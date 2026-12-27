import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s40132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 7674737329858134196246) (lf 90117)) (node (lf 2885984291) (lf 918828887084433452) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1130485978969063432) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 7453115184498247565320) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000833945388945089052676) (lf 1026932871938015243) (lf 6789167522324991524902) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 1144031965176578100) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 1103489670777962516) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130791) (lf 7453367386077380771848) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 8412553050711841521688) (lf 7674728344649111994430) (lf 117108525670533)) (node (lf 12282388643) (lf 1035930175722291258) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 137999447556128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227927) (lf 6789167508031340363788) (lf 3227927) (lf 3227927))) (node (node (lf 10404224881745549475850) (lf 7822239228152575868956) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16711622837) (lf 8486466156383682871372) (lf 16711622837) (lf 16711622837)) (node (lf 192420910940238) (lf 1130534360165761072) (lf 192420910940238) (lf 192420910940238)) (node (lf 3359043) (lf 6789167512429386874900) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1597603) (lf 774702701744422923) (lf 7453250302382673575962) (lf 1597603)) (node (lf 12148056227) (lf 1117010366875484204) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 1130511267736879112) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941677) (lf 7010438362724686807048) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 125351439925259) (lf 7674728331454972461094) (lf 647215)) (node (lf 1351106279510458404) (lf 8043618185729653817398) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323595) (lf 1130500273559961622) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056413) (lf 5903624713299868942348) (lf 2056413) (lf 2056413))) (node (node (lf 10256777044238889312262) (lf 8486421091800106762264) (lf 8191291225207982391364) (lf 10256777044238889312262)) (node (lf 103915996995749) (lf 981886980462428218) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104422856248672326) (lf 1130517866685792292) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3473693) (lf 7674674273965792755724) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236557) (lf 918820090991411228) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 963886875604074580) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826977) (lf 1130511271360757822) (lf 1826977) (lf 1826977)) (node (lf 3342667) (lf 7305793440084505690132) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 1035913683047514123) (lf 7453250305681208459296) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 8043600170231632674868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 1130491476795719692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15839396016) (lf 7453205256490795139080) (lf 15839396016) (lf 15839396016))) (node (node (lf 10134659219) (lf 8486204919017992585240) (lf 7010591507102250238000) (lf 10134659219)) (node (lf 130303739076749) (lf 8412634131997808754742) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1130534358420930582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3187075) (lf 6051207673089068548108) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 8412697165899917639704) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 112157300195400) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711868569) (lf 1130514568285077542) (lf 16711868569) (lf 16711868569)) (node (lf 3244331) (lf 5903633724897170210836) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682645) (lf 1117010365801742364) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228309039) (lf 8486484176279750525014) (lf 4228309039) (lf 4228309039)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 6789095455934860443670) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 136351521865739) (lf 909815092638990368) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 139650056912948) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 134699570495500) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056419) (lf 7453277314084833198088) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122309) (lf 7822230218754297856024) (lf 855785091249979448) (lf 46732801122309)) (node (lf 7449600047) (lf 1117012566569861174) (lf 7449600047) (lf 7449600047)) (node (lf 1712333) (lf 1130493677161185312) (lf 1712333) (lf 1712333)) (node (lf 3195149) (lf 6789122472035066576908) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 8043555121041219354652) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 1026940568519524424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1103496269324222506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359031) (lf 6789122476433113088020) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 7527082324569524437036) (lf 1564827) (lf 1564827)) (node (lf 1441185969377509408) (lf 1144040763819868250) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 1130525566220091472) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 7453250300183650320406) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 8191264178321450680342) (lf 155659)) (node (lf 12013838499) (lf 139649520042028) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 1103472077786349576) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498697) (lf 5903624711100845686792) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552835717) (lf 963886874261880843) (lf 7231952430489609371686) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 1144034164199866420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119860459299010) (lf 1130525562193559572) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114783959) (lf 7453376393276635529224) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822122132367603810436) (lf 918817891968155672) (lf 7674737351848366751806) (lf 7822122132367603810436)) (node (lf 6863008549520194945170) (lf 7822338323837052616762) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681647124) (lf 1130496975964553252) (lf 186922681647124) (lf 186922681647124)) (node (lf 3408153) (lf 7453250294686092181516) (lf 3408153) (lf 3408153))) (node (node (lf 10537361555) (lf 819740901202378780) (lf 10537361555) (lf 10537361555)) (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587355) (lf 1130511270958104632) (lf 17114587355) (lf 17114587355)) (node (lf 3342661) (lf 7674638249566820237332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 963853888912556043) (lf 7231979445490303877146) (lf 1409359877)) (node (lf 12148121765) (lf 981879283881033772) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839618) (lf 1130514566271811592) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 675614717875765256) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 136354877718539) (lf 909818391173873702) (lf 3288473613)) (node (lf 97318390292645) (lf 1144016572147777590) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1130507970141470742) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007229) (lf 6493920523659648335884) (lf 2007229) (lf 2007229))) (node (node (lf 12282175639) (lf 7896161310237346398232) (lf 8191264204709729747014) (lf 12282175639)) (node (lf 101716973625493) (lf 1144039662160740410) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 137999715991588) (lf 14430134423) (lf 14430134423)) (node (lf 3211553) (lf 7305766414088694906892) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635348) (lf 136349911416860) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224218816401005428890) (lf 1117012568583127124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122060556337312) (lf 1130525565012131902) (lf 122060556337312) (lf 122060556337312)) (node (lf 3490125) (lf 882786897804951572) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 819749693805658123) (lf 7674674284960909033504) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 837768491569725492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 1130500272888872972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 7305649318299359805448) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 774702703623634968) (lf 828759095439196208) (lf 12013723795)) (node (lf 8707709976289488486540) (lf 8043735279319965663286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (node (lf 3260675) (lf 7231799293808627335180) (lf 3260675) (lf 3260675))) (node (node (lf 31338296188937) (lf 8486529178191163850776) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123407855638) (lf 981901273039798344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2039961) (lf 134701315325990) (lf 2039961) (lf 2039961)) (node (lf 3457325) (lf 7231799298206673846292) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 1144034162589253660) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 8486529212276024311894) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 1130517868967493702) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 7231844335302459260950) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205143287027277830) (lf 981884780365135883) (lf 6789149506826970382372) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 918833287144243252) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874249) (lf 1103469879568367636) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859763) (lf 7305739390291907379208) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190675) (lf 8486313005409049673752) (lf 882806689014251576) (lf 99516071190675)) (node (lf 1466419) (lf 1144039661892304950) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1130500274231050272) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7453205258689818394636) (lf 3326221) (lf 3326221))) (node (node (lf 10268876937) (lf 1144008873821437980) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 1035953265466703944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 138000118644778) (lf 1810651) (lf 1810651)) (node (lf 3391803) (lf 7453205263087864905748) (lf 3391803) (lf 3391803))) (node (node (lf 1827007) (lf 1144013272941756460) (lf 1827007) (lf 1827007)) (node (lf 5033746499) (lf 1117019166726733924) (lf 5033746499) (lf 5033746499)) (node (lf 65427989127207) (lf 134705073422430) (lf 65427989127207) (lf 65427989127207)) (node (lf 3408231) (lf 7453313350578433622038) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 6789122479731647971354) (lf 548883)) (node (lf 15235080355) (lf 8486421102795223040044) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 1103475376321282056) (lf 55531042086981) (lf 55531042086981)) (node (lf 197919140249672) (lf 7305577260705321746440) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 112161729912964) (lf 139652204494859) (lf 8191183122324250886182) (lf 112161729912964)) (node (lf 12483657899) (lf 1035926877456089140) (lf 12483657899) (lf 12483657899)) (node (lf 44535388921869) (lf 1130488178931875862) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577650871) (lf 7674755336560062316552) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309060) (lf 1026904284635660312) (lf 936853183077679166) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 8043735281518988918842) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916741) (lf 1103486373316771876) (lf 14295916741) (lf 14295916741)) (node (lf 3162395) (lf 6789194529629104635916) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 7527109337371195686940) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814563866) (lf 1035940071595622476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 2089183) (lf 1103496270263746616) (lf 2089183) (lf 2089183)) (node (lf 3260743) (lf 7453313349478921994260) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 139648177471495) (lf 7674755346455666966554) (lf 2483134469)) (node (lf 15369412773) (lf 1117018063456993324) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 134699302060040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960209) (lf 7453178234893030866952) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435957257) (lf 17047683083) (lf 7010591503803715354666) (lf 5435957257)) (node (lf 95119232770189) (lf 981884780365283382) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1130514567211335702) (lf 130306155323533) (lf 130306155323533)) (node (lf 1126034063100707004) (lf 7305577262904345001996) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14429905047) (lf 954846691000483864) (lf 936857581124190278) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 136351924961338) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 1103483074916057126) (lf 14430036119) (lf 14430036119)) (node (lf 3227941) (lf 7305793435686459179020) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397525) (lf 8043735265026314502172) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107357) (lf 1117018066141347924) (lf 12685107357) (lf 12685107357)) (node (lf 6778806339) (lf 1130512371275055172) (lf 6778806339) (lf 6778806339)) (node (lf 3244369) (lf 891794097059708948) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 94565113888779) (lf 7305793446681575456800) (lf 73735)) (node (lf 127005875298467) (lf 1144016572013559860) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200121538) (lf 1103489670241091596) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056437) (lf 7305658325498614562824) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 8043555118842196099096) (lf 882802290967740464) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 1144030865799151670) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1103489671180615706) (lf 6375989319) (lf 6375989319)) (node (lf 3514795) (lf 675616916899020812) (lf 3514795) (lf 3514795))) (node (node (lf 10330428900450345582600) (lf 1117019161626460184) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 105015777091751) (lf 136353669611592) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1130500274902138922) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 675621314945531924) (lf 3211569) (lf 3211569))) (node (node (lf 8117414157133615939724) (lf 1144039660147474460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228325409) (lf 1117019165787209814) (lf 4228325409) (lf 4228325409)) (node (lf 1603338648727093284) (lf 138001997692998) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539291) (lf 6272631657866327261206) (lf 3539291) (lf 3539291)))) (node (node (node (lf 221195) (lf 981886979388424203) (lf 792723701350400036) (lf 221195)) (node (lf 101166882275464) (lf 8412670159695316156468) (lf 101166882275464) (lf 101166882275464)) (node (lf 50032947060803) (lf 1130494775867523092) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007269) (lf 828737105206640648) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 819738699897421848) (lf 8781541992974418231352) (lf 117110136283283)) (node (lf 3557187603) (lf 136351656525878) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 1130511269347491872) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 6272631652368769122316) (lf 3260687) (lf 3260687))) (node (node (lf 12416458905) (lf 8412526031313100505116) (lf 12416458905) (lf 12416458905)) (node (lf 3825655833) (lf 126450951569480) (lf 3825655833) (lf 3825655833)) (node (lf 1810645) (lf 1130507971886301232) (lf 1810645) (lf 1810645)) (node (lf 3522875) (lf 6272631656766815633428) (lf 3522875) (lf 3522875))) (node (node (lf 2214797329) (lf 8412535047308448284716) (lf 2214797329) (lf 2214797329)) (node (lf 13356277955) (lf 139654621593700) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 138004682096744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342697) (lf 7305766419586253045782) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 7674566195271317061658) (lf 1335429)) (node (lf 1351717) (lf 8043735273822407524396) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 1103483072902791176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1630363545428901930) (lf 666607518621007880) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385041) (lf 1035947767908483083) (lf 7305766428382346068006) (lf 385041)) (node (lf 26941055131685) (lf 139650057191476) (lf 26941055131685) (lf 26941055131685)) (node (lf 12248998395249496195084) (lf 1130493676490096662) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2089211) (lf 936823496263729160) (lf 2089211) (lf 2089211))) (node (node (lf 47832446984211) (lf 139648177864728) (lf 8191246189211708604484) (lf 47832446984211)) (node (lf 1387137825643986964) (lf 963872581952913466) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 1103490771363348516) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293467) (lf 7010591487311040937996) (lf 3293467) (lf 3293467))) (node (node (lf 120409073868947) (lf 8486340029205837201436) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 139654621397068) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587351) (lf 138001058168888) (lf 17114587351) (lf 17114587351)) (node (lf 3162443) (lf 7231979442191768993812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 819740897712504843) (lf 6789149504627947126816) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 139649520320556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1103463281961631756) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973843152) (lf 6789122469836043321352) (lf 15973843152) (lf 15973843152))) (node (node (lf 1204243) (lf 7822122132363240767512) (lf 7453340383171314171946) (lf 1204243)) (node (lf 97318390243469) (lf 136351656247350) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1130525562327777302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1148555360443678910) (lf 666609717644263436) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 13745439023113) (lf 8412679151501408124952) (lf 999910174930747466) (lf 13745439023113)) (node (lf 34638441930791) (lf 963882476215304264) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711868629) (lf 1103489671985922086) (lf 16711868629) (lf 16711868629)) (node (lf 3260711) (lf 8191264172823892541452) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 1117009266290098204) (lf 103914386186381) (lf 103914386186381)) (node (lf 851282596235411612) (lf 136353669791828) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15504023779) (lf 1130517868833275972) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 8781559987581718446100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 963869282075574283) (lf 7674737335355692335136) (lf 1122313)) (node (lf 11208532105) (lf 1026919677798449204) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1130514566540247052) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056439) (lf 7305676339897124077576) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 1116987275788779544) (lf 7305766438277950718008) (lf 29139004497941)) (node (lf 4228243499) (lf 1144031965310795830) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 1130517866014703642) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260681) (lf 7231817308207136849932) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 139654620971032) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841239) (lf 1035945568885194824) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 1130511270018580522) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424565) (lf 7305604288900155785236) (lf 3424565) (lf 3424565))) (node (node (lf 1319063) (lf 136349911695388) (lf 1319063) (lf 1319063)) (node (lf 516129) (lf 1117018066544001114) (lf 516129) (lf 516129)) (node (lf 1099008066820260004) (lf 1130525565817438282) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342687) (lf 6789149499130388987926) (lf 3342687) (lf 3342687)))) (node (node (node (lf 42333143965709) (lf 126450682888203) (lf 7231979450987862016036) (lf 42333143965709)) (node (lf 58827026571307) (lf 1144030865664933940) (lf 58827026571307) (lf 58827026571307)) (node (lf 99739700883462732043010058) (lf 1103483073708097556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798679) (lf 7674701293364533772296) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516071190661) (lf 1144014371111223320) (lf 936849884542795832) (lf 99516071190661)) (node (lf 12550840499) (lf 954865381221662778) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1130517866417356832) (lf 14430134467) (lf 14430134467)) (node (lf 3195157) (lf 7453223273088327909388) (lf 3195157) (lf 3195157))) (node (node (lf 32437539397651) (lf 1144013271868014620) (lf 32437539397651) (lf 32437539397651)) (node (lf 136901614297269) (lf 8486457149184428113996) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832803997) (lf 1103496269726875696) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7674584206371291693076) (lf 3350935) (lf 3350935))) (node (node (lf 1319065) (lf 8043618180232095678508) (lf 1319065) (lf 1319065)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 6789032397843495747592) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 7453367393773962166294) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 8191246163922941165590) (lf 155653)) (node (lf 2886000675) (lf 963864884029227052) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1130488177992351752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 7674476113383164837896) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 1035940071326973963) (lf 7453250308979743342630) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 8412697181293080428596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860459299010) (lf 1130512368053829652) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712130775) (lf 7674728314962298044424) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136348821) (lf 837753100688637976) (lf 8191237178713918963774) (lf 117110136348821)) (node (lf 12282388627) (lf 102261695512634) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1103512761327796256) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 7010528436916257636364) (lf 3277079) (lf 3277079))) (node (node (lf 10404368996933625331722) (lf 8043600157037493141532) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16711622809) (lf 1117010369022967884) (lf 16711622809) (lf 16711622809)) (node (lf 192420910907470) (lf 1103486374658949176) (lf 192420910907470) (lf 192420910907470)) (node (lf 3178821) (lf 7305676346494193844244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106663500726404) (lf 819738698689216523) (lf 7305739400187512029210) (lf 106663500726404)) (node (lf 15369281699) (lf 1144031964639707180) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 1103490769484300296) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 7305586267904576503816) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863934033926) (lf 136354743484427) (lf 7453376409769309945894) (lf 9961593105863934033926)) (node (lf 1351106279510458380) (lf 8486340043499488362550) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082829) (lf 1103483073842315286) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056381) (lf 6051198665889813790732) (lf 2056381) (lf 2056381))) (node (node (lf 10256777044238822162438) (lf 918817893981454360) (lf 936856481612562500) (lf 10256777044238822162438)) (node (lf 103915996995733) (lf 1117012566838296634) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104422856248672278) (lf 1103503965503078436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3490077) (lf 8191183108030599725068) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 954848888547246108) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 1117010369559838804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810641) (lf 1130512370872401982) (lf 1810641) (lf 1810641)) (node (lf 3375437) (lf 7453367392674450538516) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 136349911056395) (lf 7010591498306157215776) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 819754095341912116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1130493675819008012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974931) (lf 7674566185375712411656) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 702645111867277336) (lf 7305739412282139934768) (lf 10403094675)) (node (lf 6936768500368374268044) (lf 918834386655871030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1130491477735243802) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 6272568601973985820684) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 8486484142194890063896) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 136353132675144) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040021) (lf 1103496269055787046) (lf 2040021) (lf 2040021)) (node (lf 3309867) (lf 6124994653782087483412) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 1144031963565965340) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576148527) (lf 981902373625217110) (lf 34638576148527) (lf 34638576148527)) (node (lf 1035953273856082082) (lf 1130534361507938372) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359063) (lf 693636812966674454) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 139650056749067) (lf 8191291205416773091360) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 7822338320538517733428) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 1130534357749841932) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056403) (lf 7674638242969750470664) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 7896017195049270280216) (lf 7305793459875714990136) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 1144034164334084150) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1103473178908606496) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 7010483400919983849484) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 8486276978811053899804) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 1035947767908483144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1130517867088445482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408183) (lf 7010483405318030360596) (lf 3408183) (lf 3408183))) (node (node (lf 1826971) (lf 8043591158634331406380) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 136354072445018) (lf 1597507) (lf 1597507)) (node (lf 57731273482279) (lf 134704133898320) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457381) (lf 765694407004733462) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 909809595080851478) (lf 286731)) (node (lf 15235063971) (lf 7822338316140471222316) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 1130493675550572552) (lf 46734412161093) (lf 46734412161093)) (node (lf 197919140266084) (lf 6124985639985762959368) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552966797) (lf 981901273039798283) (lf 7305739406784581795878) (lf 112711552966797)) (node (lf 102815948431523) (lf 1026919678201331764) (lf 102815948431523) (lf 102815948431523)) (node (lf 14631395522) (lf 134700107366420) (lf 14631395522) (lf 14631395522)) (node (lf 17114783927) (lf 7674737322161552801800) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957885309074) (lf 954846689523990552) (lf 891817186803892286) (lf 7822230220957885309074)) (node (lf 1482805) (lf 7896125300132025040954) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1103478676735262756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3424537) (lf 7674611223571009454092) (lf 3424537) (lf 3424537))) (node (node (lf 12550643867) (lf 1116992773615435804) (lf 12550643867) (lf 12550643867)) (node (lf 32439015923739) (lf 1026932872340865100) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1103490772705525816) (lf 1827035) (lf 1827035)) (node (lf 3162439) (lf 7010591491709087449108) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 1026904284635267083) (lf 7674728324857902694426) (lf 2483101701)) (node (lf 11611185285) (lf 1117012565898772524) (lf 11611185285) (lf 11611185285)) (node (lf 954875284410613892) (lf 1103496267042521096) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1648378493358686254) (lf 5903651732698609958920) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957261) (lf 139653412601867) (lf 8781559997477323096102) (lf 5435957261)) (node (lf 103915728511147) (lf 918834384642572342) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 1103489670912180246) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941725) (lf 6789068428839538032652) (lf 1941725) (lf 1941725))) (node (node (lf 14429659287) (lf 8043735262827291246616) (lf 909835983359918150) (lf 14429659287)) (node (lf 103915996881045) (lf 1035930175990972474) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 1130534359360454692) (lf 14967038151) (lf 14967038151)) (node (lf 3244321) (lf 7453340366678639755276) (lf 3244321) (lf 3244321))) (node (node (lf 1279039888305635340) (lf 918820093004709916) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9224227823600260169882) (lf 1144034166347350100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 138001460822078) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 7453376399873705295892) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 837764092583575559) (lf 828750299346173984) (lf 13221666949)) (node (lf 12282290339) (lf 7527109350565335220276) (lf 12282290339) (lf 12282290339)) (node (lf 127008023044291) (lf 1103483073171226636) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 6789149491433807593480) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 855780693203468336) (lf 14161207443)) (node (lf 8707709974640019669132) (lf 8412670160794827784246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 1130500273828397082) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 7305586270103599759372) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598996) (lf 1117018062114816024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105015777091763) (lf 1026937269984591944) (lf 105015777091763) (lf 105015777091763)) (node (lf 136353804877976) (lf 137999850209318) (lf 136353804877976) (lf 136353804877976)) (node (lf 3506477) (lf 7305586274501646270484) (lf 3506477) (lf 3506477))) (node (node (lf 6936696433977169445004) (lf 8486529180390187106332) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325175) (lf 1117018066275565654) (lf 17114325175) (lf 17114325175)) (node (lf 1603338648727339076) (lf 1103503967784779846) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440987) (lf 7305631311597431685142) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10268778629) (lf 1026920777309929483) (lf 6789167521225479897124) (lf 10268778629)) (node (lf 101166882275492) (lf 1117004869854134324) (lf 101166882275492) (lf 101166882275492)) (node (lf 12101424440460528091144) (lf 1130491477332590612) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1728691) (lf 7453313342881852227592) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 810731502924365848) (lf 7453376419664914595896) (lf 117108257235091)) (node (lf 3691421747) (lf 1035927976967716918) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 1130504672277626912) (lf 6107586627) (lf 6107586627)) (node (lf 3162383) (lf 7674566187574735667212) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 810733699665920028) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 125351439925320) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 1130534359763107882) (lf 14832853205) (lf 14832853205)) (node (lf 3440955) (lf 7674566191972782178324) (lf 3440955) (lf 3440955))) (node (node (lf 999903581619568790) (lf 819749695013699628) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5570650179) (lf 1144040764490956900) (lf 5570650179) (lf 5570650179)) (node (lf 57731273252903) (lf 138003608305758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457383) (lf 7674674279463350894614) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 7010483408616565243930) (lf 548899)) (node (lf 12013887651) (lf 918828889097732140) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1130496974085505032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 7453151213295266594824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112161730035853) (lf 1035945568885194763) (lf 828753597881057318) (lf 112161730035853)) (node (lf 102266125508770) (lf 1117019163505508404) (lf 102266125508770) (lf 102266125508770)) (node (lf 42336231399437) (lf 1103469879702585366) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372063017957162926262) (lf 8191264170624869285896) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237015) (lf 1035911484024619032) (lf 1071961172301643838) (lf 1237015)) (node (lf 1387139475112869924) (lf 1117009268303364154) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916693) (lf 1130507971080994852) (lf 14295916693) (lf 14295916693)) (node (lf 3195163) (lf 7453277316283856453644) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 7822257242551085383708) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 1117019165116121164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699612375) (lf 1103503966845255736) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293511) (lf 7674674278363839266836) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 139648177471499) (lf 936833391868379162) (lf 4630618117)) (node (lf 15369281669) (lf 1144039661221216300) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276964839556) (lf 137997836943368) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040960177) (lf 7674539163777948139528) (lf 16040960177) (lf 16040960177))) (node (node (lf 3288604689) (lf 6346382606463792283672) (lf 7453313361573549899818) (lf 3288604689)) (node (lf 130303739125925) (lf 1026920777310076982) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 1103496267982045206) (lf 121509793800333) (lf 121509793800333)) (node (lf 140204310388959) (lf 7453151215494289850380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 963870386017198226) (lf 1117009266021662744) (lf 999907975907491910) (lf 963870386017198226)) (node (lf 9002857884217955877012) (lf 139650459844666) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650839) (lf 1130504672680280102) (lf 16577650839) (lf 16577650839)) (node (lf 3162407) (lf 882782499758440460) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 1144039663905570900) (lf 12685058221) (lf 12685058221)) (node (lf 6778806307) (lf 1103492972534120516) (lf 6778806307) (lf 6778806307)) (node (lf 3260753) (lf 7674755343157132083220) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 98960878764043) (lf 7453367399271520305184) (lf 188423)) (node (lf 126456052375714) (lf 918833285130944564) (lf 126456052375714) (lf 126456052375714)) (node (lf 15436792007) (lf 1130511268005314572) (lf 15436792007) (lf 15436792007)) (node (lf 2007267) (lf 7453232278088559411208) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 8412490000317058220056) (lf 7674737344151785357360) (lf 1220629)) (node (lf 4228259887) (lf 8043744286519220420662) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1130511268944838682) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1144040759390683160) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 139652204494920) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1130504672948715562) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 6789095454835348815892) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 1035913683316555804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516153) (lf 1144040763551432790) (lf 516153) (lf 516153)) (node (lf 125909316706469) (lf 1103512763877933126) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244383) (lf 6493992586751244533782) (lf 3244383) (lf 3244383)))) (node (node (node (lf 352267) (lf 1035930175722176523) (lf 7010591500505180471332) (lf 352267)) (node (lf 101166882259080) (lf 8486457135990288580660) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979623499) (lf 1130496974890811412) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007253) (lf 8781478916191355863048) (lf 2007253) (lf 2007253))) (node (node (lf 86321931657349) (lf 8412535036313332006936) (lf 7674755362948341383224) (lf 86321931657349)) (node (lf 3959873587) (lf 139650191409206) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1130512368859136032) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 6789140486433576091660) (lf 3293455) (lf 3293455))) (node (node (lf 12416393353) (lf 8486313007608072929308) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 136354877718600) (lf 3825639449) (lf 3825639449)) (node (lf 1810637) (lf 1103489672657010736) (lf 1810637) (lf 1810637)) (node (lf 3211583) (lf 6493992585651732906004) (lf 3211583) (lf 3211583))) (node (node (lf 1297054836503805968) (lf 1116992774689177644) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13624713411) (lf 136354877751398) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 5460866824533992112136) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359083) (lf 7453340372176197894166) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 720660609754202138) (lf 1597573)) (node (lf 55528894341157) (lf 954857686116761644) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1130504670667014152) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630361895557480490) (lf 5903633718300100444168) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647185) (lf 136354072313867) (lf 7453340380972290916390) (lf 647185)) (node (lf 26941055131661) (lf 139654621200436) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 1103473178237517846) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056411) (lf 999873891047030792) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 7822338305145354944536) (lf 891820485338775620) (lf 10256632912558071889926)) (node (lf 1387139475112755220) (lf 1117010367815008314) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326235) (lf 7231952416195958210572) (lf 3326235) (lf 3326235))) (node (node (lf 981886983818403986) (lf 837755299711893532) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399648923) (lf 8043744303011894837332) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827037) (lf 1103512762938409016) (lf 1827037) (lf 1827037)) (node (lf 3195211) (lf 7305766418486741418004) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 7305658338692754096160) (lf 9463472261)) (node (lf 1368103) (lf 139654621134892) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1130484879725854732) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973843120) (lf 7010483398720960593928) (lf 15973843120) (lf 15973843120))) (node (node (lf 1543675923) (lf 7895909108658213191704) (lf 855777394668585002) (lf 1543675923)) (node (lf 103915728511117) (lf 139650191130678) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 134700241584150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1148555360443547838) (lf 8781316788803793485836) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31337759301653) (lf 8486466127796380549144) (lf 1071967769371410506) (lf 31337759301653)) (node (lf 34638441930775) (lf 981896874993221704) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430150809) (lf 1130511269750145062) (lf 14430150809) (lf 14430150809)) (node (lf 3309863) (lf 909804097522712588) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230797) (lf 1144030864054321180) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 139652204675156) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1103503967650562116) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 936830093333495828) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13745036271621) (lf 981883680853491723) (lf 8191246169420499304480) (lf 13745036271621)) (node (lf 12416589991) (lf 1035926877187407924) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 1103496267310956556) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023651) (lf 7453250292487068925960) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1144008873553002520) (lf 7453340390867895566392) (lf 46731190542357)) (node (lf 7449468971) (lf 8412697182392592056374) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 1130525562596212762) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293449) (lf 7305604284502109274124) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 774704902646890524) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 117654858416200) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 1103490771766001706) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473717) (lf 7674539170375017906196) (lf 3473717) (lf 3473717))) (node (node (lf 1564833) (lf 139648446578716) (lf 1564833) (lf 1564833)) (node (lf 3825606689) (lf 1144039664308224090) (lf 3825606689) (lf 3825606689)) (node (lf 1099004218327990436) (lf 134703731245130) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143932933) (lf 7114129419) (lf 855774096133701668) (lf 42333143932933)) (node (lf 58826892337187) (lf 8043744285419708792884) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291179273090748661770) (lf 1130504671472320532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798647) (lf 855758702970912776) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 7527109335172172431384) (lf 1071957873766760504) (lf 117108257235077)) (node (lf 12148170915) (lf 963872580610621498) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1103503965234642976) (lf 14430134419) (lf 14430134419)) (node (lf 3227925) (lf 738667311682322444) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 6863008536317934354460) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639129) (lf 954875278302806092) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 1103503966308384816) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 6789149498030877360148) (lf 3408193) (lf 3408193))) (node (node (lf 10805813401) (lf 837764095804915756) (lf 10805813401) (lf 10805813401)) (node (lf 14161600707) (lf 1130480481410842632) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 7010393326728413020168) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506539) (lf 7674728322658879438870) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 891795196571336726) (lf 286725)) (node (lf 11208532131) (lf 1026915279751938092) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1103469878763061256) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 5534689829625983565832) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 112157300195339) (lf 6789194543922755797030) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 8486484157588052852788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13691871426) (lf 1130514567077117972) (lf 13691871426) (lf 13691871426)) (node (lf 16712130743) (lf 8191237149027105013768) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283269) (lf 1116994972370288664) (lf 882809987549134910) (lf 117110136283269)) (node (lf 12550824099) (lf 136351924682810) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 1130534359092019232) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293463) (lf 7231889365801174908940) (lf 3293463) (lf 3293463))) (node (node (lf 10404369013426366930954) (lf 8412535038512355262492) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1116994424628740248) (lf 1117012568046256204) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1576312102422495310) (lf 1130507972423172152) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3195205) (lf 7453250299084138692628) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 837753097467133963) (lf 7453313352777456877594) (lf 1089541)) (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1130512367248523272) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 7453160220494521352200) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 139653278367755) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 1351104630041640972) (lf 837769593363054646) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 1130504671606538262) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 6124985642184786214924) (lf 2007277) (lf 2007277))) (node (node (lf 10268893331) (lf 1117004867975086104) (lf 999906876395864132) (lf 10268893331)) (node (lf 99517816152213) (lf 1144034164602519610) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 1130525563267301412) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522845) (lf 828739304229896204) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 963856087936204828) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 1144031967324061780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810593) (lf 1130514569895690302) (lf 1810593) (lf 1810593)) (node (lf 3440973) (lf 7674728321559367811092) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 139648445939723) (lf 7305739403486046912544) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 1116992775226048564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 1130494775330652172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974899) (lf 720650714149552136) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1116978479695626264) (lf 7453313364872084783152) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 1117004869988352054) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 1130493676758532122) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 6493929530858903093260) (lf 3227907) (lf 3227907))) (node (node (lf 31338296188949) (lf 1117012564556595224) (lf 31338296188949) (lf 31338296188949)) (node (lf 65424633159703) (lf 139651667558472) (lf 65424633159703) (lf 65424633159703)) (node (lf 1745049) (lf 1130517866820010022) (lf 1745049) (lf 1745049)) (node (lf 3375405) (lf 6789077440436839301140) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682637) (lf 8486484144393913319452) (lf 121506840682637) (lf 121506840682637)) (node (lf 1432179320012849198) (lf 1117012568717344854) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1876069) (lf 1130514570432561222) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 6789122477532624715798) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205138888510980100) (lf 954863182198259723) (lf 936836690403262496) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 7896125296833490157620) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 1130485979774369812) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056371) (lf 7010591485112017682440) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 8043591147639215128600) (lf 7453367412465659838520) (lf 83418980732527781374738436)) (node (lf 1369121227842879504) (lf 8486529194683838267446) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 1130494776672829472) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 7231844329804901122060) (lf 3260685) (lf 3260685))) (node (node (lf 10805780629) (lf 774704904928591900) (lf 10805780629) (lf 10805780629)) (node (lf 9076626847213796245654) (lf 136354072313928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1130525563669954602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424567) (lf 7231844334202947633172) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 810742498040643628) (lf 1564823) (lf 1564823)) (node (lf 4765294659) (lf 139652607328346) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 138002668781648) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506533) (lf 7010591492808599076886) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 936831192845123606) (lf 548875)) (node (lf 11476983971) (lf 7896125292435443646508) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1103473177297993736) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621353597059760200) (lf 6789068426640514777096) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 94568470126724) (lf 1035944469373550603) (lf 7453313359374526644262) (lf 94568470126724)) (node (lf 102266125508770) (lf 1117018063993864244) (lf 102266125508770) (lf 102266125508770)) (node (lf 1679437) (lf 137998642249748) (lf 1679437) (lf 1679437)) (node (lf 16577781975) (lf 8191246156226359771144) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 963853888912949272) (lf 8781541996272953114686) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 918836585679126586) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531270608053633044) (lf 1130500274499485732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490073) (lf 765688909446594572) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 1144014371379658780) (lf 14698127515) (lf 14698127515)) (node (lf 1414164371814629418) (lf 1117018065604477004) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114587351) (lf 1130512370469748792) (lf 17114587351) (lf 17114587351)) (node (lf 3211591) (lf 7231952420594004721684) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 136349642588167) (lf 882790196339834906) (lf 4630585349)) (node (lf 15369347237) (lf 1144034163662995500) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 1130517864806744072) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718439) (lf 6789095448238279049224) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731785) (lf 16643866635) (lf 6789194546121779052586) (lf 2214731785)) (node (lf 97318390292621) (lf 954863182198407222) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1130511268676403222) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941693) (lf 7010429357724455305228) (lf 1941693) (lf 1941693))) (node (node (lf 118209782161559) (lf 8412670144302153367576) (lf 8781560015069509140550) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 1117019163908161594) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 1130496976098770982) (lf 14967038103) (lf 14967038103)) (node (lf 3277089) (lf 855760901994168332) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 1117004868243521564) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 8486529211176512684116) (lf 12685107381) (lf 12685107381)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 7674737328758622568468) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 94562832187403) (lf 7231979448788838760480) (lf 13221798021)) (node (lf 15503515811) (lf 8043618184630142189620) (lf 15503515811) (lf 15503515811)) (node (lf 14362927298) (lf 1130504670935449612) (lf 14362927298) (lf 14362927298)) (node (lf 1666396739890462770) (lf 7010510420318724866056) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 7822194189957278826520) (lf 7305793455477668479024) (lf 12013756563)) (node (lf 8707709976289488437388) (lf 954863183674900534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 1130504671874973722) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 7453160222693544607756) (lf 3318163) (lf 3318163))) (node (node (lf 10330428896601853558792) (lf 1144039659879039000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 1035944469373550664) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1103512761730449446) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 7453160227091591118868) (lf 3522861) (lf 3522861))) (node (node (lf 8117288054694580748428) (lf 1026906484061798428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139650796044470) (lf 1144039664039788630) (lf 139650796044470) (lf 139650796044470)) (node (lf 1603338648727339044) (lf 1130525565549002822) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473755) (lf 7674566193072293806102) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10201669764) (lf 139650190983179) (lf 765702103586127908) (lf 10201669764)) (node (lf 96768164659336) (lf 1144026467618357300) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 1103472078591655956) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 7674674271766769500168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626131) (lf 1116991673835356184) (lf 7674737348549831868472) (lf 99516339626131)) (node (lf 3959857203) (lf 1117019163639726134) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1130507970812559392) (lf 6107586579) (lf 6107586579)) (node (lf 3211535) (lf 8191075021639542636556) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349897) (lf 7822230220953321111580) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825655861) (lf 136354743484488) (lf 3825655861) (lf 3825655861)) (node (lf 14832853197) (lf 1103483075587145776) (lf 14832853197) (lf 14832853197)) (node (lf 3473723) (lf 8191075026037589147668) (lf 3473723) (lf 3473723))) (node (node (lf 1318945) (lf 7527091331768779194412) (lf 1318945) (lf 1318945)) (node (lf 6644392003) (lf 136354743533668) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178857) (lf 828744801788035094) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 7231844337501482516506) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1117004869317263404) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 1103478674856214536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 7674512142180183867400) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 918828892453707908) (lf 136353803845643) (lf 8781478932684030279718) (lf 918828892453707908)) (node (lf 12483649698) (lf 1144040761269731380) (lf 12483649698) (lf 12483649698)) (node (lf 44535388872717) (lf 1130491477466808342) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130745) (lf 909801898499457032) (lf 16712130745) (lf 16712130745))) (node (node (lf 47830433718291) (lf 83569997840408) (lf 7453376426261984362564) (lf 47830433718291)) (node (lf 1387139475112869908) (lf 1144030866067587130) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832803989) (lf 1103489671851704356) (lf 14832803989) (lf 14832803989)) (node (lf 3244315) (lf 7674638245168773726220) (lf 3244315) (lf 3244315))) (node (node (lf 12550627475) (lf 8043618171436002656284) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 136353132920908) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967070935) (lf 1130525564609478712) (lf 14967070935) (lf 14967070935)) (node (lf 3342663) (lf 8191183112428646236180) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 774704900767711243) (lf 6789140497428692369440) (lf 2483200005)) (node (lf 125906229502117) (lf 1117019162968637484) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1103512759717183496) (lf 1630279) (lf 1630279)) (node (lf 16040730801) (lf 693629116385280008) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436088337) (lf 702645109585575960) (lf 828755796904312874) (lf 5436088337)) (node (lf 103915460059277) (lf 1035927976699035702) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1130517865746268182) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310388927) (lf 7674512144379207122956) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1253401) (lf 1144030863785885720) (lf 8191291228506517274698) (lf 1253401)) (node (lf 9002857885867424645268) (lf 139654621249594) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1103486373450989606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211559) (lf 7453376395475658784780) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 1117019165652992084) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 1130514570298343492) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 8191264177221939052564) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 918833285130780683) (lf 882793494874718240) (lf 319495)) (node (lf 11879637157) (lf 954862082686779444) (lf 11879637157) (lf 11879637157)) (node (lf 126458200121538) (lf 1103490769752735756) (lf 126458200121538) (lf 126458200121538)) (node (lf 2007251) (lf 7674593206973476683784) (lf 2007251) (lf 2007251))) (node (node (lf 15944596496403) (lf 8486276976612030644248) (lf 891809490222497840) (lf 15944596496403)) (node (lf 7449485359) (lf 963870382929657910) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1130512368456482842) (lf 7449862223) (lf 7449862223)) (node (lf 3211529) (lf 6789095450437302304780) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 136349643259928) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 981902372551442504) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1130507971483648042) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615890572) (lf 1117019161894895644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228259873) (lf 136353804009558) (lf 4228259873) (lf 4228259873)) (node (lf 130307497435301) (lf 1130534361642156102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 6789140491931134230550) (lf 3277151) (lf 3277151)))) (node (node (node (lf 614411) (lf 139650459451403) (lf 7674674287159932289060) (lf 614411)) (node (lf 1400875) (lf 954862084163272756) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1103478675661520916) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007221) (lf 7231979435594699227144) (lf 2007221) (lf 2007221))) (node (node (lf 99516339658901) (lf 819738702179123224) (lf 909828286778523704) (lf 99516339658901)) (node (lf 3959840787) (lf 139654621216822) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 1130514567882424352) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 7231862344203410636812) (lf 3326223) (lf 3326223))) (node (node (lf 6789122479188201341064) (lf 810733701947621404) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 16643866696) (lf 12416639157) (lf 12416639157)) (node (lf 1810589) (lf 1130512369932877872) (lf 1810589) (lf 1810589)) (node (lf 3277119) (lf 7231862348601457147924) (lf 3277119) (lf 3277119))) (node (node (lf 10805813401) (lf 1144014372453400620) (lf 10805813401) (lf 10805813401)) (node (lf 14161584323) (lf 139654621610086) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 5682227753418909384712) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391851) (lf 855766399552307222) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 6789140494130157486106) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1117009267363840044) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 6124994647185017716744) (lf 1941733) (lf 1941733))) (node (node (lf 385035) (lf 139652607197195) (lf 855775195645329446) (lf 385035)) (node (lf 24741897609229) (lf 837769591081353270) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 1130494776001740822) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056379) (lf 5534689831825006821388) (lf 2056379) (lf 2056379))) (node (node (lf 10256777027746147745798) (lf 7896125281440327368728) (lf 7674755369545411149892) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 1144031965579231290) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1130514568150859812) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 7305739392490930634764) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 1116994972638724124) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 8412679184486756958292) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967087313) (lf 1130534360702631992) (lf 14967087313) (lf 14967087313)) (node (lf 3244363) (lf 7453340371076686266388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 981870486713761803) (lf 6789167519026456641568) (lf 10000343173)) (node (lf 30239724199971) (lf 819754093060210740) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 1130485979237498892) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857723101360) (lf 7231844327605877866504) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1812111379) (lf 8043483061248158040088) (lf 7305793452179133595690) (lf 1812111379)) (node (lf 130304007577741) (lf 7822338321638029361206) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 137998776467478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1148555359906676926) (lf 5682272791614206427148) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 18143619768329) (lf 963853890255241240) (lf 999913473465630800) (lf 18143619768329)) (node (lf 31339772698647) (lf 1026932871938015304) (lf 31339772698647) (lf 31339772698647)) (node (lf 2040023) (lf 1103490771497566246) (lf 2040023) (lf 2040023)) (node (lf 3326247) (lf 8781559983183671934988) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 8043744272225569259548) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 139654621462612) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 1130525565414785092) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 999880488116797460) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852209157) (lf 1026919677798285323) (lf 891800694129475616) (lf 40133852209157)) (node (lf 11879637129) (lf 98963160629300) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 1103503963892465676) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023635) (lf 7231916385199915925512) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 810731500642664472) (lf 7674701319752812838968) (lf 46732801155093)) (node (lf 4228243495) (lf 8486484158687564480566) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010252525584) (lf 1130534358689366042) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 7527046286976412385308) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 136353803845704) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1130512369530224682) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 6051252713483388846100) (lf 3506485) (lf 3506485))) (node (node (lf 1826977) (lf 139654621003804) (lf 1826977) (lf 1826977)) (node (lf 466977) (lf 1035947768177016922) (lf 466977) (lf 466977)) (node (lf 9003074083391570215076) (lf 138002266128458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375461) (lf 7453232285785140805654) (lf 3375461) (lf 3375461)))) (node (node (node (lf 42334217805837) (lf 16643588103) (lf 891802893152731172) (lf 42334217805837)) (node (lf 58827831877675) (lf 963869283418030132) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 1103486372243030036) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986667575) (lf 8781505937789120135176) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136316053) (lf 7822257240352062128152) (lf 7305793463174249873470) (lf 117110136316053)) (node (lf 12148170899) (lf 981886979388538938) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1130525562998865952) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 6789149493632830849036) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 819740898920677404) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 1117009269511323724) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 7674593213570546450452) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 1116994973712465964) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1130484879457419272) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 7231754255613330292744) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539307) (lf 882787997316579350) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 7674755344256643710998) (lf 548869)) (node (lf 11476967587) (lf 136350985158700) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 1130491476527284232) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870067985174806694) (lf 5682263782215928414216) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 136353132675079) (lf 7010591501604692099110) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 1117012566435643444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14631403723) (lf 1130517865612050452) (lf 14631403723) (lf 14631403723)) (node (lf 17114783975) (lf 882780300735184904) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641530511650192507012) (lf 1144016570134511640) (lf 8781532989073698357310) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 139650459566138) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647172) (lf 1130494776941264932) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326231) (lf 7305676342096147333132) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426299748362) (lf 8486322014807327686684) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1531963) (lf 1144034165810479180) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 1103489673193881656) (lf 14967070935) (lf 14967070935)) (node (lf 3227973) (lf 6789194534027151147028) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 954846689523597323) (lf 7674674281662374150170) (lf 872488965)) (node (lf 125906229436579) (lf 8486484153190006341676) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 1103492968507588616) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 7674521149379438624776) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 126450951569419) (lf 891803992664358950) (lf 2214731789)) (node (lf 1351106279510409228) (lf 1116994974383554614) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849485) (lf 1103486372377247766) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007261) (lf 6272559594774731063308) (lf 2007261) (lf 2007261))) (node (node (lf 100615582834835) (lf 1144026465739309080) (lf 7674755370644922777670) (lf 100615582834835)) (node (lf 103916265447573) (lf 1117018064396517434) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 134701181108260) (lf 14430134471) (lf 14430134471)) (node (lf 3178785) (lf 7231979437793722482700) (lf 3178785) (lf 3178785))) (node (node (lf 10477894764999764770828) (lf 1026906483658915868) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227824150619963546) (lf 8412697198885266473044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1712289) (lf 1130517868430622782) (lf 1712289) (lf 1712289)) (node (lf 3457357) (lf 8191237155624174780436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 7453313356075991760928) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1144014372990271540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 1130496974353940492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 6789140484234552836104) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1144000077459849240) (lf 7674674293757002055728) (lf 14161191059)) (node (lf 8707655931444491223180) (lf 1144026467752575030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 6789077436038792790028) (lf 3252619) (lf 3252619))) (node (node (lf 31337759285257) (lf 1144034162320818200) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 963886874261880904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711852185) (lf 1130525563401519142) (lf 16711852185) (lf 16711852185)) (node (lf 3440941) (lf 7010438369321756573716) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 1117012564825030684) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200551866551) (lf 1144034166481567830) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139264581) (lf 1103496271203270726) (lf 57731139264581) (lf 57731139264581)) (node (lf 3490135) (lf 7010483406417541988374) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143286557491204) (lf 981884780365135879) (lf 999887085186564128) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 8412634130898297126964) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 1130488178797658132) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859795) (lf 7231952413996934955016) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657363) (lf 8412526029114077249560) (lf 7674728341350577111096) (lf 86321931657363)) (node (lf 1450157) (lf 1117018064128081974) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 1130496975696117792) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 7305631306099873546252) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 1116987276057215004) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 139652607197256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 134701583761450) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359035) (lf 7305631310497920057364) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 1116991675177533484) (lf 1826967) (lf 1826967)) (node (lf 5033730115) (lf 139654621511770) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130534362313244752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539301) (lf 7305739397988488773654) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 999881587628425238) (lf 286739)) (node (lf 12013854883) (lf 8412634126500250615852) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 1130494775062216712) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621353597059760200) (lf 7010429355525432049672) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112160656171140) (lf 136353669611531) (lf 7674674288259443916838) (lf 112160656171140)) (node (lf 11544125602) (lf 1144039661758087220) (lf 11544125602) (lf 11544125602)) (node (lf 44535388921925) (lf 1130534358286712852) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 891787499989942280) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957683957892) (lf 981868287690866712) (lf 909831585313407038) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 1117004870256787514) (lf 31339638579221) (lf 31339638579221)) (node (lf 186922681532436) (lf 1103483074781839396) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522841) (lf 8781415867995595816972) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558611) (lf 837755297430192156) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 1144039663368699980) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1827031) (lf 1130514569493037112) (lf 1827031) (lf 1827031)) (node (lf 3227975) (lf 7305739396888977145876) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 136349642588171) (lf 7453376403172240179226) (lf 1409392645)) (node (lf 12148056197) (lf 8486529189186280128556) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276495052932) (lf 1130525561388253192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17047609574) (lf 7231817306008113594376) (lf 17047609574) (lf 17047609574))) (node (node (lf 3288473609) (lf 17047683079) (lf 792726999885283370) (lf 3288473609)) (node (lf 103915460059301) (lf 963870381587365942) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 1130512368188047382) (lf 121510062301325) (lf 121510062301325)) (node (lf 1810621) (lf 7231790286609372577804) (lf 1810621) (lf 1810621))) (node (node (lf 118209782145171) (lf 8486457120597125791768) (lf 8191291226307494019142) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 1144040761672384570) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650887) (lf 1130500274633703462) (lf 16577650887) (lf 16577650887)) (node (lf 3326241) (lf 8781505939988143390732) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305586188) (lf 1144026466007744540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107373) (lf 1026937270387376212) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 8191246162823429537812) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7231862348606289805445) (lf 918828887084204043) (lf 7453340377673756033056) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 1116994974249336884) (lf 15503646887) (lf 15503646887)) (node (lf 15436669122) (lf 1130507969470382092) (lf 15436669122) (lf 15436669122)) (node (lf 2023669) (lf 7231871349203642138632) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 7895981166252251250712) (lf 7674728336952530599984) (lf 14161240211)) (node (lf 3288719403) (lf 1117009268034928694) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1130507970409906202) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345598984) (lf 1035911484293300248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107957911) (lf 116555346772040) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1130534359494672422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 7674521155976508391444) (lf 3178801) (lf 3178801))) (node (node (lf 8117414157133615939732) (lf 1117018062383251484) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228325425) (lf 1035945569153761366) (lf 4228325425) (lf 4228325425)) (node (lf 1603336999258325028) (lf 134703462809670) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490139) (lf 720658410730946582) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 954865381221548043) (lf 6789194542823244169252) (lf 106507)) (node (lf 101166211170440) (lf 8043735278220454035508) (lf 101166211170440) (lf 101166211170440)) (node (lf 50033081294923) (lf 1130493676355878932) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040053) (lf 8191183105831576469512) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 1144013271599579160) (lf 891813888269008952) (lf 117108525670547)) (node (lf 3557187619) (lf 1144040761403949110) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 1103489671583268896) (lf 14430150867) (lf 14430150867)) (node (lf 3244303) (lf 720652913172807692) (lf 3244303) (lf 3244303))) (node (node (lf 10805780617) (lf 8043591149838238384156) (lf 10805780617) (lf 10805780617)) (node (lf 31339772813337) (lf 139653278367816) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 1130504673351368752) (lf 14832853149) (lf 14832853149)) (node (lf 3506491) (lf 720657311219318804) (lf 3506491) (lf 3506491))) (node (node (lf 2214830105) (lf 8043600165833586163756) (lf 2214830105) (lf 2214830105)) (node (lf 97322144410151951708749891) (lf 139653278416996) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798918) (lf 134706147213416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309929) (lf 7231979443291280621590) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7305631313796454940698) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1144026467081486380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 1130500272620437512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630363545429098538) (lf 8191020976244990836744) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139275) (lf 139652338728971) (lf 7231979452087373643814) (lf 139275)) (node (lf 1417261) (lf 136351522308148) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 1103472078725873686) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905708437688) (lf 8191291192222633558024) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47832447000599) (lf 136349642981400) (lf 7674737355146901635140) (lf 47832447000599)) (node (lf 11363446580124630417428) (lf 8043744288718243676218) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14295802005) (lf 1130511269615927332) (lf 14295802005) (lf 14295802005)) (node (lf 3277083) (lf 792710507210866700) (lf 3277083) (lf 3277083))) (node (node (lf 14698373275) (lf 8412553052910864777244) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559979) (lf 139651667804236) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587355) (lf 134702523285560) (lf 17114587355) (lf 17114587355)) (node (lf 3457353) (lf 828743702276407316) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 810733698323546123) (lf 7305649331493499338784) (lf 4630683653)) (node (lf 125906229436549) (lf 136350985437228) (lf 125906229436549) (lf 125906229436549)) (node (lf 47833655337027) (lf 1130534357481406472) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906513073) (lf 6125039683181291503624) (lf 15906513073) (lf 15906513073))) (node (node (lf 5436219409) (lf 7526974227183351070744) (lf 7231979454286396899370) (lf 5436219409)) (node (lf 103915728511141) (lf 100062672257078) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 1103503964563554326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1148555360443678942) (lf 8191020978444014092300) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18143619768341) (lf 8043744270026546003992) (lf 936859780147445834) (lf 18143619768341)) (node (lf 1499191) (lf 954875276826345544) (lf 1499191) (lf 1499191)) (node (lf 1761493) (lf 1130507971215212582) (lf 1761493) (lf 1761493)) (node (lf 3227943) (lf 891789699013197836) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186389) (lf 954848890023739420) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 1144040763417215060) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 1103496271069052996) (lf 6913024035) (lf 6913024035)) (node (lf 3375445) (lf 909808495569223700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 954862082686615563) (lf 7453376406470775062560) (lf 581639)) (node (lf 12416508069) (lf 963869282075738164) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 1130512367516958732) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007219) (lf 7010528434717234380808) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 774702705905336344) (lf 7231979461982978293816) (lf 46732801122323)) (node (lf 3154468903) (lf 1117010367546572854) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1130514567479771162) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 7010456379322219577356) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 139648178143256) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669463) (lf 1026938369496236104) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 1103489672254357546) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 7231817312605183361044) (lf 3391797) (lf 3391797))) (node (node (lf 1319067) (lf 1144040759659118620) (lf 1319067) (lf 1319067)) (node (lf 516145) (lf 139654621478998) (lf 516145) (lf 516145)) (node (lf 1099008066820260036) (lf 1130517869235929162) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 738672809240461334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 125351037042699) (lf 828752498369429540) (lf 1155085)) (node (lf 32438747504683) (lf 1117009267900710964) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 1130500273425743892) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 7305766411889671651336) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 1116992773347000344) (lf 8191291218610912624696) (lf 117108525703317)) (node (lf 12282405043) (lf 918836583665827898) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1103496268653133856) (lf 14698602707) (lf 14698602707)) (node (lf 3178773) (lf 7305649320498383061004) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1116991674103791644) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 17047683144) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 1130514568956166192) (lf 14832804045) (lf 14832804045)) (node (lf 3309887) (lf 7305649324896429572116) (lf 3309887) (lf 3309887))) (node (node (lf 1319069) (lf 837764093523214380) (lf 1319069) (lf 1319069)) (node (lf 15235326147) (lf 17047683178) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 5903588682303826657288) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 7305793441184017317910) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597587) (lf 702645106632753163) (lf 6789149501329412243482) (lf 1597587)) (node (lf 11611185315) (lf 1144030865128063020) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941709) (lf 6789077433839769534472) (lf 1941709) (lf 1941709))) (node (node (lf 647179) (lf 1035953265466703883) (lf 7305793449980110340134) (lf 647179)) (node (lf 26941055082509) (lf 7527109351664846848054) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1130496975025029142) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546404981246148614) (lf 8412634115505134338072) (lf 909834883848290372) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 8486484160886587736122) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1103496268921569316) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440925) (lf 7453313345080875483148) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 1144016570402947100) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 8486466160781729382484) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827025) (lf 1103489673596534846) (lf 1827025) (lf 1827025)) (node (lf 3260747) (lf 855765300040679444) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 1026906483658555403) (lf 7305676353091263610912) (lf 11074084997)) (node (lf 56628540203047) (lf 7527091336166825705524) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 1130488178260787212) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973613744) (lf 7305631303900850290696) (lf 15973613744) (lf 15973613744))) (node (node (lf 1812127763) (lf 8412417942723020161048) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 103915460010125) (lf 8043699250522946633782) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1103512760656707606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3162371) (lf 5903633720499123699724) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188951) (lf 1117010365533306904) (lf 31338296188951) (lf 31338296188951)) (node (lf 65424767508503) (lf 1035940071326974024) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761433) (lf 1130512369261789222) (lf 1761433) (lf 1761433)) (node (lf 3195179) (lf 999876090070286348) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638229) (lf 8412679153700431380508) (lf 103914654638229) (lf 103914654638229)) (node (lf 4228341807) (lf 8412697199984778100822) (lf 4228341807) (lf 4228341807)) (node (lf 15504007363) (lf 134703328591940) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 6272586621870053474326) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133852274697) (lf 98963160465419) (lf 8191264183819008819232) (lf 40133852274697)) (node (lf 12416508041) (lf 136351522029620) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1130525561656688652) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 7527082313574408159256) (lf 8191210153817619808312) (lf 46732801187861)) (node (lf 7449468967) (lf 981884781439172662) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 1103472079396962336) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3178765) (lf 7674539165976971395084) (lf 3178765) (lf 3178765))) (node (node (lf 10268893321) (lf 7822194192156302082076) (lf 10268893321) (lf 10268893321)) (node (lf 7010591510958326464662) (lf 139652338729032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1130514568553513002) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522869) (lf 6125039689778361270292) (lf 3522869) (lf 3522869))) (node (node (lf 1269911) (lf 810742495758942252) (lf 1269911) (lf 1269911)) (node (lf 401441) (lf 1117019166055645274) (lf 401441) (lf 401441)) (node (lf 1099008066820014244) (lf 1130534361910591562) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391845) (lf 6494019608349008805910) (lf 3391845) (lf 3391845)))) (node (node (node (lf 80999653353768227677749252) (lf 16643588107) (lf 999889284209819684) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1117010367412355124) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 1130507970007253012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114800375) (lf 7305793433487435923464) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626117) (lf 8043618169236979400728) (lf 7453367415764194721854) (lf 99516339626117)) (node (lf 12550856883) (lf 1026922976333332538) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 134700912672800) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 7453232280287582666764) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 7527091322972686172188) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 1144030867275546700) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938767) (lf 138000521297968) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1144016571476688940) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1103464381204840456) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 7305541231908302716936) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 7453376400973216923670) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p40132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20743b352678bce17b46e85265867a2baa931c69b22f2121c62b84a31b91498605980af180d497e34e869906f60f323a8c6e10ea20b9292ec2991885058e01e8162a4b700a40305259816648a292bcd410bda371292ac8190dc1494e34d8cc719ae17b48bc8cd4a4a334fc2f28d4aa49f1bac05151c98c9a47243ee524d808a0232925c07300aa080c91982850e6a206439f5249807601b2909d2130e6d491e02a9232a48b0684921c0a30102272e37588170dbd258e01d808c82b3258c4b9821b1395054e35186a1248201b40ac8153039d490635186a1247f00ec01e81d2a41f133c2698dc48d9f1e5405186cf0de91b1e37780a28d83028c37586ef0d821b1c369878f241e019291ec0a308861bbc91dc8130f1d48e639d87d70f2548de02a80571a7d48d60fe8294a467080c12151c58d364712918c69d0d32199432c8365079948be1f4851f089148b634d84cf09a635dc8bc8d74a457184c1f4854f08fd48a605186eb0d821d3c1725227a2f23732912c7010235488e05f81e11991488666a917919ad487e05f9210a43b0184001811a8ea320643a8521ba42a028a908d211014548664098700a42f33cc1ed8d8ca42b1c04909c8130ddd4846378916f0235483e0038442a41b184c658520b80e201cc6645209837a46ea903c8170df931be0ce819f011a010c637520580a647828fdc053005602b409e91df80c246f605191bd0da51c5e3ff87169a2f345c605845b1a350d7634e91fe86a71a8c34f869d06a647ec8ef835d058a47fe106829486bb1a7434c83cd23be0d446ce81db1a0a47ec695833706ba3304029813f23fe046c37e86c10da6097461b802b015a0182901c20100e612b42518dc31bbe00e41f38014a403178422451ff817e078466e43518d3a1a641a883cca3bf353c9008d8124060d4c8ef82ad1ad60b5c03980550d3a1a640f48ded2372028c37786c70e6e47fa901d2011b02076c682869d0d3202b461b81e5079a199432c826706c948068fd8d2b1a9e07fc1a986a30d3e1a7417182c5052a00640f08cdd00e2480c90080b3015e34148b28c36a40746e40f48deca4030b4402a869d0d32028c37786c7079a1cdc19b8240a3ff46fc8fec3370799473e8e78732a3f7477c1a982b90f3d47de40b8732a3bf318c1a991f503b63414053806f0d461a7c8fb8d6b059607a40f281e11bda330466e81a123be04f48fd51df80a646e48ef80a305ae09546a751fb84c630da8fcc8190e2547de631835323ea076c68280a700de0a5c34e869b05520a5469580210062078466e81a100fe1b7c360871103d207942458ded1982377c05f854f030547d6351869f0d3a0b248f9c2cd23e3081c14a51ef902e1e2a8f6c4c500ae47ae05186eb0d821eb426c51e98e26288e40c86ec86a7076c1a9479f8d3e18ea1a9c3531b3a288c8e38d6b00e634140f481e503c237b46608cdd237204fc64780bf23d2029c05680b518c630dc6f3803b0122123425184ad1bbe370c2a783e7030611e438b87ff0f3d47a605f805300e6477c051827723cf06048eed1dd0e21478e34e869907990d4e8e38d6b0d3a1a640ed8d0523c636041e6833706a60d446608d4f00a6080c16b826104ce09046958c370e6600ac056813d23cb1b043698060a3c7471c6b58a23053234ac14d8c63008a34141328c3723c6067404651e380a202cc167807303d207946f68cc1237204f48f0c0a323bf1bac8eec6c123b71c9c0f951d98482475e38191d58ffe1ce28e9c11b00c2474637e91cf902e1b4a8e6c729145b206437c4a238d321a6c5118a2ca39700ec8b251c9903a201a511c69b0d32198c32c81e903ca07846f68cc119ba153c6ef91791baa14d428f8a22a38f1a7414851c58946121a366c6cd0e751fd640d87f4a3871cec05186cd0de5470634e869906a60f328dfc203048146f640b86ea991f06740cf81a1191e318c8ddc043011946e634d84d1099a46de6ea91791bbd46d634c862ea35318b435c4211a3521d9a107c20f042219b28d9c12d06c946c60be81a88eaf206c3ab51ad8cea46b28d7c679087a14828d6c2f7065d46ae10480228ec320743b051a9903a1d528d3c4e70a11469608b83489017202c32651a38e3e1eee40a87ba8f931f2440e871ca3431a6433f86b8a33f19fc386c66f0d2d1b46368870ca33b1f3c3ed876ea3371edc8ccc81d0f91465e32687cb102a202a8cac52123271edc3e1c81d0f85464634e83a5074e0c14147518f862a46363ae86d10f7e14228c5c71f0eb320543ac5189803a007c2e15187842a0a3a8c2c4e50a0d460e00b801f085546068ba917f840e0a3a157c207055e0a328bec325018a041a8bdc3f9090545e61fc848aa2ef0b9439988170e9d0ea634e83af075145d634e83a8a2e7113c346844c82c7058c03651718f2245be3ff8702a2db0eb417c832c84130824105866ca2d7031c28051698ae612f28b3c4c309b945960b7806ca2c707748ac5161818204228afc5730981457634c869d1665456e40b87ac8b3b167435851599852153c61751578cea08c42ef515387e6454a8aac3f1089d454e24f8482844f13e427d866b0caa0cb411b8227004545462bd83b70d61453e2bd86b0a29b0834146514b88e618623efc81b0fbd45262b986b0a28f11cc2ab514589e613d4011514385e60ef41c65141841a094a89fc4e90aa1) (ReplayFast.packedGroup 6 0x131c268927b1b494b3e6b8834319414b3605f807307120d0c0c092b524321c52511c0150146288c36152cb8de60a0c3a1c7d70e8547c634e8d0d23e23542964d2c919b94afe10392bea5930e246b552c7891635da3c3c8130f0d4b1637a84470f2b1de43ca52978d3a0ab414849cb9396028a8f4c389014647a40c0515b8146137c8ad86ea81c700a402880ad033e018c94b80e2a58702b40eb8ce4a58335441c48d70a57f1a741548292a55f04e495752bd8712060295cc051014a4ae295dc0ad014a33a4670924d18814ae603f8063256f49d437152b5817e046a959c38905054ac60eb81d48dcf1bcc37380a3098e1334268927b19e91da640d8768a55f050c64a52ad8f6a1de437452ab8e864aa63eb86e6a49b0ae49264975a55223ac53a80db12e94aa695480d901ba26da954c93101be230a953c743002a4a363eb86caa4bf1bcc0515259999e077c65447b990361ee2925c2ed06291be6176838e85eb1a6c34e82f5067e497c94681df0df235c4654805303ae33b405981e31b52492c6aa829506ba008469b848b05a2369403a84cd2451492e059869900e60b3c92c8dad0c5e1784914924b09a234dc2fc8da2a4b3135492c52a58916369292cc2cf00e649628aec2951aa91be60ef86a30cca196434f92a50dee0da41b1835d0df11bde37b915ca51b497c19f82f5251a0d746658ccf0d461a7c95282c504ae33361e78ccca54b1a6451c529b80aa1a748df8241246a3322946d25f25364a34952529b998e333c33286590d3a32441b483430dee2a92946c33f1996497c1ea8ccea4bf0cfc17a86990d3a1e7c0f08ccb251a331c02a82d1079a46d419b81db0bc2330c12380b322ed1d9e39b82408df3095c162433f85ea0cfa37bc3bd0d322bca19fc69905ce28e217ad15d067e078434c82f515e60cfc37b86650cb24a4c35186510cca198434c869f251209549568cc48def0cfc14b91c70d32497c0ed81e503c2330c6488cc92552300c09e8956868f0bb4189433f85ea4a6c37b8cce85eb4a6c17a876b102a1d943b3881d0eaa0a5c17992a703be078465491c71aaa09dc37c8d372556361419f8346a557095c12d8d13053235c237cc1e1052e471c6aa807303be32a419e8d850df20a6414e8d7104ce30740f181d71b5233b48fd84cd09a2131c9318da4a53f36942678dac8df3361414b869d1a260c4c1328261183a35c437c8c4f0536355492dc20705251be6057929d03be32a40da8c7f017604e492d9297253d0d1e0ef81e11952014c14b869d1a6e0d1c9558d1304b2081412a8c1d052635c494e81411aaa02bc14d8061189e1b540da881918fe1be405d836d253d4aae1b581df03c232a414b86a30ca2199434e8219065a075c1488ced1aaa04fc14c829d1ae2313c12e81b502ea31fc18888eaa54f0cdc94d86990d3a0f3466742f5a5360bd237bc1df0ded4a6e94d83bd0776194433086990d3e2bcc37b92a7198a4abc1ba92aaa55f1a8c32886650cc21a6434f92ad865a4aae54c85d904362fba953c3bb0cca19649538361199a09541e78ccaa54f098466583d5254b0764661529b877a077c1dd86f78cca196434c8af306c60df45fb42f5871e0e4417a82f305da09dc94d86f703c2300c95392a5187e0a7414d8cc504c6332a953d2a903b64a9a954c26704ca332c14c8cc4a54f330c66681e51922014c08d87030ffe1ce48df83db198e097466552a580764a8e09a806ca543076c0e746f7852e333c60e81df19524a846278963036a06cc63f8ced026e077c65481b518fe014c08d86fd0e06205c3ff86f70e724a7c8df80351a6e096468952a1853a0a6c68982631ae14a6e94d8ccf2542075c67652a183be32a4056813d253a014414b80610da61b5440b88190e661be48df8d37253e313c14e829b1a2609546b8529f8d361a740da8c7f01c606740cd8017011906d634d869d03694a7634d869d004e00a46278c7f036b030c0da819aa537014403981e103ca07a40ed8c9119b6330c056813d02361bf438188170ffe1b4c37880a309a21334263928119ad4a662568090a52f1be440c86d4a52b33243098cd6a2b3456460152838d321a741e69283251a199432c929383ca0d92948c6610cb21a64301862ea51f0b3c1688d2ca51b0b8c944c79f0d321a741e6824f23694a0e8e382e30d321a74941879f03b607940f081e90c5e482c944824f07994a2e029928f059e48a49458dcd185e4a346f5528f80a6304c6b48d5d251b04f42308068a51713442668c2525023712944c69b0cc2196464e8d2d19ca351c3018053059e02cc8bc9229099a3502937c4d1099a49ba633d28918ce30ec0cf8c3e98cf06940d08c66a51331ac66181a318814a0e92f9282a50f02cc620528582fa49aa93bc6990d3a49da941d2872506076c8e39285015202cc9248c40a50f4a0c0ed91c724c24a16168823b00aa198432c869903d218bc0f08603241610d4942922924fa13346b2528585a2015434c862f0bc245dc919528385c61e7a935c2ed24d549de1bb83cca4bb49dc92e8c46a5031a6c8bc9263195e009c93fc13d00c149f634d8d5f22f2357293dc69b090e498c2468027010149e64098736a4ef0a7c14d8d08a4eb204c36b52738d3630a48bc8c24a4b7015492d52718d36133c269926f9a8245e469f526d80a6028c90a8122a4d70c4c108838ea4d3)) (q (ReplayFast.packedGroup 6 0x2949458ce884f3075c02c827925c6078413c930d033a075c02880a30dd64c2c40b86e10e4e0a6c0f98ce8a61b0b641678d7084f306740eb81e303c20144350827925164c2c05182d905b64bac6d6530b813e48d40eb80510dd61bbc40b88130e4e1c0408d80bb03e64c2662081b518d54a2e0bb82f503ae02b40588cf9188247149458cf484f306740bb82f500a20294370827923bd1b860528119013e48d40f0805100fe1b8c370881310321c0437681210146147428f82d905b6368c6d684458bf2114a08cc1d703c607846d48cfd07a20f546ca825b1af9027e91a823b03ae078c0f080510d360cdc04f8d471b5233f41ae833b015a04f46b28d9500e60b6412b8d25005608048fd80610da6205c3c586bf260e37648bc848b1b9a00841f183f304a600546de85e10232116c22253078d32132c2678dcd1bda4c162fc862ea60737b496cc6131bb1027e11d81d703c2014434d869d013e4b0c69b8ce51b3a49fc95c8d2d238e0a5414b801d0042066c245819d1a8201d496c88190dc201fc622929725f70f5469752d98dda0f0405152b9847649fc6ce923503ae339409e81e11a6e4b0c028807305b2477a93fc027005231140da8c70a4df0144016846700c5367634d926e813f48d40eb869b0d321a741ae8d9d013e133426a84c709a246e493e862f0bf237146e88cf31b92121c2459263027a127c31a801f004e36c46ba819b08ce0a6c0ce92b89b3b48d40eb81e100a24b643c588170da6367401592fb24fe33b297dcd9d00564b643c588170da60d7491a81d700a24bec673927f815a49fa97ec2e11ad54bee96c878f10261bbc91a81d700a2016403982d9260e028c056926125a3096c674528b8c2618d46824d9da5b21e3c40986ef03ae07840288d9d06d6095c97d8d1319c201cc16c93049b3b4b643c788130dde0d7491a81d703c24c0c6ce8073260e344a6cec1e1246a0d7498192d90f221ffc381878f10261bbc3c588170da61b7c19b817705ea075c0f181df00b21a7c102825304aa4bf497f80750c2636742fc864109ae4c1c67692d11ae202b413c928aa60f014419d82d919d64c1605680a2a607355419d8d52a6031a7c31d85f91aea33cc1ea8da2a5ff369419d8d8ea5fb1a7c320869b25f3138424352d9866e48d40f080510d364b64900833b25f2345c102825704a6363c2f09179091636646c683e308c2110a68bc05100b21a6c68e91790916346c1f183f30a3e345c22052fb86ba354c12b8d08a5f348d402881e1066e4b64900835d0d364bec6af927d0916147c6b483e325f1480634d8da522f2122c6d1802107c6147c9008252a5f701cc96c923503ae014434d82d923f633d48bc848b1a0233cc1f1851f25f3118422052f78a3e2c7296cc35d246a05dc17a81d703c201d496c86131aaa339c19d82e11aa6095c97ad1fb1a114b6619b923503c2014496c92f50bc248bc6ce85f91b46346c19d82571b1936766d68d2b0676095c6ce52f58d32094c31782051a554b6603a835d246a075c0f0869925ea18bc03a835d00a2178491785f91b4633cc96c8d5ca5eb36b46828d6b25b30b648fd52d388b6110a91ac1df03c232a411d8c9d03ae32541e883d5194a096c650423b83ae078c0f081df00a24b4c11d8c95195232e405682dd25aa4bd496c80a30dde204c39b869d237e090491a8c9ea5eb077c0f0823b1952075c373cc9507aa328211dc1d700b208ec37392e3815a498467446e7a5a6075c0f181df00a21a6c34e92e305ba4bbc957813d18d633f40da80c31882066c037819d25e61cec3eb86e6a5e71a748df8241246a339a977c051243a1f5c39d8241001e00148e9423ba5a6075c0f180510d3a4b8c16e92ef047633f409e921d0fae1cec8df824125e348d46b2521d80a21b6c382921ca5df4b8c16e92d303ae014405680a5188206d494b8c6b19ce04e405d91bf23ae046a11dd2e305ba4b4c028869904761ffc37887390482091c00585e1014618bc976c4d5237108ee96981df03c2199432c823b06d205dc17a81d725ca0b9c9765213a426091a976c6990d3a2aa48e389f504fa339a975c6350b514b8e96981e103ae014434d869d253a33b4056813d00c21b4c36b881710261bf439592e2a5d31a6c34c8ae2a5cf33d48bc8cf2a5cb1cb438180510d361a7409e92e3823602e40cd92e1833a07ca96fc6f125bb1ffc3ba52db99ce4afc67052d3a5a6075c0f081df192a32a496d83d5259d4b6e0ef81e319724b540f08ca905ba075c64a80ad02ee0bd4028869b0d3a4b6405186eb102e1b7c96d8c3d004e4b749578c650186066c0ce808100fe123414b8487238e32c464f84910c2632d431a8cc0a5bb077c96d8c3d004e078c65c92d503c232a416e81d7192a02b402892d923bd47968f286eaa5b7077c0f18cb925aa078465482dd03ae3254056805125b2028c37588170da606d463280290286018296cc07300de327c96bd29718794b5634d84cd09a232c48bc8caea5a7075c0f080510d361a741a1929d19da02b409e80610da61b5440b88190dd61bf437092d1013a0b4416b8d711aaa471c94b8295052e313c00e807f033a066a968c1e103ae33b409e80ad03c636a4028869b25a231fc05d811d0a3e368c8bc8da500ea133405152d183c2075c67680ad03c636a4028869b0d3a06d40618c4f033601bc0ce80a3099a) (q (ReplayFast.packedGroup 6 0x4ae41a082d105ae4aa49674341a2ba02fc03880510d361a641a08da70162131c05186ed0dde206440986c30e261e6c39b82430bc218bc6d685ed1b4645e46d2854f030606741a283e3089d0d16028801508f20094013848d011e313a1a0cced25720cf41a2834122ba02fc02883ed04861cec3eb87930e323694266854f07d51c6634d91790916368c1f1851f09a211221f6c6990bc218bc6d685e71b550fae03880510de61b2c38c80a3030602bc0ce928f07c200543bd83eb07da202640d88090c994ae68ae80bf00e2014434d92b904821cec3eb86f30e0a048c28f8da322f2369426680a301624aee2d38da6a5731a74957c2d105ae35c4954cd5524c30b9c148405ba43a046434c869d03b60f3419b805b05a20b5c6748ce723ab0b9c8e3405b80a202fc8ea8cf50a9e1334038805925e61cec3eb86f30d961c1438c80a3256a048c0c1926100b6147428f819d19e64aec0ff844d07c600528eac69b0d3a45e42458cf30042147c14a812319ce1c0c16b91d5237d49fe6d481db19f91d9e90e81190226027c35186650cb21a6434f869d07760b741a1836925d21bdc3b3886d24fe07ac9548d7d015e4bbc09c8c8915520e240be8d65131a0a5414881bd040e0b32954c3430d321a74554807105ba014434e838902fa359414a8291252e07f414b8c5f04820294013807f25521cea93fc34305ba49fa94dc297050549fe0ee8071253633cc93f859f19f149fe0ee80510162131493f529b83ba01c4028869b22f233d423a859f19f202c493fc0a30dde204c39b92f290db336c0ee8cc28ecf1bdc1a192e905ba49fc04f80510d3221b43b3851f0afe335495780a30dde204c39b929a8ecf1a64436857d0226027c028869b0cb2198c56c853522f2335c26692af014649b4377800f10261d9a957c69b22f2027c05780a50162332c61f8cd9252e4a5431a8cdca4ff0eec089809f0afa07ac974869924fe05f40fb898ca4ff1a6434e8aa8a43b0464089809f0d36199432c86990d3a198c6638ce503b607741b48d371a8e479c2a78d4122f2122c69f85350042147c14a8d2d07122c728f3c69b0d321a7497483bd164946f602891e4847702fc03891e6823304f40568113013e014434c869d02320cdc1e6823b0686333c038921d24e2457493f8da7253a0094013802b005a313c6898da1011e493425292cf1b4a0b4426191bd00d14a7604f8ccf017e01c409e80ad00a21a6c03186d3102e1afc37e8015023a0f8c28e848b1b4a0fa42268da2a4ff49c404f8ccf017e01c409e80ad00a21a6c94780630da6205c35f801507c6122c93f8da4a51f0094013802d189e4a2c6d0527f813e333c03880ad00a2018c36986d7102e204c35f872b002a07cc1f3928f1b41457634e81fd04064572938c1ed0226027c0f5927f08be49c42958da2a51f067c0d08c7f189e010c945c4ad011d487604f869d0d320cdc1e68343199e02fc0f6811303d604f40568051033a07cc39588130dae1c0490e811d0a3a49c493fc59f1b4d49c622f84651b463684912c3f10899487609e91d3815a31c6028806884771a7434c8119066e0f3409e81ed013e1a8c3508d3706760ef4699890704760efe0b581ce8477027c66386990d3a267c0cf816b18e1046609e80ad0226027c02881190476331c03892b50dfa1c0c40b87ff0da61bc41df80a323a6341c8f2c02b00c1474e056805100c200940138c45249a023469782b1251d33160139224877f1a6c33286610cb21a649388d9d1a9e351c31781e906d234dc97486f708ea35048bc8602847704f4056809f23ca08ec66591d3198a4afc1df8cc8a3a704f4056809f00a21a640ff92ef243a0b7c3eb8cdd0e7649fa11dd1e5047604f40568051256a1bf440b86d323a631240138060a3cb04f405682d125dd474e028813d256a1c0c3ff87390dfa205c36980ad0d32474c977806105be001401591e524ff091491ac5e10c5d48960d0807ea3cb35ac95f8d2aa3a704f405683bf85ae4bba13cc62f1b01046608c86a30d4207b404f81d10477014409e823b256a1bf440b86d30e061ffc39c813d015a014434c92ef00c20b4416b82df000a00ac8f88245252e17843178d6a847704f4056809f25de0b4416b8ccb252e332208cc6a30d4207b404f81d1033a04f4056811300a21a6c6638071017e4ad437e87030e02205c3ff88130da61bc438a8181030604646a09179090e47142528d3f1a8a34ec22f802d00c5046603886650cb2153c6a381e906d234dc37b83bf08ea028a04fc69b0d3a07840f181d7047648d404f8119258634dc6a38ce524fe4ae469691c7052a0a5c00e80210336122c0ce8d4100ea0f5469792e5252e1ffc62286e500fd04660eb81e303c21a641ae81190dc209e426a84c709a246e431785f919e6368c6e4863507aa35d2370c6a100e601bc03a8c471abe47142d4427986ba027c91a81d703c6078402882791aaa339c056813d23a6028c37786e11026000c91251d386ba1a8417082d31ad64bac6a846e1a46a075c1ae8ce7027a02b402891e484f348d40eb81e103be014434d869d0dc209e40a092af027a33ac676930918d60b6401380c30146066c375819d102e1b7c03f829b25a109e6370809f246a0784028827900064a7408d82d9243509e6370809f246a014434d869d04f2066c05c91d28dc3075c02c80ad24c2) (ReplayFast.packedGroup 6 0x1a6431785f90ece027c1ae920b00a21a8c6e182c9238a1d4c6b28d5d1abe07a42658d9d24511d4e34f805b0c821a8c1ae8dc3059247143b382cf237207a43a951b980b61a6431785f9013e0d7490580511b9a376426592289b87016c3b3835d250636743a9c3d500b61a6431785f900a236a46d58da303ce118465482e5027a1d4c03487d70db51d9e0f6805b06ba027c35186a10d361a6434f8767098e135426684d1244246e493e862f0bf219046e28dd1238a454c93181d1059236c40d0829b08ce256a3b3c09f00b60d7490580510ece367466283d507b6095c6c24d9da61a0b4c6aa4cc5a4520f546aa82991a251d9e944805a8e330f546d583db06a2366202dc71903ca076402d8ce51a6e4bec38c81d900b63394056809f198e01c46e180510ece351c6ce80a30dd6205c3d68cc50c6a352c6a2927b88d2137a02dcdc30d32331431785e10e3207643b3809f00a2016c93d8cdb19fa01c405692d325ae0f546be52d78d3218bc34d86610cb218d43018de122f2130c6ec52d381461bbc40987370d3a4ae491992f0a4f7370c34c8cc50c5e178438c81d9013e014434d869d24f6330c056922125860a5401081fd09164ae403a8cd6a587482c66482032571488634d84cd09a2488293dcdc30d32331431785e10e320764028869b00e249ec08c92af2572133426892e6a55f02bc0588ce90c6a33e208cc69d03fa080c08c527b80e2016c6e18699198a18bc2f080510d36198432c869d015a180c21a917924f607f4101829524fa13342a780a30de21ffc3ea8580a4f74ae426384cd1bae18d41ea8d7680b7370c34c8cc50c5e178438c81d903ca1d9c02d805124b233b48ae8da900e202b495c91ed8d3613342688da522f2368a6e1c71903ca1a746e182dd255d370e38c81e50d3a34dc16c82d31a5a49846974cc58e3207946628d3b9a760b7c1708d369a77353c16e8dac998b4b0c38c81d903ca1d9c04f80510d361a746628d4f19ba34146d68ded237201c405186ef10261cdc69d8d6b052a00840fe848b1bbe153c120833723cd34ee04f8cdd00e201448dc80a30dda206439f87130d360e241018283052e323c0c081850006153c6ef9179090e122c6ea848d07e649146e18c6308b647148f68de6998b4b0c38c81e50ece027c34d8cc51a8e36a466d8d3b1aca0e2493d84cf09a6489e9138dd8a4f734ec6b28203013e336c03880510d36028c37686ef1032204c39f878f0512184c6ec9179091637341f183f30bda47c69698dbc9a77027c66d807100a21a6c34e8295004207f42458dd9099e4ae42f085ed089e3732662d2c30e3207640f2805109aa331469d92d700e2028c37788130f1e49ec8f88ce525f634da8f8d2df03ca076434e81fd03fe457414a91f125c70f5467352df89aa014403880a30dde204c39b86eb102e1d3c0f281d904820cdc97192df19ea4b962a791e6a5c71a746aa8d7105220a5c17252df87aa479c96dc54f1aed4b5e38c81e503b2027c9294d3b8e3207940ec8cc5013e34ec929cccf19860f546654cc589aa4b0c04f80510d36331417a8cc725ae482c66492950146184c8bc848b0dde494c66a83e307e6204c669878f25a54b5e04f80510d3a0a5494b802103fa30fc03792b90bc217b42278cd4998b1354961871903b2014434e807101461bac37786f1102e204c3ff86d30f1e1cdc3ea8d3b24f633146728cf519ce4b6c2a78295237a161400e92f3026a147419b8132998b1354961805100e2028c37788130f1e34ec93d86f10ffe1f5437588170dbe1a742c0854f1abe0a4494b8297198a316296ac5ff08a54a3e2a78580a4f7014434d869d08da122c01083e307e60a546ac8d2d25ae49f269dc4d52586014403880a30dde204c39b878f0dd6205c36f871903b2079434d928f22f2121c245848d07c64b541f984d7238a4b7c69d92e318ae068493d4d3b80e234ec622802d03420202971c0510bda48ca96fc05119ca33cc67892d78bda4b4a96ac7670e324b460ec86a10b514a3e34d8699243a0f649478da4a43b1a6c34e921d19d94b0e38c81d903ca1d9c04f869b0d3a02b405780a50162330c6768cfd1a0a33a46208cf9252e4714673921d99ea0e24309854f16411c663b3805b013e01446488c9d197201c41f692d5243a327c9618cc105be1c6495c80af014a4b5c65052c380b6027c648876719721a7490e8c9f193a0a4496a83ed00e2014434c862f0bc24aa495c82d105ce328295cd1c30485487602d876719724b5464e83ed013e324403880510d320b5c90e8cc10c5e1784121873b0fae1bcc05192a9815e02c465086351969487602d8c9d05ae1d9c65c92d5013e324434d8699243a32c4947c54f2503184c5f2521d87da014434d9179091632bc1f183f30bda32b422d84430f261f5c39d82428ecf016c0f38c9d07da027c648807103d232a416e81dd192a02b4332865906d2014434d86610d320f5437b91e719421d9c660862f0bc218d41218603196a1cec8bc87d719621bcc40dc4c301451d9e1f6809f192201c416e80ad00a21d9c39d87d70de61b6c05184750992134c9408cb08ecf0b7412187198bce32f21f6c69d03fa080c14a8c9e87d71a6c26784d325cd0d1696f80a282330a54673405b8232027c3b3834100b6333c0ed8cc2868307740f48cec80b7044c08c876724fe487434e805b19da)))) (q (q (ReplayFast.packedGroup 6 0x1a740c0800f05060a5c4cf929903a1491633084350f06198c201801b013e016c1ae920b1a4201443608c5301461bc43ff87d50dde204c3808cc91abe37ac6739221095a023c0ce922da41e4a3c6b2520f813e016c1ae8cc900a2483a910c05b06ba339c04f8cc900a21a8c3508c4703a206848f88d65241f079c64f813d256a0ef411d51f18d361a642a789c89bd707640ee8c9f1aca147c6dcc54f0b09314e16c92fc8f073484360809f00b60d7490580510d36121c245849f238a12343c18d6b1ab20b846bf80a28f070f8c00d801f1a42027c02d835d2416014416c80a30f0635fc6698c530712009c6dc924503b233c26dcc57d086a196434c869d0cc614d497b8cac9aff1bac40b86d300a235fa3c1c09f00b60d749058d2100a20b6405186eb102e1b4c3c181dd1b7a35fe0168cdb88b601923c1c09f00b60d749058d2100a20b6405186eb102e1e0c36986df0d461a840e88cdb19e23104016845b08260204031850318ce04d40844cdb85b2348404f805b06ba482c0288d7f03ce336c6de8db918bd35fe16c8d21013e016c1ae920b00a235fc6568c3d192236e601692449aff027c02d835d2416348402882d901461bbc40987010dd6205c3698279027a3134669802d08b6018a626c389256a08ec19d81a104b63132690c6c1086a016c1ae809f09a61344262876719ba35ac1a98ded1bce47146d681dd03ce318c1c48d051982068438cc13d04751b0613c805b06ba027c35086510d36198434f869d0c6a1b0426884cb098a37846b18cd91bca375c0ee81e903ce1184243848b19f2369c65a83f3071204f42eb8db9098208ec57f819d0b92493469046c184f21a6431a862f0bc2016c04f835d2416014434d87190d8235a46f282d908be028c6bf86ef09b6204c246878f090e110c1f48ddc8d83014402d835d013e482c34c862f0bc21c642308d7f04f218d426f8d6305b21b026bfc69b0f621ed440987790f1e1bd422180a307c60fa416c848b1abd1c6613c8635013e1a8438c8ccf0f17076c0f485a88e3309e434c86350c5e17843c58dab1bca076c0f281e908be340465e87191bd51e2e13c86990c6a18bc2f0805108c235fc6c091f119da369c0ec8ca90a3e1e2c22351f188c2016c028835103b607946758c95028202fc28f806923a204726c0c34124fd35fe23082790d3218d431785e100a235fc2be81e90ea6369c6c084430f171e2c40b87ad09bd36060038013253935fe23086990c5e178402d80511afe36a41a88d95029201a436988170f16110c1f491f09aff118413c86990c6a18bc2f080511b0207946bf8719817e1c626c0c69b1b4e137c3d888130f1e110c1f183e9254935fe0f682790c6a016c04f805103d60d4465a8ca50292137c034898fa4ea1ec238cc051027a263a13cc05b013e014434c8719199609e46b881db03ca07a43cf8ce9194235f431789f7027a02fc2f08d7f1aea1184268898f8a3e04748b8844684f3016c1ae87191aa2027c66586a30d421a7c34e838904f248b46c089f70c8235fc6ba846109a2132c6be8d7703ba471467481d1189206844c7427980b60d7438c8d51013e332c1c4869b0d321a7413c8d7522f235dc4fb8d811667184c59949f78d324c12436c2d907120044009818708ee0a2213cc09f00b60d7490587191aa20b6402880a30dde204c3c7869b1afe118413c844307c60fa496342798d3217842f282788e33027c02d835d2416014434d86990d3e1c643cf862f0bc217e432084d7241e0b4c96281d903ba21b405186ef10261e3c4fb8db11bd632f4917851f1bba11241f1848a9b63118436049f7813e016c1ae920b05a6014405186ed10321c4c66a8dcd1aba32bc1c480bf030e48a42a7829b24c63712436c69f0c82135c02d835d013e1a8c34d869d10da33546e68d5d1ba213341c48dc524c647148a9829b059236c423389f690db1a7c320805b06ba027c351869d09a2132c4368d651bd637641c48461238a317c1649220a58b483c16986990f3e1a7c02d86410c5e17e42f08719013e0d7490586a30d3a330c6738d0119e60e2423086c1099633d48e282c91882488614d89f68d830144360520f8f3e016c34c862f0bf2178438c809f06ba482c0288341241e339c6768d0119e633f416781e508c2134464a80a30a3e4b12907c71906821e7c02d86990c5e17e42f0809f06ba482c02881d903b632a46ce8dab1b4636a4230851f09a21b3c22343eb899e0faa8f8c0510d3637648bc848b1b9a0f8c1f991f087d71a6c1f584d509a607749135201a2f237628dcd1ed01461bbc409878f0d3636949009179066e368c28f926c850b016c1ae8d55013e482c028869b0056080400a828507c6184c9524dc38292479238cc69f0e3218ea3b3d20f1baa132c6ef47539b52079c65447198ece027c02d835d2416014434c869f0c5e17e43208753052e370c16782990536488438c81e91bd6317c8dc91c50da6376440b9307249d488602d81492442079c69282571b291c663a98dc305360a5c34f805b0c821a6431785f925a646e438c52d38ea6370c14d82cf0d3e016c32086990c5e07b404f835d2416014436988170dd6028c98083d50996313c944d1c51b49488609e81491932095c65251b980a201a4937806108c236c4012929918ad370e02d876706ba35940f483d51aa91d4e34f805b0c82) (q (ReplayFast.packedGroup 6 0x1a636b8068989b016c13c8179197a0d7411d809f2416014434d81e5050a0e2416c80a3195a1bac376881710321eb4389873f0d820604001800f051231346e68ded22f24b62626c09f00b60d74905805101461bcc3eb88010dd6205c369817904f2194433086990d3e1a742a7870304aa313403285d90c5618245944cbd8d3632f49768dcd260e480265ec9f70c6a37342638dc8995b067402d835d02f208ec0f2828505b20e2404f920b00a21a6c05186eb0dda205c40c87ad0e7e1b046568dcd1bda322667e9179033e06846ec8c8918be184c8dd8297050d32b614283890d36153c3818cad19e645e490e4cad8d321a740cf83d103de241c0b0815718f51c0e34d91b68d8305e413c805b13ee18d46e8927b1b910a1634d8da31b5245e42a78da4847749f42a78d6482f3027c02d835d241601443608d2102f233746648cd305b6028a0bfc6131b4905e634d817f02f21a7411d8699164908ee0bf8179237208ec142870303d20d0438c8ca88e0705fc8dc8d210d82027c02d835d241601440f58353195a028c16d8703017e327a656c28502fe34a405f8cac850b05fc8dc8d210d8205ec14281e90e0636620bfd1b904761b0421a805b06ba1a6c32c866303da076c0ee8d811aaa36b46f58ca90a6a147c6d286130a9e2f0a0bcc179237208ec69086c1013e016c1ae920b00a205fc65e80a3245a10d434d86590d32198c29a81eb1b860d4a65ed1b90476027c02d835d2416014437586ed102e206436987130306000c05f8ca9192a0d44652814900c6118465e417f82f246e411d8d210d82027c02d835d241601440bf8d2901461c0c916c1e92457355416d8dac8e07016c1ae809f00a21a6c0f5835305b6339c64f8d650a3e153c3c18d5f0e06122c3ff83e307e61e44220845b1ab134a611d86eb102e1c9c694857d03d20d048fec753027a07ca694c6ef10261c048dc823b00b6027c02886990d3a07ac1a88d29195a479609e8d7fa3fa4ad2656d1b90d3632e42a78cb1091635fc1f98caca37308ec69086c1013e016c1ae920b00a2044c0f287531aaa36b416d80a30dda20643cd8deb245636926f5c09f00b60d749058d2100a208ec3608dad1aaa0b6c051869b091635fc1f98da082f308ec3608435013e016c1ae920b00a21a6c32c866302fa05e46f581ed03b2076c0ee8d81195214d46aa8dad0a3e0b6c5e18613237137ae14281e90d820a141a981e5086a016c1ae869b0cb21a6433185351b32370e16d8dbd993e359428f8bc69b330a140f2827900b60d440ce823b1a42027c1ae920b00a2028c37586ef102e204c36987011a52068464c87830a3e317c92691fb1a4932660288ca5187a052492691e5193134a60288d8119d6325428f814102390a160ce823b1a421b0413c809f00b60d7490580511aaa36b467682db033e06840518c7f189e1bb492691bb1032344c14b86c30e7e0a1268bc6a10d361a7c04680930036011c24584b69a03027c02d835d24160a0c14382011a5634943098d1684771b0411d869f0c71336e05186eb102e1b4c0324cd38d82027c34d9295091635fc1f98cd298e712342434c6f993e30f464c91bb1887080494d478380a204f408e423b813e016c1ae920b1a4201443608c5301461bc43ff87d50dde204c3808783252a08ec6af8deb19ce488491686eb102e1b4c13c805b06ba01440ce819f249a31cc684804300564a2c66d8d5884771b043c19295013e016c1ae920b1a42014462980a30dda206439f838904760a0c14b8c42847708ec360809f00b60d749058d2100a2314c05186eb102e1b4c13c8005189a11840324c4384761b043c192950712027c02d835d241634840288c5301461bac40b86d304f2310c2308c4d80a2095412d8d291b32370c6804c43813e016c1ae920b1a4201443608c5301461bb440c87130dd6205c369827904aa01940018027005606046708c6f188508ee3608783252a0e2404f805b06ba482c690805118a6028c37688190f361cfc38981d903ba08ec94e8dbd197237b46ec83e7017e184c0c0828708f6067414b848d00fa024c62f423b83ba07643608783252a0e2404f805b06ba482c690805118a6028c37688190e2608ec0258047253a32e46448c5f017e068c0c0423b83ba07643608783252a0e2404f805b06ba482c690805118a6028c37688190e7e08ec0fe828926060e2494e423b83ba07643608783252a0e2494e86c10f064a541c4809f00b60d749058d2100a2314c05186ed10321c4c6268023017206040ce928b0dde204c380879b0e7e08ec6ec8c5f07d24a92626c6c10f064a5404f805b06ba482c690805118a6028c37788130e021bb440c879b0e7e1c4c21a86610d321a74331801b07c6100c922838924fe08ec62681dd258931361c486990d3a31340f392c596663762626c3890d321a746268b33196131361c4809f00b60d74905805101461bbc40987010dda20643cd873f0e2602fc0c0819d251631346208cf5254b184c143807d08f5313613c805b00a204f4626423b871209e402d80511bda07740f38d05198204f4626823b033a4a2a93fc38924fe076494ec6630afa196421a85350d361a6434e8b25163a153c28f8cb0a52b016c1ae809f251f0bd494a8cdca4ff0eec93f819d25164a3c0d0921d1a094a3e62c8c630a9e11fe309847ea4ff0e2435186a10d32) (ReplayFast.packedGroup 6 0x1f5414389f70d360a1c8bc869907d605ec3ba80bf030e0e249408da482f733040bd8dac850f32bc6ae8da302f702fc1c4818680d302840bc809f00b60d7490580510d361a6434e828703d2079c629806908fa05ec8bc834108fe1c4c40c86ed0dfa028a23fc183030a02fc1c48ca88683016c0bc81e918a6027c1ae920b00a21bdc1a080a288fb01a414381e9014205e434d86990d3a067423e847f0d8245e437ec6d7253d1b066ea8cf30ece13240d0926288ff067423e806900b605e414381e918a6079c0508279013e0d7490580510d36028c37586ed102e206436987130e7e1e6c36086fd22f21dd405f8187071233b46d29271027a11fc00380628eeb32a4658886d08fd1bf66d18389188511f6034805b02f20a1c0f48c5303ce0d7437b8cd280d3016c0bc828703d2314c0f3835d13ee35740bd8da3071201a2143c0a102f2027c02d835d2416014434c869d050e11f462981e506a60b6c6738c9f244604f437e81830e2a204c3808d7e8dfb016c1ae847d050e05e4629835305b6339c0f28c9f027a09e402886990d3a06740d08c47249a342401580610da6205c37e8d7e88fb0a1c02d827902f232f4050809f06ba482c028869b01461bb440c87130f3611f41a881e506a61dd40c18011017e32bc64f917918c51dd604f805b06ba482c02880a30dda20643cd80a104f21a6c3ba8b3322f2313400880bf18c711fc6584c4d8d362ccc8bc82790eea027c02d835d2416014405186ef10261c0437688190f3602846268c9519d633d40a0847f18c60472626c69b22f2067404f805b06ba482c02880a30dde204c38086ed10321e6c37588170da6028413c81a119321e0c28e8c4d08fe316492691fb1a3931361f1844c966706740bc8279013e016c1ae920b19e632bc0d08c4c8eeb067404f805b06ba482c6738c9f034232b4623447d8de21ffc3ea86ed10321e6c39f871324161a6c23e8185030600443ba83891b4636b48bc847f1b491dd637887ff0faa0faa23ec69b033a0fac36086f51b4633b48bc819f0342369463f8c4f0c26010c23e848d011d1bd634d86990d3a1b5e1c48b248d8334146d68c8f07120a5c0c3800f05050fae2c08d64850f016c13c8179197a027c1ae920b00a21b0436b87b503ca1de462986f5014502860bc8279013e016c1ae920b00a21a6c05081d903b607741428c53047632f405186f10ffe1dd414383eb22f21c0c38c83890f1e0f1412d92fe8f1f0e2434c869d16651c6665c854f19611c0e6f6854f0e050fae1ae823b071232bc1e2833b04b63632143c09f00b60d7490581790142076c629805104f2077465e80a30dd6205c3d6869b13ee18d46e88dcd1b9211a42a784db18e63712050c17900b61a6c3c781e903ce028462983eb18ca05ec8bc89f7253e0e246378719050d31be66084cf196105ee0f381e902f2027c02d835d241633cc657817b027a4772632c35d1aba27dc37b4c5398a60b6416d8da313ee36b2629c35d1aaa35744fb8c5287d702843c781e703d205e404f805b06ba482c028869b01461bb440c87130e7e05ec8bc89f706820fac0c0800f017e0a249068cc087d71e3c05083410dd6205c39381e90afa0e248fe8cec86831bbc409870103d2016c1ae8d55241e339a0bdccaf1aba368c05f92bc81431e3c0f3817d06820284034817b050f0fac682417b80b60d740bc86f7014205ec0be819d04f2027c9058051033e068414384c9099e498c6588c8518b2371492691bb1a3a0a5c015820105061d0440986c50e0200543c18c6387c611be28e844c850f0684050817b02fa1a743818c8f18c6130c23a846f052e0ae46f38b0d050e34ac901874118af204c36246f7a4fa133c6b5406982f209e404f805b06ba482c02889f70c6a37446798caf1aba3724234813d18861d04409806886831e3c0f381e900b60d74644834118a648aa1a0c78f03d2079c644817d033a05e413c809f00b60d7490580510d36028c37586ed0dde205c40c88130da61c4c39f879b0e02334c62191790dee34141a08cf510da184c23d8287091a01f414b809318811bde0be819d03ce07a413c809f00b60d749058051033e068462b813d256a0cdc63286f70c260f646d246f7827a027c02d835d2416014414486f7000a49c40314c6587b236b262bcc65187a49346374c43833a33cc0cf81a11906315c92691bb1886346a669c09f00b60d74905805101461bbc409870102f209e46aa927d19ce327c9108cada49a4bd2644c19d02f209e404f805b06ba482c4fb8cf3195e35746d181a105b2313662b924d23f6346a3c7c17904f2027c02d835d2416014434c869d047632f462681eb0dae0d4c16d80a30dde204c380878f1972479467e478f8f1e016c1ae81790476027c62681eb0dae0d4c16d8279197a482c34d854f195a45e467a8c89196132b60bc809f00b60d749058cf3195e322609e92048f1f027c02d835d241609e40bc8cbd00a208ec62681eb0dae0d4c16d80a30dda206439f869b033a05f43c78c891b991e3e0be819d013e016c1ae920b04f205e465e8051047631340f586d706a60b6c05186ef10261e3c37688190e7e1a6c2a78cad22f233d4658819f0342321462c924d23760a5c6804cad8a9e1a846798dc50342498c26b85a88daf09e402d8179197a01444fb86c10c6a33cc6578dd10f62372409e881308d2))) (q (ReplayFast.packedGroup 6 0x1c041a18d4519ca181c62247018d3a325465a86071879198e6b18ce71a5a311c64f849103420d0c4bf423b8cca19641a983690c6a05e421a805b03d608ec8f391cb22b108ee350869f139612f411d83891a020faa11dc69b1ac634b4623823b09220d0c55f4607834212444c843eb8d361a745528aa108e62a7a1a9c1e70c6a4b421a0c1d90b5105e6038923725221d9c69d81791b4a34dc13c8da322ba0fa42f68341195202fc1a986131aaa1dd495f8d130062005436188190dda1e34051922f014e36021a9c3411952199432c83691a6e4a4413c8da30bda016c60e86610c0e33ca1a0cd37252209e46d185ed0cb2198430386a30d421a6c08981d90ea633b42a78c6f0c2635543ba9297034207444e241798cb24a4433086070cca1a641a08d411bbe495c38092911bbe495c32c86610c0e1a8c350869b0d3207640bc8be1071205f46af89d7252e07421a0d2911a76196433086070ece48dc03886a30d42199434e8c4306d20d040ee8c8306a609d495f929705220a540e8829703fa0fac3318d3f193a33943ea8d0707d202fc0d08031014e00545c3807e8cc70d0c6578c95187a17b405392b887d70fac928926707d71a6c34e8aa315ba05f44c343538cb21984303869d0cc60d4c69f8d2d1a960e2430983ea9907196433086070d461a8434d869d1a9e33046ea83431be217ac5518add259205f494b81d1130d0d06332865918860da494883409887196494886610c0e19940f38c4304ce0d848f3854f1a8e365419c8d048e030da4658834315dd0d4e1a183530712327a331c69d19060e2438043419a02196433086070d360d046a78d3f1a8e352c2a785e515b90d0633186590a6a1a6c6828add15a6499c1a08dd49a0b1a642a78ded24ce2bba62bc6991319310e32c86610c0e016c34d8699181e30dc612915918852e1e62b86e293971a7c35084bd0d361a6438c8cb5187a12445c340839396020a680d1e70a9e1c641a18d4699e733cc57543538d3a0d0c6578cc1190a0d4a67cc69b0d3208ec5714c838cc2196434c8d5d0c0e320c5774cf3867a099c6c24c538cca19641b4805b0d361a746078c01183a45646294cf184ce0d8266ecdd7016a33d266acda7016a33b2669c05b180e02d46164c7f98fe0b6416b8d3698ff31fc6aa4cbd9a820ce46c74cad80a2477a64cc4cb13ee368a642cc851981323e9868d9d1aa1322626b8638990b184c64f4c839ad617b46964c7f85ba34b2639d1ef0da531be69b82790d36198432c86071b4617b45ee4c6586c2479a631c29b13f1314e1c48343154131361488d54988717b45f04b338d3e1902595d21301452c960d091f096431e343cdc8190f352c3634d84c70986489a436c05101461bac40b86d300ca001495c47d59a5a4a5c62247d3891a136a3bacc4f252e355239fc0a3242a0472380c61315491bf626b86408def119426c46d79aea07741ea8cf28d831384320447180e211c22c2c51d24d911fe1a192ee88fb0b4c16e8d2e88e302fc1a1926c87d7179459543538bda2caa13cc3531b5905fe013808282f7028c37987d7100218aa0bccddf0cc2196434c869d0c0e495c59740a1815e13442f58db0813f1a7414a802100d31a6c245405b813e01a405780a50162016c6658c3f19b2471431a929480b705ec34d86990d3a2c9405081db00d202c402d83892575016e02d817902f60d7434d86991aba05fc5b3844d07e235642338d6882ff016c034835d014207746b281d9193e02fc0bd809b00a21a6c34c851d0b0a1f4c5b3881300be1c0408e417b82f2028403480a50162498c0bd85a71bad05ee050854f00d202c40ee85a71bc105e605081dd03b6076403480b1014a016c1ae869b0d321a740bd817904f21b5c0bf43419bda147c660417f8cc6196421a85350d3636a46548dad1b4e313c28f91c502fe2f0a13cc6630cb210d429a869b0d3236f20bcc6630142077432c81d9086a14d40ed806901620294057805b06ba09e41a083eb071211f4238854f02f235f223ec47d18be47146f0447d8d321a7497b4471a53a37620bcc05b06ba01a405280b10142077413c81db07d60e240ec8341017e05ec04c809f24160fa42a78ded0c2605e412a8d2487d736a46d38c4f0a9e4a221a0c719187a471465a42799aca311c6b1854f238a357a0bdc6630142077432c81d9086a14d40ed8069016202bc02d835d0d361a74954817b04f20fac31a92c1068235f21f5c69b0d3a369c6f083890683147c58b427980b60d7403480af016205ec05081dd03b602941438da7071209e2143c635189235f48e292da84f302840ec80692552198c0ee8659086a14d4058869d1bc2379428f846115f505ee6a886351ac5028603480b1014a02b402d835d0ca21a6c32c8ce7188233e48e28cf501423414309817b07760d446c0854f0d2e2f8a0bdc069015a029462080b119f2471467a805b06ba339c0508d050c261a6c34e8ced02f60e241f38b2119e211c42568b0c82f701a405680a5188202c467c91c519ea016c1ae8ce70142341430980af19d2026404f920b19da48741c48cfd03ce325405f817904aa33820bcc051005608049538288814301a405692ae80d3016c04f869b02f201a466a917913ee4a52034c17904f2027c02d835d24160144050806903b2076c0ee8c53197a028c37686f110321ffc389873f0f36) (q (ReplayFast.packedGroup 6 0x343462481a100620a7403f4733a4ba48a2380c6a10d361a7c34e803d007649040208c67097e26544cd847313210a1e34c862f06ba1c0403b824f23ce153c3a982868e272ccc0aec15300b6090c0a9805b02ba1c4c0a9825d06ba016c61b878f18251c4e0a9805b0486054c4fb863506ba482c3898d5f1bae33746e28ddd05b2015c262845d22b51c4e0a986990c5e17844fb863506ba482c12e860780b6304c6698c2d184a30cc16c84c300ae0fa422e923c8487097460e415d84ba30a20a9c15d02a6169c599415d82ba054c929415d82a605746d2824303ba35c434e8da90a9e181c3898d55052a081c13547139a6e016c60e87130152472c62747139b0a153c26682d100aa01c435186510d36199432c80a324521bbc14b829b1026313c39b9209237e1a5c197836d150d181e02d8c1d0ca2198434f869d02da09941728da10bba181c37ac295003201b2303cd131ae21a8c34d869f1aaa0b1414c8a250b9236aa172c04100d9090e0ae81530f3e35c4676824307b63612121cd7119da02cc69b82d100aa016c60e86990d3a099468981ff0c5e17841218733102e1d3c172829705323132144c699158d0a1614c89f882bb054c0ae879e85070154121423b8d461a7c34e91f3052105760ae869d052a08ec00c86650cb207641b4916503ba016c8ac91e68477054c0bc815302ba1a7414a80210cc2196434c862f0476180c295844c8477008400c86610cb207ac11d82850c061134095806c8477008433086591afa153c30191e7026211320aec1530cca19640ae8d411abe05e40ec83690c0e32c20bccd7707aa33d20aec6650cb205740ec81dd06d205e411d91cb18a508ee0ee92e51ac905e60a9817904761c4a0bcc6a30d3e0b24332865906d2016c34d8c131aa234b46b28c9f0a9e0d0c0bc89ef04ca49720aec6990c5e17840a9847d0cca19640ae81e706d2479c37a86ed07d600ec03681350ece1dd41c4807100aa080c919873b0e6e1f5c40986f30e820a241418475052e028c4b180b3033a4b3464a476788fa34bc65092cf00aa48cc8eb92b48deb1a8c0a986650cb21a64317815d03ce0da48f385e108fa01c435081d10dda0e2437a87670eeb0f54672476780aa48cc10180550e761cdc3eb88130de61d04144828308ea0a6c94380a28deb199432c83690d3a34bc67492cf0dea312211dc38902a611f403886a30d361a7c34e82c90ece08ec14d80a913f2212c4fd854f08ea351c051820325951d9e02d869b0d3a45646318bfa8e270e2434d81dd00b61a8c34f869d182e35f42a7817904ca0b1468689f9053a472c624428580b60a12378c6f1014505760a983eb0e021c4c3b3803b0cca19640ae47138076199432c8d7d0a9e05760bc91e706d2057403647018d461a8434f82c903a21bb41c487010e261d9e2a7875387aa33f2389c69b0d3a27e41ea829b18811c0634d869d19d231246be81a10a9e2652376d2e31aa10fae02d8c17050b0f54603423b8d461a7c164869b0d3a312462f854f13f2497413281798cca196463241538d3a054c667817924c24a3a0bcccc705ba015466b80750d321a7431a862f19b217842618179252e0a5461f81fd07d505e666b863519b2130c34c862f0bc2331c02d8c0302f202ac05a8c3f0e26330a0bcc2dd00aa4b0a0a9c6610cb21a740bc815304760a143808d54850b054c11d82791a6e369402d8c1d02f2199433086590c260a141b48ca90bfe36ac13385e724ca3612142c2791a6e10d434d86610cb2079c14285ff1b56179c5ee423b8d3a49840a98da50c6a369c26186990c5e178469b915d00aa01c463f823b03ba335495c423b98fe054c11d86990c5e178431a8da71a6e369402d8c1d03d61bb4627871380761c4c0fa806c8e2718d43a946ed8986457402a807107d702ac95c423b82a6369431a8da709861a6431785e100e21a740ec8cd524c234dc8ae805518fe4ae20a9c6650cb2054c6a086ed02a6016c61486a30d4207641f58cf504760e246af929718b2074413381a1197a315a11dc05b18521a6434e8aa904ce32f20a9c1530cb208ec0bc86610bfe1c0e29584528deb06844bd41538cca19640a98369047605e421a86610d3a1bd4380c295004217fc22746f58dea0e2468087668deb34b464f834319f1054e11d8179086a1a740ec81e70e02054c381801900760a5437a47038cc21964036812b25a91bd638983890dea1a742a7870319fa317c30981a113351d9e34d869d154a2a8430987028e27311c6738b251ac91c0602d86a30d4245646178c070dea304c94b81d1164a2fea1f5c6650cb233c211dc17900e2199432c8635047635046ee805505ba0fac376c3691962181c34e92611abd181e1a186990d3a0e2455443eb9bae10d40ec81e719ba2c3405186eb102e1eb426f84631b6a0d4e1f88531089908ee34e92610cca19641a983690d3218bc2f0863502f201c463f823b03ba181c380838907d632746a28ce500a602fc26180b501461bb440c8713030206743a9c2e71a2d0fae0ee805b07d60d0c19c8c0104ce32921f5c20300aa1a6431785e10c6a1a84328869b0cc21a7c34e83eb154a2a8412484b708ea1cec1f880470fae1bcc0518cd300da098c226853b0bb210ba380c1dd00e2358c6738d2d193e130c05a866380aa0d0c59546078d461a8434f869d097a0744331838907d6) (ReplayFast.packedGroup 6 0x202a3b2c8150ec91c2e40a870a8fb720543f046c590261b12398c8130e611bee40986fa8f33205c92746bf902e1afa3bfc8170f311df63bf877c8ee31dfc3b8475f8efe1d7a3a6c77f0e991c963bf87248e1f1dfc38747cf8fb61f3a3e3c7db0f8d1efe3ed87be8f531f6c3d447238fb61c8a3f7c8050ff11fae40287ea8f4f20143d34797900a1e5a3f1c8050fc51b2640e86c887df20741f747d9903a1fca3bcc77910051f5e3bc87f08fab1de43ec47b58ef21ed23c4c7790f111e863eb88008f1f1f5c3f7472d8ffe1cb2361c8190d851e1640c87848c9b20443264781901e19323bbc80d0c991b26403864c87df1e041f740158d920052362c6c500291b0e36180148d7f1afc00a4775817e046e029811a8ecf011c94547538d3246a23a7c04922f9176633885d8866319d419843338cea0cca35ec6990d791ae634c86b8874b1a741d246b78d321ada35dc6990d75158634d85608ac71a6c2b145658d3615922afc69b0abd175e33885d68bbf19c42ef45db8ce2176a2eec6710bb9146e339851a865f19d419743358cea0cd2196c67506590eae34e83aa874f1a741d343a38d3a0e8a2b3c69b0acd028e23680a28e93016c93947418cea45b239dc3f908991cde02091648e67016c617471980b630b2389c05b18511c4602d8c248e03016c61046f380b6306a377c05b182d1bb602d8c128dd7016c60746e780b6302a365c05b180d1a5e02d8c008ca3016c5fe447d80b62fea23bc05b18050fb602d8c1c87d7016c6194345857e1ac20c0c071017a067c0c0433f854a0bd63ad81cd900a1d220e5c1cd0d5e072a144c2890342067c75942899dd2068c7b442878ae60a1631384b6848701541a192b4847715fc1a283c4836b1f5c3bb417985a202bc0a0833d25dd05760ae8fdd067642320aec34306723fa2051c08303c2020c05191e282331de43d040a381061964332929304ce0cdc05180830d3207a402d869b22b22f92051c0a3010607a40ed807502324afc94b91c7052e099c02d8c03180e45646058bfb017e00c40d080a700fe060c36f8153902e1c4208cc08303b6099c02d8c0f18260b5c309815d186d028e041869903d2076c8e082850d3632746488c9507da32e438c84cd0232028c5f241198106470434c81e919221c640ed8c950d461a8434d929703a230f40d089c8814701d434c8c9f190a0b5c31a862f196a178405a91c30491020e0a981d70106090c0518ced1b0a0f6c6b840a38486020c05183d5079e33aa051cce907a235ba041c15303ae054c121808302f23692041c33f04be09940eb81df050a01d434c80831a6e33b46b88dab1a260b4405981ff03c636a48f692b90bc2179c31782788107077c14286650cb20da403a817705ea11f48f3847508ee11cc1f5808319d23394670834302324bcc39d87d70de61b2c05180a9261202ec144408388fa077c1428083036a0f5414340838e9e08ec1ea8c491a1a354414e80310105181e00a928d0e750a1e1428d2f18ee343496781ff23b20a1a1f5c1df0dcd0cfe02d8c1d03ae0faa143c0bb026e046a121c15302ee016c121833f04ba30740eb824306ba016c6148c13050e184c61b4289806a0052143c07506ba1a644fb8635246a181a121c15303ae054c0ef828502ee0bd402d824324b230746d28d3704ce361419e91d500ea34dc63f8d55237e184c39d82790fae18d43798da719aa206a121d1d502a6077c332865906d2090c1338697050e19440ef817705ea13848f38c8508e60a241a18d2d0c26353a34bc15303be199432c8369048618d413382e7238e0a1e0a981df0cca19641b48c7f050e194667a83d11b1d0a1e8f381df050a05dc17a86a10d3e01d423a84730d2e0a1c3288289097a06d401d86ed237e1cec3eb92a30dd51bb667283d11a651bae37987050146046c05d8c6b016a321a34bcce707a2354a328c33b068634ca143cc9507a23292142c05300aa3272121c17705ea077c02d869b0d32303c6148c071802015416e80750686057461b84cf0c26304c8e392bf252e0a5c6058bfb014e00c4041847315c5057603a805500b61a7431a8c2d19a6130c05186ef10261cdc0ae824903fa080c14a8c1282bb1a6491a415380b6054c0ae8ccf1806090c665825f1999090e0ae815300b60974601415d82a60d7402d86a30ca21a6c32c869f02ba0a1460e8da51aaa090c6b8825f04b21a5c68982c5053228ac2a781dd1b51090e02d8242850b05740a986510cb20a1c375828504be1a5c38081dd0dd91c066bb83cf1b1d1bb61c487010dda0f3c6ca47019afa1bb62a786ec850b1bac1c4828702ba054c1ae805b182e1c041428257079e306a142c05b182e1a8c34d869f0d3a302c16282848e03016c8b146eb82a60d74143805b1826354412f83cf1aa50a1e0a9815d050e09741c4805b0ca2196412d86970dd61bb634d869d16451bae0ee9158850f054c1ae805b04ba304a0aec15306ba482c0ae82871b4a1e7c6b88ced0166016c60e835d191e27dc64c8da300ae0964662428782ba05e40ae82870f3d1b5e09380d0850f054c0ae86a307d60d74647920b0d3e27dc38982870dda0e24380825f04b20b143a086d70e661bac3a78ce9015231023a7c0b3014e3122399c73300d91b5e26586d68e83015c90b8d748e671a8c350896302d2073a375c0a30dd6205c36f873319d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b226eac49109263fea6e8c6810e1937363c08dc98f7e141a6e2c7bf0f01370e30e86b09b7b15ec25e4db59ec23d4c0d08eaa9b6317346d6c7e30eb536ae11682c29b530bac06c83149b4f0bac18a4da58b5e17326d1c6690665367623985509b3319f48d24d958cfa045c06d8523232614226c7c27d08e642e47f08343210536362d7827d1b0311cc30d4d7f862a35f63af87c09aef13a48a34d758afa1aea6b8c27d0726185c6b7c7ef0ed9358e3f185ca9abb358c6ae8f6303463b8a6b5c7690ec5358e6b190129ad306940cf8ede9ac73d540d28ed69abb067c0d08eac8d9f1b3c2204d59a4de474408d4d55808e02426a9c213042a19b26a8c091076e023a6a7c0bf0e7d352e242848b0ada04426a3c075099a1e626a2c2dd0d8d350607c83349a7f010c15680909a773e4c2328f8c9a6f0aa492d4d2f9e4a00bc7cb4d2d807e01b2695c4f7112534a62d785ce9a4b01345634d218922123c7574d1d8f761fda633cc670881346e29583fd0d6e17c42274d178a9e11e2689c049021934362fc825289b7263c26d4d09817602fc74f44b1896218840484d078d861b5239fc0530e7d341602680229a0316fc347866c99fb486c0904cf985ee0ed419742bd857a024267ac5a10ac133ce2bd808b03a933c62d685cc99db13942844ceb81ea0cba674c5710d6122ae342870c822313dc2b0410b8222005c0854391872222aa673c3f9089d33962e587db0fed338630e86408867226424e44298852006c2194cdd808e129466cc3f30855335632d85d899a71d7c1894ccd8c8e141a665c4f10a35331e1188330998b1a441b14cc38f76141a660c6670bb2175c02683f5085532d617b83308e8b1f643a24caf88421772654c2112495327e348812d06c522a63dd876a914f15bc44948998fb21e8a449c1930ac122362de8022908301c403a8c9909ce1f2c403c7bb0a1118662de8806893313c42af43918b2212641c887cd0fde18622acc3af0d610e4603880750722138c2ac8557113115662ac83910cba1aec65484fd1082158c24284e11107076c2d448418cba21ca1c8c07100ea22a44468c9911320e444208559195221e60c68560893332d435b4391915222342ac8ca900ea01bc65788990ac20e4426b84e110f2220c20584990f4a1eec8c28893113f1a24439c1e10d750e4665485590b5207b44398c9f072232d435d487380e201bc338889f0356229c39087ef18b10e461dd8ca90ab232bc44c85610d3201c403780730d6206ac1cc871d10e649a41c848a98a8622a264fc07100ea01bc30f8c9f11061ff43fd87250f52126c0d584d7197b07b42d44cb982060cca65ac67f1151156603880750afa16242c68899112613a42ac4cb181be06b2657c07100ea32642ab888d09d214dc4494ca980e201d42b48571113232644464ca5a4d21c72650c7a70f99317e176839298b301d40398c9c82bb317c0ae8c592135186603a80730c52186264fc07500e6187444f88a7193b16bc30d46198c32229a64cc4e70aad325602a879324761b34363800b0505324635686af096d323e023808e990f0e241e24c85890e122c1f9915e990702c405280af1e2931ce639806498ff481c36f4c77805a02bc233806498df15d40ea4c6b805a116c2218c6798e6018a632cc651c8202947744c65815a029c7004c638076023a62fc15d1fe531661a1833d21b5315e19d811a961b01fc58681f298a70d0c08d4c4f89ee15a4626c5870abd312615c8090988b311426384d1224d311689a84c52251310e2f885f50cd931063e38524987f18cc3584c3d8d5a18e261bc5790d610d5e2988133089a0d3c1ab8c3387fa0fec3364c2f80e60b648f44c2d876a0cb2614c573096d30968e7828284870d0c12191d704813086408842a858f0af41634c1d8fc21f2c2a84c1b8a6204ca60bc2f70659304e344858d0d75303e0138465092a018c605d2b70101301e02480c1065205540834c03834207ca600c99523792ff690391da97f718dc3584be5814a009c0304b87932a0182599c109022203141964b2b87ca1102592c1f301022c3692a8728958f20442174abf8f4e125a552c33d0ee92a8e37d86e2953f0bb41c64a25892a02024fdc11d22de00524cac9950db127e61f8842a93ef008421649d78cde1ac24e5c51f024527268a1899b8ee219324cac72d03e52646356864092f7067c0f9484b87e2115240ec5770d61206e33a866f070920663648754858f12c404842c3858e1ab416142bf808a0afc0e1c1c30119205e00e80c9065e08e23e3c7c70f01205693a8c7090270fc421747518ea201fa408c3f707ea19b2407c045058212d4048434585820d12406c06123a21dd2405c6890b1a1ada403c5bb0045201609e877486cf14c4229435f86be197c1b34803a472110a400c05525711ffe02a8b2a81430b4405047f980e64aca37bc0b10ded1fce26384de8dc315f4370447185ba11c23f8c4cd245d038e05e80e282ff01bc0bf405b80b64562032c05100c90186028806080cf0144033406380a2018a120c0550481060e0388182830f01c40c3444380ae110a03fc06f00fd11ee03a847a8883015c220444980ae1122223c057088d06160388184848b0154122424980aa0922123c055048d048e0298122823b014c08e411f80a6047a090c053024111e603a8478810301bc04047e1902a) (ReplayFast.packedGroup 6 0x1fe23f9c0b50fe51fc602b87f081c7050c0714cc9876a33aa452c02f24ad22862bd9220912715bc695417f814a05fa43bc07100ea335c039809f1991215634d869d0336007c24581e10105213e17c92c6874303d47714391808a08e204bc097072201bc03a862100e63c24427806f00e601d4784862122b249c40388edd07423cf479d85e723820a440ef81e10e720e1c7668f2b25ba0d0c1e2484fa2fe3be21d0c62100e201bc03a8edd00e63c2431982910742075c774484d890e121427883f30a351d2e243848500420ffc44982928723187404b88551da61d2c427848d00ea01bc0399021109a135c318849b1e1e3c3424287a307f21f647838c590bca22947ee8390909b2154427848d1142025c42a8621109e123403780731e16187442a848500420fcc1fc82391e0a3c1c778845710ee086c426502190aa1884427848d1f0b0a3c0108484970f0e842b0409790aa4b44310884f091a0244021803b0126067404b800100e201d403992cd2042396c7c281b32082050c5c352d190aa213c24686210122228600d848490f71ab435588518326158433591748e97213c03a806f00e6214430e88a104360a943a587a9093a103443d52cf80e201cc62f4ed39da64b3c96852d3808a0242968c07100ea01cc0f19020a59f21543108ed3259e01bc03a807103c63b72774c07500de3cac78983d51dd14b3e42792cd891a024400c828e9da721544278621091a01c40378073090a121c010801b0aba0a3c0488ed2a59714ac91248518c422142442c21b0549220638685ff0bfa14ac91282570bb5213e30e884f0c3e2202427c61f0c4201bc039884f04362214152874518b1217e17f836090ab217c30e885d18b21fec3d4807500de187c42a849d0c42211c03987fd0e9a4b2c2e482a4a597187442e885f18b21fdc3ed85af0c3e21542e5840d10a54b261dd91a8a58f0eb41d15187874a0eac1d79186a58b19a4301447f827a11fa961d1d100c54b0617c83ad07494afe2c98110a57b012408752bb882234a295cc45f222d4ad652c8b4b01be269a959cbb508222e4a957c15f24914aa60ff82dd04814a9e2b484f10ac14a963368811253f1704011529d828e018292ec14924b9105601c84630b921052389c575076e1c4a94dc20504a54a5e023808ca52b006c22651bf8bda46fa947c57b03a94a362bb851aa51719543278534a513115c74b52878366023a940c58d1fc149fe2738506964b00bc59247358e6a0a0a397c1f30e5e49f63da84dca4f7168c3584397872e0aba939c0b30e7d49c603780751dfd448e22d9122a4a302b40149250a4cf19743358368847b00bc03780bb24ae029c37186df24321b143cc823d0235499628f811ca22f445c23284672261498e13085d8a4c3119c6d7525d815a018292cc0ad24a1495e0d292568d8701cc10186c2a4af029c04046fb8df61c52592c1a516492a8e01780a71545494e333851a889317ac16880b3192a1124006801323b1489e22e9226a4a304f45c3524f8da6018288bd11708d2446a923c61d1d9d49163dc850aa48307fc120523984fa450a91bc7c10ebe0c6a91ace0d1f1e117c7c945838e0e1f542c1523384062002917cdad0ba148b616b92468e27188435840a381461c4a915ce910926380a913c4591d05453e2dc85d88c0b19d48a7447f85ba11fa300c6050cb6180280bc02723bd2a8e0d28aa29db73b6c80b81a31dcd3b6e0d2819f1db5370e3388dc2a4470d0c16e8cfca443189c04584c09c5707fc8ec4e0787d211e26facdf51c1237cc0d08e069beb37d46fb81a31c5537d60d2819f1be9487610d85d09547020455180e4a437187c242521786fa22aa90ac61d0bad484e2d685caa35f13948d7520f88be117474d520d8c4a1ac2905c0dd0a1d48168de86d3047e1e62635c3e518d5480e09f8e049e8b04dc70f4f419e82052409e81431e893d069018f6102823d02901c139028e3f12091c24923ae048a900ce27026e38528fec63504e133ce1db8cf2a3e71d5c18a51f1827a050c7a751ed875a1ac28a7c3b5229d47a62b786b0a3cf03748ed91e59afa492a8f1c383233d47762dc86028f8f19e43e391aea3b70374676460f8f261e3c30740078db21e4422f8441000e018a8ecc2d110014756333866b042d473e17f91c3875e0e928e0c1ff237f0b7c14151b987e6120a8dbc0bd0346060a8d4c68b0d7146961d8914e878b0b841e25193817e048a8bec05324bd45b605d813b18ad458e200866ca2bb0ab48acc20d051d44d62008484a25307dc78a51278fde1f3286dc7d90ea942e62368614a137426c85c88bf01ba26ca85cc0d901be24b284dc8e712e2036c53850838b5e16d45c450138aa61f263e481aa9fe701f46f34fe18c5a3f7634386b69eab1a443364317881e143c3de87c10fc61d7c2e78649062d3d4e20786458b5e172a321c6430c8a463a78ac5750b513b8e1bb8cf89dbf13dc2af8ce70a69141632385050b9d3b5e35686ab03a2073c02180909d9f16e42eb4ec98c1216b42e584971be31ea43f24ded8bb2175c0268cd899cb16bc67286149bd70edc313808b0591379e0d791a30a19379602380949bc3392c844845b2115377e840908d0c2642522e6c5af0b9a334e66987e6984b30940324ddda16a3c9414d90c89bb3036c67647538d0e1d4a6ebc6830e1937566ea8ecf091e)) (q (ReplayFast.packedGroup 6 0x26e43bbc67f0d6d1bf65c38199263a0e64982846d0eee22cc50d8b7b159a2ebc10d807d139a1d6c0e687a7054e1bf424d48b3a60a1a7423688b312ba25fc10d807d13561d6c4e68f85159d2736175836d062526ae2d787a70fde2b0424d497f8d3a3e1450e496585d60db410d831292bb16bc5058abd13e22df2459c69d1f0a2ec23bbc199263a0e6434e8f8514ed0e665c3819910a24c147f0839913ca1ddc4d5896513a626244e68411043616b4175836d19a6173a3bbc46d260a21444bf85af12ba28bc20880dd191222cc10d92bb0fba1f6430a86290d6e19dc33f86891316270417584e50eed22ce4b38549116525fe428869d1f0a273a4aec5af12ba25fc4d689f184360bac1b6867f17de0c4a4f2c8510d3a3e144bb48518ade1d2c428439983322e1c4f289f10731138e24e8df10b9d0e6623680df22c60e6420884e300fa3dd2271c69d1f0a28da1ccd3051fc21a745618b91172a0bac7ee867b0b5a3b8c2b4875f0c9a275c2718398a2c71a747c28beca107104403e87aa93e32e1c0cc89e501be27c4517c46d145e104464487bd0a1d32262d787a70fde125c560cc890c2928be2d793051fc21a742368a2f04362b04337867f090a1adc1ff84010c5219b430a82e90fee1d6418c4ac1958a2e4c175836d0cf60c4c3ad87550fde1b2430a84e50c52202c5c14a2f8d3a3e1450a4399873215824f8c46d03323f849828b8713ca037c56089f100fa28bc545c3c91dc528be06f931f17d22b9c2da867b05d6369c2b48a8a93e328c451789f10cfe16d45f74ac1a1062e34560867f17df2fbc3ad49f19fba27c2560cfdd15812a2e3aa875d0d921c8c99149e59fc211b48b18a6913ca2a2c548841100fa16b424e87a50fb6172c3048a5ca2c711b48b185af24e21044994807d093a1e8c3ec86150c520f2435e53298d3a3e144f352718d3a3e1453551638d3a2a347c2c66f0cfe3b8c242856907fe10044eb83950cd92fbe3f786b70c5218520cccf8510a206644dd931d17dd3bd6022809497df06645c38f8514f221445bf8a1f176601f410d8bb316fe1214010801b07e6025411c8ef5138710345a941999f0a21440cc89db263a2e1c7c28851033225e44b489af13ba274410d841125761f9429e87bf230a270a428c56f076221420ccd31d170e066454c846d172e28e403e8bef08223dd62b487aa9e6315a44eb4f0b87fe458a0ccd31d0ad23c2c2368b871e62037c0ce81991eea01f493887ab08162dba7bacb8f04361214010801b07e6043c11c8f75264f103c5a24f0b8ad23c2c7985325a6420c52785c199170e285c06f819d0d3a28ec51989d70822121400d83ff07e6043c2b0817707323e641ec8f0a8f57037c24e87a50f561eec392850d264732c427181770ac149c610d841124e14c86983875ca63f0db45734f319e624c7697484849e632e1c0ce92fd08da2a6c54785af14da10444f4807d093a1e943d187db0fb2172c30a86290126121421484011e624b5c2f28a94a63701f424e53198ac24bbe32a86b08dfb0b8c37e485f8d1e217a7c2cb871f094086022808e970f0ebc4039021170e121400d808f25dd4c5e3f287e70ebe1efc988d31106314c5617382c4a6270b9c11682c4a623192c2864c898c523222983c7bf0a1d49c695d8df109392e1e9389307170e2ef2938d271260f19bc983530f8802170a938d2710ce24c1a938d30f170f0ebc34e8569260e49c432a8b86a61f2fdc13a8807204211b42b493070caa15840bb8a9b1732277406f8bf1193a10443fb87fd0eb21eec392850d0352192c1ee8314a61b09cc985cc6305994c261f98484a60f15a42ac419989fe06642b05305878e4c0e34586baa6030b9c32052ff8822461297ec3f9090940862b7819320414bee3178638900f201c1d792fd100e0ebc27092fb0b514bf625392eea5f7075c0ed83a6a5ef139c2728bbea5df0b9c16445598d3a1562972c6990d1219b295cc2e70c793cf60778022900f3cf440392ef25c946762708638872746741c94807a5ca201c1d7869d257215cc4eb8bbc900f0ebc34e827508da4bdc95c857313ae1ac43388bf717ce2fc44ee80df09ce201c64e52b9875e4ae297bc69d257215cc4eb8a9aa57315cc95c52f5803e006c08652f38fde3272978c4f900454bbe34e808b076e15ec358818b0cae07440ed91c28423084454f52ed8f7e1f92974c40107e6175a973c295042a081c2ec52e5852a008424552e383be0d8a96fc17723854b760608534a5b748dc28452d9845a177a403c8070fed4b5e34085fca5ab099c16652d181be037446352cd89f619b2963c4e71932466c28352b98d3a0f24938529d816e47aa3e5c7590f9549c635d92578c9e1ac2913cc5f04220d1a910c5b50cf21b228e0c7e10fee186a8c3c40f23093cf679e856d0ac215b434d86550d620aac36050218ac2195434d85589fbb0db46d34f3d8ada1384795c1d70b513c3e317863a99fb014c67e4f0b81be143c782d1a303513be691b850e9de318d42ff4ee99aa60a52771c67f0d75330e2728cc30fed346e2978d1a961b029c586435782c20d5a40bc0c1102d2c960538b24800f02c40034ec9881a3b226a2c0551a89321e16c8c8684870b741214ed38cd2461a6cac4d7257134ae014929c8d8701543614ceb88c2489a512c0ab1449335e2728d94981f02ac60747f985b2) (q (ReplayFast.packedGroup 6 0x4c743a553798e9a1f9a9bbc21b0b994dd63ab8708a6e7006400e810ca6e33c2c245536fa24e1852280c0210a0133c63048cf0a6db11cc24b536b84362fba9b4c381233d1eae239841124fe4b1c3de81770fde1eac8ba5367986611522e8d2ed0ba1463e17584e7231d4d960e781d1008604329b1c2eb26c319e42728dcc8e9715bc3a58562910316e4440535f8c5215f43bb535d819604ca9adc4f90cd94d662368405096d4d5e0bb9334a6ab46642a9535381fe08dc1995351a672011c0e9534f8afa18543148776a69b0e0c386534b8cbe1c329a4c1db1dad274e06e89d2a68f0ec40c9931d114d0efe0b883bea68b102c8c253438b72176a9a0c61d229d4cfe30e85dea67b125c99dc7a70f794ce604881d2a66f11cc963533589ce451a999c019004210aa998c04104d94cbe11985dea65b297c1b98916a6574c8c4765329952e29ac2398a86a5430ec495083a4a64f13bc9724305860a0c1c011532386da0dcc47b493d927a11cc48e51cd81ca47340f9521f80a6487a990c44d0c054c760f49190a63319c43118a38a62f0ec40c583a4a6230bfc1e383a4a60f10042eb512f8eae1f12841d121225e116c74b49c38c4215620ccc1992106270c24352d79456259457052718b6a2fa28d2c28f22e9270e2bb861f0ce615642bb861f25f2270a7bac7fd0ff61c943d48f74a2c716f411185d8a1070664278856b032e15827c2c36d13e52ebe5d78d289eeb01f424e81ad080a034c28d49db8ad613c402680490a35201e30e8638873f0b9c166419983320e7c30f880725f2276a7a9c21b13c937266e486449be313946f3c40f1ea637266e487e49aff139c669c4e517892e5e06f8ff2971f187498e4b8b86e62362403c61f100d2dfe20892c6847b015411e4b6f81ba142251cc69d2349276e2b989c38b52122c642801b03ee023243dc04d085d217e127885e8dfb01f40d743ff81b623ba1cfc199090d0e6632786530bf9066623681990d4a1aac310861d0c3e0ffc37e9305073e0e645dc89b91fc229dc5da8acf16fa28745d885b5043601f44e68b6f0eb51bf61ff8bbb0332188430f839907fe26ec37e819907fe11b443d85af13b6086c51c807d1386138a5b7c1cd0f4e1fbc153849b0c2a0b8c26b86290c7d2afe28f8eb69473187c5bf49db8c42287a43dc61d17651bf653c83ff8dfa06643558b86873f1a7433f8ee3090a44d41ff8561073e19b23d5c27519391bf60cc861f0c4211b41cc86fd13b6187c3558a9910f61eac8418b968f57187c30e86ab171601f43d5840b16d521ee3108a388dfb0664310861f07321bf443d8abf16de086c20892bb12d21f943f387bf0ebe4c44968854913b92dbe0cc86210c3e0e6430e89d103321aac37e887b157e11b403e87ab081618745b74abf8332188430f8399135e1bf443d81990c3e18745c7821b264e25a606f93171a5121ee0cc86210c3e0e6443d8968946703743d24a09a642369a43dca3308da066443d84110dfa037c310861f07324bf430f861d0c4228ec2a484291412042c2878fa91f421ef422e8abe94670664310861f142d21ee0cc86210c3a28ca3d2d3070fc91bf60cc86210c3e0e644bc846d0332188430e861f073221ec37e8a8f19a610442d7807d093a1e8c3ec86150c52187c97e8a9b226a4b5a37eccd31afe25e4208807d093a1e943ed86fc9aff18745474cd38c3e29b243dc1990c4227a21ccc6ab0e9621ea0ccc1990ada0e645c3c1970792158432e86ba96f709843204ac18b5a19ec55ec2eb10323f724dbc2eb0cf61b224d5c1db0d792606546895f8c122a4a1ccc199170e0e644c0895f158226ea4afc981073206642b68b8708da13844d5895f136e25b44d9821b157926061cc81990ada26042708b7b177932263248614911b177c2ec8425111926061cc81990ada2e1c23684e1177a152453c8bbb143e2ecc49a821b01b20dcc5d7898097df0bac1894baf9b5a0c6a560c3b10ada064c2b086670cd646041d285dd094a076c0e84399833215b41cc84e10b522b045bd8b9183f2152a5bdcf2b0c82158432e866724c61c32560c197022127c617f89858d1e0d921ccc1990ada0e644d58b87130a25a44ee89790436152429e88c725a20dcc4f84abd8b5e26043ee87d90c2a18a431c498589c216a40f68971139e152429e89a70e7622fc84d89bf06e6139455e831505d6485c4c24abd8eba1b443df81510a16101422d91169437037445a49ab8d3a0ec40c99318930316bc6948405098218e432080770c520b8c30a8745054d0e665c38199073215b44c089ab1436086c27085a903da27941b9836d145f23e42a48af49437037c4fa8fdd0eba28243df840f0a1d26ae06f89aa93cb037c18d8ef90eba101439184c100ee06ba4d5c9ab0436485c4f249f186360c5c3ae891916be1efc8ed49e589c216a44f2837303f225624f2c31716ed26ae90b8a3a930326044d549d39afe476a4d5c0df17e22ba47ee875d0a9214f43df894d23b62f324c0d21717e125fe27085a887330e6454c495d822e22ce3e0870f0295214633583aa8dfb2a5453086091ea50e662b6846d151e2a6c4f484e10b52298429e854903da103c54088ef09ca461406d87bd1bce1f8c3f78d29053a32720cccb8708da06647f0930510a24c741cc86fd12be26dc4da8981136625b410d85b5139a1d6c3f786150c52) (ReplayFast.packedGroup 6 0x4efe30e9403248e3c3c30e94030bbe0864a1593bea85b18bc61e5421a3f21b529dfd3bf28414fd60e581df27e950ae30e94030bbe098412a85d70cb619a4a15812906c950ae30e9403265e02442ef826104aa098c2eb86612826330433883cd0aea4e3ca1381b7171e1594a14c15727c1509e0fd94058396077c0ba54038c3a501431d9403282e18baa01c61d280a18eca098b8f23063304338940305ca0f341c2808304e209cc10285d3061218bca12c5f70cd95066273850ca8071874202941901a6012c21585bb0bb20864a01541b82d605a413854198c3a50143209299080a50629d7c59f275d5016a0d9405282e1874660854b0d22508e8aa93a8a8432a6c5de940301ba2562a02d41b080a18741bd941f085616ec2ec821904c650140fd941ca83f07ec020804b283b04a40ba541ba306504c30e8cc10ce2506c10c82330ba6088c131825504c210ac6f6830901460fc43368575080a507434686010a9618d40fd85a903ce50140ba541d879a1a4c627853327c14fd60e58f4502ee4fd2a0dcd55080a1874338914f0bb21984334865b0b7a30841298041009609bc1c2941983f6072c0bb818d17ee2f9c5de92c708e62e62a0bc61d229e16e41279415046627e2a0ac68f0c05063e182818ea82719c430e93e4831f15e40c78022844b16f411285d8a82319a432d9292a81f07540e880c31a255036025810ca817076c0e554098b7a42b29adc69126b50b2e14a82ca87eb012c0db842b07ea1592150c27d0541501e2c38110a80b034ca01ca9b1df22ef27a2cf411c723d147065283a1b6185a377c6ef250611f2a00c48701054ffe21e8bd6a59b1a3496650ad8c3a1762835d0ad20d60a7c78053fd83c607a41d253af8c3a33045c793aea75b0ef4523419183224eb27aac4f71ea94fee13e838ca183430478c829f20e54fe602685d6a507471c941829b0dd928960198a24a7ef0be419753f5920a255447688d904fa489a9a3cbc5268e2f529f9c1d103aa4fac06181e10096020c9f8c3f300454fbe24485bb07e617729f6c0bb02394efe9df8b98988b133462253eb80420784034c06901054fa62708090a7cf04c41b253d98312073c0ec80d0a5434f6451d50d38a3e353a867cb35077a2bd2731ce63219e116c8694cd3a74e334c5d4418f81de063c95053e58d3a0ec49c753e38d1e4f2c33653e195ea2fdc5cc8be708e605729efc02900c54f761f893cca7b7079c0ba53d997ee09f459a520fa266483c89e53d788ba11a473453d58d224b329e9c5d90cd20cb29e8c5d90cd216ec2de8333279f03b401153cd85f60bf401153cb86024f2a94cc0472531163e2c785a8a7970c0c01153c99c52147c74753c7a71e46d431d5293a5260d829e2c10306694f0e0c481caa7831a4427d83030cd94efe5bb840b17794ef634891b29b7b022c6de53bb81ea0cd29dcc66b06c14e6e9cd8a9aa76f0ef448353b5809610ac08682f710214ece2ba89d6a7630314063866ca75f15bc2af53ad89fe15829d4c58f026214d29c7c5750d614e3627e8484a70b1a342ff522fa45e0c4a9a4c11713e5464608b8fe8829b116c0a641938326062c8c8419383260ec434e85750ce61ac451c818b269146461d89190a70728d410d8a92a6574c8c99553818b5e18529b2c2711a5a09aa995d32b06e229129a3c47317054b5e0fd857d1e291eae9cb832c8327064c9b287aa914f10449d447ab8cae28e417f82f905d219ac3d588a7177a2a6c9a38be71476086c98e841117311eae3d59381271a4d1c9c192d6a68f28dc5ca8be3270a2bc296bc5af25ae139c9c78a21142a4d1c4f9538f89ce16bc10d931d08222b1440c8b82a71b29ac54b8a45150e10442d784e71b9a19f433d8a7f25022a4a9c0ca7727024e0e1e48c12a5af2f1427292d6a7032e8c50e8bb9159e2ea4274938ca6cb07dc2a482f9060e15d41d8818b26c94d1e208938e914f19ac9a347ab8b12229a0c9c1930a7a1eac9bf8bf68f574e0c0c993810a7a16541d8937f0f554e0e0c9853d26fe2ef29c0c1930a7a4dfc5fb937f14764dfc2ca8bbd0c3e1a743028be71536086c98e840f16ed4c769c0927e83274dfc98e938303251eae3d58be683270ec45de819317ce1eac5fb538383164e0a1bcc68506f21c329c1c3b10aea1a744eb934907494c769bf931d17ee1a7451d8bd7177a139430f86051536086c5bb840f27054eae64291689b9313946e44cbd8afa32f29d4c40f16854e362d788198cfa20644b2537f83164e3296bcae126fe4b5a98ec3b10aea4c726e4c40f0c1237229d3c4e709d22e8a9d2c575170f16245c35127a24e451a9c3d38706254e8e346866d253f16fc94f53a18b820934301539f8836146a9cec64b0aa54e6e1b98958a7330db45705397844208bc01153958d220dec8d947ab8f562e6295dc4110f4a4aea956d2ad09b14e4e0f48fe0a7231dfc36f538f8cfa37329c6c3b107920e92664c37f199128e630f8a38a71735f42865355a6aa1d529c4c2eb06de274a9c3cdad1a514e16208821b139a1d743df927ea707141c9c0d2ed1a5132866508496a63b1a7498e512f862a44bc2914dc59b8a143218bc0dd062d4dfe33e881985d62062043c087251d224e2078dcc8b2b1654449537d85d619f43f0537b82ee073a98ec61f13ad1d2e2d78616854b086c15282f50635064e0c983b122ea)))) (q (q (ReplayFast.packedGroup 6 0x520e35586ad03a15206339869b0ad61ac28d0c77703d246828e6c0bb23994ee601d80909427124c14e8a12a32b01a41f98082a023461427291949b3b13a46ce4ed5a7723b540d19010a2ef0a7c0549176a8ff030c0638560a8fb15e428d4c1786ea305a614c4e1185151ee35486a7039d4ee60d28ed4a27719d419786a30cd944b616e8246a15719749dc50a9814a0192851c40d0b95405680a90a9225617b489d5015a02a428c2f290aaa02b17ac2f3912c9db33b640d1819f1dc93b6676c81a520293d667ac8eb0a8f33d5c0d08f649eb33d9c0d08f589dab3b840cf8ed4a8ef00ac0315475817e0472a39c0bf030551c62a691b8a8df3eec22f8fb0a8db009c92c4fbd9f7a147c7d8546b9aa60a32a34c02700c5519e310861f140e01f45a1546580fa2362a31c45f1e95517e00b945e871f0bcc1c75203828a07b47a092031e8951865c181171589517e00f842ca8bb008400f83091021516e09b813f1d5551660d080310101515ea2b908b06864362a2bc33d067642623c4c7890dd1515601e810ca8a704cc64ac01700d91cd61fc84548c1f183c221400d992a110c006801310011b0e3618734a69715a42c4856082ab05548f9c0c10265285e06e91f2941f037c6d3434986922852291c04d04710d261a4853d14190d26507836b269627842a18a0b09ca0e0c1be88cb13da037408b82eb0cfa0c5450b87550cfe1d843e183491aea148a507ca0f0a86282a507c70d0d0628343408a110d0a27b433b865b2696278427285491196280408b80dd0c1210f450785250c3a175c922c7c5080a49129a5ca1519aa283c1c0870d0d0228443048a0099ab0e04118934b065a1ab466a544b86fe512aa28c3ad0665513e1189340a89b16fc2258602a8971874118916322ae176419883f7009603a401154498cce44d42b24cd599aa1c32a23c6af0b5151162f685e721dd510e576836d1525336e0288cdaa88300a405e819f015a060ca108062a87f123c20a543d89960fa4220543b817a060aa1cc4a3011e006c2414d75877635d28c5d18b035150de1d883a49007134c0ff88028a43139429054358a3e4242a0fc139026e3912683cd0700c9501e04782cca7ef19cc336851306654eee243861f25f23212303c1ff0c0e4aa2003c4c5000d4d4e09b93ec988b15f4622532f876a4eea96cc61d265d488e1da9352a4231a646e152058c4a4b62657c623195d46fe2b49406832315bc0c842258c4a089282fc3ad27ed353e02a920498cf01549114c0180a64842440c0ad180112ee3408880897312ec35584b895ab0ce495448038bda200c8df4acd88ca00b40314ac3827a001c22f916f0f0600440018c66931301c46a748f589c212122c7c2e7045209ca0c7c569031d11ae578846b0b1e505c29e8ad50a862b342728ab708d623d409a858f0ad215d42b9859b283e2b7c4c48ac3090e1f0406d81ef08161c940d481af20be153c7b4905320c7012c8c18108a0bf418c248905ea86316fc226479783de0fd2235c46b09c22b0a235c46b0a7a2bc2235c48d09ae23d409a858f15aa2adca18862d15d6114c21e867915e219fc3868543159a139420593450f7a1edc3cb87c308d6149409e813920a23d9c1c09183281950ce01e806ca8632bc42cf8776a85f0ecc114832ca7274e4c3a9542981be492aa13c3b30d61508e025842a91eb23d42a48af0a83f15cc283840b1585505e2c885a8a82346c48c5924a8b1f16842c791a383b61aea2c7c67f15e10fd627380db0a12468c8d8418f8b1216a20c4c0470096072a073c61d01ce0ed411885d90cd24d4c9e840e7831e062421080e6831318742708639248e18ba073c61d031e15ec27083f522c6107401180e70b1e152a073c61d0c8218e4073853f031204946aa862f229e16e412a93208b1f07dc2c754058d1e093c0978364a7c30d8c12b8368a7ab4f2c9ea53bf824e0d92973c25906c9355632e865f01a10fd630e8425265d063e30e91630ce20fd41db822d05ce4c4c2ef85d9059a1984334865b0b76011c610818f25cd0fd66aa83f5275f15149cd53a98d1e093c990503f8b76107c2eb43f59aaa0dac30e91630ce2330481f9247229e16e4a0b9183046637b42ba93e506124cac1e681fb01064a949c793a90aca4ebc1fa81b904c650129d4c36b275218ec2fb827126560f341b5815f27c14ea61b5932b079a098c12a80912852509a81fc61d1e1e18749df941f1982504421583f12752152c3388d550c3a33049f291630526507c9df941108560fc49d481fb17ae2fd45bb92a1087a0f7481f53a98d224ea29d7c61d275e1902a0fcd5528272a6c1b68af4a7eb177c2ec85bb08554efe30e8cc11aaa0dac8b18233265e01042ec826f0cb6094ca0f94230a95355630e9163277e355479e93f5248e107c32093e90a2e169c0e5818900454fd66aa861d1e1d3cf630e8427265d355630e8f3d229e09841318219248e35549df94130a2e4fd29e1c1e106bd3cf6a0982911e7a4f0c2de822304960c0410b53c38c3a3cf4a0893bf0a2e187479e94111aaa4efc213841f004607dc9e154118bbe175c12a8261282150ae334865b06c53cf69df85790c3a50ac1198223285e175c33385bb1e7a146aa17d42b277e098c13082330432504c28b809127eb15140fb93f4a8574efc30e85df0bb2109c2de82530a8a0e14a01c06d04dd) (q (ReplayFast.packedGroup 6 0x2afc7584121a98a07fc2218ea1027e091439c916f157e04823c9c3d11d411e4619d8e9c8887048c0ed8ead0493097c12e82491d55048e752844302463ac2221c44303b23a72221cea51d7217ac39b8eaf08b20f940ee8eb709a2110c3c986cd0f2245bc4e583432481272e122800f139549060ed8eac8247076c75681d905ba075c74e8e9f0686048c38286cd24823a8c1328eab04c609261e78ea88247464c28e929522c9002e029834300161b1c9369279001e0922005c0090016048a8adc4c722b5532e75582571d45532603982d90d8d34164088d04a98f117475c54c58bd63ae2a61c02b29812afe0f48abea98302c403244df816e137aa5fc5eb0505156e24284870042156c14a89c3051d52f60af82e4a46701cc9194d4d893e4c22612c5e71a9a00040058c24a97732a437c42b985724a629dbc5a10a693f4e30f8ed69dab0cb48d68049021136d6492837314d5056e31082e702b52cbe76a8db496532cbc1de8aee93ff2ba41de8b288a5f14bc293866c93eb27d41de89fe91f34edc47c4ec5a53609ca1d4c3af07513b06760829d05323b12760cec105363f4aa5cc3ff126921e62b78878a95f1a2ca50c5910d75527e2bd84b6a93734847d2547ba8f63ecc2498eb4a8f712542478eb2a83b14c409c8ca29ba7012c0874d4d85be21b269ecd3d0bce17ac6e94d3d9a9a179469e4125824a03429b7c047293d4b9e102845d08d2308a968c3f3085d4b16008844087530ea40f083a2a56f23044da80dd12e5494e2308d1087ff4b441ff8978a4073b647b24f4585ce0a327a0d21704a52c7656883bd16292b6658e83bd15b1386e7a08f452406382409d8e1a9d0f117c22b8e86a36700648c6c021085d45d68c68318a2a301f406f81aea22f139c06d85089ee715d41874c898fde32227acc2e704713b6e239936f0aa135e614e829b1ee5358631391509a570e046e84d1f8cbe19a42fe4d11804e18448548d0b8fae1b7267bd043027a3f92679c4e9136d30562309116980b49ec320488d85ea0a823a3c17300d91bd676d8f588d87197c96245e99d46172475745c78a2e10ba2d9c68f049e180c33483608b63188c44645058042007c18444318c46175a210c24f05ce09ac136837b24921bd416144098c42275a1c8c4e908e64df43fb8614867315dc2109253195d0c460f09174861f1a64358415b876608a416240d782b6034c1b580d7081210c4187833928f60e441888cdf07a207846884391861e056c069836b01ae10c4131941c8673034c1c894a0861f10c4204831101ae056c187850506d6034c33785b116ba16cc60a8469067116ce327865702be4b9a2d8c64f0cae46cc096825902e9141668583db19bd10c6204836d01ae19bc29f8ad68813035c33786750a7e29fa1c8c64f0cae46cc096825d02e90c3e67b83db1af1081661894b91bc50386156896281af056c06986a70ce21aa433786730cea4adc4768933129620bc4168311061e34ac07080d703aa01dc0fa82e3180a492428280ad0b62347c15c88d9072207f41028207054e350c6b080611bc61d1c36987db0d7e1024218450585c61aa406986a70cea19bc4768d2b03aa01dc339893301ae0384338894b18120ae446c839103fa081410382a7181a3044618874705ae1f6c28284310812171c36185e90fc110c616b866f0ce2252c21885cf0bc61b0a2d8c15b256e19d433788ed062219cc49980e101ae1aa406986a71a5607540fa8c05016a19bc2d88465122d16c633a866f11da19cc49980e100c21b4c17186a901a61a9c69581d500ee035c416882f0ce2252c21886bf0b664de446c8cf3057210a468a443185c61aa435381d500ee19bc338894b0ce60f8c2d8937911b233cc15c8085086234529bcc2a726f2173a602c2e300ee19bc416882f0ce2252c33989330cea33dc66f82630572301446c839119fe02c415381fd08d21d1c68387db0b6210242e74c15980a0f6c60a52b782b604ec0a28c9306e61a9c337867514fe14b42d44d2b8cde526c06e80df11892ffe95b817e8673117c23294ae82b7056c0fac6a50c81056e5ff837317fe0c44337867503ea0cdc19c815b26550ce60ed833904aa325c19d8d1083eb2ffc188836b0c9e195ca5d815b02de34ac12a836503e934ae6048d1f192e02c469580bb23a2047a0fac66f0ce62b3c06f81f5131552bea578dcea97719bc339893301be07dc46254b988be373aa5bc36d157152d60ee81d90a6934d669a86d2994f153c5434bff8cde19d46538bff028e14fc4764bff994e14fc1b5864f0cae19bc33a88ed265604ec0ec836504ba2ffa69ad20727d9329e337867514fe19bc3398ba3294203740fd893e86730ce469a833d194d0ce619d8339193552ce0ff8244a96319d43378a9a8b9747242e554af9b7e0134a4f54ad83fe52ae1688282a95312b42144acd81622b32a50c66f0cea5282a53ca7706da2b3aa52c0df1351528e0cc855ea94329fc33786731746037c4e0549f8ce219cc409549d91da086c4a5549b8cde19cc33a8a77126603644dc5499937203744bb549783b6075c1d254958cde19d44a880dd152524a647188bb01be24a2a49c68f06d1524633983b7186d523e295873aa91b078c2af49f7803227daa45c0430129522611686250bb112ee25d8776a7ab4f54011548780a2014c02b8e22a90b014405782cf0de1) (ReplayFast.packedGroup 6 0x77c74f807103ca3ab416e86c724f248ec0af809b00da0cdc02094531d5e1474120c457165504860068eb5098a06d4752805504823a8405a81210a3e3adc0f481e31d5a3a7c68482dd068601c43638c0124f204d409e8df3013706d47528d2d013504860068eb504823a8405a84c5036a3a9402a82431d5a078474f807104920484363923b298e111a090c1b51d4a0b4475482431d5a003475a82411d42131405a8ac31be606d4752826304ce3a8c755833d024109260da94c51d49090e0068eb504823a8426280b5036a3a9416e94c5001509060068eb5098a06d4752812303ae07740ed8df31d3e3adc75680b10a3e11c2006c24904863aa40068df3036a3a9413382631d563a8c56a81ff1d5a079474e833d04820b7c3c1424984863aa40068df308863a840da8ea50e7245bc1248e9d04ce3aaca2d8aa51d3e07841e88eac84930794756800d1be6090c75484431d42099c1e88eaa848f099c7554243801a37cc2218eb9048e090c12482e50bd24cfc4888ea107aa3ab40f781e10396269a124c1b5001a37cc12382e302e609aa123c4431d420994a65424385c600346f981b504d6091c75c85e90485091e0b982e4848706d47528ea303fe0b8c135800d1be60b4475c8eaf08b23ac40b9806d0036113c2f082830e7a1f5c305409ba5523a8a006ceb9036a3a9400680ad1d4207640eb81db1d3a3a7c756834301361dd4121870522de001436686d9100a1784896409b801a02bc75482470f05003604d81b51d4a092475885eb08c2003416e8ead08aa30941abd1d118e109260da8ea5013630ec61c82491d6601d41b384551d5a351493c847f1d3a07642988ea1089a052400f83571d5511fe16e83430ffe09042f0800f0b0a114a22ac1db03ca3a8409e8e9c86cf09247598075036a3a941068eb7013630ec61c89cb1d760d9c93791bd00c23abc7518025000a48941f891550d1a149c2f085f10cda20048ec830505ae3aa469b8ea686cf06d475280550da6351c16886351d5109261fc81b51d4a083461d8c3919ce1cec8b985e104923abc016846700ca1b4c8fb922d1d4e45e46a584f7032e3ba2124c49f25f9026e04d820d1d6e13442668eb11d660fe447a420d836a3a940f381e903ba3a74756847f1d4106d60da820d1d42110c0ec81d703ba076c6f98e9d1d3e3adc7568247028201c475d8eab04b6095c75c8ea91d4602bc169802b0492336c26884cd1d623acc2fc8ce68493119c2308eaf1d6217e48aa420d849206d409e8247029202b474e8ebb1d5607940ef81e704ae096c7568e9f1d6e3ae47518ea905a601c4015820d1d6211842688cda841b17e41b341b58c56481c1068ea904b606d47558ead0f2607643c88774841b083405980af06773a842218df2841b31dc755825f036a37cc3d0820d1d6e49d4028862b02a6481c927857f1d4106d63159207067607940f08c251d3a342475881b5023a3aec22a8d0c8aff07640eb81db0eea3a7474f8d091d5a0f041de811d00e2061c2bf86c698ef0f6c1e792411d41315e010844e984b07940f081e91d3a34249328eb68c571b4c3d0862b1be51e863d08eb8957f02bc8de47a18f423aa412a825b1d463aac015880524ba019c750846103b23ac474e85f9036a3aea3d0c33b015e31dc63891bd1d5e11847518eb1253617e49128ebb0a6206d474e433b849e18ac6f9833b04aa3aa475c80af157e1b4c63b87a118e12afe315833b1be6095475482571d560cdc9038779079e3ab219dc62b1be6093c19b8ea300563ae440286d3240e1de419d480580ce119c3d0c4611d5e4554758433b9d5a3a8c19d8ea904b63aac19b92070eea1e4a3c1c6351d751dd60ec81d71d3a1dd474f433b8c5637cc0158337015e018436992070ef23ab41e78eab06aa3a74406833a8ef3076c0f281e11d42201474e462b84be3aac2218ea104ba0f6c754460d88d202c42638cda841b07a40ee820c848f1e0c1238eb8878b15c428d42478c1a3a9416f85e7078a3a7409e8ea103b63ab41a182470e7a1de431543c585be076475080ad078a3092306c059036a183455f8e9d1d5a0764750814924d91e0e26984d5099e3ac475b948f1d650f1623084671d620d4c75741b5836a076c7508783027a0926a668df2836b3ab412481b500e20cee74f81d7041b493c75041b59be63ab417081b5028204f47558ea104b6095c0ee8ea91d723a8c75b80af005613548be8cdb0f421184233862b1d623abc2f09154836b37cc75682e1249e3a840eb81dd1d3e3adc26a81b500563a8c12a90d3015e3aa20dac1dd1d6e13540eb8d091d3e0b8402991df015e3aa412d8eab0676315c38281b5190e0f147538387041a3d123c1c783299b097412f8ea929970f6c755478383d23adc26a81e11d3e01c46f980ad0f06183475c4805900a3a7a927cead249e3ab41e8825b1d5549b6755825b249f0f5475450d3817e01c46008cad067600aca654abf83b607940f081e91d423a7474f8eb7015a04f40388783a1a62afc758460d9be6026416d82e105aa3a9c7568ea9041a076c0f281e103d23a8474e8e9f1a123adc09e82551d4600ac030880d0da61b6c19b92070f1e094c3c192650bc2147475892251d5e17a4233860c957f01c44c48cad0a3a00b49128eae9397014416f85e710021e64002924e88ab11542fc89ca88ab147401084551397))) (q (ReplayFast.packedGroup 6 0x3d3e23494c29d47194c7514241898a0902221c62708851c1634687049e8b15dc9cf46efa3ea1bba614c61f18513c5e05294689e1b009c8544efb8d1a5132777c19f287512662b584989d8706f44364ec1a3064ed275dc3b527a10b2e31082ca847b04dc11e4eb98d464fca40bc017102d3ade34d8f549d6b18949894eb387e20fec28d4eb1a7322a1a757c0492355300e0538c029d5b492429d8cdc9d570b44a5f4ea982ce50ca753c3b1076e0a32752d17b07f246fc226475181521d42751c65b0cd219849b34ea187e210b274fc62129213a0e1b88df3877a2a5a6b1c3bb1b312a6634091dd04ae453a204c3b708112a5e1798d989523358c8c3400985fe0f1c1b0836303be002253ec573061d29d6345931105fe0f1c9714a6981a64dea52ec73b0509290e0fd8f1491d7189c2ac47c38f863a7c53a47c39d4223ac6f98a991fc22a447418a6914ba2a5c29e8a7d09ca4d1433c843d0f6e1f0c2928117242e290a750c549152d3a7e2a18a969d073a0c54b4e9d83f225fa741cdf312fe2a640ed8ee299d319cc674497f8ae625fa6b1cd630f7938ae2c892fa9c4f16b430485ee9be7164454c4dbd8c1210f488d4db981be143a6b7c04d231a08e26a3c0df03513516214842f008e45a267bccf71cc934de0378051014a405a690c33d22da475c9544d17859a0b0c1d782948b8f012c2e34c3b98763b047614805822e2012684c04b0a2e460c0864cfda0723f6409e8e4a994b05f40f783bd236232941c74cdb88e6449c30a480985e620223c4c03308261e240404cb991521be2650c1432881264e1a3831b01b203744c94c9f85da48ba63bd48d033531c674184911d01319e6ea8ff898a7012c97a842e987701dc7608fd1053e3f7a61cc077053641aa619cc33089930de00c801d021116c600e8021266616c42174c2594b22b56529841114a92b1e0258ac695870ca46894a73a56e29cc06d80df11d129ce49780d914e52a9606f8ef893b7133468b49cb818e4bc24c4c6171ade0e3247aceef09264152436c043011d201606c836f02964dd46d347d78cea4f34034866c8f5b162c43c47a180420a323c9c16928651e463108fd28f070dfc9974779880212223bac61f22910e7e310822b073d13be27784f327511d1e211928c86ef0bdc1bb80f906611cf617b8377193d1ce61db81ce8e0b16fc22585fc8d9b0bdc1bb93bc8cc70ecc1148c168c57130425e860787e6122a2f8c01f0036041a2f4c5e91362036453745e981b603744b741b5836a3c5c77d82991e1916162c28f4f1fd6051c71345858b0a38540a08f928b0b04ec09c8e6c8aff19c4906447f80de0b3c14d922888e311cc6508d9c88ab0b5c919444781be479428744438d3615b41e8c675284d0d9e1da8cb886af05dc62f428385ce18ea124c10513b60482123c3b10d3a19cc61b42458c4e36f211fc625045a453a106c0bb0686181a0dac1b5215e0a7483841b5853e0a6c836412383c2502a090c2f928a1027601684652981026e24584850ada1582006c29523860a3a005c5f3284900268e19159075500060048df308863a840008eb703d2026a000c0091be600040068eb5001604d403680411d5e118c75c400b801237cc2218ea100163a740f2809b813a3ab2005c00d1d6a131c11f809b1d6206d4752812103c23ab416e8343001617842298ce70a3a3acc03a8cfc824300246f981b51d4a04841688ea9048e06d475280091be604841688ea904c63a8c0ff8e9f001a3ad4263809b1d620cf455287050e0e1b343ea82450bc2114c673851d1b723aca090ce9f00e234240068eb5098e00246f9823f01363ac40da8ea51312300428e833d089a3aac00d8746801300040068eb508d23ae2000c00d1d6a00042618eb3098e3adc04d948f1d6100060068eb5047e04840918ea1000237cc1068ead03ca3a741ab81e11d3e06d4752800902e63aac19e8aa50e0a0f6c3668ea904c652cc7514009800237cc04d8eb1001a3ad411f8121001206d47528d2d00da3a8c00d804103fe113475788011d720a0c12443578012003475a823f036a3a9409a945b1a5a099c7518e2b1d5108360008df302463a8404ec3d507a2091c754400b836a3a940068eb5047e002416e86628013003475a823f01363ac40da8ea500ea01c404e8eb31d3e0fe40ef81e11d3a3ab4237800a8003048c750800d1d6a08fc0da8ea5041a01c400080091d3e077c0f08e9d1d5a04f49618c52841b048c750800d1d6a08fc09081b51d4a08344368eb705ba3ab422a8c7106771b743da87f285531ed426c4123801a3ad411f8121036a3a9409181d703b637cc74f8ead00e20b74436423f816202d419d41218bc2048411f8df28507026c75883f9036a3a9416e8ead03c207a46a54249801a3ad40da8ea500aa3acca3d83e709b21ec43d687870f3250fc16b82d11d463a9c7548243840e0aa4147423f81363ac40068eb5036a3a94227845319ce006c1f883fb0a3a3acc25c806d00ea348409a812b1d3a319c75681e103d23a7c2b38eb70a9e2cea090c5e101363ac411f844f19ce0fc47598eaf00ea048211fc1b51d4a0b7411f8ead08aa0d5c3bc4121805a336a04dc00d1d6a048474e81d91d4202d40ef8e9f00e206d4752805503ca3ab416e81e71d6e026c6f9845f22b5026e0da8ea500aa003475a81211d3a076475080b5098a) (q (ReplayFast.packedGroup 6 0x139c20886291db6336c9c0857d02fa1fec4d487a92252135c24b4ce588e6339288fc1e90d6d1546239841109ce49fc3de87b70fde46649c0935f0aa1140600e8500933719e42d6899aa05b449488f854f20594dd61bf8740a6cf0ec48f4535b834601fa997cb51114e2db24efc5690b124b8a4adc8dd04362442464c8c913be07bc4ad5313a94a2d423d5c0e90f554bc62c486b6a5c7152c7fcc6891ff14aae30f915e80ff00c414e820100fe4aac3fc52c381fe4f3a6fec91706e22ae2638cc711bf9428622d90a0a57f38a40a48fcea56f050409f8e4488270f9420946258ae2152a11ac2350c4a4f4a1dfc177077d207630f881ca55349b4199529d8ce64a5e2b8830e9523103c2d68a90a51f01f4153512f822e0bac897528d985225fc236857d227d332e2b58ccaa4f31314220526d8cd6146a92ec1cf1aa2072a927c3b7058949061db808b0c4e0b3291ec0dd1fb948ce08183b528fa44c6335832e9fe3515c7f851238c420f4274cc3ad0ee93a1e33e8b5c9b2b365474c9123226136566ca8e871d1d48be0f381e51dc548b632d85daa443444c88786132175487e1e58c129dd74a3c2bd86ad0981309661281a303423daa612c001033e3baa143cc63050e258a533cc2514e2102c533520d82be514a14cc2991de547de217842b0c46453a804cdb901be0c6276ec06f00ea3b72803c071243d2dfe2398b7e9e1301cc03780751e11400e8a2851a8f1b4d6c9ea44178f1a1e1420b44d380ae134c91e4c87990e3ffc2669002990f134426590088ee7188431d4185990e0e243b991f9030913fe34d866d09fb13fc27e4dd583f615d439c44fd89fa008a633cdd518ce3b3424a9006a3eb10f437a51e582d6145c08551df9dde50848de51d7a7923a6a707d1d71cca04ec70751d7827205047c551d19e8e3f940a38e20a39301947868029000145b609c8d36971301c43cc4b79967e2de42078b88933f45b44cf481d8ce620724f5c1990931277e50188c913d6277c402895aa38743eca2290928993132494e4d799af200028dec029015a050c03051ab876608a419a4dc5815a02947734b219c0e2c84a1e4cf98ae62026270877c8f470dd467c43678cd613cc27a939706cd1df625e9297096d1b2606f84e508223712189c4e902fa336a141c6ad050508fe1db823f13aa4e4c4ee423f876e08944e7817f138208fc4dc84e5076625dc1d7899d05da19e42d686c90f6e461c4d4423f87660edc4bb83af133a0bb40bf86af0d5a46ac11f877d0a36151433384f109e645244d689c7135227044ec8489101211cc3ee87550f460c4c10c85dd089a273c2068645092e117488a477d876e46ac4d683b312ee0ebc4ce82ed02fe270406985452292492c3aa89d910121df44e351a9a14616b48e4480989d246646ce857d13ba3f8491089d48efb1df41de88091315428e30485ad214520261dd89dd0d16162435d477da4d213c437c81772696277211fc3b723560ecc4bb83af133a0bb40bf89c10d5e276411f877d13160db41de8809138e13c417685450a2e23146cc87630ed21be40bb884d0ac9202633e84e910121d8c2a28d9911891df61db89d9075e1abc3be801f09e60fcc7e991a88efb0edc4ec877d2353271c4ee83b7235626b411f8473076615148a4817f138213a48de86150c520f2c8d451bd87660edc4bb83af133a0bb40bf89c10fee1d643f083130cf2086421089d48efb14448d586af0efa1624242855e847f16bc2da89cf047e27528d5c6ad05ce1b0236bc3030dad462e0be924b0eaa1d7493487230df20f648d8514ba316492a1f0c3e10e19089617382249dbf05f48be4dab8cf63732067c19b03be033c00f844f0a6918ae35786ad0c5508961db86ad045a0892670c22d05ce089699f822519c21d9c68b4d4798c60b0a1ffc3ff297226ec06c8a789973007c00d810e932704bc068477d876e27720bfc53f02fd17a62f4892b01be23923bdc1a90e3e1c743ac9199273a0c521f0c36b21a505fe29b853d1dbe0ecc1d791ab237a470c06f91d10d12163435b86bb077605fc4a28905234e05f465c417f81be3b7c28e83af06e607bc0bf8b651646111c925840f0eaa1d743ab8bd924d21c8c3bd8a9f035e0f8413a807705c636aa0bfc1ef06e618a406f83b7075e0a5c86991a70f7a1f043f7877d0e1e1c943af83e102a2052c6a381af13263f74171919300ee086437f82c324aa09d4598914b02fd47464ac8b350f2e2f9a8e1c93306e607bc06c8b1328222ea28deca77149e2a1c3cb88eca35714f41db83b312ee0ecc29e83b7229214dc76f83af1372271c4ce918d21a747948d34edfa37e077c2c3853d07661abc29f90d306d64cac3488edf049e4f0a869c53f075e14dc8df8177076e434c29e83b3231a2a6c4ee8b3512b2492c0f7918aa31b4634a4c80db01b229da8c6c933118a037c4764a51a75a29428bec3bd071d45b61de898ca2b73dbca0f8fcea29325dc1b988c4a25b103c22350d38d5e227a857c36d141d42a67c59043026e3f92838d45f0a3541b6a2f8fd2a02f29ac1b68ac49afb0b7416c9080863335f418c489f8b26227c95f4ff982223b7a795d1bf0b0e3caa088c52d03be04427efc65f0cae19943358ee89fa731dc2b240cd819a066a07dc67d15e903ae07580fb00453a1e22e8e869fa301cca424f55814e5162703c4cb1c0d) (ReplayFast.packedGroup 6 0x15f48094b71a24e36321b3cb7106ce26a415185370ce62db434c871306e22d3c5828b5d14be281c9b587550ec237ca1b3cb7113520a8c2b8869922460dc43398103076a0d9c5b6877528fa4d440bb8b4f054614dc5ae8a1b16092dc655c8b6b8b222bfa5a5c17d26a928f60bb817d16962d92478c8f1147a0dc446e4b6986d64cb46fe83ad14e92d2e278934a969303443a38022967b0c746824b21960a0ef455c4ac1808e0af255bc54f16412ace33e836f225d2ab66338aad02822a2e5458ab30922123c78d4ab3a1ca125478f4aad98e248ac24784951c012a2e79090f30926439a52cc1e12941074e95881d28f47040c3d148f186da0dcc4784a1b877a45f46b58a96916b22d452f4a0582461aea4bec2e504dd23262828c3289df199c27748b58436281a408c737249231ba3a2cb3f1435143e61b833285471d14337850f16960a8c34c8b4f13464da452a92170a922ab429e890b168e20160f788048e8b2d44287c7450a7a1d142a487450cfe19bc15186990a1e187c2708a8b0b1222d417f9371185220446a248b585461d1452c850f151615f4337857311d6138430f8ac1021622d450288c90b4225f44868a5703de0dcc7a9497d967e139428487b70f824664392875f12b635bc4be88f1215e23724bec1ef19ae3d7410d8a3c92b713849558077035e07b40f7818f251a243a287ca59116a0a8c3a28ac102162814214850f1212294c59c837313a60bac55b450f8822485c59f8ac10cde143c3de87c1039a1d7c4ad8fe108a625f452b8fdd155d256e2cd85a113863d9446481ef07be01f44ad82a692fb3b8c0f28fa11f4e147c7a448b594b20a8c3a28ac10a7a15244d2896b116a0dcc4e982eb242e25f252cd3690e892816151874515824da495a854926d2296456089a712220dcc0f7853d16ae33b44e98a050f820bac59e87251566187c27081af260a01dc2c493aa940b33b44e987c105d20bac3928ab322a206a41e392df14092b063378699169e14f45ab8b4914b22b042a4891095830dcc4e982e926fd277e2c893048ef719d474c474585462db43a2877b13be297c989853f16ba13942c88fe1260a2dcc5608ab893bf1d145b682a30d3219d41d6853f0eea4cbc5ae84e513be1434069837f20bd277e3de87e316ea34a410c93748ef72db4151869916d22d3a3a2cb6d0546277c99687450216245c4d48a5f231a07bc5b5861f09c215cc3bd83af1ea6281a3bdc57314be4cb434c87750ef619545b2858929452dae99682a308524cbc7c6854b070a2d561e38c128ef71a643ba8c79070a4c14988857d02ee1dea3a2c9df16da0a8c5aa93a516d6245c52f8b7316ca4cbc06e85ad09ce14343db89b715720f1c3a24b6b87621a643ba8b698cae4dfa5aad2810a95277e5b682a30d3219d41d6877516aa245c5a1932f1352036c2a5880b250218a44ef8b7516ca11cc273938116c334742864b558cea1a645a7c71303252d2617c83ad07924ff47714b3f81be036c46e4b3b88222422581c2f906fe50ba580c62707a12bf64758192939307842b392fd0717079429a42a3854615a4151838b0cfe162435d81e1139219362c4864d2695268620889a08d93139433c85ad1b9919369c6856287170a8c1c5856d0b123f844bf8ff917210e2e5a8838b05461a642c485691fc23fe436491230c9a2db2364c2a315fa16242b48fe11ff20e2c5b68a5f05da2d0c5ae8b73135219e42d686c88c9b16243264afd87160a8c34c858916da2bf43898af90c9b193457fc68b07961aea57ec6550f5919365038b5d15722dd427283bd0c992be627b87ac95ef0bcc558c5af153b09f44c44a499f7a3d42326c5af04fa19321c5cb0515fe0a8c1c58af70b1227221c5caf9082216247f0853d16022bec2d6867909ca37348cf921707022a741758a4885470a8c1c58aab8b222726771879783b625fa18cc4e701ba0c645b747459826152a151cb51160a0e2c4e482a316da1e5c3a28b648f2f15cc2708aaa8e8b138430f8a5f140e2dd410d827d263a10148af949f00ee11b4442874519390a8e5b286990c3e181415189a88aa7164455842a382fa139c270861f0f2e281c5ba891704fa3a742be93ab0aa601dc3e69013039a0f7c1514ab183f216a24e4c38b0ae61384582869922462724555cb6509ce297c4d4817d01be469c3db87c123321c942a98cbd23612726270861f1153022c64282448ffb05f488b88a9071d1f862d78d708c9b0bcc1c689890ed618a43f0880b1d0d070e02381c287170e2c3fe8b3b166e2cf42738b410b5e485c57b8aab0c9a4e4c59f464d877a0bcc33786990c9a19ec558861313912ade90b8aaa8c9b0bcc33d864d13121dc413e917d14021c4c0be89a08ffb0e2c3fe8b4916962d3c57c8ab709d214f45a34ab7956e4e4c5a64ab78b5e11cc558921715592ac6179867b0fc230743fb934e8ffb0e2c3fe8afd156e2ac49c98b6295632bf455b8ab109ca14f45aa4ab188222c0c90b8ab0956f10442a88ab727262dc255bc4e71606485c55b4b038b5a0bcc6d54afd95fa154458147fda7262bfc5b084e716d22dac2da91a108e619bc34c86291db6336c30a857d02fa1ff477189a70ee21c4c50283cb04fa450c559438b96862d945828b6d16a24e4c5ba8b73224a202c5ae86790b5e11cc273841116fe4bfc6e687bd07164bca892c5af08e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x518a8b6ce9523ae38d42a78bc4a1ab117c86a8fb11e6e401488582d322d91d1e95a93d48837145c20d8746a71b07fc9c694aaa7ab39c487c845f21dd4f46580832ea79f045c57353c99746045c567533d88164d14239933ca78f15a432653c588164db29bdc27d1439224e2d78892a2c30cb4197804922c12bae4a78aeb022e2f3a9acd0f1212a17ac87d45d1881e17448c3529f8096171c00f81088feb4dec19a47df8fbe1fd4322935927013406680929f27c54f0606a8a608597023c16543cf879e0a828f4c69b23d1331e1bf8cc69e8b18747a28cf9091607e42c5897e9d3b164474e53bfa89608c433490aca76b16444bf53ad83c6073a3a3c747065d4ea60bf86b0a74b04cc70d40ef820203bc30c53a38d3615a4891539f9f4204229cec6312251181634c8604967f1a64891496ba866116c738414d829a14923a2cb3f0e8a25aa8abc61d22ad05360a6850aa447187475dd2231d753ef633a8fbca6cf04cc0f391f301920764a23832ea557094ca0147ab826603249ec409f8c420ecc339857113860c3c1e6809e8e8f19ac3a3430785f21eaa092c307024936a634e936695fb15ec57e4b918cbe2e421b7c36f1b513e9e27092aa9d731a8475c4f458b763e9a76ec0711db913ce2798f44a73305940e0851502154e5e35186a1007600f40e9538d85a245da106c055041911fe054847e89930b542644c3985c630e22d8c0190b61313627b8c4ca6f7012c59953758c4233a29b8d10b1cf6116c882535f890a36aa5c8c66b17214d56207840d123513d633584f509e64e5c1985351876a4f128eac24f2525417e3358f450e8f0bec5808747279903de07b85790e711eae1bf83ad0f56417a8a2d1d522894d3e0bb81aaa66319749d09144a3ab0a2c8ea532f8586094c00c8d508ee70b9c3b9532d917a11cc46153158c424c02989c1e72623079435d439f876e02141cf51b185ce18841d9815b228208a48d8530b832e1592982c019043e501a11ac3b304694bfe23990149d8b3b141384d718b6a35c2979c2f926fd4b0e2c886bc985b30b411782212585475612691d4985b0ed4616833501fe4f32961c3b525864f34197417b89aa05ea976c2f9075a46063a0918105f20eb43a0917f0745143e17d850ea5bf006c04652c1876618840ad822905ce4504166826d04d60dfc9244ce18c4233827fccff905893a2e06f93249cff13842c8912899d74844073409fa246056c04f8082982b30546758e7f08c63a2a95ad3d71cda118487652b1a49209ca0cac6350f1504960ca8124a51b042c000523788162a92915c3ad109e46060f09180a3bb18ec12a92250c0133261758a9c90ff15a47e942c9875e188434e83a9058a0b2432b871320411e0e33a8cc9076a03d43c1866510fd47361db857ea3634c2c1364eb5844a3ad28d2d3b1021146762dc91dd07e24c828bec231182d45d611982230045452e0b285a8a28748dc8ed512fa35a1abc80151278cb60da27dec3b5271d2dc62b4858b0b51109e00b84271f7a40fc33885d70cce198432d8b70a24b0d3c61050b983f205d2857c12906bd404e060810700923ef27fcd02105913ef62ef85d9084e18627d3c41d24293b6e2da8eda9f4346249d84ecd983a187c7668cf89eeb0b9c31083b7278d3d7622980931e393d4e34e8b4e91a722fc48f807d11a53d2649092bb129d1dee34e877a9e3718bc60e4ed5a3aa400a766c62921713a6617b8ed51d0f46249e04dfda5da173a6f9c5690d6137363d084829b5713c42b58d6f9fa6030c2b240a381461bba68ec4052309341e30f8cf8960304145804cd79fd604f47364cbd8c0250c42ff4c718c3e13846a28c28983b187c8ce4b7f8d5618ea5b8ceaf0a352da602693309697030c0cd4b079696492a580c0f100452ac618193be84a30944a0a436581820d9254ec4e501be45d21bbc22f06ed28f62709241048a228402692d089f313e49d14a1b818604224f5c1372399256e273938b249522d606a8b768d83187c360487f83f631bc389877525a51c869ed85a88e1718841db93148c0b187c302449b8ae62c0221fc02b24b10e4e58383bd157506be179827d035d0d9ea2f900285470ef4558427b877a2a7206ac2a30a860352124c17d09d22dc20d7c47309d205f41c9855681ab0a8c06a8545122d053e2c489ea81ab0a8c29b857106ce04d43398b6d01aa4cb40a789c3140e22d452f8b5d03de036418d875b0eaa1d743f191990e4606bc03e8b4312b610146948b74829f04d406a932d06ce0a8c52f8b0503de036451e914a81ab2db415185370ae20d9c0ce81350d32448c50d83ad0ef633a443f887d140e2d745a1946716ea07bc5b485af16fe13c49a58589049205dc0ef8fe1260a126404a81ab16e62ae4236873b0e3e1c8408b8f750e161e9c765861b029e052c24d843f04f600a405880d51a0d2dfe5ba8b4316ba0eb40ce8b6509d211cc3e4817726222dfc08b8ab88f931f242ab4b7f85f20eb496091a503ca008424480931d99286e1b38b6d054614dc09a8673140e2c145ae81ef147a286c6fe868b16fe13c45c8d34b10e716244394b7f96ea1a645b284e916e22dfa50dc2a306ce2c1451e853716ba2e44278934b0b12286c55c868b10e52e461518367160a28f40f7853716ba281c339869916ca13a45ba8a1b16e22ae45bfcb4309c21dd4315807715fe) (ReplayFast.packedGroup 6 0x1e9438685430cba197c19780d30a161f84229874101a610a43c98141185a4dc4497894c985b4aec48a47e18222112c11882290f0603b42c784f90f4a150c386865b0cba30b421492708f4b0f34867854b020648cc4088e0f12b113e62258231045204443c180ed0b1e15d41178221079a34ac867854b020648cc9e88eb3065e4ce44088d1f05d205dc7078629120a25544a587e111b103b608886750a7a433c1e6878301da187c3ba84e11be6020c1f69249190903b629e844b046222d408890cf0a6e08a492d822f04320f3421487f5216e2d1467a832f01a603b427c87f517e21e9446944f99b4219d427c4cf5845e08a42ba832515f302440e9444b82221e0c19693510cbe1c34225854a8e8306c467a444b822215d419686651b8619d43ba878315f2121c196866b05f619a49a884291bfa1d042258c2c9c1f383c8e8450b963a27fc1c9840f0a153d260488c6e9cab42dc83c829d1e4d37f6a2393c89a832b1450a923917293356889910d08c239f25a2cbb926f62c4a1fac5e70bca4262113c3f5044e43f4231910887eb442c1fa911096071c34340862e8a1727fc58e8b2915b213942d68dfd0a151d062018c2c88ff006c01084ff090d106e268847e860f47f430041118222106c3a0830700422c0c17c828f2455205e73d911108be442a20dcb45285e199424d8b450452106a3fac7f5102e2ec25a2c1110a922d1411892be968b0f3433a8b450eea138430f869b01063214867896307d92d160888545116a10a41e68bf1219e1fd45a2925b16652d163fa8da10cea0cb4335865f28d62cca5a0c6090fea3c9c5c98a3500fa2752599d2a1216d2ab61178d4091a71fd46788d2917e5205e205840f17191fd6206840f16f9163e40b81328acf026c2b3441b85ce18849864111a88e04421fac4572209089e22e845922010446088814985f250bc97641118b1e106c0a48227066a0cbc1108231045e197c17e80230e1a076404685a10b4a19ac0eb85610cd2197c2d381ed0a9622d49db93dd079a044486788d28223086477a811127760fd49ea893312962514250c40f2639089e0a4841b044e335494f85a7079a482472a86750eea30dc69582530a7a114c66a85a50b4e48240ec81d701a6168460a870d0cba09bc2b08219168a121c55692bb1681089e0a4841b0a9612841188227065a2ccc3fa865f00364d0c22794b4894305240eb841b0a9646fc90485a7079a22d425090cf253e234e25c917927ad12860a481d70836152c8df85a7241207640f68429090e0fd44ac414982920cbc32f870d02920cbc17e8335044208bc01186690cca19ac118841b0cea152c45a88d309421dd421448d3865e197c332866b066a0f3433a8e1b11f2234c06687751dea357446248d38b0e313c1fc85348943077c29891bf08060234a25927b0942121a0a4c41b2262335494f91311a563c6c8988d2b0a7a47cc66a80d308360f34386865f065a08641178ef50212007c2288149079a515c9b88141125e25244698939087a3ca2497c6091e9224ba6f9c69b1be544c620d913104622ccc3fa92d8a263106c94f88b508360f34a2c854b079a19d48b085310cca0c9486793d70b464fca20dc09f083533de5568c6799ee26b220dc571079a14dc2a18c67066a0cbc8988221046208bc33582fd279a4fc420d83f11bca22d4099887f18ee4a242d390cf0492388670785851fca4ad47105289879a386c47c8d5d13b9319e2a185370ae20f34289851723e6516c2d381d70b42482472a85610522433c6e188b527ae1cec94484b90492319c9ea545b8a8614dc1e691f328b3433c0a08958a4e3114c938545791f2514472f4cf7961e2b146528b8482230444298927082930e4c48c814199ee05040a4813f1c4105067e381411c755146594860913fd51361b8898aa8970f347ab899f27ad4f26129826e84932554462893f128a24144a589250492236275ec9b9162628745be8ba9279201f40be8ebca4e3121c20147fd97ce2bd43fe8bbc87eb2ab458789ad16fa0fd45c24c6798ce2ab408b8b828ffb27743fe8b349fdb4e0493886149cbf397c738904b027a3fb2a23cd2d00da00f419a4ffd9ffa115c80244f989f230b28cac40d081e282a72ac6a10d361a7c04191951ca951067f590dd0686423a95dc90b12224aec484543f982a50ee28b9062a863153c74a515ba2b6050c09e8f50a84f1a6ca0053d7a84e4f5c22d84652211509e8808e7508be43f29ecc44f182938a69ec8e289eaf1bd46fa845b1db20004a1381a11ead4336232845f21993e8ea3d949b1f45509e7b2845b1ecd509625b8ce71829508600f842ea83f0a4410b540b8af215ec21454078c3242b29f9cbfb04e54f8ea0f8e289877045c61d53db8b4e30529ecd00d08ca3ff29ebce7708ae39e2944c4b9158a2ab447b4fbfa512392a633cc67135a2c3c50a8b8504fa05f47df53d592aa2ab45ca4b4196822ab448a53d1a79a4f42898d1310a354f4e12e86c2a1e34f4c2f385eb21e14f4e84585e521294a26845845f211d3a3674292891d194afe30e93d2a56f1ad434950a5809610ba850c0210899427e05280ad1dc1397e95b92be9c9f397c7274e558982121a728c01f00360422727ce551c9e115c7284e5f9cbe119422f909e9cbf42848524e5d8052009c0004d959cba115c72f4c15982a365295ac1470282)) (q (ReplayFast.packedGroup 6 0x17cc78d8de5147627749508b9900fa3c0a2f9c2311d750e3e13e8954813f03b4005809f0702433a04fc00b079a03b41bf8381071e18849d1809f0c6617ca1c7c00b079a03b41bf838106d62cd44ac8bf115ea28ec1c786330c3e4a846a08bf717321dac3b687650fde2a5c64e8d8d17ae11b44d3438f81da0e0457a837f12b2002c59a836b13ba4a846a08bf70ed61db43b287ef152e32745eb846d071e269e6278be68ffb024c000438f994a05f406d838f177a1dac29b8765152e2f5a319c675076a3ef48f4808307da4be413386408be71ff44ac400b801617cc33a869d0e2517ce005822902420eb431082e7059a010c3bd808e80170be400585f30462488a2f9c00b0cea1a740768381169e2fc22c3d46f1c3108561308c0480170eb417c858700160be41d6869d01da0dfc1c0892f0a1e14dc3498311042a4fda297d14106210a2e1888215125d002e34e867500161c4c00580ed0702513c0c98bf080170be434e80ed06fe19d44d3852f04520b9c310828b1a2e0484924804304da17dc00585f3228a4692297c3ad05f2269c18880ed06fe1a74297917f051e00642878ce90c6601b413649a78ee60be41d6852f0c02269c29b90a1125d269e076837f0702152c17c83ad0a5e4e142e0892f851e0c421d4cb75168611cc5b2428b85160be41d445fb84ce351a2c3d17f062114be8ac831186220e8a225c3cd219e0c1a191cc150a5e152a190d15b27c63862105d0cf1ab90516426906c81db05149df81450a92082c07683ad079a0ecc1da86af0d5a22d486783210896258c03584c108520c8a260c4e122be4b443be444b828a1524190844b01da0eb410590cf116a0f3422983071e3610a2225c53f02890c8e3fa8bf116824412190c0ed075a0ed41d981450416152486788b5079a1ab41908963064630b492d844a864703b41d683b5028a082c2a483b3219e14fc19081690d5a0cc47ef83230d8233e439d93d2864722d41e687f508522cca190c0ed075a0f340a2820b0a920ed41d990cf0a7e178445a86a30d5a19d41918321185a496c183873b089a130461483fb0fea024c6218f271cea42dc87f9097220e02942678454864703b41d683cd028a082c2a488b50d5e0ed41d990cf0a7e0c8c1988fdf0b0e13840fc87208b0f22d41e687f50852024c72a8a3a86470ecc1da86a30d5a19d4191832b01f209bc260830708522bdc8fb44c18bf630ca183ccf526e1082e2a28145828a130418380ed07660ed4356820b05ca30b44974423a5a245a2105c543028a13044d08587084613cc18380ed0d4619d429b869309ea4f3433683310416170a4d0c231215a19a4198492f86620bec9e44587828a0c1c172858708524ccc11893c88b0f150c0a280ed0d5a0c1c2c382e513ee4f2433a86a328be0c8468285370d25161e1188f3d125d051e33a8d05066105168ab84c1060e03b41d983b5075a1abc35681450e1a1a0c32e865f0a360cc422985871a5a051c270915f249a1b020a3c3cd1dea2cec67a89a121ae3e6473a8147123126864d0858f1c1e077c9b385a71ab926864d189a1134d33d667a8e7508c243f267ac46708b239da59dd1051f3e43849b88e7b028e163e4858b3b1221161e2c38392828b03b41d683b507660c1c2608cf5116a1abc356814509c2457c4b19424828b22d486783cd1a56258c7108b410fea3e640a2894b03b2163a710d0cf079a2a448824d2b916a433c1e68d2b09c230a467393d69a57433c1e68a9121ae3e6473a8093028e051479388c50346075c8144a918fea22d20a2cf2721ae3e648268145152133d626080ed0d5e1e92648c517253d24be8b192aa898350cc076832b076a130461b830727911306076832b060e1a8c33a81050a8614dc349940300da4f24289820e860f03b41d983b50d5e1ab418384c1125e30b6118822f085210bc57bc3f319f124be695914f085233d467c44c181da0eb41da83b31a560c1c86783cd22ae22d449784c112c63e9c69690cf079a1fd47cc90d706623f7c5de8eb301b65132260d1571a5630b457b84e10982324257bc7f515ee2562616d15707660eb469583b50d5e0cc47ef8e21012613846168c909c433e9c3fa8eb315ef39d486b81471f3124be8ab83b3075a34ac1da8c37052646ec225cfa70fea2cca183c0ed1a560eb486783cd0896145c172853707660eb469583b50d5e1a8c356892f04620c848ee88b50c5214dc33a8511244a002c18393671c42252c4aa88f711b22bdc482492f8a6e453c497833119f219ac17e81331fa6383c124444b81da34ac1d690cf079a1abc3d283ad1a56455c45a853707660ed4351867506460cac08291f3280601b4046914d1f4e3acc3c18513089630f2759c8d9129624942068e549bfb42a46fe8145027e3d1a6fecf6302763f1a6a0ca3b17ee2cd491c8af495230694462458793fe2ca4a288b1d15222b62260c6af0d5a089c97e91790e7613042c382bf0b51347e0ef81e7254d33d62a58d4d1e56181a616d3d722f23cac39d492f8662417c42647e1a4da0cc23d2c4f50a351e0e2d381408e8327fc2078b1c8897002ca014111964e09f451840ed8cea04442ba80ed13864bb2076c1110cea1e0c076844b0eea1964332870d065e040c2a5458fa1ae04ec7f7450b9a822c3a27cc4fd0ac1112e0888575089608c4114878301da163c10c83cd09f2) (q (ReplayFast.packedGroup 6 0x17c8d59369134205740d7899b019a10a406a81b50432234c3ee87e524d21f643df850b15f24d145ea8a2124722c6a0d7cb8d17da2c9c4e78ae717b228c40d78bca836b017c8d583310cd619a417d82fd090e114c201802300d6024c027415d8a8a0332090d35f1e1636aa066cb6b26d20334090854b0ad2017c33a84f126be041401081b5252e094c1959402819b4da409080cd0a95051e11483b3285e0bec1654121a6d2152c5b5814701a6048402f85430ae22cfc1248d552916041406a854300da034c6338ca523e6161c24385170b4e33da0a3cb6b0ae22cfc02f85430242092414581470cbe4c4c6f28d2d1c35051e145822f044204842a18571167e1a64801805f065e1ab469682210492517c0a381331c3646e4202925b043209242d38737253618e42c292b71aba383c4d587dd0fce49a43ec874d0a162be40ae83bd07ae124415389fc851715c402f83310fc20bec129897c8243017c11881211342418c99f41218462017c4d08517267d017e1ba800b00be0be49bf812080bf017c0ad812106ea002c02f82290766143c1994121863a017e19182f9075a017c1ba800b06fe19d4090937f05164c9c61b892e82430484191c3750016017c3448675182616348d181e106460ed476b8f7286470dd402f800b182630cc1c0853703c246fc344858d23461a641bf86750126035421487f5112626741948327063e30dc728939f04a6170c01e92e5064609b431b8d40933b3b64a3c80009127262c4ea899d1372271c4ec89cf0cf60bcc27388929867002c60981e50b1a1a2411890ad0cce346c29a450f85ce3a6202fc05f0a1e040c1bf83810a952d2e73d91a295f32a9c57389f315c23634578499b959e2ea45d18bb517622c4c57c93a705e6266a57ccacf1772287491c8b1282b73f7c0ad450f80be143c33a8f749357173c69485ad17e514668f892008a1f017c1da85750a1e08bc57c450f80be0ed42ba837500160ccc32f8a591bca073a02fc05f063b0dd48d8405f86fe017c1948327063e0c7428c850f125d146628c805f064e0ca41ba800b290213c42c4934b0932075c0c78ea90c6e1214136802104a514661bf805f064e0c7c18e8375292e05541c085190126002c49780210912035422889f71356236449289511296231403e8609081a3cca4d5c9ab171a26b45c9946103de18247e749ab935610345a589d51b7a27025a5c1ef20a63b947e4934700fa4d224d5c9cf14623aec6a3431d86ea017c193838100160dfc18e854b0ad613c4a4081b58b1206d49a585a90c6230ca18ec37500be0554069851901260dfc1c08b4b049232946aa8c67063a3af46bf84110a1a1edc3b08eb303de3fca18ec37507020dfc28c805f0cea002c19380d30492319c6aa8ca501264a5c18e80d50b0f10342c3898b13b227544e0899d138e19ec2d7860905e613a42e5458783de01f428b8ee4863b058c06a8453287e18c44d5405f80be04861d682f902420884497405f87020dfc02f854a836b15a40eb864c80bf0e0428c837500160dfc02f80cd0491032e0008df702723afa02fc51906fe0dd42b8805f0266032c838405f86ea0e0428c800b019a15c4049837f00be0884117826501aa06d4190900308a6517c0cd8ef4836b0dd40058519019a0e0402f826501aa496c18e825704c208842b880930d3219d4426845327b6517c0da8d050b4e18fc35a8d8f1ab906d618e826104ca08841ba800b0d320e0433a80d528be34140cd85a70b4218fc2c3920f0d6a45b4622813921aa4032066c5711c41017e2b8851906ea002c049837f0702017c19992a90cbe033422980d51bca06d477acf030dea11841728df4836b0b94190405f81260a4406a845300be06d477a8f0393aa18244e74ef58ae203540f78ef50a36197452c86f508b2480a77ac2e528be066c61dc6f508c237d20dac0930642099c1728991036a30ec26b8a15146a28c40f788f51d91017e22980d5052215c46f2884d0cba146c2d387370b4227dca2f81db04a6066c6ae805f1b1f18245968bf317be2bb45c98d8f1469017e2c3920f102e45b402f81391fae3b447f1935b1f8514661ba800b06fe08c499f8ef5064e484428c90629deb0dd411890ad00160dfc32d93130702152c856865b0cd2199c79e8a5901a2186275dd3cf179532964e78ae717b232945934eb393162704741899c9c4316247104e99967e18840e482cc9cf719749a549ab8b4226aa710c84d093130ee4c58967187627026f2c5a1234535765c68bd9164e2b9c5f68d8f146135564fe88d913e6259c6528a2a9a8f01f40f78ebe9a83149c93d8c15116934ae88f86b89a3f092c1fe4c4f80964fd2626c6890a95310e20f8b009867078435e4c2d9af23dc25a7c3ad05ee46025a0c6750d421abc74c473d8d460ff2377c08d1f4d1b3675b930f189d04b611086750e7a1b34096825504b2076c37781751d0e0ff259dc6ad0c5e2ab24e5c58b0abd21fe27e887e87fb1a4417b867506ee1cf409681e90f1a272c01183fd0a692cce75b930f18992bde27e85f2824f049c55893c31aa92bd612a86c0955b095431d49a785ee4a4a319c5f31a3e0d7a2f9c1e103d2158227ac4f5200644ec8c4814681eb0ed407a81fb155a3d2204fc1ef0351002e005809f289e4b02005c0ed0702002c04f8231219e42b4334861d22c6513c99f83cd0526) (ReplayFast.packedGroup 6 0x114624414980fa11cc27141478f9e451a093c12715ae19e457641278cf619f45e8405f80fa2e12005c12700be002c17b868f23a9002e005939300bd049e02f83752726002a02fc05f242e049a096ce63219a3652093c05f26d2002a078c8bf129247d449c405f81e21dec02f40f180be03c4093800b0c3e0ed460b82f706ea3ef457a86592525049e02f860501e303c478d805e81fb4ffc5bb40f181e2051c02f810301f90416926864081fb03f402f861f01e21a6433a857309c21dd42a293bf020a16245c8818f22960cc411782bf098104162708573020a16448a54105820a30a47d392df091504169df85450cea1a643ba84e10ae6187c08283f322d2258c0e18720820b122c6a240fd8a9603c402f84e101fa017c09381050a2e1bba093c4e10ae6187c3d286070ef90486877896b21d103c61ba92c100be03c4081cc130b1a1e5a078c0f106fe152a07fc2e504d903c634c805f103a0c9c27080f101fb16240c781d7254d03c627980ed8c3e122c67c40cd8f8a149204ac0190119017e02f80cd05f250bc04a8b4f01d9025604a92f3019b017c06680ed242e017c06680ed0cc602541da8c17044208648be87a307420bdc33a80f081eb19743d640f19522152c366838117e1033602f814726d2025406683a10f46487c2a540cd8cea02541da8f7300be03d4066822f01e2040c2a5880b0b1a4e72078c575076a0cbc99c865f14b1033602f80950aea1a641da8675066a0cb407f865f05f6094c52c8de50d6207449dc82bd04d1025602f814900be03340769217025a1a6c02f80cd01da0bdc33a809501e203f40908e87024e347c9de412785ee19d461b8b411665048633a80ed05ee3adc27b917d0d5e51242f981df198903f633a80ed05ee3adc27b869b235a32d4357822104623a1c9878fd281e3017c06680ed0d2204b434d82f70cea048402f832301d90256066812d00be03b433180f106ee025407e81af1522049c07482290432088492d81b510fd08a6078812701fa017c06680ed025a06bc331837705ee19d460b86af0452092c57b824906c6077ca2484fe8493456435780950cba35bc236873505fa18bc61e84d717ea0ca45cc422980be03340768c17025a03c44d3865d215e1abc2f9412780be03340768663025a03c407e81af15220ddc04a91ad196a1abc10c822124b62cec0da84fd024e3f4a0dac46d0e6a0bf44d587dd0fb20c745fb41af86ee1a6c17b8675046245f466380e905960a2c61040fd825a017c06680ed05ee03f4663822881e303c42a5414597462ed421e8b5081e304b402f80cd01da05140788249035e0954317863f1b5611b40da42fd971a273c5188bcb17d204445b6807d087a3c1a124c12d1b56017c06680ed01e211b460b942d036b135c5fa8b9906522fc20d7c56b09e218ca078c10501e204b402f80cd01da08c48be935f083e0b2a0a2c12d0ad613c402f80cd01da32d428d8231028904b602f80cd01da485c02f80cd01da198c17e948b066606bc17b81b5025a4ef40748c1704961cf20dac0cd066609242148a9100be03b4331829105fa394424481b485fb017c06680ed242e017c06680ed0cc632d412482fd0667017c06680ed035e1a4417b823122fa0cc44d386a304960ccc07483fc8667017c06680ed035e1a44124823105ee0cc48be86a30cea3b048ab432385ee46b465a86a30d5e0884118822f09e9092629b81af80be03340769217035e034c066805f01da198c124833304620c8a199c24900be03340768663035e034c1c5832397e20ccc5de83231afe2d821c5c05f019a03b460b86ad049206bc627915684930334124823117e2017c076866304320ccc1c0c9ab0fba1f64191cbf717ce2e64239831da5423272124c0cd00be03b433181af01e20414a038333063a305c191942d08a6135c124433397e22e642068b76849345641248bf517ee2f9c5cc847306533b245bb424984922db2191c1af0a26017c06680ed05ee198c949865b283e49c4580431d835e03c4082940701fa32420d7c05f019a03b490b805f019a03b43318cb5046206bc17ed25b08522a4424381b597ee2f9c5cc8473254242fa0d7c05f019a03b465a91ad167608bc110912f2372114c3178bf502b72fdc5f392ff1731033602f80cd028f056ca1740cd819a1a240a3859309ee272435d415d8b320e2c609414782ba03340a3805f035e2dac34486990cea14fc9cf8c37045e00f49e441af96d603349b4814702ba03543fa84290b1a1a2452c91a31126024c4ce415d8a6e03320a3c6890d32017c33a82311342455c30e90ad0096458c3348c43184103369b480cd02ba03e402f814702ba033407e80f900be0bf45b580d501a606bc2c48569229619340f086bd02d218d476241af8fea06bc4cd8d7f0a1a1ef43db87e324d2142c85181b485fb08c430e93f485971ab430c85dc8517197432f865b065a1ab435785dd1ade4ccc9f841b5965a27545ef8edf15d9057602f815d196a033417b868b079604a49f0415da6d20572088c11117d9057602f80cd02ba06d411480d50fea10a48d585890ad22e441988219044208bc92d84fd0abe11b439a824911a61f743f292690f52142c24b84d703f2063a124cbed164e28c45e58be904fa10f485e422989e215ac0a28cca836b08c466383350cd619a417e86ad0d5e17749848fd282bb)))) (q (q (ReplayFast.packedGroup 6 0x4e4404040d18cce19a4068491d8a2e503248dc91b123a3ff4806491d88b211747fd491ba00a40042318ff682ab0cdc08b8453026a40140ec815528a641747d881431d1d2446310924e843f4504310932f1ff1083e107800b1536083c12b837d0016087c54a800b12221824547491180164f02486c5b104a5083e12b820f215a16f45b58252843f5024129420f8016083c90b821e841f096c360890d04a6244434c866f0a7a19fc2a1820f0a0207849e345978b2e1402486c25b04be24444868ee29223002c10fc21f151924362a187030b3e143406a48d780162a6a285c50b1859200e21a88d704ba098c87890772126200c87d48d79ce6179473848d3821e52da108c211249523263ab87b91191161e2c3800b14ad161e2c3887f821e0db455745878b0e280c43f8b5719c2161c5018b5f0d3221fc5ab885f8ce21c4a2c3c87f16ae187442f8b5916b616d45af867106162d748d086290a8615245a3890d01ba224c57d93e50216161c3fb87590f76232618a864b16dd161e4d2829710be2d642da8ecd0b0e2ce2449c27d2506492a43fc5c501aa2d7a42fcb5f0c5a2d745af84bb01a9213605d811a903b397403143338cb619a4199942a865b0cb44f44305860a0eaa3fec4851a9a4c1a3f5cf2f1cfa344488947e780ae01d426586c68fc307540e880c328a91e9629b92248f4739ac737854f1c591e5e087932a8ef7043ca21476983ee31ba373c6e708b2119c71f4207840e002c11c474d82fa333a39ec21b0e791d261e68082879f2324226438d84360bb413e8d29270e1f743f392690e9a0f3c1c6473383c63c5234bc7330a3e1a5a39ec00b14891cd600583848b3b079c78a42c191b209f44824045808a354496982c10b391c86261848f0ded1bbe90391ef0a3e134496292648413140410446ed83b6077477146e7a0a2118471e46cd8d3a1a641e6808308da0fb414587488d9711a422e8e768d3f2344465847311ad1a465948b1d15b227fc21e840f0c12446a331c0d51231193600b94208c673dac72181391f990c366fa830d08be1bd2303c67516791816716902708be408a2f9cf1d1bf2117c79043658be2041c9e583648bd3527446c44ff8cba13fa2eec01d002e08e22e8d08b09a242422e1cf931f1a115c7c7410f8016043a2ccc9b9028a2d141188f06884b2d447ab89b8863b22dc48e891b153a237a186cc25203230946b48f5a844b0894841426ba796008c3c6885504d50896746845f08ca4462087c30d021e08b4112831d19c10b2e9a2840b059509ae181826a861b0dac0878599084a2dac0878599242e039c29b8f1b0a7e0c322cccb6b021e166490b80e70a963d1454d8bd701ce2ef41ee8a3b16ee13945cc89dd08162e5a186cdb5061a4524085918d0b0d16662a18b6b275d043e90b810f16d62fc202fc05f1455164e2d092a68b1f29ac5878b93142a2e541768d708b0f01f43fe4425a48e4d04026824f1df64f2ca029174883b107421293ca8a6b4fc425e452589c218aa1c7c38f11b1108e3479292810f18841db854503f6022c270808708463e9a291c62925922a7a28dc9d901be2ee2289cbb501be27521c7c38f12090bee17d884c8a1f28cc909450b800235e414f8f7e89e717c4279410fa42e043a27fc66b252513f62078a6289f7254c1b98a94821f2dac087800b273513de20784f6861b2e2c4f3410f96d6043c27f82e70c423c3a10fc95f14bd043e087836b049e217c0f289f0821f2dac29f854916ee1514087850b0a92002c2078bf515362f5c27d85ad061a4d82094c5c51522103c51e89a8821f143c2a48545001617141b5868f049e2ac431082e7084213f410f822b08522a4414a812903f226141af92310cae0784389808f021e3fe44ce823e8a1f2dac27f450d8d8210a460a44ff8a92002c54d836b0a8a13fc2a4850b1476086c29f84fa8a1715245de44ff8a92002c29f84fd153617145488bbd17ee2f5c51d821b1a521f943df918716ed13f6127812903f20d7c0f4897e89f72ddc5eb8bf50c12174227bc43d0cf2461480887bd0afa1fac27b86b6897f1cec91284be86ff17145bc841106fd03f607e8bf489f3012411c40098d16002227bc6291c4d09ae27d8992843f092c10f826a89eb103c6df44c1825242e223ec3b127fa44a223bc65727f9100e3ab87690805107e05b80af1cd903ce32c9256810f03cc0434403a49629a437c43fd8a6a152a1d9d10b0bda4272171c2e30d810eb62358af2874327dc291438b82fe0ee21c0c4110a190dfe2068b4c86ef247c496840b12210d769aa858e86a315bc27c42798d321a741e6824f0c5e1e7c12e82550dce0fac330869f0bb20d74376865906a21c341dd827905ce04442e492fb03b61b2c0f4873309aa0b6c19b81e108ee079434b86f3027e401c053847d25321c021bac4f316910d8e809810a82f70b840bd420d806a083219ac19d0bd1013e28d804f1da90cce12d8368866311cc3e1432f9b5a4872196c97900fa29b2194c5051e150c9e09c8fca864733841dc40ef8cce03bca3e431d8c3a19c49c7866121590bf606f938b141d0bee2f8935e85974cec98d42bf97fe2f92145cad9072610f459442498ad21582118cb7d00fa2872117cbcb17b22fb46ce8b8c845314041074221961e11cc59141b5928a11cc49240f9971a2f642398bec81d303a407c8022835f) (q (ReplayFast.packedGroup 6 0x4d403f81c9992a079c8488f7b030a422401b901f033e07b4696924900da002c77e81cb0036029c48f908d212641a40f390890b92072409984ff0135072601b851d0a62422c2e883e508b22cac3a28416830b0104a01826326c901fe09a800f2866392a007c1ed026a01640a18cfd1ef6030403f800f0a62306c2118452801f01fc02c81ed0e9a42440a18f7b19fa030405681352116072480f800f00ca140c28b92a72112378401683e50016041c2f880431dfa068448f8789211a123424140658016042a007c00b03ca50dc0ce80c1015a016448e90891bc2003c099833721560d8443c86850a96422c1f2802d033a0794843901f0ba24244056805103da140c28a80651dfa0744109891f0f120edc0c2908d091a3732032c503033a0794843908b015a014411d8185005a079405682690daa0192134d0870f0a104c2468d3f07aa421211dd08b005a02b411d400f80b237848449087203e174484580511a6234cc28e85290a66084c77e800f1aa6003211dcc731655072602c81ed03be33f203fc05903da1d3484881431ef633f406080ad026a19ac32f81c91dfa009c134833706b20bfc18082f7210e247484482f900fe422c2e8823b03be407a11dc0ad034205dc843909100a208ec14a8185a10235f40c2407f818234c469981df203e068448f908d07f23abc834829500fe420217cc0c1123a422401380591bc214c439d844d03be42342f8901f033a247a134c1c91dfa01640f6874d02863dec67e80c1015a04d40f281df23e6306c80f851d211617440d0823b1bc2012c28b800b021908ee80f9087042642240258517021a0c9417c906900fe3f7c840421387ca11043ca86dd1e190726334865f00b207b43a681431ef633f406080ad00a204d46988d33008607940ef901f047647cc60d81c9011e1d3c8d28caf0a2e14e46f088b483931744845851d00e2421c0218d311a6606740e481c7001e084c01183e304d2110491d86c705a60b848428c3f212909a66988d331f7e37843899298801f422c03890811afa30bca64925f0022003c91d87430ff2110414b8fbf2532378211dc1df203e01c40f2908700864244060833705fe0c0417b93cb0262041c08683e3033a0d4428b8269210235f41c48185162e153c84683f9211617446f086ce830b0e24038823b030909a614682ad056209a24a8d08520720f54843488d834a2ff49a947cf88ba424a3e5c15f1fb11e7e23390928e9b079c67e46d1991a322c358463d911a0d1a1abc27506ad148e340868d0a95144e3a2890b1346036452a43bd82720afa17dc135057d053e57883bd166104a627380df1579021e04382fb13aa002c54981291342144a094cbf500162a4c0948b2d0a462ed429b814f17a22f7c274863d04324e0c5f490ad16d616ac5768127157918f65fa800b0a462ed454989c906361d74368853717a20bec4ea89c90a8a25440f7814b022e2692291c00b152628d417d89d51392148c18d875b0eba07343df863d07be07bc94782a712a22e4c03b853f1f4e34745e8463d85f627544e4831b0eba1c8c8a88b930c3e15cc27089e48a472fd40058a93139208649c18be916d64cfc576840514110bee0948b2d07621a742ba8dc317d20bec32b8f5285f72fd4094937f165904a60438bf500162a4c4e4812917d24e0c1a3875524d228d417d8bf304fa148c4cd42fb80162a4c4e4812917d24e0c1a3875524d228d4576923917e504a65fa8a3500162a4c4e48b6b15da2fcc13e92390ed61db43ac87ef068e086485685ab0cb6185c3148d2a810f2fd409483af010e0eec31082fb0ae6164407986ba85f70bec5768bf300162a4c094869d0c420ebc6748bb5010e0eec4e48b930b221aec32f864f074a1c4c6f9817713aa2f7c99a87cb141d0bee04383bb295d04a60438b2d077a2bb45b58bf4810f188417d8bb5010e269c1738b2d0c7a13845b9800b17262a4c3cf840b13e227542ba8713239a2fa421489931ae607ec1ef8cee810f1d3404383c917e9021e31091b505f62ed459687cf033a15d43898fbd239a0b9c5498be9132607ec0438129085233bc1ef8d7293270b9c5da89c9292a492c3aa9269153e09d44888deb04324acc4ce47cf85f62ed44ea899313e22cb217dc621139219cc2b88559165a002c54982fb236a1c4c50189d485f7002c54986210ce615c42ac8b2d05ce18f42708b930f3e1c4c67489d502fe2f443e78bdf0b3e151417d84988f9f05f427486f90ede1f3c8a38bf28e9b18844f489d513fa2ed433985710ab22cb45198a932746448c3a68bde94672cb44ea89c91407280c3aa89a12495280e93486f902ee05f45ef84f126962fd24fecb7313d227544e4850300162a4c06f89f1165a27f46c18c7d02d6042a4fec3af0d3a037c31089c91be61dd45ef8b9309ce102c17e941915da1edc8e7919926ae2fca4f8c0df139250a43aa875d24d21efc37c817702fa2f7c8df8ced17a11d3642a874c93d30edc2ba8ceb16e63dd433982e7147a10a43fa8d9e9393043c00594429357500435849a797ea0f2496149a596d62bb24d0c0d90a8a25424cec75b0eba1f8c3df8ccd0b9d266e51a827d15264e0c3a590db068d264e0058a92930b002c52f497da26a120c90a802100363d624b5c10f294d257e4c580df159d25260878a7f06da2b5a49cc55d0905247e1f3849313b6) (ReplayFast.packedGroup 6 0x167c84881bd1dfa0aa601d80910e26318a109c1a1211600b47bd800f00b202b410986d30db21cb413b819d034a3bf4a1c87670aba378484886ef0189084e01691bd1ef5068684581ed005a3dec007901f017a067c0d08e4b005202b4154872b0e5249d48fc80630306084c6f042a983da422c0d08e4b015a00b47bd901f033e09de00781f28343407c016859f2122168c0d08efd007649740474235805a3dec24684a3114a3bf2109c54d22a5071e05d851f0b0649920dec1bd0383169c81c41bd805a3dec00780a7034a07cc39592190363077c05f41a1805a3dec017806f09a2015c00780bd0346169c81c80a718062c348f08729052e47e40c181810a9a0e1c13b84830f424202084c51f018b077c7ec40bf9fb202ec932409d8a3e1f2a022d2250089012e24684910856011c77e4045a11e00b47bd800f211201147258acd01621b64396804b098e42442d081e3207225ec80f404b801e423c7258acd0dba1ed423286f709be123424a9085013a3bf2022d089211e00b47bd800f0e761134846801b0986123c8b29039016a2c9477e8287033a1cba021cacd131e1c82016c0451a6234cc0168043017e4224025851707e207044099423018a15cc31184bf089e16e496640bf8f26392c0218efd004e029400780bf211e169c2d1859f20724244084908d099a0f9c24981a1203e06f40d8879c837b030c84680451a6234cc23c847b0a9a066c0f0908707aa421431a8ddf073a2fea0d8d27517c906860d0891e821300b4022873b0a7e14dc03240bf805a1e4c72580bf098e130c848948f2119010e02287931c96003c6988d33237621b4313810920d200ac021908f0b4e167c251927b2072424484682bb056a02b42668075210a42041678cac808701144368573237600b426b80430a6e145c52e404389ae01144368573237600b43c98e4b0086422414280bf098e523c84840438212010c01683f123ee4552084c04510da15cc8dd8d311a660d12016c7931c96422c016908f1f7e131405880bf2112145c084848d09b20d843d84109817e42240588045001e323ca118efd07e63c5c84686dd09220aa2016d08b0f26392c2cf9091005a422408481570a7e0be47ec4109808a1d9c77e85170096167c84885a72072168c007943b1436042424f901f28fe42340d0854f117900b62d390390b3e42443c98e4b015a1744845800f08b600b403186d323de1bbc5958fd90a3a055c8f98b6b123102fe022800f06b22b344c786f6808b011484480bf1dfa06f481c819d001e1e4c72580ad0601011605f8efd037a40e40e38043033a06c425684230426003c6988d33015a07cc395872d24ea01148348abf210a0b1c93d4045a53212b46988d3305720ac40229085210217447e841b18362084e11a8e4a836302fc77e81bd2072003c0ce908f016a07cc3959275038e34c469981b128ee41a4407938e8363016405f8efd037a106205fc19d0426422420b8e4b036240e405f8419014a003c4ca8f16817f02fc80f81b7042642242ba8d311a66145c93d84ab1b8610a2211c575244a14f46758ea0817f06c481c84171c96009c0528213211201dc2ba819d001e05dc60181d10e561ca41da92752432495478b8081091a106400785170b3e3424a11909102ae0fc47ec908b017e499220ccf1525963efa0d8c417042642240ce81b1203e09a42d38e4b211e424c013800f08d2105478b848d09221b4c846815328e251ca20bc213046a4222109c417014a084a20bc793033a003c7258c0f211e169c81c830183e60c0439544159e2e0294605441383ba40e2033ce4b001e019a08ed1ef240e1104008811c871302d400788150f610d86725800f10290d66246849510da3bf21a8c1e3203d0c963c889d6860349d4937909285ff18748cf8dd125f50be6849851f08c2161a11ac169030907060058dd2837f24f449b4013853e0afa007c00f2072004c063c5a7211d02760d7826e8027004c09a9249013a422c007903903b23f640ee90910a3e031c00984d7026a34cc7258fbf02723dec76192090936042c29b8586818f004c0079039037a3dec06381352492004a04ec013026a4924009800f207206fc7bd9209052e392c04e9089005a02c402881dd2122424c26381d703b6407c843807103824214169922883830ab46be860c837f003c81c80c7818e392a04ec013001e40e404e8f7b018f04e4134409d87e204d40de92090a2e429411a810a8027003c81c81351a6234cc009908905f23f640ed83251c9604e47bd804b0a2e02741f89225214a45cc22785270b721f5c9d8891c813b3bf4007903903ae407c0ee909121160c9426b8fbf05f23f6428f8301211a004c8448e4b02723dec28b804b03b6421c04e8053015601bc09a8d311a66424c17f80c7037e070461f40c782123944063809a864b003c81c80130e6e4222180c491156d0bfe84a90f102f50be600781d9207108ee060891c813b004c844800f20721cdc138403d81564ab40404013802600ce231909280273bf40098e4b092a02ac00790390476136c04e40139dfa4a8c01f803d20d23dec84985c9092a00cc17c87310f0e1054009841885f3003c81c86e3144a068c17bc1d7203d09a60ec8fd8843b1c240a840138026037410e423b898e01fe0ee9090801f003c7ec813700fe3dea109c7931c95003e0ef800f1c96))) (q (ReplayFast.packedGroup 6 0x489484540e38236407c0ef803d005a3dec0078fd90302392c01480ad00c61b4c90386ef01c5060608d901f000e423417282131dfa1d9c25681bb037208d42c3853b0a8233ac214411b807a001c846802d1ef6003c05e854f19423bbc725871505ca48640af8fd901ef4994071d3532116147491240e1805a3dec0ce81a50ece3bf2022c493154500f6848803d2116011405587cf211d02ae2cf9090808b003c0168f7b212201147258029015a018c3698153240e001c846803d2116132c02b807501563f6405d811b0f32078c0f4901f210e0f0c0c040ab83ce4242022c02d1ef601140cf8350808b167c0178efd211e02d40558045007a422c0f68351030a057c020802d02ee038464780910e7203dca0591830c325222070c02d1ef63f6405d8007211a132c02b84b301c607a48438951185e038484040e3891a05dc8478059000e42341f484cb00ae01d40168245039e0ec40d0909501c6134c16d8291210106860168f7b1fb202ec6988d3303d2421c1af8c2f0726420435980d5051a0abca3583390b2d038e003908d07d2015c03a909510061324842402f805a3dec0d2802e81574224003908d007a422c265802d1ef6003c2cf908f016a123c02184d91c961ebc3d992550e5a229477e8095a5c20a1a022c03d2116001c846802d1ef61474296943d05f23f6201ec59f0a560112003c095000e3bf401e9039005a3dec0d2802f0362068204ac03d2072001c77e802d1ef6029c007873b0a3a14c44468fd8800f038c251908f04d212a425380072112003c6988d330482067404a80ab0da62b3472593a912c5025604a82b884d30254a47908a848300f481c80b5001e0d640f94095807a40e407184a3211e1234003908904d2407c0388361071209040f490871afa0b4c84282ad012a0a3a1c4c02d007a40e4134901f00e2090407184a3211e129c2468007211222840e783b106c207a484382911af90d8622b84c500ae02d48f5426983c6090607184a3211e001c8448457098a00f481c80b5091a00b47bd800f21220d640f984d9033e1ec480f923b02120902071c269211e00f481c8007211200b47bd836101c61474295852d21163f64262845716560be68b8935281c70ae40718e4b2772318c1b0803d005a078c39c856f090d038e134908f098a001c84483e500ae0be41b0857d007a40e405a802d1ef600dc236800f159a31ac36991ef02a6090433c81e3203e01c405e819f01c6060c0c086bf227e13a417685b7232d0d8601e903904d2423c05a80072112003c848835903e606746318e4b08ca0e243f943598e4e02ac15c872701560be4007800721121cac93a8acd1c9648ec848803d207200b41208109013a1bbc0e4c1c91fb10be6003908908ae0ae639d908a84d300f481c8007211200b47bd800f1a6206841fc8ea522f61cec6738ccb248e486c29f8df306ba002c0dc909a807b169c0039089001e423c01e8e4b00a202c456686d302a60ae4134908b07f2424c0ec8fd903ba075c0ed9091203e356484384c717120f0c0c3854d091509a613482b9001e001c844803d1c962b343699207059f499403f42b9805a3dec05d8268807b00f48e58efc81571474003908923de481c120811d211500f60168f7b03ae407c0d185a7005d0046932851f0e0e1e545954007805a3dec007803d1dfa001c39d908b0022423c01780ab034a40e439b8e4b1f7e207436981d91fb21bbc03f4011807a3bf4003873b002100f62529308805f423c055802d1ef600bc15c82cf0a3a0be4845803d21121cdc0c280072072057c8468fd909224d4c63f8080807b131401e42f9815600b47bd802f001e14c47ec811d01761bfc92a8a2d144a02040729089091a140c02089f8859f423c055802d1ef600bc167908b0e76423424884c3010249f437442cfa11e00b47bd802f098a0b3c844803d892a115c01e42cfa11e13140168f7b005e0b3c84684910f9e00f2167c2b90082423c3e783f3211e13140168f7b005e00f42468b8f08590ae6847802d1ef600bc0078e4b181e42241678f17082a1b4c36e848d09221ed484680070e76422c17c909103c646e480f854d05710be600787f30dde09a481c42cfa11e392c2349092823b00b47bd800f0a3a14c49f68fd8800f0b3c003908f0023127c0d081c0800f001c725811d0a760612003c0ab05f2422c0168f7b005e1474007800700c61c5c36a92550022407c0d191b70102153424691b8802314741f9908b05f202ac007802d1ef600bc03186dd0f6a131436991ef08820044062800f000e45bc262947524ca407c84887d31271047666e8efd05f20fcc84584c50a3a0104036842b091a00b47bd800f0e6e057c81c8fd9114a047436f42f987e6135c28e802d1ef63efc0208ead0e6e061429d842b1dfa40e40af848d114a3f64371921926a50b3ea4782cf25fa1cec28e848d094a3bf417c83018a623f6217cc02d1ef6003c9f686ff03ae49544529038859f0fcc6a5873a857300b47bd81a3017a1b4c0a9818284273f64109802d1ef6003c11a90890563124c59242358a3a3f64912908b0b3e50d2109c02d1ef6029c007888c836300b47bd84a3046a3bf437186e524321cb4109901f0362077c39d8fd90a3a4d4a109c00f180506c60f181b0837b4d4c7ec41b1a11600b47bd800f036242420d0d08b1a6234cc0d082131c96) (q (ReplayFast.packedGroup 6 0x234031848d0126018c005836b0a86467c085807d07fe000205ac2eb153a4024205887e8163463494640ab9ea217ac7a1409d86d602348cf800b06e2043c1b98a468133147c4674095a49250cc0e54063811a0dac38686590cba018c2cf85a70d02150c29e919f0aea043c04e80ab076a0edc1d880950c6a307404c8249016a02f49e492492866514c05840bd80320074086925c816b06bc0e591f303d502661b5808d00c61c3434080ab076a02541db8635183a0ec4356810f233e14f42a18659013a114c32d865d0b4e077c0db81b90f5a02c470d88f9013217145c790ad22c60a4c94d84fb016a33543f540b587ea3fd491083b315d502662148307013102c604a863508a60dac046919f021e34b403682e504ba4cfc00c801b01320a34244869106d637f405880b51caa1a7c87f40b5821e0dac9aa84591fe223ca058d07b1e5a44148879221142642ea04ac10f06d60254036801904a64d92055c57506d6023403185a70e1a03cc34080b103aa1e4c05540b1a49202ae31b8094813b169c2ba83cd03160ec41924095821e0dac762408d80161e5a033d2490fc1018e1b5919f021e018c1e6836b0e1a197c23e406386d61c3432f931706d6018c38685430a4614f4229810f012a467c03388f9011a002c478409583b21672033c36b233e14f42a1870d0a46114c03181f700cd023640b86cb2212118473c406786d6043c78a8e1b028215f40698ad916522c741c984e5235e491460a4063a866043c1b5919f011a0f34172836b0a7a043ca29870d0a86148c229865b233e025435683b50bae026403180668133043c4784063821e246c113813b165227fc3048062812b49243b4408da49215d403fc3b103a5019e1e688f9044d018e0878f511f763ec422b8fa910221cdc1d88f6f079a04fc47c8f9e809716e42eb92251531011633f84bb11ce238497888e5183a1f0c2a888de808719fc27b4033938210f44d4402f8042006c11c40158d023b3c8a7870d153201344fc40119d0635ac91c400fa88a4d62003c02f1c9600cc844879f000e00b47bd802f1c9600a400a811d22de1b640334007801e423c0088007015500460199089005e1e7c7254007805a3dec0178e4b0052019c003908d008600cc84483e7002240e4369877f13b60bda021c00f211e0054226801b00664224003908d1a6234cc2468493017a3bf2007c007211a00cc844802f1c96003c0214033802a0fc42378032807b05fc2bf4033802240e40639093005e392c00a84690b0e0c04007802f1c96424c234802d1ef600a40588d3500c500be017908f002240e4003800f02de1cdc9249089151612e40198908802b004481c81d92116004481c8fd9002a147c03f4015802a001c846908b008a1bfc3cd8e07007a42442a7901f0022075c81c40459fb200b47bd800f27d900f60088412802b3f6400a908f005f00440e04015891a001c8468011207212442478efd2112011c6479287033a407c0168f7b0176004481c8007211a005437f91f90306153c03f4015805a3dec05d908b002240e400782ce802300b47bd800f007a0044847802f016a3bf400a9089008a1234647819d03e61cac90c804b2116025405f404b8022423c0178efd002a4224022848d191e011c04883b7000e423469983f1009610b42bc857e808b005484480451fb202341a98095802200bc77e908b012a4abc7df4095800e42341f492752476004484780b5005a3dec0079279013a4f7c725408d8022423c05a8007211a1ec48b34045805a3dec05d8015211200f4008908f016a001c84684cd001e13743d8921901ed0056008802f1dfa00f48478007211a1334007848f0086392c0198405016a13643d9872d012900460709089000e42340168f7b001e00441588efc8023011404c80e1007a001c846802d1ef6005484580110fce031490c81091bc100560228099000e4234070908907ce00b47bd8037007a133403a800f1a6234cc046851d0a6204747ec916f00a602ec378801524e602b484280e31c95031604c802d1ef603848448037000e423400780110fce48ec93a8063287a0274725408d889a0fec00d801f096202f425786b1037231dc2ac808c817b12c40478d51271d01160228007211a038484483e7007a00b47bd901f0a9e3bbc38d811913b61234249840b1dfa3284725924918c637549dc4045805a3dec0709089006e00f4003908d001e011480f80bd033e153c08d80e4808b03848448007211a00b47bd800f1a6234cc1588efd008a02b40598e4b210a00ec163815324f5011606285a3013200b47bd80e1211200dc003908d007a133403a800f1a6202ec4f580450e7e067477e851d0a3e422c226801f00360fec63b808f11d60232084d2af021206f2008c0e12112001c846803d099a00b47bd800f014e02b477e8e4b255e3f6484980bb08b200420a9c2e70372258a08dc6fb1ddd026604c901f03c2421c16982e10236421204cc03d0132001c846802d1ef6067c2a78eef02a61c9c13b409d807a00b4084851f013a072208dc6352129038e0fe826320d2080484082ad051d03860718fd9005a3dec01e811b26a6486439580e1001e060404c81f2830300f40718fd9023600b47bd80bb000e42342668075001e1cfc93980a7210a3bf417392988237147428f811a81c7038ca5e8e4b212611841a9908a8237) (ReplayFast.packedGroup 6 0x24bc01680e307ba0f4c827402d8e8e02d2007c00b0a8a012c30e80330cb6175c07b842b07e24ccc6f68549007e04240f281751972039c9c986b504a6021c80a80e3001e00b2071ceb1202e11cc3e180a386da2bc2019c61d0066175c025854523064ccc2ec80a301c603a493b860681d314fc30e80330bae176405180e304ae4674025854501ee10ac1f88ded1982152401f810501d204741f5871110aa016c37585eb17bd047630e86710cda0d2c282839524c63012071c0a306d6187401985d7009615148c19333080a37b42ec8cc10a92041433880830d7619b430380e705d2038a051c61d0066175c025854501ee10ac6f685d90a9200fc005822d01d2024c08e808304f2028a08ec671020a14fc025861d0a8a3304019803f0212175c8c1800b0bb2152407b842b01d24af40ba931103be08b40498405043219b4174804b021227740ab8b2f201225aa074c1050c3a19c49f280e715fe1a64a2e40338a9200fc082804b0cc216e407480330aea290c8e680e701221adc31a811d15fe3b1208ec16b140900ce2a2804b0c3a03a49fa86610ce216f42dd8cc1007e042408e803303be008c0ba8261180a0494091411d8cc2012c33886690a8a03a461085b90a7e3a8c3bc85ab02d6034c2a2804b0c3a4fd410c853f0a9200fc0438cd3023a0c2c0938c1509ae04ec5d48bb916fa05144b5847321d504ee18585090f7a1edc3e087a7136e1d7c18d810f1d62405c9e28af0824f234c96d8b50823b15140258549010e18749fa89850a8a14fc2a4803f009618743388c150b461ac419587c3150e29ac53b8a7f08e6102c21e911480671514025861d01d24fd433086710cd230842dc853f1d461de42de85bb0b5633042a4803f0212008c36b8087024e04744c290211eae10944ec89c7135a00cc239840b2229047608e8b5116ca26a40948ab8823b40847ab8425135a262c4e0840b26c503a696c85bb0a8a152402581092846011c07480e714b2072a074c5490b72012c02680470b761514a1185bd007e0424074817503be4f240878b6b165e2772074c04b008e16ec2a29423080a005c2dc853f1d4616f433485ab0c3a152401f810502120dac08e85a90c721abc31480e906f604fc670828f125e055c2cc819b088e0c34582411d8a9216e4025804d010e14fc01f810506f616e475187790b7a0472091c00b06450476129826d0c6a1adc0ad40f7a7f21762074c01b003208dc0748da30bb102d659080f6807f012c30e8671023a00fc2ec933f0cc219a432d80410a8a308201fc11d0096042430e821904c6096401f84870c76190431484d704ca002c1168549277204eca0d853f0a8a057c091810f02a6055c05a8b8316fa332456240b599a6043c0c1818115c202d45d44183821e2ee405a8af0830311cc144914719b61f342d587a70bae10149b641578f86297c5438a6b13ce29dc53f84730595054e357861d0c82135c0258cd302a627644e389b9135a26a499e89c082a7012c08781050212187433893e501ce49745028eb1202e529c0bb865b0bae101428392c70f6e11cc93483d30f861be45984123820a042430e9163051e002c0258487000e055c0ce80e702a64e4c04384530bd6048c82290c307aa43620abcf0902ae060481e8f01034a3e020c0c2d7040606047888ee11e463c7c76380b3099a4d1c28f88010bc23d720c0c231030201f414d8a6b01be3e1a0c0ca07142a48dc4f3415793b2271c4d6896708e63c7c859829b2189054e85a90c91e4a377469782d70ea104fe4ec89c112ee271c4d68391131504ee30e82630c82099412c811d009619c42d1815f24f648c44d5411d9a5a0b9499f411b93ba28ec03e8b98820b041430e859f0096150c00a8e2a820b167c2cd804b0b2218748b1864105ce0a3c005867101ce4bec0f181e92682491c4d5825525960ee436183aa80970424270804b0ae6505a025c4e10c3a041429e880705fe012c317410581ce041208cc95f1489041608284e10c3a4d0497d41058212138430e810516e24eaa082c4e10c3a0412084c1f70b4a18742d386410212098408d82630de6370c11982431d6a002c2d08119077207e40eb81db03b23b4c1d583050bae19ac32f903f07e20ff208dc1f900c504662d3861d023219044039263233e2c0a08cc1090c3a196c38685a716f504262d38109100d04362f98605034648d2084d3410c5e16440ed86bb0cb642b207bc9a9160a297c9428b6481cb2494a3288c481c7277454d8e8b1779026e0ee81d70135038687891c2818f055c11d40bf8c3e1df205ec0bd0ada02fc063819710a24c2a063c56d03d2065c2b140c58e7a2b9a05fc56d0c3e1a6c063858b033102f630f856d017a031405f40c78cea47b2062c69b073a15743588675033102fe30f80bd090215b42c5869b0ace066432a91ec817b15b405e861f017e36a440440bf8ada195498540bd817a0ebc30f856d0d361ac41d78476817b02f42b6869b075e187c977855e817b110c0cc409da3e64d743d54063813a018c05e836b118a467c46340bd813a0dac05e808d233e249c046836b0e1a1a048cf8f1a817b023405e848d013a0dac8cf8543017e10a448c8621260214f41b5870d0d02114c8cf866f013a018c08785a313860f3447c830705ce34b410f9364817f0dac386865b291102f604e836b017a23648cf88da817b))))) (q (q (q (ReplayFast.packedGroup 6 0x5ea050cc65014203040ce80b108c2415c7d581a51e69030606084612392342c30840c1a0ae49647ff40a198ca39047498e131d12380471281370093147c4464033805a14f401f81050096042430e86710b8a177c92385d708a6198432d87790e1a002c019927b04c201240608ee304ae0e5c0f29487240a4b4c78480d1033a038c0508e931d12380472d841b1cc102860748d111e26028479c40e988c2119c88a40e3a0c23a5479d946d201503461e483b88183187401685df248e175c32d870d04c23c3a058c10b0a2600046888e128093481430e802d0bbe491c2eb865b0e1a098431d862f245e00b430e85df0bae196c386800b0092485c92382610c7618a42a185ab0432003c031810500963b8c1dd83c903c2034406980b10182237c4658923112623ea060c70d0a7a0304071831b0eba1efc0748893161233b458540e994020d244f68a0d1422039e21e815481c728fc4f08a650022292a058c53d00c602c4060847301c6278c5268a41002229ea071c31b0eba1efc0718a1911262c42071cced2416102c2c340c18a7a1f0c235831b05d61d543b08d9916322f0c1f08ba0816302c423987c312060f8449840b19256243c472840b1df1012630e85df0bae16ec8ba4033805a14f430e85d70016150c0258779248e114c2ef8219001e018c01f81050212190478a8c15035e042c28985871f4624245299143166d00b601f804b0c3a00cc02483a9005a491c2eb8c150b76113a016c04b021204140198f1500920484007800b0b5215c48c686af005a018c202933301c602c45358b8516fa434c74580c10441038e8c687c317c62ee48698e8b166203061748ce1125d02c62398a8717523a2c22382eb16462b8402fcb5517cd0126025800b0c3a00cc31c864101c6003c08481051e2a16a42b8918d021618a40168063007e017c0608b6513522d0c52f80b1080a01245ba40e38c3a4fbc8dc897c81833edc7d984691c2502c630e85df12fa06bc7d14049a31a018c025804901620c543ad87a7093a338411840b185d60bb45678b1316aa2ef2024c049222d017e8c6891712aa24944a288c511da24cc8d3840b00931ef46448e8a8067002c0078063007e041402581090c3a19c43fe80330aea4f940738ceb076e4e4c14880e3016242cc1c78e6b208e017c09e8d091fd2177c2eb80c100921862058cceb076e187405a805f1a12177c2eb80490cce196c2dd80ef0c32152c22792dc80bf386c0ef925d0396062496985de8067002c007804b01d202d4090803301b24ca2019c04b01d20ea4019861d00be15c4213808f021214dc81f844d0016003c031803f0162046c71c8e0923ca1b9a08dc12301d102c602583a90212003c05a800b007e187405883631a12119c23086e7027a3fda058c1090096048400780b50016018c00081ef1ec2038c670811a80bf003c2a58109020a003c074804b016a002c085918d007e1944090861d0ce207bc8c6810b1eda49ec0bf8093016208c402f854f1e0a445a074c61d00961ff4005800f007e03a408e853702164634709411d801e152c01f861d00961ff407481091c82003c0318e6b0066002c2b8903f084e11340478e891c02047422c8e812876384c07181a513b90476092891681d300cc30e804b0ffa002c007810901d20474093903f0a6e113482b846116ed049e085918d1ed10476025800f001600cc30e87fd01d225640a1813d023a04960f789a8823b119c230811d0a9640fc226911528763eaa08ec53702163eac2988f4c81d300cc30e804b0ffa002c007806302124e4c0749047023a245c233846121ca4554875411d828604f47c883631fd103a6005800f01c5028679a80a11dfd00ce019861d00961ff4074811d0016003c1c28ce101263cec5b5811a81d300cc005800f01d200fc09281091c8a048e025800f024602d2092c04b001e02d4019800b007e0414084812501a6050c1909067023a077c090901b01b2329a092c033023a04240928f6f0066002c007804b021621b48f28537248e23d482a84531686116c82e41258096003c05a8033023a048e0f7812193b2271c23989ac823b002c00780e981ce038e5b58384806700fc30e804b0ffa002c0078063021239c482590f5016a397c0a18f971a1200cc06085df0bae03bc68940b5836a2552019c0630be2042c4368f250a6e342422690e90242124c5a1402d8c4a16a2007c0330cb21514025861d0cb6175c99980f7001e05ac1b584050bb208646f6853f0a920424338800b045a498c1bd828f0c761904602862909ae168c94c8cd3016a00b49f280e724ba4e4c0bb80870b1e038c2da80e919b6141c5d440e98f7a1f043d3875f092e11cc1108347150d038e3e1814f24d62cc2016c00b0cbe048c01683ab02ee27644e389ad266e26e205accd302ae2a945d48bb903022df2016c6b513ba055c5528bbc801f1874019865b0bae012c2a291830bb2152401f800f0d16039c00592bd0981003e30e80330cb6176401f800f04aa2ab42fb8ec4801f003c2a2804b0c3a00cc32d85d90bae460c07b842b0a9208b400583f12666197c01f8105021209c40d7802d0d0e18040738635257a16a40ba86af03be24bc10589dc805b1874019865b0bb2012c007853f0a8a175c07b842b0a9208b4005803f26660fc410c8ded0cbe041408486930d7a18d42d48f150d5e) (ReplayFast.packedGroup 6 0x2302016c321149222ea012c67f189900562c493c7113e078400a8ee30a9500562c493c703c21af4318830f0d7619742af8485003635447f0855b0c6a2dac007842901aa169c2a4808715220ee411f82c3043200544c08609263e2a945d84015a20a43441ea9054801f003c2b4861d009600944e5861d25d20052012c4f1198100560258484801f00b400a854300b619c4025800f005a00cc8dc861d004a03dc0779183014201248568219080a14f401f81050212020c06588ab0d0a0de456186510182308405580d105d211840588b63169a0c6452d40d19c2e147c70240cb8c3a00b401290ad0066012c041805b0ce2003c8dc80f701de10ac1f180a10092101429e803f020a04242e2800b1a120304055860b0fda47bc06584611c26385c3f88e04819710d4058860f156a045c64340ab8bd610f40558f5f1c1604f405840c18b0e11847098e0b0bd6032a02dc02d004a42b400a805b0107485c94d405b805a00cc30e802501ee00fc007853d009646e433880ef01d2005405080490b0e118402d81bf127617ac729405b805a00cc30e802501ee0424082803f001e14f402591b90ce203bc074805b002a0284024858708c24ccc06885eb018204dc71b405b81a61a84351808303c2016c0e7800b066a26f2077c0ef03ca020a074c049007e041434b80a10092012c01991b9080a00b4007803f002a03a4230845d087a03444a78943124211c4239851f1c49034601680330c3a009407b801501a6012c215800f007e04243388e1b00161a540688a7281d300b4019861d004a03dc00a80d3009610ac0508049080a003c01f81090ce202c470d800b0d2a144c068d3e5242e5172058c0d11226242c48a85b50bca330c30a40a1809210d430e802501ee012c01991b9080a00b429e800f00c600fc08281090ce20fac00a80a10a8602c4077832101d2475c08e80d1023644e208ec43d08be253c4a1892108e211cc08dc51f201503a6074858681df460c29e813311561a1489240e9864206fc49d9139201610ec0e340b1a3060fac8dc8fb71f2e1a5461080e9064202c2074c34f026502c652481be814f144c539843d12510126025803323720124016853d0c3a009407b803f07d60054229912b001e042482e80a11f623a3c0a181bf0a8610ac05681052266133403a806321de002c8568219080a19c434a8c2105d2029ca2e93e514e625d418e85b508e64d8449540a7866e0d3c1a5834d200a442c85380bb05ba300200ac04b0c3a0052024c61d005a012c02480158a860052024c02d0a7a1874229803f0e22028402480330096150c8c180a7004a42b43388215005a485c30e802501ee012c08281090ce200b401f853d08a61c440508543198201240199183014e1a54336800b0856003c099945d072a0e6c0f540a7807e1c4430e802501ee012c01991b9005a14f40078063021219c445590eb208a39a4099814300523f9c068874724f635440778f1c814300cc007804b00163422024c03f005a14f430e84530e220094856821901ee012c01991b9001e018c08486710a863eac7088f671f1e33048c1842b0016485c0998f4b027a03442348fad0d2a49ec336945d1aa20ba49f2839b0dea4cb418e4025809600cc016853d001e150c8c18025242e04ca012c049006600b42a1804b0ce21984334865b1842011c8c185bb284616e429e8ea30ba616f4007803f020a042430e80a1004a000405380b11c2e381428f80cb0bd63d0470540cb979e2f042398b808163171492940a7800238447d78f671e963ddc266813d01a234dc21f8469033a30ec7d6819b03c249ec7cd839d05b23e0a012c1090096041401f800f005a14f42de85b90066174c751865b0b76150ca1186710cc219a46108025008e0124050800b0b8a02c405380cb01c738fc09b8e228197050c19340a78b8a04240258105007e003c016853d0b7a16e401985d30a863a8c2dd94230ce21984334865b18420094023800b0092028405880a70286118468880ca814f012426585c50212012c082803f001e00b429e85bd0b7200cc2e985431d4616eca1186710cc219a432d8c21004a011c00580a10162029c2f580c1026e3d0471b40c19e823872053c02d0cb61c3400580330a86012c33886610cd2308402385b90b7a003c01f81090c3a29cc2ba93e5081206241498a5903c218bc31d825b06662ca47268e571c7637ec0538454816306fc06880b1018210f44a7894308e62482060cdff1c7e39240d28b0d052e0a741478e58816301d406080b108c2038c08d843f033a0cd44ba847501d1046e77b80ef834a4962074c461237a10fc8fd86d31876069490381e11e520f0442640e39d9606944ca91bc81a3243c48a8473121102c606080b101c603449298fca81c7494c82d40d180ea133428f903700c21b4c36d92070f1e213430583371a9e094c81d40b19dda02c477340c19b8a02b40528eed0163147c75f40a1864206fc8eb8a490142419c79f900f016241fa050c0a10a3e3cdc82e907d0163069421f40a19da23f3c7eb81a511010126016853d0cb61c3400580330a86012c33886610cd230840238025230616eca1185b91d4646e4007803f020a04242e28c65016202847db913920c244ac79d83210092402a058c04718ca14f40ef81e50266062476e8ee306aa18bc80a8a731f6a384c7ce8fb900a2)) (q (ReplayFast.packedGroup 6 0x7bc41340b9801620dc41d80b9103d046e2a480ea821b025c07580e900e201d4037889d108a043444884e70f9207bc2a48832821b03ac0748845012e2274038807500de14e444b84e90f9207bc2a28832812f005404b93a310c5025e00a810d10ea0ebc18580eb01d2049404b8f30821b03a40868015108904360758543002a01c4037889102361dbc3918cb10219046e967810d8016218a075c13b01d2210c038806f02361f4439281ab03de20bc2a2888f196203aa074c0e9027203a444d81370f9a1fbc45680e918b2043209dc89b02730054458413781d2046e03880751932046a097c4a30121049e0f181e11dc5048e3a0839281d303a41db81270016048a093c87727d61a740eb829510ee01cc37081e31ac903a603a806f00e603a443b91c7188e357c0eb91c50e6503a600585490a8614f409183b101d2049c42b40e980e201d40748853001e217420792c710b6005443140e9825e019406e884101d221c400a8874825f01bc0398821104a4b3c3b681cd110a04b6007882a824f209c444886f259e1dac3b28e83242e2192092c85510ed048e04b93b2823f047438f87590f76047c06f85090c96139418a80651051047e0218dd910b10476038806f196206b406d80428237155c44784e90a6e2252086c00f114503ae005886081d332a496740b981ba2102056c0371125019609a806280c31a743a4403d81d22a32015c5190c65009e013801f002e007433885d304d5009e013851700c9009e00e801f01d6460c326803d005604d4061812f0172043c19b851d06f63f5480e816502d2047c81a8e4722de02b440690770db2009c8e98ef308d21d9c83a403d8606005c00e810f021a0dec9ca82590de500ae1bd812f003a007c0758135018602e408783370a3a171c0b2816923061bcc246802b1c3e38e4716811f0dfe49547aa803d1bf100ae24680c3025e02e408783370a3a00ac08d909f00c21b4c36a920724aa047c7e28fc11eaa3b1a08dc10f0de600f6259803d23750436338841d0ba61e32084cc7918f61ac207dc0fb17ad041e2f585e3188102a654b84030ec501e6197936a80b7010c1088104809f013c2d382b71321013e0eb85930d5a1a8ca4883af03ae1abc1e8817f00b604242d3862b190a3b742a1808d047e01e405482ab009e006c22681db03b2150c60a81630182097411383c506be433c32e8de4809f150c8b2804f200602c42268c14809f023400e8021020e1134027825b021902a62d081d71dba0a5c16191ff052a0064010916503b21134727812d290e089405482d1188a48a2084c5a70d5a1cdc02d81d7190a3b74315817f03da4894084854306d61ab435183af0d5e0f440bf823f0e6a01e408e811b16d62f9a090c00f17b1047658d8b310442241452780d9023a10f42108086823b145c7d5411b82fa046c08e80b501b20cc4535411d9c6240c422f902e823705f40d494110e3a29ac53f87c3233235da03cc87d01ea2dd452f8b0516862d9406c8078821318ac1d78543011a08fc08485430a2e043411f410987522c145b2808982fa409202dc54300b60aec958405b8d5a1a8ca4881db03b21cd45b5808910da323c0478c63078a006c933824f00b62dda044c6ad0d4652440eb857107a213cc2d385a1254e18ac2458089056a0a140ec93cb03b6145c28883750496449c10b40b78b22468ca0b40a9990602dc0548e02820b241448380f5002a23fc00789010016010c082802511fa240c10d84a0820b150c4824033a42e0f32012c0f5004a14f4467803311aa236c33f854309ee2332019c0252726236a012c0630a86188433785c5061600941db87130aea00cc270808b1142314c0e94033876e171407a935508523624380924904ca4b52012c621061603dc90b82e70ee619042d1853d0b8a10a407a93550cde270c01288f9079a44140828da1006504163808cf508a617d41e740f785ce1b0207ac00f0cc50116022848481e3043c80b40ef821e504a074c10f263d03462e08250819f043c99140cb821e3ac2062c1e3019d030613285fa817b037c273817d160e35d4a5d407b90be338203cc47302fa492c3ad87550eba1fbc8cc92690e46451c2aa8c5f035a191c27584ed04fe0a0403d80790c2a13545114037843616bc176827d068e489c9c3875b0eaa00dc0e687ef24d2221415086170c362a7c05481a309260b842679242810738a409c8fbb08ca3ea202dc5a727b1012e340934c802b16247f085890096005477181e100b500562b48b8701061514005804b031e16244bf805b031a21cc32780148107012c0c780830b1215a497184991a9a332a041c04b0b1225fc04180bd10e64f1a05ec5890ad219742af800b090a02c62f885451971020e07a8082815730c4050cdcf08b636fa041c5890d760784025805b8b1225fc9e3404b8b12075c5a54049818a27ca022c0bd0915010e00788e711de23b402188e90a8618b4022404391ba23b429e854311c6010c470403f8ae623aa016c67d0251009600a800f0852035434c810b0b4e167c7f080250d6e1aec03186310c6a0c3c52c81e516d60ee41c583cf006600b484d8a730c120c84053835d223500ce31a8631055201b469680191a2d00b60169021043e09b2016c10b08523d5c0168033007e18241bf89c5136a26644ad8972807f25c44df899723ce26ca019c0f10c12) (q (ReplayFast.packedGroup 6 0x14c40b88de9197633fc26a8136832f19c43398429093e12b46ed8c61099e34da0c7c0d50cde065c0c79155033334f404341978ce219bc3398c1d0fe9063e3378dc11a72179c043418d81aa19c4339867504de365c60c802f08ce1184227887b21c5062608382e70ce219bc339867506d625ac01e877b04de00bc06a887b0c1213d20aec15d0cde021c0c580d50c1206220c5c6710cde2fc20c4c2051862378c8aa84651b7d057633986a50d4e19c4327866f0caa05748aa80d5284a2a4460f8dbf08d236da0c2cc0d184617b461a410784ba096c06a8107021e30646cb846708c2361c8aa8d8a820f035412a864f0cae1aa4337867304a600842d8844f182a18d4695852f089503d686783cd0e6a360c6c2871281ab003c00580d514c2035408392170a9214f455d80f50b0e4e242a18b52820f003c45a406f976214f40379217176101be00a8ba7173a13a45d880d50a9224b40058a710cde0604565931305d6045c33e811d08a62eb40378175087a041c7ed406f959603544968065175a06045ce8453262610f408b806f1fcd028e08780a2830715cc08f41818cfe1a24343868b03020054669800f03060614043817b001619dc27080d50312103c30485cb05d60eb46f88ad683132b9c5e58bd9007a0bac01689d3139e1f1c96b805a830b021c0058184830719fc3438087001e1a240c0800b0306061653f8a8d0f86372452f41838cfe1a2c0078687010e06043448183075a2b5c5738dc91571060e33f80150d0e021c007817b0d12334c0c089b70f6e2a442834181801e0054005867f0d161a1c344864f0d32021c5d48a7717462b3c5d885ad19e61f743aa81811fba1c4c8c68b5121463a745be41818cfe1a1c043801517521a2c56786891746002c53b8bb10b5a33cc3ee8a1d043633c45a8417b8b5a16d45f641758d3208a412940cfa0d6033c14c8f1082cb002c34c83290911056e09a891d274901ee34e807a82af3fe4982829482ab05540078bc882ab2f4c043815515562e020aacbd3010e00545e08bcf0aa2150c5cf40e785d601946d38ab30eaa15f43b08d630d7501be28e80e6806f01bc01b415380de27ea0a7c06f041905360378cac828b01bc8ec413f80de1cfa09dc06f0d8904e603787fe826f01bc8fd412d972a285413e8b0e8253462c06c80c18a8a016a056cad5081a13f204ac1e30395023e33f870d23c6485c1b5808f0b223b8a047d393024e1bb404780f3001607a41e481e50eee18a406086090b5a02b44f188d1145227bc09480d301b20c8404a89608253023c00589e305d603cc18a875b0a8625fc3f191950c8902b6094806f1482219c56f80ad154104a608687c3149a0bcc13d410d843636c44e640c1950a2c7c5ee8a2715ba0bb4151408f95564c542cf866f0d321c4c2e2854323c610a4310867f1fc21ddc31a919f00c6301429e84530b4e0ebc52c8125242e002c08580f3018204347ab9021011e09b400c8252821b26f44d888bd021a25ba092cee90a020a5208fc4e1016d047633f870d1fc218b42cf8cbd04b618fa08dc1ef137903ce07980ea821b4e248f38aa081e7003c06a40eb96ce03ac5f3810d01e62f6a086c0eb17ce0e0c0058a890a8e485c2a08dd117562b8c5e38be1081e0bac36440f38a822f1c1c1800b1512151c90b870d17562b8c32d84e5242a42b420282190a0e1f043af89cc81d72f9c4a3853d178e150c0058a89175603742728065242e2b8c175867d022e48f450b875d0e121f143df814c81d3037446440e5958619cc75740cfa0d630e414e906e8173127ca1140b58566081a04bc03d081e25aa044c01517e101ce0078a91076215d40c98bb1171a03e45ec927f258e1ef40bb87a7093a01dc0fb81d080b701cc310805b118a003c4a58959002a2514005804312aa16bc04b88f7011215cc27093b50b223f84043867b016e04a4079804f126502260448959002a24940058043012e23dc175800f1296251433b86890d0e24fc04384e92352245a044c959002a02d404b873500b623144a2800b0086033c24385910d760f240f080890209025e5b5895880e7016c007894b12b2002c02180cf0bd201cc4aa809716d623da04bc5af17de1d6c3f78ecc80eb4e4c043407380b60394492800b001e17a44a58959002a255405a85af09c6103448b405b80de002c00780730bd223644a58043019e20b44aa8193020a0b0401b863d07ae016a039c9590d321884a48871300e6003c4a58933124a10444ac8015016a121c2148db280e7188400a84e1115101c635684b529060754061891c80df01d4039806f0016211a037c07300ea03ac0378549104101be0398075012e03ac038806f03de03640d3871f0eb20dbc90b884880e703ac05c80e9021a01cc2a4812c80e701bc039888505ea2592086d2170a92208a074c0b9012e03ac038806f00e607bc03280d9054a069c38f875906de485c007886a8173002c04b80eb0a9214f408f854310ad025e07480971072485c075409781d2002c41b8075106a01bc0398097067e273204bc21b001e20fa03ac0eb0a8603ac038807501721c7c38e8759233249a404b8c990aae13a429e8888812f03ac086800b012e03a441e885b11164b3c06f88711fba0ebc434837d14e902e6005809701d201c403780b9107a216c658888a8173002c074807100de046c05c81ab023a) (ReplayFast.packedGroup 6 0x10a46dd41318ce219bc339922501aa36ec095c4e10fe902860508ca302560122055c46101a9028602a80490142147c055812b804219c433984e10b4e10a401881079ae6035e1ed8cee8157362c912809101a9028602480550ce219cc270842901aa19bc33a89490123361c02bc4671b2d015602486710cde19cc2708090809300840fa403b8bf2315c68640398cde19cc0b085310a9500c6338866f0ce619d401e896b082203c2010c04901aa00e401d805500ae48940108c1f0c6a00c2010c057020e099c05080211b2102860248057089a006c036826704c64894055805501aa1a9c2318d391a2a361c0b4816f02be16a46408cab03d234846cf40578156015401d80390ca6193c30182e70c6a02846118dc704c6035c02b40a18076015431a803901aa11740508c2b04ce3642055c055007600e406a8049088a0974611845d0c6a30aa050c0d5009219bc33a81311291015601c8c3104ce365c010c10f00420b9c095403b814200e406a86730156095412e825b007630c460c8055021e04be2d893c8815702840248453014219bc0cc80ab04ce028433786751b9e37bc6a48d970bda1dea055c0a100720124337808708a60612050c6530c9e17fc1cc803b8d4a012401c86a70ce219bc339825d04aa30d46188c09007612fc048c4291522307a01dc03900921cec61386710cde4dbc8ae8c1f182217243098bec8073012401c80210cde0b9c2299393147500e602c802101aa0124338866f0ce600bc214848d007208142568c6105f6152a01cc6710ce610a4246802101aa0124337846908c2371c2a584ad026a0afc62a402f80b20154050402181aa012433886530c9e19cc33a8297004200bc131887b04aa4c8422880aa80430a5c0248021012200e401d844d003604bc9f48bf8825f012401d844d0036489406a812f08ce4fa4630412fa7d2314201dc03901aa00ec94c80ab8156015602a92611845015622c8461183d00ee6308c5508c22fe201cc6530c9e097413381070c0600e401d8c61189619bc33a86351a7a1dea01dc03b025d00e632786530c0619bc0c486a70d521a946938c611a92373c6cb8ddb2532492402a81ff00ca0fa46df80390315041e12e80490ca6193c77884528123008414b80490d4e1a9408381590122097413393b91b2204dc6a18de30ca6193c33786751b8e180c2f5877a812305640108107052e03540488c2b1b8e11846f141598042041c14b80d501ae4b9c048c0490d4e1a9439d936f096e4a5404840d780921a9c35292492772035c09bc73b26de12da06bc26704ba035433886530c9e19bc33a860301ae373c6c5877b0c1200f206bc26701aa1a9c354866f0d4a19d422e8d9702d21b4406b8131887a1dea083c0d500921a9c33886730d4a316c0838c51085212fc25e8c5507e6117c217804117f1041e06a846318c100c623384631855008603b8297020e00c4010405781aa1a9c33886730d4a371c23184691b5e0564611402181aa19c43378673004204c46d78fa70fe90086024844d00420a3a018c0d50062118422d81311b7d00c602b80770d4e1aa4352813702ba349c0188c31026209741338dbf1a92365c1f281ff00ca018c0c5c1690b3e057c3688de9197602ec28f815282bb035435386710ce61a946f18c3108ae05646df413780ee035435386710ce61a9422c845d026e36dc6158159885219342d880410a6904de06a8459086a01dc35386710ca6193c35486750262307c68a825d0f26169c3018d391902075467785eb034a0562098c6730b620a3a083c07701aa012435386710ca6193c33786730d4a041c214864d097e04c409b84610b62057412e80410c064fc425e8189810e18d469e415d98220a74604410780ee035402486a70d4a041c0ae84bf0262116409b415d8ce219bc3398a90826f349c14e8d668263346414e8d5a820f345414e8d568093041c024853f103501260249393031604c4a58815d0a7e19bc09b805a82bb19bc3398bbc826f035435386710d5219cc352867501ba103c0848c531b0d04c6337853f011904ae33786751f0a279a083c13100921a9c3298657049e524c0ed81e925d64e12024c107026e099c0ae826305ce19c43378675010e06243cb803d025603543048d271a9232ec19e804883130b9c35386710cde343c0038d970bd6179c6c58d9b0c6a01242988ca306861e2c6c1415d8c9e195c9f34137820e193c32b866f026e021c02d815d043209bc40d8189186204c465d8369027a076c67f4189826e041c337808700b6057410c826f10360624606864f0cae04c41b48c9b03b604f46714189826e041c337808700b6057410c826f103604c433780870bce041c09b805b02ba0864137881b243e1a940c48c350c6a4bea0c4c1070cae193c09b866f010e016c0ae821904de206c1b48189197e18d40f48cb3196e076c2348f4f0676324a0c4c1070cae193c09b866f010e016c0ae821904de206c1b4813d0312076c6814189820e195c32781370cde021c02d815d043209bc40d83690d4e06520aec66f011a0b9c327865702ba062440d8261181204c464b8369027a076c66f41898d4e19c435486730d4a19d41378c19000e17742f58d131b165074084415d9a4e09846cb41378312057431a810705ce0634130818d01aa04d40c78d49186237bc69382df032e36fc22d8dcf0e06)))) (q (q (ReplayFast.packedGroup 6 0x45411685430016152408a93150b4e168c34c803f0242005429e867f021204742d1800b0d3210a432680ff015e2dac1844121876e503a08ed3150b3e15242a180d5052e002c08e909b024218247f08a728243152400585432136042c33f859f0d7607942d38321004a010a08ec54300161524085853d262a167c09080d5023a38647d4845b1f6104762a1800b0a92042c00a81150a7a4c542cf85a70b4619fc35d81210d3200fc06a802109c23f8404183cb024e3d5c08e81250c1225cc4da81552712261a092c67f001601bc4b883e1132d04867f08452822b0b9c08a411f823e099c8cf411f8a8610a408dcc1501a9045608d867f058614f42c885430d76005434c83c90229047646188bf1172154445b411b8a7a15242a192490233005433f811d242e046413640038006059208cc00302e9045600181248227000c7d0410980060822083c003079d03fe0018d2481e7000c23f40ed800637ca075c0031a01039e0018f7481af000c53e40cb80061c4a057c00311d502860018774813f000c563409780065172048c0031ac1023e00193e48107000c4e1405f800649ea02ac003254900fe00183448077000c3584031800619b2017c10b231a023439a8f948043002c010802f001e2a0a017c03b0061008601085490061008601880eb011e00fc010800f005e150c018402f806203ac047802f0cfe2e9c29e80dd177e4bdc073402f806203ac047802e807f485c018c00301d61a6401f8713006100fe5f3800b150e0154591800f17b228ac10d803f170a03cc206805f193e019e304807480bf002c065405780063d4a02ac0030062003c7a98bd880a3103406a4049800628e201fc03f164601242a2805b000603ac005806500621a646b08a2b009214dc5e28a87001e2f6410d83470eaa1d847418b6b15c101260758181006215ec08f403f800600c457e931917b100c6075800f006215240798bd92726021c2a2853f1752060427b8bc4806300c401780310076016a01ec40f01a900c606a800300ca00c401e803f0ae2012406c800f17b2014402a8b8513862c8c925875b01d61f8c851807480ab0144313803f026a03ac94e804f27690146018800f17b200f40f7804901b200fc0058065026a28ac10d831b0eba1c8c02884f301d9014637e8b84809300c40058a86807f00c40058a87007e101409a803d00160cd40188065175207bc99280e9088e36e417582f10e121f040a58725013e061c38a9219232614742a5403f8062048401e80310016019409a83351752042c207912d1f1a2c8c2a5805f0e6900f601889c68077023c07540318a7a00c408d854303de26c401d9389242e260a018c03b0a8600c409a800b021614f4032803d007e2e6c074870902960544089805906fa2b4c1759325080a119c7b785a7010500fe09a800b00ca14f42a1810b007600c401e804900a201741be803f0e121f140a58117022a2b244c191e723b6274c32184e50f6e1f0432482ef0e4a027c0c387150e3604ec3ea8437080e0fbc29084cd0b0101260328543007600c40a88709242e00fe01880650eae369c3dc91db159100f67b085a7007a383439b9165252a170a01ec0591a76489491a403ba42e002c29e8a7b12de07bc52081170a86019409a8a6f066a22cc6ec4039800600fa018c0d901ba26c2017c00f128100860078ada8027002c01e4003802600bc0018173007600bc00180210d4e1aa433786730cea09949248067231a00c412f80ff007100ee01780030d4e1aa433786730cea05b4132816300da49240208039231a075c91f40398d4a008435482cd0d4e19c433786d118da31d464080010b920a7c5184031800619cc33a8167021500be0178063000605a40178063006207ec35480d5012e1a9c63780390b52015c3388673295100e60178063006207ec35386a9275900c60178063000601ac8b28673005e19d4337810f006204643378675005e19cc031896b06da19c401e80d50c9e14fc4a48a9b09ee18b404340318ce600bc33a80210ce200c43268dd318ea0f6c6344031805e0084031800300d6035404b8d7301ae4594001402f8ce219bc339804909c2035421487f51b0d004e01080308007000c2cf8048800719cc33880030092138421440038092000c0098055005e19cc338866f02560352017c4e10b4e33bc0178039195604f40108d730cde0f546cf81e119a23a946d9854f23be32040b5805a805f00bc06a401381aa000c02a80490ce219cc0098cb7007204dc6e540139bd200846bd80d50ce219cc23084671b9636ec2d3936f07e210a467d8c5d10f6123409e801280631a9431d40038006015402486710ce6035427084290121000e3398003006219c401d842903b2015e0108106807713840244031812e0352001c0d50006025c06a805500ae000e050928b00aa008435386710d5219cc3528003194635b46c3936f07e210a443d8c4b214a12346878109053e0ef2001c05501424a2c018851d004204c46b980af00ca043c65581791a7200ec6e082d509aa04fc001814c8263028494580210ce219cc1f8887b04e500c606a80210ce219cc6bd8d9300ca00c424680971b764dbc1f8887b18ba004e0098d22812f19d4338866f0ce6025a018cd930ce219cc21480308143015402480a1026205646e54031806236ea0acc6710ce6035409bc45b09c2) (q (ReplayFast.packedGroup 6 0x5e6291870c82eb003c0014173802a2a6a06ac43701a905b621c80d482d7115c06a416788ba03520b2c45b01a9058e22f80d482c3119406a405d80ba03520aec46901a9056623180d482a7116406a414b88ce035209fc54d090d00862b080208277158c01041318aca0082096c481004104ae2c58020825315bc01041118ad60082081c569004103ce34d802081730fcc05c406f80de2eca030c69900c103c628680d480a7014c0a940e58b8a0d7206bc40101e502f62a2808c816f1b0417383b880cf0314001402d85da0bac5534015a726005405e869901421494007803f0016019c06a8981002a02f40018021005e040c53f84e91bce29dc2a2857308a600b434c80a109c2492460a81c3282d019e01f800f0006019c9c98075010d019e01680bd020600fc05b80671442138430f8573001e000c01785af183a4e4c31480870fbe19e43f485ef018310f406a40b7817a13842b9803f0016154c3cb4067807e003c001821b017a00bc03b806705c618f203bc21b175e03fc202875b1f4e073403b82e3054d019e05e84e10ae6019c0c080b680cf2dac01f802f001e000c2a280d500b6036406082eb00ce4dda060c0bd007e2a9c024898a817b0054010803f026202f429b8b8309d200b450a800b14d6003c001802f0b5e20645b58ac4817b00fc0078003001604c4535802d142a086c443802f01e202f44d680c1161e04b401b813a818300fc09540bd807e002c5be8a6b005e229c4b4402d807e003c001802f0b5e04c400a802100161a64065811114d603c44d680c10b1a2e0c06b818116fa02f40168b0f13be2b1206bc015004200fc08881310d32032c4d6800b01e229ac2b8808302522c3a060c6990196005401f8111026226b400580f114d6008406b83bb023a2c3c0be918b01ca03640608b7c81af00fc00a81110262003c001802f0b5e008435d8c13260606045c18ac50ae2035a088c69901424ed42c881db0222060435d4131827e0604695803f002a00840178473001e000c314862d270204c4043413f802a008401f800f000604fc314862d010e00bc239938102631fdc3ed8130827f00fc0178015004211cc2b8803f001e000c6958687010e035476484d70b22220c35e4137810e003c00180d51d92135c95c40ed847e4dd206bc4e9001629ac34c937d10321dac50a8e9f010626b476f8b0e818b031406a85c501ae005440592810a6e040c010802f0c52021c3fa860919ca4c745be40d7818a035429b8bbd0a7e016c046831711ad0316017821901aa031409e8a3b0c4205fc076802105ce0b14166827500ee04dc3608b98818b00bc06a85c50016005440592810a6e008431480870c12031408187f519ca29ac10d8a14818b035494080870c12005401085370d12163460986990b8a18840bf80cb023a035c06284870fea10a4816413d8436235a09dc21107ae18f209bc5af08e636042068432823b0b9c31083af01da008400780030d3a4dd4041803907920b2413a802f0c82135c5488b7f0c521d2c3fd87a926da2e62051c2c31222318a017c02f17ed01d630480d4805f2dac00587c3014600bc4ec8af100ea2ee428d8a0f0eba1efc00a91a7004101d600587c315e2028c08e80150a6e15c40108bd509d2003c0418003146e20640bd8074823b002c3e18b31005e276400a802102520054010800b0f8600bc4ec811d177100be00781f7005e2e542708575282d00be0958b3100161f0c004802f146e000c10d83470eb61f8c9c980870263428c06a412b8aea020c00781930005049e0c88020824b0b9c920411f89e20082088c97f0a8a013a084c55f004103e69538020813b002c547408988160352039c575010500be34c80ca8027015c001400986161e5c001854512d6002418580ee801314fc0c089490616035427b93930ef5000e5f88b6b0212016c0058a8d0006273c5738009100a2f2a004c00b151a000c4e7810900b62b9c1b7875d0e461d6c3f780d903de022440585370b1a00840d486290c5a00bc2a78fed17d9000e0018b27021200244ef8734801302240018b270092121c0398bcb01f215d41d8810900b6004c0048ae7013a4642001c699019639fc518800b151a0bb41c3808900062bfc90f82910afa121c5f6811101f207dc11790410fa20f643b893fa80070e1c084801315ce1cd408f8bcb0d120a4408880f9000642ca08fca310212016c0088bec82133a745c68013002a008409289cf0a8a2ec40c0811f09ce2c9c0938ae7078e04245f64127824a273c0058a8d002a008400985451d3a2ec42738a9105f904962a280151d3a004c5d8812501f20ec42ba801500422a442148487258e0efc8724125802a3a7434c80cb152210a407c82910222121c85f411f80162a345d8811d830202f208cc0db12ba376208ac61f0075044e00e836680e70ec42ba869d0142020c2ca853700e504263a986bb0d72021c2be86291db5039606f94ba807f164401f405f801e10a201fc00f0a7a19fc35d803f1fc2114c0c1811f0c821aac441403f802a00fc29e85430a92002c97a916b0f2619fc2cf87770c6a1a640078fe1233e044c0728118807f169c2cf897f0cfe167c3bb805f007e18d429e8543140a4ee4969811881ff086c18d405f807e19fc2cf86bb0eee002c34c83c9077218c402f40af9c5e153c740403f822a00fc132919e807f) (ReplayFast.packedGroup 6 0x8e01183ea806300c401c8047009e052c0a48e32809f44742a7902a808f05740ac80ae807300e40ae81591d0900e674b814b224100c603f902d02c20602017ce69005b01ec877815d21d900860ea80711581007e06e80e90439005e6e88002802723e458e899f13ea036c2854009815601740714003801e002400f80150006025c033801300420eec86788d7021e00b4173942701da4dd400b803905da2e6402883d701f6114c01781112185005e01682e7012e188400480210776509c0658013002a433c00585710062190427784210d1e093c00b822b078a15142cf85a701620d940b28c0703d500be09a81ef009e4172016c015147600bc00a801311ae00240018b99166a01441c640218016005454d8039001200540018b9900a200b400a8021000600245cc805100720bb404b8545011a004c3108e9f01ea00bc07980fb08e618bc09b4039802601f2010c013001600540b98b35001600540778009002a000c5cc8051004200b651d838d005d008600980210006002400a8b9900a2277404b806717ae0bb401785af270e08640168629050500b61738989062609d408f82c310da323c1e2402185ce188400481568027002c0b98003005a0054009800913ba2e6402880c5004100b600a80391475008610d805b011a03645d7802e801303dc00580970a8a0054017808d00b600240018a9b147600b403b4009802a235c00480210106005451d88af000600bc01b80768043022c7d3809700ce189c2bb808b097e007c06587110e6e3ae200fc02101460bb400f80470026034c04b80150006019c2a280f5010e2e6402880fb01f9021e010801f008e005406980970026151407a806717ae028c176800301163e9c060840501f6021a051c01f0107004c03ec0151669011e00f8013002a2cd401082ed0006040410d80d3005e4e1c0a985cc8043002c0b9401f812e02f40058047002a2a6c310803901d6000c04b806700fa0bb45cc805105ce03f431d864101f618a426b90cf079a00bc04185af270e262408f802103be086413a85450146007a07dc4210432044a03ec047002a00e459a404781d600544ee8a3b173201f404b8003027a15c40288047023e00bc2d78d2909c64de43f2846d07be1c8c9a78130808f000c0288015008e00ba075c0eb01ee00540018a3b027a00bc2d78da50fba1f6476640eb81ee054c00a8003183a341c314846d005e4e042d787f714761f6c09e85ce81a702f404b40c58a8a025e062800b002a2a6c5de80eb001e03bc3db87c1000649a43af80d3166a00e40098a3b012e03fa069c00f000605d400a8bd723ce50a4925834700b627740698219043628ec38583571ba903ae0ba8015230a2f5a062c015177a003c075408388e64db444c938080e701cc0a0407b80f602ac0b38e6c80f705f4738407380e6399c0b190e280e705ac0b08e688043040c0958020807300e40818082807303ec0bb802f023a01ec00183af0d3a01cc427827500722e642d78d81018a1fec9ba93a7028d01ce07d817700f6000c0178073030a060c01c8175274e2ef45cc83812336451a0c2c3af0d3a4dd207dc11d075e0e9c13a83a505d2473c03d8003005e16bc34e80c500724dd407d93a7173211cc8e04183812e2ef20bac0c502e90606819913d0a9e44da0bfce151f7602ac7d641658186121463b41499d22153c74b4141a1ce39b40b290ec80cf003c29c806682274e1c017411186f6016a080c0151475009e01390f281d700f400140e581ca0dda068c0d11f2d038e82292591fcd03460688f8d10963e3c05582e51c1903460a984531f1d032601e86c8812f2a6c06f89dc80ff3a6ca188e3480ab015482c90650156390a02ac05502c6059c72240559c7e057482e404182ba059c071402d953603644ee4027a1ee153c81340238e22059c38c401f80b6433c39a8782802f002c2a287970192005c29b9225012e007c020804d004e096c01140278e6a09ca00bc5370b3e0324270800f13ee517c9f8802f000615c49129331002e00542028027005a020c023c5af147604f45cc814913b900b606492252662138400789f728be4fc40138003005e16bc005801f09ae101400a80fb153600b45eb8b9909d24db43d48780804f0444084401f8192005c277801f09c2093c3478027244a467430086c328be4a4402a4027849e3bec2169341004e45d200fc24f0f4a025a00bc0c9002e093c0684017803e011c080857900fe005a04bc6010c6a2da200bc01f0a6e005c075401f81920344127824d012e196432f868d0226007c065828f01d60ec418840eb802a433c1e681f70a8a016c17281330e6a050204bc0c901a2093c007800b02fe03ac04b870482ff0324068824f00164894089809707ee17f204bc6311a9a091c03080968227003c075c4e1085903463d2800f0192180431a92911d3e03442a282e481a3002c13684e1074103262a1800f0063021c03a80028047150c29b85170b4e151402d82e51c3600c404380c9002e006c099868f004503262a185370a8a169c28b82e500b6386c3798031010e489400785110ae21384216811307ee04cc075835b282900c62a1807502e9008e29b85450b4e145c172854300b6386c37992250a2203440118017026607942d940238b3e169c01180c9006216e44bf842c81a30074068813282fb058c87c417b8a96))) (q (ReplayFast.packedGroup 6 0x18e004807880bf00240544037801200da02cc009231d014e1078004809f0024992404d80123a2a01dc009142d00e60048ef8806b097c002402f80be0012016c26700090076332801d00c1008601680138026059c0ae8e108027004c70c400d8b4e01f4007800d0e6e169403885a1007203c4002804b00fa003c00684290b4e169403885a10072096c30186670b7e026c638401382c63ec2006c00502e207dc2d385a500e2168401c807b001601f4085801500ce1784010811b04be099c13281db0d86075c00683ab262a004c0178031806205640a99108806344040b390fc805f4274796907b271a432a010c00502e2075c92480210235007606b8068802f002401685090f821c3c0a8801702c23ea200bc009005a05740a8400580b6019400b800f000a002c01d8053241a04cc00e82e71d89008639d9225006204ea00dc12900d5006604581210249001600b800900ca01f40058005003200541ff4019801601f40328005021601c4068400980ca018a002c019000a005c03e812f000a006400d806500c600bc2d3807d0012008411191b280130064026801700ca018c03880050012006c068802f0b4e00ec32f819d002a00d447c808f07620e8c2ea80b48043005c2ba8065002a002c1e68253011e0ec40109364806b39947f292512085006e032800b00c600bc2708d088013001400c806500c600bc2d3859f00e2005c425819d00fa002c70d815b1cbe02e4061812700121e8a00cc01700e20014366857500fa019400581f708a600ec32d80cb0036006470d937309f24f2200dc4310bb6175c96986ad281d00660328063003201cc03e84e101c9006687490e30156399a002c06500c60194172806500e2005c22992490aea01f4005801907621f842d38005003605ac0ac90ee80370164032807f02ce43a200cc06500fa01c400a83cd0102098c036817b003611440278019000a0214145812321c50066032806d003601c403e817b08a24e5c00c879304c6097400a83cd249215d400585a70fc200d4753863501c22ca48398f191bfa42c414e88d4810300541e68065249215d403e8071001602042cf85a70f261f840368d2d076e006400d844d010601c40328fe5218237f486f809921b102060329433000a00541e68065249201c404088a11dd612e48b28d2d0e76006414980cf13ea021686b816b21b102060028065010a34b40404085802a0f3403288f921ae0564870408180ca4924040916500320e7c0028015079a0194924807d0016021486b8f191f16430424a89e101ba282a042c01500ca4924041c9f5051a033a040c0951e2900be03e807100ca05ec017407fa1c60b94734407b80964e82019cc53063e027a001c03300050096012800280d71024001406786fa000a032c5490005017e34a800280a71a0c001404b8d02000a01dc70d000500d61db809103aa00ec04282bc805b01c401a8003000a097c7be82651ef207fc0168f8905a23eec1c19249000245dca568eab0bc2114c7d640359c2a3eec0bf814b244a3e92016c003000a14f42a182671c2a3eec007817f02961cec7d283f10852187c6a24029807e26ca013c1e70681001e01f896c800b000c2a480630006009c0258003004e00a40af8feb02de412487c802d218e017c02980070a82019c22990f321da132c2f5844900f60012016c003006a009c2a082630059017e013841f016605bc824400580a6001c168802700ca051409c8005288205340af8e6c80a7000c01a80270a820964016ce6d21f200b40a5922521cd00d60018dd1242e017c00180270052057c7f581691f2602ec83a80351ba2019400381ff00ce43cc03590ed07d2053c02990dd00f7147c0f490f680d7000c0138dd10a82114a033c003004e150439d90ed0a8e43e403d80670bd6054c0af816902de01ac790815521ce3fac7c9904919b205b406a848d0479019e00180270a82151c66e873b21ce054c876405f800643e401385410a8e114c8768153121a439a014c0031cda009c2a0802d0096114a013c00300ca002c0338f9300fa009c29e808d08a6029c8764027804e000c873807f21f2054c0a590ed1cda459400d8dd70899009e03f807d00ce3e4c39b8e6d00521cdc736819d00ca077402f8f2119ba07140d9802680bf02945f286d524aa0204246805e80ff01f404680831e2a1c0c876807f05ca01ea03fc07d011a020c78a870321da01fc8734083800601f4046853d0106021c873408d82f2000a043c07d00ce3e4c032800b014e212c8764083800614f403e80671f260194005800f1ba20394053897f0e0643b2033c0030106021c6e88066810f000c00592f51ba2000c0418dd708a1019e0338452810743b4a19807a80cb01940418e6d00e2021c39d802c810f002c032808d2092021c0418585273216840eb8027804e04ea043c065010e02360058065010639b409a814319ae3e4c063807303ce14c439d81df004e03e497a844c810f076482440838006019409a853d00da0b9400d90e70a8601fc876817b08a101fe0a990f880fb150c001403f800600fc0058a7900b62b4403b8549100a24d201cd2250e76113400d83fb22ca00e4084407780ba01c629e800280bb00545d2405ba42e000a028c2ed05d62aa2027c003245a1c32023c0ad14cd00be03d884b005d007600e85dd279100e639d81d70061) (q (ReplayFast.packedGroup 5 0x16c003813f00c2032a008c0090326001401e80150002019402d8051009e03744ab88db106200dc0824005802a000c00680090002019402d80170046007400c857500e2015c01380250026004402f83b70041000e0028003002a007a001c01500b60194000800517d62bbc001895280130194004402780fa0172012c07d1639008e03e8934804301f450f401f80fa2eda00ec07d15a1006603e8bba802f01f4037401380fa2c52004c07d0012004c21480010216006401f80df007a005c01c821b0049005e03e803f01be005a00cc0150026016c00c88c7002a26bc000801f05d6263200cc015008d002600a89d100fa0194085909b002600a4004894d00fa0194085909b002600a42148001002f07bc0268f650c96169c00b400980fa001400080e501122de40f78009001a00ca009c01d002a274402d807d000a0074014857309c20084572800d12fe01c43608065004e0064016810b002623ca010c00101be0bac02c804d01e610140508c29025a011405b401d803a01f4270800500e21b040328453005a29cc0858020803b01f4000800d0ae6138403886c100ca25fc016810b0032046c011811503ce004c01282970772341c1f9804480334b2c39d8c28800f01f4032857b00310016000800505d6001c03a801d019201f42d680150bc2043402380e7143d007600e807d00ed007600380750002001401e806300ca009400380050002000e06e82eb0005001e0038015001e01944a6400780fa003c0378001000a0054007800700e22f32003c67b05d6139408b80c100760332002c01500b6003c574805b000a01f400a8ad0800b000401e80750a1e005402d8a2e800700f4027400180fa019400a8003000a042c003809307fe0cb4000400780fa0194002810b000601c400a84e10ae61b0405f802d0e760ffc010400580e20194021805b002a003c00384e10d820124017802d14a20f341f6810703ee0012003c015001e001c02b809c800f01f40078041085201c402d801514a20f348828da1005e001c0299097005643f42f58a94800f01f40328043001e010400a805b079a10a4528800d209a07c42f08071005e36848828003052242dc00381070061001e0178da100b600ac2cf90fd220602ac2688e7508aa00d484b400380b6005407b8621000e039c065808f0096000c00e400780fa01c4032804300b600540038a47150225e40f78066800b01f408d80231e2a00140f38012803703cc00d404780fa00fc4dd404180fa011a004c1ef001100ce0a58f6e8057002c08340138066004c015403380aa14640208320803f022406e804e800b00cc00240098012007a033c0090231) (ReplayFast.packedGroup 1 0x5800f00e201940018015000a00044a68bcd00b64e2457440038006003400480110036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40132 : (runProg 6 (evenMask 217) (s40132,get4 s40132 0) p40132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h79 h84 h96 h100 h108 h112 h116 h117 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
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
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have good : Claims4 f s40132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,Z7273,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5247 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),Z6725,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z269,Z4531,Z7568,Z269⟩,⟨Z1041,(R Z5389 u63 63),Z1041,Z1041⟩,⟨Z1902,Z6138,Z1902,Z1902⟩,⟨(R u121 Z3046 121),Z6857,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,Z4820,Z7771,Z484⟩,⟨(R u121 Z1276 121),(R Z5527 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R Z6344 u116 116),Z2131,Z2131⟩,⟨Z3425,Z6972,Z3425,Z3425⟩⟩,⟨⟨(R Z620 u15 15),Z4956,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u84 Z1435 84),Z5720,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),Z6532,(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩,⟨Z3621,Z7108,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3983,Z7337,(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z5283 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,Z6000,Z1755,Z1755⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6755,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4679 u117 117),Z7607,(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5423,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1953,Z6192,Z1953,Z1953⟩,⟨(R u126 Z3198 126),Z6886,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z518 u15 15),Z4854,Z7809,(R Z518 u15 15)⟩,⟨Z1319,(R Z5562 u117 117),Z1319,Z1319⟩,⟨(R Z2210 u44 44),Z6384,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3455,Z6996,Z3455,Z3455⟩⟩,⟨⟨Z654,(R Z4991 u100 100),Z654,Z654⟩,⟨Z1487,(R Z5757 u117 117),Z1487,Z1487⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6572,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3670,Z7145,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,Z7428,(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5319,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z6044,Z1787,Z1787⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6787,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4746,Z7688,(R u65 Z415 65)⟩,⟨Z1121,Z5458,Z1121,Z1121⟩,⟨Z1976,Z6232,Z1976,Z1976⟩,⟨Z3318,Z6903,Z3318,Z3318⟩⟩,⟨⟨Z554,Z4877,Z554,Z554⟩,⟨Z1355,(R (R Z5659 u100 100) u117 117),Z1355,Z1355⟩,⟨(R u108 Z2278 108),Z6428,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3521,Z7038,Z3521,Z3521⟩⟩,⟨⟨Z691,(R Z5027 u60 60),Z691,Z691⟩,⟨(R u32 Z1558 32),Z5791,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z7178,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4307 u60 60),(R Z7477 u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5362 u63 63) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,(R Z6094 u116 116),Z1828,Z1828⟩,⟨(R u121 Z2958 121),Z6833,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z460,Z4789,(R Z7739 u116 116),Z460⟩,⟨(R u7 Z1149 7),(R Z5486 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6296,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3373,Z6936,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z582 108),Z4929,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1389,(R Z5681 u100 100),Z1389,Z1389⟩,⟨Z2344,Z6474,Z2344,Z2344⟩,⟨Z3572,Z7072,Z3572,Z3572⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5197,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5831 u63 63),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2613,Z6680,Z2613,Z2613⟩,⟨Z3778,Z7232,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,Z7280,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z5257 u63 63) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5974,Z1720,Z1720⟩,⟨Z2669,Z6733,Z2669,Z2669⟩⟩,⟨⟨Z292,Z4555,Z7589,Z292⟩,⟨Z1049,(R Z5396 u63 63),Z1049,Z1049⟩,⟨(R (R Z1922 u69 69) u117 117),Z6160,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z3056 121),Z6863,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z488,(R Z4838 u100 100),Z7777,Z488⟩,⟨Z1282,Z5532,Z1282,Z1282⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6356,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3433,Z6976,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z626 79),(R Z4962 u117 117),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1461,Z5738,Z1461,Z1461⟩,⟨(R u112 Z2430 112),Z6540,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3641,Z7123,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4015,Z7362,(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R Z5288 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1759 u100 100),Z6008,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,(R Z6762 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4703 u60 60),(R Z7621 u116 116),(R u7 Z337 7)⟩,⟨Z1103,(R Z5430 u63 63),Z1103,Z1103⟩,⟨Z1960,Z6200,Z1960,Z1960⟩,⟨(R u126 Z3206 126),Z6890,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 Z525 79),Z4859,Z7820,(R u79 Z525 79)⟩,⟨Z1328,(R Z5576 u63 63),Z1328,Z1328⟩,⟨(R u108 Z2219 108),(R Z6396 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3470,Z7002,Z3470,Z3470⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5000 u60 60) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1498,(R Z5766 u60 60),Z1498,Z1498⟩,⟨(R (R u112 Z2504 112) u128 128),Z6592,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3677,(R Z7150 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,Z7448,(R u65 Z69 65)⟩,⟨Z943,(R Z5328 u100 100),Z943,Z943⟩,⟨Z1791,Z6060,Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z6799,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4772 u100 100),(R Z7695 u116 116),(R u65 Z427 65)⟩,⟨Z1126,Z5465,Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩,⟨⟨Z563,Z4889,Z563,Z563⟩,⟨Z1364,(R Z5664 u100 100),Z1364,Z1364⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6442 u116 116),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3531,Z7045,Z3531,Z3531⟩⟩,⟨⟨Z696,(R Z5035 u63 63),Z696,Z696⟩,⟨(R u79 Z1595 79),Z5802,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2576,Z6636,Z2576,Z2576⟩,⟨Z3733,Z7194,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4339,Z7491,(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5369 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z6110,Z1837,Z1837⟩,⟨(R u121 Z2962 121),Z6841,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z469,Z4794,(R Z7746 u116 116),Z469⟩,⟨Z1235,(R Z5498 u63 63),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6308,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z6940,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z587 108),(R Z4936 u63 63),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1393,(R Z5693 u100 100),Z1393,Z1393⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6488 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3591,Z7076,Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5207 u63 63),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u1 Z1672 1),(R Z5855 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2622,(R Z6702 u116 116),Z2622,Z2622⟩,⟨Z3786,Z7251,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z7297,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z5263,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5982,Z1729,Z1729⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),Z6741,(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4587 u63 63),Z7594,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5408 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1928,Z6172,Z1928,Z1928⟩,⟨(R u121 Z3060 121),Z6869,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z492,(R Z4843 u100 100),(R Z7789 u116 116),Z492⟩,⟨Z1302,Z5543,Z1302,Z1302⟩,⟨(R u108 Z2164 108),Z6366,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3441,Z6982,Z3441,Z3441⟩⟩,⟨⟨Z632,Z4968,Z632,Z632⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5743 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6550,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3647,Z7131,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4045 u63 63),Z7383,(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z5301 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,(R Z6022 u116 116),Z1763,Z1763⟩,⟨(R u120 Z2907 120),Z6773,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4731 u60 60) u63 63),Z7643,(R u7 Z341 7)⟩,⟨Z1108,(R Z5446 u100 100),Z1108,Z1108⟩,⟨Z1966,Z6212,Z1966,Z1966⟩,⟨(R (R u126 Z3210 126) u128 128),Z6894,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4864 u117 117),(R Z7825 u116 116),(R u79 Z538 79)⟩,⟨Z1338,(R (R Z5582 u60 60) u117 117),Z1338,Z1338⟩,⟨(R u108 Z2224 108),Z6410,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3491,Z7009,Z3491,Z3491⟩⟩,⟨⟨Z679,Z5013,Z679,Z679⟩,⟨(R u126 Z1536 126),(R Z5777 u60 60),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2515 57),Z6604,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3691,(R Z7156 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4239 u117 117),Z7461,(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5339 u63 63),Z958,Z958⟩,⟨(R (R Z1815 u67 67) u100 100),Z6070,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u121 Z2950 121),Z6811,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z436,Z4776,(R Z7710 u116 116),Z436⟩,⟨(R u7 Z1135 7),(R Z5472 u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6262,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3337,(R Z6915 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z572 u44 44),(R Z4896 u60 60),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1372,(R (R Z5670 u60 60) u100 100),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z6452,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,(R Z7051 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z702,(R Z5046 u63 63),Z702,Z702⟩,⟨(R u32 Z1612 32),(R Z5809 u60 60),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6648 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3741,Z7203,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4391,(R Z7520 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5376,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1876,Z6120,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6846 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,(R Z4801 u100 100),Z7753,Z476⟩,⟨(R u57 Z1245 57),(R (R Z5504 u60 60) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),Z6320,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,Z6947,Z3386,Z3386⟩⟩,⟨⟨(R u108 Z591 108),Z4946,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u32 Z1400 32),(R (R Z5698 u100 100) u117 117),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6500,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3596,Z7083,Z3596,Z3596⟩⟩,⟨⟨(R u32 Z775 32),Z5216,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u65 Z1689 65),(R (R Z5862 u60 60) u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z6712 u116 116),Z2651,Z2651⟩,⟨Z3800,Z7258,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z7302,(R u65 Z22 65)⟩,⟨Z864,Z5269,Z864,Z864⟩,⟨Z1738,Z5990,Z1738,Z1738⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6746 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4631,Z7598,(R u7 Z305 7)⟩,⟨Z1077,(R (R Z5414 u63 63) u117 117),Z1077,Z1077⟩,⟨(R Z1946 u46 46),Z6180,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6876 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z509,(R (R Z4848 u63 63) u100 100),Z7800,Z509⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5555 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,Z6374,Z2180,Z2180⟩,⟨Z3447,Z6992,Z3447,Z3447⟩⟩,⟨⟨Z644,Z4974,Z644,Z644⟩,⟨Z1476,(R (R Z5752 u60 60) u63 63),Z1476,Z1476⟩,⟨(R u79 Z2446 79),(R Z6564 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3661,Z7137,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,Z7413,(R u1 Z45 1)⟩,⟨Z915,(R (R Z5309 u63 63) u117 117),Z915,Z915⟩,⟨Z1770,Z6030,Z1770,Z1770⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6783,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z387,Z4741,Z7654,Z387⟩,⟨Z1114,(R (R Z5452 u60 60) u100 100),Z1114,Z1114⟩,⟨Z1972,Z6224,Z1972,Z1972⟩,⟨(R Z3259 u128 128),(R Z6899 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z548,Z4870,(R Z7840 u116 116),Z548⟩,⟨Z1346,(R Z5654 u100 100),Z1346,Z1346⟩,⟨(R u108 Z2271 108),Z6418,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3503,Z7024,Z3503,Z3503⟩⟩,⟨⟨Z686,(R Z5019 u60 60),Z686,Z686⟩,⟨(R Z1547 u96 96),(R (R Z5784 u60 60) u117 117),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2535 121),Z6612,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z7162,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4279,Z7469,Z141⟩,⟨(R u84 Z999 84),(R Z5357 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨(R u121 Z2954 121),Z6822,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z452,(R Z4782 u60 60),Z7734,Z452⟩,⟨(R u7 Z1143 7),(R Z5480 u63 63),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u48 48),Z6276,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3355,Z6924,Z3355,Z3355⟩⟩,⟨⟨Z577,(R (R Z4903 u60 60) u63 63),Z577,Z577⟩,⟨Z1379,(R Z5675 u100 100),Z1379,Z1379⟩,⟨(R Z2321 u61 61),Z6464,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3566,Z7061,Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5052 u60 60) u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5826 u60 60),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2608 u116 116),Z6664,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3757,Z7217,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z262,(R Z4495 u100 100),Z7531,Z262⟩,⟨Z1027,(R Z5381 u63 63),Z1027,Z1027⟩,⟨Z1893,Z6130,Z1893,Z1893⟩,⟨(R u57 Z3032 57),Z6851,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z480,(R Z4812 u63 63),(R Z7761 u116 116),Z480⟩,⟨(R u121 Z1268 121),(R Z5522 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6332,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩,⟨⟨Z605,(R Z4951 u63 63),Z605,Z605⟩,⟨Z1424,Z5712,Z1424,Z1424⟩,⟨(R u126 Z2393 126),Z6514,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,Z7090,Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z5227,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6721,Z2658,Z2658⟩,⟨Z3806,Z7266,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,Z7275,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5249 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5968,Z1706,Z1706⟩,⟨(R Z2663 u116 116),Z6726,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z270,Z4535,Z7572,Z270⟩,⟨Z1044,Z5391,Z1044,Z1044⟩,⟨(R (R Z1919 u69 69) u103 103),Z6144,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z3047 121),Z6858,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z485,(R Z4822 u117 117),Z7773,Z485⟩,⟨(R u121 Z1277 121),(R (R Z5528 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6346,Z2136,Z2136⟩,⟨Z3427,Z6973,Z3427,Z3427⟩⟩,⟨⟨(R Z621 u15 15),Z4958,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u84 Z1440 84),(R Z5723 u60 60),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z6534,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,⟨Z3632,Z7111,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3991,Z7355,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z894 84),(R Z5284 u63 63),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,Z6002,Z1756,Z1756⟩,⟨(R u126 Z2815 126),Z6757,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4687 u60 60),Z7612,(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5426,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1954,Z6194,Z1954,Z1954⟩,⟨(R u126 Z3199 126),Z6887,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4855 u117 117),(R Z7810 u116 116),(R Z519 u15 15)⟩,⟨Z1320,(R Z5564 u60 60),Z1320,Z1320⟩,⟨(R Z2212 u44 44),Z6390,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4992 u100 100),Z657,Z657⟩,⟨Z1495,(R Z5759 u60 60),Z1495,Z1495⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6576,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3671,Z7146,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4115 u60 60),Z7444,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5323 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z6048,Z1788,Z1788⟩,⟨(R u57 Z2940 57),Z6788,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4747 u117 117),Z7690,(R u65 Z418 65)⟩,⟨Z1123,(R Z5460 u117 117),Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z6236,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩,⟨⟨Z557,Z4878,Z557,Z557⟩,⟨Z1358,(R (R Z5661 u60 60) u100 100),Z1358,Z1358⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6430,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3524,Z7040,Z3524,Z3524⟩⟩,⟨⟨Z692,(R Z5028 u63 63),Z692,Z692⟩,⟨Z1564,(R Z5792 u117 117),Z1564,Z1564⟩,⟨(R Z2556 u117 117),Z6628,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3716,(R Z7186 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R Z4311 u63 63),Z7480,Z163⟩,⟨(R u84 Z1008 84),Z5363,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1830,Z6100,Z1830,Z1830⟩,⟨(R u121 Z2959 121),Z6834,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z461,Z4790,Z7741,Z461⟩,⟨Z1182,(R Z5487 u63 63),Z1182,Z1182⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨Z3375,Z6937,Z3375,Z3375⟩⟩,⟨⟨Z583,Z4932,Z583,Z583⟩,⟨Z1390,(R Z5682 u100 100),Z1390,Z1390⟩,⟨Z2345,Z6476,Z2345,Z2345⟩,⟨Z3574,Z7073,Z3574,Z3574⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5200,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1659,(R (R Z5833 u60 60) u117 117),Z1659,Z1659⟩,⟨Z2617,(R Z6682 u116 116),Z2617,Z2617⟩,⟨Z3780,(R Z7236 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R Z7281 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z5258,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z5976,Z1723,Z1723⟩,⟨(R (R (R Z2688 u20 20) u56 56) u60 60),Z6735,(R (R (R Z2688 u20 20) u56 56) u60 60),(R (R (R Z2688 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z293,Z4559,Z7590,Z293⟩,⟨Z1054,(R Z5404 u117 117),Z1054,Z1054⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6162 u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3057 121),Z6864,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z489,(R Z4839 u100 100),(R Z7780 u116 116),Z489⟩,⟨Z1288,Z5533,Z1288,Z1288⟩,⟨(R (R Z2160 u44 44) u58 58),Z6358,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3434,Z6977,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z628 79),(R Z4964 u60 60),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1464,(R Z5739 u117 117),Z1464,Z1464⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6542,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3642,Z7128,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,Z7372,(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R Z5290 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1760 u100 100),Z6010,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6764,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4707 u63 63),Z7622,(R u7 Z338 7)⟩,⟨Z1104,(R Z5443 u100 100),Z1104,Z1104⟩,⟨Z1962,Z6202,Z1962,Z1962⟩,⟨(R u126 Z3207 126),Z6891,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u79 Z526 79),Z4860,(R Z7821 u116 116),(R u79 Z526 79)⟩,⟨Z1331,(R Z5577 u117 117),Z1331,Z1331⟩,⟨(R u108 Z2220 108),Z6400,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3471,Z7003,Z3471,Z3471⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5008 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1499,(R Z5767 u63 63),Z1499,Z1499⟩,⟨Z2507,(R Z6596 u116 116),Z2507,Z2507⟩,⟨Z3679,Z7152,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4197,(R Z7451 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),Z5329,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1805,Z6062,Z1805,Z1805⟩,⟨(R u57 Z2947 57),Z6808,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4773,(R Z7703 u116 116),(R u65 Z428 65)⟩,⟨Z1127,Z5467,Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z6252,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z6910,Z3325,Z3325⟩⟩,⟨⟨(R Z569 u44 44),(R Z4892 u60 60),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1368,(R Z5666 u100 100),Z1368,Z1368⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6444 u116 116),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3533,Z7046,Z3533,Z3533⟩⟩,⟨⟨Z699,Z5042,Z699,Z699⟩,⟨(R u79 Z1598 79),(R Z5805 u60 60),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6642,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3737,Z7195,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4347,Z7502,(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5371 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1840 u44 44),Z6112,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2963 121),Z6842,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R Z4795 u117 117),Z7748,Z470⟩,⟨(R u57 Z1239 57),(R Z5499 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z6312,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3382,Z6941,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z588 108),(R Z4940 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1394,(R (R Z5694 u100 100) u117 117),Z1394,Z1394⟩,⟨(R u126 Z2380 126),Z6492,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3593,Z7077,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z754 79),(R Z5210 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u1 Z1677 1),(R Z5856 u63 63),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2623,(R Z6704 u116 116),Z2623,Z2623⟩,⟨Z3789,Z7252,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7298,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5264 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z5984,Z1734,Z1734⟩,⟨Z2735,Z6742,Z2735,Z2735⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4603,(R Z7595 u116 116),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5410 u60 60),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1931,Z6174,Z1931,Z1931⟩,⟨Z3069,Z6871,Z3069,Z3069⟩⟩,⟨⟨Z493,(R Z4844 u100 100),(R Z7796 u116 116),Z493⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5549 u60 60),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z6368,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3443,Z6986,Z3443,Z3443⟩⟩,⟨⟨Z635,Z4969,Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5745 u60 60),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2439,Z6558,Z2439,Z2439⟩,⟨Z3649,Z7132,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4047 u63 63),(R Z7390 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z5302 u63 63),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1764 u100 100),(R Z6024 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2908 120),Z6774,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4734,Z7646,(R u7 Z342 7)⟩,⟨Z1109,(R Z5448 u100 100),Z1109,Z1109⟩,⟨Z1968,Z6214,Z1968,Z1968⟩,⟨Z3254,Z6895,Z3254,Z3254⟩⟩,⟨⟨(R Z543 u67 67),(R Z4866 u60 60),(R Z7830 u116 116),(R Z543 u67 67)⟩,⟨Z1339,(R (R Z5583 u63 63) u117 117),Z1339,Z1339⟩,⟨(R u108 Z2225 108),Z6412,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3498,(R Z7014 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z680,Z5015,Z680,Z680⟩,⟨(R u126 Z1544 126),(R Z5778 u63 63),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2516 57),Z6606,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3692,Z7158,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4267 u100 100),Z7462,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5352 u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6072,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2951 121),Z6812,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4778,Z7713,Z440⟩,⟨(R u7 Z1137 7),Z5473,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6264,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩,⟨⟨Z574,(R Z4897 u63 63),Z574,Z574⟩,⟨Z1373,(R (R Z5671 u63 63) u100 100),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z6456,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,Z7058,Z3550,Z3550⟩⟩,⟨⟨Z703,(R Z5047 u117 117),Z703,Z703⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5810 u63 63),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2596,Z6650,Z2596,Z2596⟩,⟨Z3753,Z7204,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4403,Z7522,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5377,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1879,Z6124,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6847,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z477,Z4807,Z7754,Z477⟩,⟨(R u57 Z1248 57),(R (R Z5505 u63 63) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6324,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,Z6949,Z3388,Z3388⟩⟩,⟨⟨(R u108 Z592 108),Z4947,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u32 Z1406 32),(R (R Z5700 u60 60) u100 100),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6502,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3608,Z7084,Z3608,Z3608⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5220 u60 60),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1692 65),(R (R Z5864 u60 60) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6713,Z2652,Z2652⟩,⟨Z3801,Z7259,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7305 u116 116),(R u65 Z23 65)⟩,⟨Z882,(R Z5273 u117 117),Z882,Z882⟩,⟨Z1743,Z5992,Z1743,Z1743⟩,⟨(R (R Z2744 u54 54) u61 61),Z6749,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4643 u60 60),Z7599,(R u7 Z306 7)⟩,⟨Z1079,(R (R Z5417 u60 60) u63 63),Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),Z6182,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6881 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4849,(R Z7801 u116 116),(R Z514 u15 15)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5557 u60 60),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2187,Z6376,Z2187,Z2187⟩,⟨Z3449,Z6993,Z3449,Z3449⟩⟩,⟨⟨(R Z650 u69 69),(R Z4975 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1479,Z5753,Z1479,Z1479⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6566,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3663,Z7138,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,Z7416,(R u65 Z62 65)⟩,⟨Z917,(R (R Z5312 u60 60) u63 63),Z917,Z917⟩,⟨Z1771,Z6032,Z1771,Z1771⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6784,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4742,(R Z7658 u116 116),(R u1 Z389 1)⟩,⟨Z1116,(R (R Z5453 u63 63) u100 100),Z1116,Z1116⟩,⟨Z1973,(R Z6226 u116 116),Z1973,Z1973⟩,⟨(R Z3260 u128 128),Z6900,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z549,Z4871,(R Z7842 u116 116),Z549⟩,⟨Z1347,(R Z5655 u100 100),Z1347,Z1347⟩,⟨(R u108 Z2272 108),Z6420,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3505,(R Z7025 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z687,(R Z5020 u63 63),Z687,Z687⟩,⟨Z1553,(R (R Z5785 u63 63) u117 117),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6618,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,(R Z7165 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z152,Z4283,Z7471,Z152⟩,⟨(R u84 Z1001 84),(R Z5358 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨(R u121 Z2955 121),Z6823,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4783 u63 63),Z7735,Z453⟩,⟨(R u7 Z1145 7),Z5482,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z6284,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3357,Z6925,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z579 108),(R Z4925 u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1381,(R (R Z5676 u100 100) u117 117),Z1381,Z1381⟩,⟨Z2330,Z6466,Z2330,Z2330⟩,⟨Z3568,Z7063,Z3568,Z3568⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5053 u63 63) u117 117),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u32 Z1623 32),(R Z5827 u63 63),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2610 u116 116),(R Z6666 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3763,Z7220,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4499 u100 100) u117 117),(R Z7537 u116 116),Z265⟩,⟨Z1030,Z5382,Z1030,Z1030⟩,⟨Z1894,Z6132,Z1894,Z1894⟩,⟨(R u57 Z3033 57),(R Z6854 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,Z4815,(R Z7768 u116 116),Z481⟩,⟨(R u121 Z1270 121),(R Z5523 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6338,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3415,(R Z6957 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z606,Z4952,Z606,Z606⟩,⟨(R u84 Z1428 84),(R Z5713 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2394 126),Z6522,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3615,Z7097,Z3615,Z3615⟩⟩,⟨⟨(R u112 Z797 112),(R Z5231 u117 117),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R u65 Z1700 65),Z5956,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6722,Z2659,Z2659⟩,⟨Z3808,Z7267,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R Z7276 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5252 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R Z2664 u116 116),Z6731,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z290,(R Z4539 u117 117),Z7578,Z290⟩,⟨Z1046,Z5392,Z1046,Z1046⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6148,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3048 121),Z6860,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z486,(R Z4824 u60 60),(R Z7774 u116 116),Z486⟩,⟨(R u121 Z1279 121),(R (R Z5530 u60 60) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z6348,Z2145,Z2145⟩,⟨Z3428,Z6974,Z3428,Z3428⟩⟩,⟨⟨(R Z623 u15 15),Z4960,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1443 u96 96),(R Z5730 u60 60),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6536,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3633,Z7112,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3995,Z7356,Z35⟩,⟨Z897,Z5286,Z897,Z897⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨(R u126 Z2816 126),Z6758,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4691 u63 63),Z7613,(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5427 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z6196,Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z6888,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4857 u60 60),(R Z7815 u116 116),(R u79 Z520 79)⟩,⟨Z1322,(R Z5565 u63 63),Z1322,Z1322⟩,⟨(R Z2213 u44 44),Z6392,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3458,(R Z6999 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z663,(R Z4993 u100 100),Z663,Z663⟩,⟨Z1496,(R Z5760 u63 63),Z1496,Z1496⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6580,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3674,Z7147,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4119 u63 63),Z7446,(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5325 u60 60),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1789,Z6052,Z1789,Z1789⟩,⟨(R u57 Z2941 57),(R Z6791 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4749 u60 60),Z7691,(R u65 Z421 65)⟩,⟨Z1124,(R Z5462 u60 60),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6240,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,Z6906,Z3321,Z3321⟩⟩,⟨⟨Z558,(R Z4881 u60 60),Z558,Z558⟩,⟨Z1361,(R (R Z5662 u63 63) u100 100),Z1361,Z1361⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6432,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3527,Z7043,Z3527,Z3527⟩⟩,⟨⟨Z693,Z5031,Z693,Z693⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z5794 u60 60),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2560,Z6632,Z2560,Z2560⟩,⟨Z3718,Z7192,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4331,(R Z7481 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),Z5364,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,Z6104,Z1831,Z1831⟩,⟨(R u121 Z2960 121),Z6839,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z462,Z4791,Z7742,Z462⟩,⟨(R (R Z1205 u20 20) u56 56),Z5494,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),Z6300,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,Z6938,Z3376,Z3376⟩⟩,⟨⟨(R u108 Z585 108),(R Z4933 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1391,(R (R Z5685 u60 60) u100 100),Z1391,Z1391⟩,⟨Z2346,Z6484,Z2346,Z2346⟩,⟨Z3575,Z7074,Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5204 u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1663 1),(R (R Z5834 u63 63) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R Z6684 u116 116),Z2619,Z2619⟩,⟨Z3782,Z7248,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R Z7285 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5259,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5978,Z1724,Z1724⟩,⟨(R (R Z2689 u20 20) u56 56),Z6738,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4571,Z7591,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5406 u60 60),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1924,(R Z6164 u116 116),Z1924,Z1924⟩,⟨(R u121 Z3058 121),Z6866,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z490,(R Z4840 u100 100),Z7781,Z490⟩,⟨Z1290,(R Z5538 u117 117),Z1290,Z1290⟩,⟨(R (R Z2161 u46 46) u58 58),Z6360,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3437,(R Z6980 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z629 79),(R Z4965 u63 63),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5741 u60 60),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2433 112),Z6544,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3644,Z7129,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4041 u60 60),(R Z7375 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5291 u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1761 u100 100),Z6012,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2856 120),Z6769,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4715 u60 60) u117 117),Z7633,(R u7 Z339 7)⟩,⟨Z1105,(R Z5444 u100 100),Z1105,Z1105⟩,⟨Z1963,Z6204,Z1963,Z1963⟩,⟨(R u126 Z3208 126),Z6892,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z529,Z4862,Z7822,Z529⟩,⟨Z1336,(R Z5579 u60 60),Z1336,Z1336⟩,⟨(R u108 Z2222 108),Z6404,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3472,(R Z7007 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5010 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5774,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z7153,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4207 u100 100),Z7453,(R u65 Z71 65)⟩,⟨(R u84 Z947 84),Z5332,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6064,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6809,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4774,Z7705,(R u65 Z430 65)⟩,⟨Z1128,(R Z5469 u117 117),Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z6256,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,Z6911,Z3326,Z3326⟩⟩,⟨⟨(R Z570 u44 44),(R Z4893 u63 63),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1369,(R Z5667 u100 100),Z1369,Z1369⟩,⟨Z2295,Z6446,Z2295,Z2295⟩,⟨Z3534,Z7047,Z3534,Z3534⟩⟩,⟨⟨Z700,(R Z5043 u117 117),Z700,Z700⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5806 u63 63),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6644,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3738,Z7197,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4367 u63 63),(R Z7510 u116 116),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5372 u63 63),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u121 Z2964 121),Z6843,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z472,(R Z4797 u60 60),Z7749,Z472⟩,⟨(R u57 Z1242 57),(R Z5501 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z6316,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3384,Z6943,Z3384,Z3384⟩⟩,⟨⟨Z589,Z4942,Z589,Z589⟩,⟨(R u32 Z1395 32),(R (R Z5696 u60 60) u100 100),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u126 Z2382 126),Z6494,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3594,Z7079,Z3594,Z3594⟩⟩,⟨⟨Z758,Z5211,Z758,Z758⟩,⟨(R u1 Z1678 1),(R (R Z5858 u60 60) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,Z6708,Z2632,Z2632⟩,⟨Z3793,(R Z7255 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7299,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5266 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,Z5986,Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),Z6743,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4615 u60 60),Z7596,(R Z298 u69 69)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5411 u63 63),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1937,Z6176,Z1937,Z1937⟩,⟨(R u108 Z3107 108),(R Z6872 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z497,(R (R Z4845 u100 100) u117 117),Z7797,Z497⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5550 u63 63),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z6370,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3445,Z6987,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z637 79),Z4971,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1474,(R (R Z5748 u60 60) u117 117),Z1474,Z1474⟩,⟨(R u79 Z2440 79),Z6560,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3651,Z7134,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,Z7401,(R u1 Z43 1)⟩,⟨Z908,(R Z5305 u60 60),Z908,Z908⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨(R u120 Z2914 120),(R Z6777 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4739 u100 100),(R Z7650 u116 116),(R u7 Z343 7)⟩,⟨Z1110,(R Z5449 u100 100),Z1110,Z1110⟩,⟨Z1969,Z6216,Z1969,Z1969⟩,⟨Z3255,Z6896,Z3255,Z3255⟩⟩,⟨⟨Z546,(R Z4867 u63 63),Z7834,Z546⟩,⟨Z1340,(R (R Z5586 u60 60) u63 63),Z1340,Z1340⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨(R u126 Z1545 126),(R Z5781 u60 60),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),Z6608,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z7160,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4271,(R Z7466 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R Z5353 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6074,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2952 121),Z6813,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z441,Z4779,(R Z7716 u116 116),Z441⟩,⟨(R u7 Z1139 7),(R Z5477 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6268,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3352,Z6922,Z3352,Z3352⟩⟩,⟨⟨Z575,(R (R Z4899 u60 60) u117 117),Z575,Z575⟩,⟨Z1375,(R Z5672 u100 100),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z6460,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩,⟨⟨Z704,(R Z5049 u60 60),Z704,Z704⟩,⟨(R u32 Z1614 32),(R (R Z5812 u60 60) u117 117),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2605,Z6652,Z2605,Z2605⟩,⟨Z3754,Z7205,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4419 u63 63),Z7526,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5378 u117 117),Z1023,Z1023⟩,⟨Z1885,Z6126,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6848,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z478,(R Z4809 u117 117),(R Z7757 u116 116),Z478⟩,⟨(R u57 Z1254 57),(R (R Z5508 u60 60) u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z6328,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,Z6951,Z3390,Z3390⟩⟩,⟨⟨Z593,(R Z4948 u117 117),Z593,Z593⟩,⟨(R u84 Z1422 84),(R (R (R Z5703 u60 60) u100 100) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6508,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3610,Z7087,Z3610,Z3610⟩⟩,⟨⟨(R u79 Z785 79),(R Z5221 u63 63),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1694 65),(R (R Z5868 u60 60) u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6715,Z2656,Z2656⟩,⟨Z3803,(R Z7263 u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,Z7310,(R u65 Z31 65)⟩,⟨(R Z888 u20 20),(R Z5275 u60 60),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6751,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4647 u63 63),(R Z7603 u116 116),(R u7 Z309 7)⟩,⟨Z1082,(R Z5419 u100 100),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z6184,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6884,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z515 u15 15),Z4850,Z7803,(R Z515 u15 15)⟩,⟨Z1316,(R Z5558 u63 63),Z1316,Z1316⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨Z3451,Z6994,Z3451,Z3451⟩⟩,⟨⟨Z652,(R Z4977 u60 60),Z652,Z652⟩,⟨Z1481,Z5755,Z1481,Z1481⟩,⟨(R u112 Z2482 112),Z6568,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3665,Z7139,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,Z7424,(R u65 Z63 65)⟩,⟨Z928,(R Z5315 u100 100),Z928,Z928⟩,⟨Z1773,Z6036,Z1773,Z1773⟩,⟨(R (R u120 Z2928 120) u128 128),Z6785,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4743,Z7660,(R u1 Z392 1)⟩,⟨Z1118,Z5454,Z1118,Z1118⟩,⟨Z1974,(R Z6228 u116 116),Z1974,Z1974⟩,⟨(R Z3261 u128 128),Z6901,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z551,(R Z4872 u117 117),(R Z7846 u116 116),Z551⟩,⟨Z1349,(R Z5657 u100 100),Z1349,Z1349⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6422,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3506,Z7026,Z3506,Z3506⟩⟩,⟨⟨Z689,Z5021,Z689,Z689⟩,⟨(R u32 Z1554 32),(R (R Z5788 u60 60) u63 63),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2542 121),Z6620,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,(R Z7170 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z156,Z4291,(R Z7472 u116 116),Z156⟩,⟨(R u84 Z1002 84),(R (R Z5359 u100 100) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1824,Z6090,Z1824,Z1824⟩,⟨(R u121 Z2956 121),Z6831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4787 u100 100),Z7736,Z456⟩,⟨(R u7 Z1146 7),Z5483,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6292,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨Z580,Z4926,Z580,Z580⟩,⟨Z1384,(R (R Z5678 u60 60) u100 100),Z1384,Z1384⟩,⟨Z2336,Z6468,Z2336,Z2336⟩,⟨Z3569,Z7068,Z3569,Z3569⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5056 u60 60) u63 63),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5828 u117 117),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2611,(R Z6668 u116 116),Z2611,Z2611⟩,⟨Z3775,Z7221,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4505 u60 60) u100 100),(R Z7550 u116 116),Z267⟩,⟨Z1032,(R Z5386 u117 117),Z1032,Z1032⟩,⟨Z1895,Z6134,Z1895,Z1895⟩,⟨(R u57 Z3034 57),Z6855,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z482,Z4816,Z7769,Z482⟩,⟨(R u121 Z1271 121),(R Z5524 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,Z6961,Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z4954 u100 100),Z609,Z609⟩,⟨(R u84 Z1429 84),(R Z5715 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3619,Z7102,Z3619,Z3619⟩⟩,⟨⟨Z811,(R Z5233 u60 60),Z811,Z811⟩,⟨(R u65 Z1701 65),Z5960,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),Z6723,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3809,(R Z7270 u116 116),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7278,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z5256 u60 60) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,Z5972,Z1714,Z1714⟩,⟨Z2665,Z6732,Z2665,Z2665⟩⟩,⟨⟨Z291,(R Z4545 u60 60),Z7588,Z291⟩,⟨Z1047,(R Z5395 u60 60),Z1047,Z1047⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6152,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3055 121),(R Z6861 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z487,(R Z4825 u63 63),Z7775,Z487⟩,⟨(R u121 Z1280 121),(R (R Z5531 u63 63) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6352,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3430,Z6975,Z3430,Z3430⟩⟩,⟨⟨(R Z625 u15 15),Z4961,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1447,(R Z5731 u63 63),Z1447,Z1447⟩,⟨(R u112 Z2428 112),Z6538,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3635,Z7118,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4011,Z7357,(R u1 Z36 1)⟩,⟨Z899,Z5287,Z899,Z899⟩,⟨Z1758,Z6006,Z1758,Z1758⟩,⟨(R u126 Z2818 126),Z6759,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4695 u117 117),(R Z7616 u116 116),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5429 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1959,Z6198,Z1959,Z1959⟩,⟨(R u126 Z3205 126),Z6889,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z522,(R Z4858 u63 63),Z7818,Z522⟩,⟨Z1326,(R Z5575 u60 60),Z1326,Z1326⟩,⟨(R u108 Z2217 108),(R Z6394 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3469,Z7001,Z3469,Z3469⟩⟩,⟨⟨(R Z673 u30 30),(R Z4996 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1497,Z5762,Z1497,Z1497⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6584,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3675,Z7149,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,Z7447,(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z5326 u63 63),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,Z6056,Z1790,Z1790⟩,⟨(R u57 Z2945 57),Z6796,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4750 u63 63),Z7692,(R u65 Z422 65)⟩,⟨Z1125,(R Z5463 u63 63),Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,Z6907,Z3322,Z3322⟩⟩,⟨⟨Z560,(R Z4882 u63 63),Z560,Z560⟩,⟨Z1363,(R Z5663 u100 100),Z1363,Z1363⟩,⟨(R u108 Z2284 108),Z6440,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3530,Z7044,Z3530,Z3530⟩⟩,⟨⟨Z695,(R Z5034 u60 60),Z695,Z695⟩,⟨Z1592,(R Z5795 u63 63),Z1592,Z1592⟩,⟨Z2563,Z6634,Z2563,Z2563⟩,⟨Z3722,Z7193,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4337,(R Z7486 u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z1013 84),Z5367,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,Z6108,Z1834,Z1834⟩,⟨(R u121 Z2961 121),Z6840,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z467,Z4793,Z7743,Z467⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5497 u60 60),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2089 57),Z6304,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z6939,Z3378,Z3378⟩⟩,⟨⟨Z586,(R Z4935 u60 60),Z586,Z586⟩,⟨Z1392,(R (R Z5686 u63 63) u100 100),Z1392,Z1392⟩,⟨Z2347,(R Z6486 u116 116),Z2347,Z2347⟩,⟨Z3589,Z7075,Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5206 u60 60),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u1 Z1666 1),(R (R Z5837 u60 60) u63 63),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6688,Z2620,Z2620⟩,⟨Z3783,Z7250,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R Z7290 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z5262,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5980,Z1726,Z1726⟩,⟨(R (R Z2690 u20 20) u60 60),Z6739,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4583 u60 60),Z7592,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5407 u63 63),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1925,Z6168,Z1925,Z1925⟩,⟨(R u121 Z3059 121),(R Z6867 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z491,(R Z4841 u100 100),(R Z7785 u116 116),Z491⟩,⟨Z1291,(R Z5540 u60 60),Z1291,Z1291⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6362,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3439,Z6981,Z3439,Z3439⟩⟩,⟨⟨Z631,(R Z4967 u100 100),Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5742 u63 63),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6548,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3645,Z7130,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4043 u60 60),Z7377,(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5298,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1762 u100 100),Z6020,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6771,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4729 u60 60) u63 63),(R Z7641 u116 116),(R u7 Z340 7)⟩,⟨Z1107,(R Z5445 u100 100),Z1107,Z1107⟩,⟨Z1965,Z6208,Z1965,Z1965⟩,⟨(R u126 Z3209 126),Z6893,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z535,Z4863,Z7824,Z535⟩,⟨Z1337,(R Z5580 u63 63),Z1337,Z1337⟩,⟨(R u108 Z2223 108),Z6408,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3475,Z7008,Z3475,Z3475⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5011 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5775 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,Z7155,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z87,Z4211,Z7455,Z87⟩,⟨(R u84 Z952 84),(R Z5338 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6068,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2949 121),Z6810,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4775,Z7707,(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R Z5471 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6260,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,Z6912,Z3328,Z3328⟩⟩,⟨⟨(R Z571 u44 44),(R Z4894 u117 117),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1370,(R (R Z5668 u100 100) u117 117),Z1370,Z1370⟩,⟨Z2310,Z6448,Z2310,Z2310⟩,⟨Z3545,Z7048,Z3545,Z3545⟩⟩,⟨⟨Z701,(R Z5045 u60 60),Z701,Z701⟩,⟨(R u32 Z1611 32),(R Z5807 u117 117),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6646 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3739,(R Z7200 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4383,Z7512,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5374,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1873,Z6116,Z1873,Z1873⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6845,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,(R Z4798 u63 63),(R Z7752 u116 116),Z473⟩,⟨(R u57 Z1244 57),(R Z5502 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),Z6318,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3385,(R Z6944 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u108 Z590 108),Z4944,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1397,(R (R Z5697 u63 63) u100 100),Z1397,Z1397⟩,⟨(R u126 Z2384 126),Z6496,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3595,(R Z7080 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u32 Z770 32),Z5214,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1680,(R (R Z5859 u63 63) u117 117),Z1680,Z1680⟩,⟨Z2634,(R Z6710 u116 116),Z2634,Z2634⟩,⟨Z3799,Z7257,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7300,(R u65 Z21 65)⟩,⟨Z859,(R Z5267 u63 63),Z859,Z859⟩,⟨Z1736,Z5988,Z1736,Z1736⟩,⟨(R (R Z2741 u54 54) u61 61),Z6745,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4619 u63 63),Z7597,(R u7 Z302 7)⟩,⟨Z1076,(R (R Z5413 u60 60) u117 117),Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),Z6178,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6875,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z503,(R (R Z4847 u60 60) u100 100),Z7798,Z503⟩,⟨(R Z1312 u58 58),Z5551,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2177 108),Z6372,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3446,(R Z6990 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z641 79),Z4973,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1475,(R (R Z5749 u63 63) u117 117),Z1475,Z1475⟩,⟨(R u79 Z2443 79),(R Z6562 u116 116),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3656,(R Z7135 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,Z7404,(R u1 Z44 1)⟩,⟨Z910,(R (R Z5308 u60 60) u117 117),Z910,Z910⟩,⟨Z1767,Z6028,Z1767,Z1767⟩,⟨(R u120 Z2920 120),Z6780,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4740,Z7652,(R u7 Z344 7)⟩,⟨Z1113,(R (R Z5450 u100 100) u117 117),Z1113,Z1113⟩,⟨Z1971,Z6222,Z1971,Z1971⟩,⟨(R Z3258 u128 128),Z6898,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z547,Z4868,(R Z7835 u116 116),Z547⟩,⟨Z1341,(R Z5653 u100 100),Z1341,Z1341⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6416,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3501,(R Z7020 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z684,(R Z5017 u117 117),Z684,Z684⟩,⟨(R u126 Z1546 126),(R Z5782 u63 63),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),Z6610,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3707,(R Z7161 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4275,Z7468,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),(R Z5354 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,Z6076,Z1819,Z1819⟩,⟨(R u121 Z2953 121),Z6820,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,(R Z4780 u117 117),Z7733,Z450⟩,⟨(R u7 Z1141 7),(R Z5479 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨Z3353,Z6923,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4900 u63 63) u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1377,(R Z5674 u100 100),Z1377,Z1377⟩,⟨(R (R Z2320 u46 46) u61 61),Z6462,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z7060,Z3564,Z3564⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5050 u63 63),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5816 u60 60) u63 63),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2607 u116 116),Z6656,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,(R Z7213 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,(R Z4491 u100 100),(R Z7529 u116 116),Z247⟩,⟨Z1025,(R Z5380 u60 60),Z1025,Z1025⟩,⟨Z1888,Z6128,Z1888,Z1888⟩,⟨Z3018,Z6849,Z3018,Z3018⟩⟩,⟨⟨Z479,(R Z4811 u60 60),Z7760,Z479⟩,⟨(R u121 Z1265 121),(R Z5521 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6330,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3412,Z6952,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4950 u60 60),Z599,Z599⟩,⟨Z1423,(R (R (R Z5707 u60 60) u63 63) u100 100),Z1423,Z1423⟩,⟨(R u126 Z2391 126),Z6512,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3611,Z7088,Z3611,Z3611⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5223 u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u65 Z1695 65),(R (R (R Z5871 u60 60) u63 63) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6716,Z2657,Z2657⟩,⟨Z3805,Z7265,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,Z7322,(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R Z5276 u63 63),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6754,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4675,Z7605,(R u7 Z310 7)⟩,⟨Z1088,Z5420,Z1088,Z1088⟩,⟨Z1951,Z6188,Z1951,Z1951⟩,⟨(R u126 Z3197 126),Z6885,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z517,Z4853,(R Z7806 u116 116),Z517⟩,⟨Z1317,Z5561,Z1317,Z1317⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨Z3454,Z6995,Z3454,Z3454⟩⟩,⟨⟨Z653,(R Z4978 u63 63),Z653,Z653⟩,⟨Z1485,Z5756,Z1485,Z1485⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6570,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3666,(R Z7143 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,Z7427,(R u65 Z64 65)⟩,⟨Z935,Z5316,Z935,Z935⟩,⟨Z1779,Z6040,Z1779,Z1779⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6786,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4745,Z7661,(R u1 Z398 1)⟩,⟨Z1119,Z5456,Z1119,Z1119⟩,⟨Z1975,Z6230,Z1975,Z1975⟩,⟨Z3317,Z6902,Z3317,Z3317⟩⟩,⟨⟨Z552,(R Z4874 u60 60),Z552,Z552⟩,⟨Z1351,(R Z5658 u100 100),Z1351,Z1351⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6424,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3519,(R Z7034 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z690,Z5023,Z690,Z690⟩,⟨(R u32 Z1555 32),Z5790,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 Z2547 121),(R Z6622 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7176,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z159,(R Z4299 u117 117),Z7476,Z159⟩,⟨(R u84 Z1004 84),(R (R Z5361 u60 60) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,Z6092,Z1825,Z1825⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4788,Z7738,Z459⟩,⟨(R u7 Z1148 7),(R Z5484 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6294,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩,⟨⟨(R u108 Z581 108),Z4927,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1388,(R (R Z5679 u63 63) u100 100),Z1388,Z1388⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,⟨Z3570,Z7069,Z3570,Z3570⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5196 u100 100),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5830 u60 60),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2612 u116 116),Z6672,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3776,Z7227,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4507 u60 60) u100 100),(R Z7564 u116 116),Z268⟩,⟨Z1038,(R Z5388 u60 60),Z1038,Z1038⟩,⟨Z1897,Z6136,Z1897,Z1897⟩,⟨(R u121 Z3045 121),Z6856,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z483,Z4818,Z7770,Z483⟩,⟨(R u121 Z1274 121),(R Z5526 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z6342 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,Z6965,Z3424,Z3424⟩⟩,⟨⟨Z618,Z4955,Z618,Z618⟩,⟨(R u84 Z1434 84),(R Z5716 u63 63),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2412,(R Z6528 u116 116),Z2412,Z2412⟩,⟨Z3620,Z7107,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z5234 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6724,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3823,Z7272,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40132 ok40132)
