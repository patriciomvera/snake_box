import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s25140 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959418) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 9150612004428334268512) (lf 55528357437477) (lf 55528357437477)) (lf 12396716473473078771728) (lf 17114800375)) (node (node (lf 221195) (lf 100065759100952) (lf 221195) (lf 221195)) (node (lf 95668988559498) (lf 7453250292487068925960) (lf 95668988559498) (lf 95668988559498)) (lf 12691900407449987481624) (lf 3178785)) (node (node (lf 10134659219) (lf 1080963977402253352) (lf 10134659219) (lf 10134659219)) (node (lf 171531867324440) (lf 6125039689778361270292) (lf 171531867324440) (lf 171531867324440)) (lf 15504023779) (lf 3359067)) (node (node (lf 50031738724379) (lf 12214288436) (lf 50031738724379) (lf 50031738724379)) (lf 13356277897) (lf 876621) (lf 116557561364508))) (node (node (node (lf 1204359) (lf 1117012563684425818) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 5534653800828964536328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1745107) (lf 16712122584)) (node (node (lf 385041) (lf 8412724187497681911832) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 8781623031379431981064) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 3260715)) (node (node (lf 117108257235077) (lf 8855473075661373751336) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551833759) (lf 1071938082557460500) (lf 140200551833759) (lf 140200551833759)) (lf 125909249589412) (lf 3342697)) (node (node (lf 2214846487) (lf 1026940568519524404) (lf 2214846487) (lf 2214846487)) (lf 99739700883462732043010058) (lf 110621361578709332567638062) (lf 1008898684568207400))) (node (node (node (lf 10000343173) (lf 1080990361923141643) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 7969669054559328321544) (lf 2751782949) (lf 2751782949)) (lf 118761551708356) (lf 3187075)) (node (node (lf 1302663) (lf 125351036813340) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 8781316788803793485836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12913153249393756454942) (lf 3162431)) (node (node (lf 10671562903) (lf 128655075131436) (lf 10671562903) (lf 10671562903)) (node (lf 14161600707) (lf 972865487422292000) (lf 14161600707) (lf 14161600707)) (lf 1108016365720846502) (lf 3416479)) (node (node (lf 12819095703) (lf 1080976072969683020) (lf 12819095703) (lf 12819095703)) (lf 44535388872717) (lf 140203773485231) (lf 126453166161964))) (node (node (node (lf 1630343) (lf 7822176175558769311768) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 7010501413119470108680) (lf 7046832169) (lf 7046832169)) (lf 16577716375) (lf 3293455)) (node (node (lf 5436219409) (lf 1053934678895329320) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 7969759128750899150860) (lf 105015642841255) (lf 105015642841255)) (lf 53332690018385) (lf 3195211)) (node (node (lf 2214797321) (lf 1117009263874179116) (lf 2214797321) (lf 2214797321)) (node (lf 125907840311429) (lf 8781541985277836836906) (lf 125907840311429) (lf 125907840311429)) (lf 13282196222757368004648) (lf 981868290979348504)) (node (node (lf 1008894837821472912) (lf 9150611993433217990732) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 7449731143) (lf 16175186128) (lf 128652189450292)))) (node (node (node (node (lf 155659) (lf 1080976068271767559) (lf 155659) (lf 155659)) (node (lf 125905424130211) (lf 8855491123045232099428) (lf 125905424130211) (lf 125905424130211)) (lf 16174948559) (lf 17114783975)) (node (node (lf 1269899) (lf 1026904284635496472) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 7453277314084833198088) (lf 26941055131685) (lf 26941055131685)) (lf 1843417) (lf 3293473)) (node (node (lf 10403111059) (lf 8855355982071061905448) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 720657311219318804) (lf 1564735) (lf 1564735)) (lf 15772475619) (lf 3277151)) (node (node (lf 981871590588432522) (lf 123157516910644) (lf 981871590588432522) (lf 981871590588432522)) (lf 14564335813) (lf 925741) (lf 126450682527755))) (node (node (node (lf 1597579) (lf 1080987064931844192) (lf 1597579) (lf 1597579)) (node (lf 127004935774371) (lf 7453115184498247565320) (lf 127004935774371) (lf 127004935774371)) (lf 1794259) (lf 69826438225983)) (node (node (lf 385055) (lf 9150611964845915668504) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 6051198665889813790732) (lf 11879702695) (lf 11879702695)) (lf 122610245066955) (lf 3260721)) (node (node (lf 954846693886673028) (lf 12214239276) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819243169) (lf 6125039693076896153626) (lf 12819243169) (lf 12819243169)) (lf 61029942616135) (lf 3309935)) (node (node (lf 4228112411) (lf 1053967664244621364) (lf 4228112411) (lf 4228112411)) (lf 129206509478091) (lf 140203907735787) (lf 1053934681110429736))) (node (node (node (lf 11074117765) (lf 1144040757645852683) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 6272586614173472079880) (lf 26940786663433) (lf 26940786663433)) (lf 118761551593620) (lf 3178761)) (node (node (lf 1695919) (lf 125351036878876) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 6125012663782550487052) (lf 16174686383) (lf 16174686383)) (lf 140202833862875) (lf 3326271)) (node (node (lf 12282224791) (lf 954875276826345516) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 7969759141945038684196) (lf 1613893) (lf 1613893)) (lf 62129454243941) (lf 136348770959367)) (node (node (lf 53328528777241) (lf 1080989267109216356) (lf 53328528777241) (lf 53328528777241)) (lf 114362968260748) (lf 9372026984762366017710) (lf 12214919220))) (node (node (node (lf 9740061023700435124228) (lf 8633832914803465977880) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92919941079177) (lf 738665112659066888) (lf 92919941079177) (lf 92919941079177)) (lf 1108007568621060246) (lf 3227927)) (node (node (lf 14026940557) (lf 918826688061014056) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 792710507210866700) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401457315920) (lf 3211601)) (node (node (lf 88520954929301) (lf 1080987063388209196) (lf 88520954929301) (lf 88520954929301)) (lf 12027736546106338197510) (lf 61030076604459) (lf 1026904287253135384)) (node (node (lf 2886000675) (lf 9150611997831264501844) (lf 2886000675) (lf 2886000675)) (lf 14966989007) (lf 16174940336) (lf 112162400952396)))) (node (node (node (node (lf 548883) (lf 1026937272601968724) (lf 548883) (lf 548883)) (node (lf 1026913085091496068) (lf 9372063007504822370404) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 132506252353741) (lf 16577781943)) (node (node (lf 80999653353768227677749252) (lf 918834389742878744) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 7305793433487435923464) (lf 1433647) (lf 1433647)) (lf 15101272277) (lf 3211559)) (node (node (lf 14161240211) (lf 8412724196293774934056) (lf 14161240211) (lf 14161240211)) (node (lf 1432213954964602910) (lf 7969732111551181389844) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 15772442787) (lf 3440993)) (node (node (lf 18143888236557) (lf 136351656640564) (lf 18143888236557) (lf 18143888236557)) (lf 118761216065732) (lf 1957999) (lf 136348770959388))) (node (node (node (lf 7158066364012550996100) (lf 1035953265466703883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 5903624711100845686792) (lf 127005875364007) (lf 127005875364007)) (lf 14698569875) (lf 140204310388959)) (node (node (lf 1187979) (lf 92361929850908) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 7010429357724455305228) (lf 12819226795) (lf 12819226795)) (lf 122060489244874) (lf 3473717)) (node (node (lf 10256524826167014998022) (lf 128649974415404) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4765294659) (lf 7969732114849716273178) (lf 4765294659) (lf 4765294659)) (lf 131407143526599) (lf 3252619)) (node (node (lf 6375858207) (lf 1080990361923141684) (lf 6375858207) (lf 6375858207)) (lf 8043708269824413548682) (lf 132507192058063) (lf 1116985075625295912))) (node (node (node (lf 13221798021) (lf 1144050654123114616) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 7453178234893030866952) (lf 57727112241161) (lf 57727112241161)) (lf 14967054487) (lf 3293449)) (node (node (lf 2214731789) (lf 1117009263874179100) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 6051252709085342334988) (lf 16174686353) (lf 16174686353)) (lf 15101321375) (lf 3227973)) (node (node (lf 18143619768329) (lf 1035940071326973996) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369543875) (lf 792723701350400036) (lf 15369543875) (lf 15369543875)) (lf 62129454243881) (lf 83572212203544)) (node (node (lf 10625756950164884652048) (lf 1117024661198012528) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5436465227) (lf 9372022478413690945710) (lf 116557292929076))) (node (node (node (lf 11342520453) (lf 83566373732376) (lf 11342520453) (lf 11342520453)) (node (lf 792726454291169416) (lf 7305658325498614562824) (lf 792726454291169416) (lf 792726454291169416)) (lf 1777753) (lf 3162395)) (node (node (lf 11879587985) (lf 1035920280117477416) (lf 11879587985) (lf 11879587985)) (node (lf 1107986125593821334) (lf 7969669061156398088212) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025179297) (lf 3342673)) (node (node (lf 119307817394313) (lf 1117018059967332396) (lf 119307817394313) (lf 119307817394313)) (lf 1630403) (lf 129207851638955) (lf 1053925885017407512)) (node (node (lf 15235063971) (lf 8855491114249139077204) (lf 15235063971) (lf 15235063971)) (lf 16040714443) (lf 2023603) (lf 126456052113510)))) (node (node (node (node (lf 1138821) (lf 1026940571136852058) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9150666053121420951658) (lf 1368103) (lf 1368103)) (lf 16174948497) (lf 8121032793)) (node (node (lf 112159850864778) (lf 1116992773347541016) (lf 112159850864778) (lf 112159850864778)) (node (lf 7449485359) (lf 8781541966586139164680) (lf 7449485359) (lf 7449485359)) (lf 16711950553) (lf 3326247)) (node (node (lf 46731190542357) (lf 8855464068462118993960) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325175) (lf 7969786154746709934100) (lf 17114325175) (lf 17114325175)) (lf 13134550210374361710628) (lf 3457381)) (node (node (lf 1279039888305635340) (lf 1080976068271767604) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 118761216065672) (lf 69826572574799) (lf 92368305291304))) (node (node (node (lf 4630585349) (lf 1117018061242564708) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447494) (lf 5903633718300100444168) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1531272257522515988) (lf 140204243271870)) (node (node (lf 1695889) (lf 3490021404) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 7674512144379207122956) (lf 16040583343) (lf 16040583343)) (lf 999919527894007962) (lf 3277113)) (node (node (lf 1252017190627065862) (lf 112162400469036) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 13624713411) (lf 8781415875692177211418) (lf 13624713411) (lf 13624713411)) (lf 135805726941351) (lf 3449251)) (node (node (lf 14966595743) (lf 136351656640570) (lf 14966595743) (lf 14966595743)) (lf 44535388921925) (lf 140203773485287) (lf 112159246352428))) (node (node (node (lf 581639) (lf 756688303235072024) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 7969714090555602108424) (lf 2751766537) (lf 2751766537)) (lf 14967005335) (lf 3162383)) (node (node (lf 3288473609) (lf 100066832777256) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 7969714092754625363980) (lf 12282388643) (lf 12282388643)) (lf 17114587343) (lf 3260743)) (node (node (lf 48929945346057) (lf 1144026463994478636) (lf 48929945346057) (lf 48929945346057)) (node (lf 13758931077) (lf 7969786166841337839658) (lf 13758931077) (lf 13758931077)) (lf 66527500738601) (lf 100065759813656)) (node (node (lf 15100813471) (lf 8634031101774372962380) (lf 15100813471) (lf 15100813471)) (lf 5302214727) (lf 62129856716849) (lf 123154631229492))) (node (node (node (lf 11342651529) (lf 1026904284635430936) (lf 11342651529) (lf 11342651529)) (node (lf 58827831877675) (lf 747672311913824264) (lf 58827831877675) (lf 58827831877675)) (lf 1549304248956297300) (lf 3375389)) (node (node (lf 1204243) (lf 918834390816620584) (lf 1204243) (lf 1204243)) (node (lf 8120606761) (lf 6272586620770541846548) (lf 8120606761) (lf 8120606761)) (lf 123709957996704) (lf 3178841)) (node (node (lf 972861642219094152) (lf 1117021358502264876) (lf 972861642219094152) (lf 972861642219094152)) (lf 1892551) (lf 129207784521898) (lf 1116976279800709144)) (node (node (lf 12013887651) (lf 8855464095949909688410) (lf 12013887651) (lf 12013887651)) (lf 1712209) (lf 135255098540210) (lf 136351656763512))))) (node (node (node (node (node (lf 155653) (lf 1026932874555457612) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 8855473106447699329120) (lf 55528894308389) (lf 55528894308389)) (lf 12396716473473078755344) (lf 16712130791)) (node (node (lf 352267) (lf 918817891967991832) (lf 352267) (lf 352267)) (node (lf 1053937981793255562) (lf 7969759126551875895304) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 15101272277) (lf 3211553)) (node (node (lf 10403094675) (lf 1116992774421282856) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 6272613642368306118676) (lf 34638576050203) (lf 34638576050203)) (lf 15772459235) (lf 3391835)) (node (node (lf 85231410240267290920763402) (lf 112162400469044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14564335815) (lf 876589) (lf 123154362794012))) (node (node (node (lf 1335431) (lf 1026943869671735392) (lf 1335431) (lf 1335431)) (node (lf 10847144907794660253702) (lf 5682227753418909384712) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 14698586323) (lf 16712122584)) (node (node (lf 647185) (lf 9150593950447406153752) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 5534689831825006821388) (lf 7449468967) (lf 7449468967)) (lf 1558297154224275482) (lf 3178801)) (node (node (lf 83572884127876) (lf 9150620980841263448104) (lf 83572884127876) (lf 83572884127876)) (node (lf 1144019320927797406) (lf 7969687076654419230742) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 125909249589412) (lf 3162479)) (node (node (lf 4228128799) (lf 1026943867054456884) (lf 4228128799) (lf 4228128799)) (lf 99740291179273090748661770) (lf 110621361578709332299202606) (lf 1026913083346157608))) (node (node (node (lf 11074084997) (lf 1080990363735162982) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 8191029983444245594120) (lf 22542605918217) (lf 22542605918217)) (lf 118761551708308) (lf 3195139)) (node (node (lf 1695879) (lf 131948911886364) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795094032) (lf 5682272791614206427148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 12913288357932668928030) (lf 3244351)) (node (node (lf 12282175639) (lf 131953610063916) (lf 12282175639) (lf 12282175639)) (node (lf 15235342531) (lf 6272640672762163413028) (lf 15235342531) (lf 15235342531)) (lf 1071983720075411622) (lf 3359103)) (node (node (lf 14966579351) (lf 1117004869988712524) (lf 14966579351) (lf 14966579351)) (lf 114912724082885) (lf 140203773452495) (lf 128652189450284))) (node (node (node (lf 1122313) (lf 8264898033328603856920) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 7305649318299359805448) (lf 57727649128457) (lf 57727649128457)) (lf 16577519767) (lf 3326223)) (node (node (lf 9731940489) (lf 1080956277062205480) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 765688909446594572) (lf 100617327796375) (lf 100617327796375)) (lf 53332690018337) (lf 3244363)) (node (node (lf 48930482233353) (lf 1080983764853276716) (lf 48930482233353) (lf 48930482233353)) (node (lf 8412670172895966150788) (lf 972870984980430890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282196226605860044840) (lf 1008889885857349639)) (node (node (lf 1335331) (lf 8855491109851092566092) (lf 1335331) (lf 1335331)) (lf 7449862223) (lf 16175186096) (lf 131950724382772)))) (node (node (node (node (lf 286731) (lf 1117004867103031372) (lf 286731) (lf 286731)) (node (lf 125905424130181) (lf 9150639028225121796196) (lf 125905424130181) (lf 125905424130181)) (lf 15101206733) (lf 2089207)) (node (node (lf 1400971) (lf 1080947480969248792) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 792708308187611144) (lf 26941055131661) (lf 26941055131661)) (lf 15101272217) (lf 3326241)) (node (node (lf 12013723795) (lf 9150503887250951602216) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 6272631656766815633428) (lf 69823216705567) (lf 69823216705567)) (lf 15504007363) (lf 3293535)) (node (node (lf 119857371897994) (lf 125356540198964) (lf 119857371897994) (lf 119857371897994)) (lf 14027366537) (lf 827469) (lf 126453166161948))) (node (node (node (lf 1335443) (lf 1117015861950873696) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 7969624018563054534664) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 1720444884563640414)) (node (node (lf 647199) (lf 8855473066865280729112) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 6124985642184786214924) (lf 12819243183) (lf 12819243183)) (lf 122610245066907) (lf 3309873)) (node (node (lf 116558232961156) (lf 112155286732844) (lf 116558232961156) (lf 116558232961156)) (node (lf 1450145) (lf 6272613645666841002010) (lf 1450145) (lf 1450145)) (lf 61029942616103) (lf 3342703)) (node (node (lf 6375596059) (lf 1080989262411497524) (lf 6375596059) (lf 6375596059)) (lf 120410282221763) (lf 132507192090831) (lf 1080956277062172679))) (node (node (node (lf 13221601413) (lf 1080992562758418538) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 6493947543058389352456) (lf 57727649128487) (lf 57727649128487)) (lf 14564352199) (lf 3211529)) (node (node (lf 7600842271574581133446) (lf 136347495333916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879653521) (lf 6272586616372495335436) (lf 11879653521) (lf 11879653521)) (lf 123710025195679) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 981896874993221676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55531042086981) (lf 765702103586127908) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 83572212072472)) (node (node (lf 53328528777233) (lf 1117018064128245860) (lf 53328528777233) (lf 53328528777233)) (lf 112713499443340) (lf 8855513644349823500462) (lf 12214951988))) (node (node (node (lf 9740061028098481635332) (lf 8855193843688383250456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 8781388844198808289288) (lf 97318121824393) (lf 97318121824393)) (lf 1108004269683425430) (lf 3277079)) (node (node (lf 10805715081) (lf 954855485616848936) (lf 10805715081) (lf 10805715081)) (node (lf 855784546461073558) (lf 972854492306014220) (lf 855784546461073558) (lf 855784546461073558)) (lf 1585320401457315872) (lf 3244369)) (node (node (lf 84122774184073) (lf 1117015860944044076) (lf 84122774184073) (lf 84122774184073)) (lf 1468229558381068294) (lf 131407411962059) (lf 1035911486239457304)) (node (node (lf 11208532131) (lf 8634112170965712289876) (lf 11208532131) (lf 11208532131)) (lf 16040730831) (lf 1666396739890462770) (lf 123157517230176)))) (node (node (node (node (lf 548899) (lf 1035944469373550603) (lf 548899) (lf 548899)) (node (lf 1026913085091496068) (lf 9150639029324633423974) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 132505178579089) (lf 2023607)) (node (node (lf 112709673787525) (lf 954863186761908248) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 7453376393276635529224) (lf 3288719403) (lf 3288719403)) (lf 123709622493337) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 9150593959243499175976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719070832476190) (lf 7969759133148945661972) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1876069) (lf 3490145)) (node (node (lf 15944730714125) (lf 125351036928052) (lf 15944730714125) (lf 15944730714125)) (lf 972891882010476680) (lf 62129856929895) (lf 139647305891868))) (node (node (node (lf 1089541) (lf 1035953267949748324) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 6272559592575707807752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1744981) (lf 140204310388927)) (node (node (lf 1187975) (lf 92362466721820) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 7231790286609372577804) (lf 16040452267) (lf 16040452267)) (lf 122060489244826) (lf 3506485)) (node (node (lf 10256524826167014998022) (lf 131948911951916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 738675008263716890) (lf 5033730115) (lf 5033730115)) (lf 131407143526567) (lf 3375481)) (node (node (lf 10805829787) (lf 1080992560946430004) (lf 10805829787) (lf 10805829787)) (lf 8634004080183119200394) (lf 132507192058031) (lf 1116985075893731368))) (node (node (node (lf 73735) (lf 83565836730392) (lf 73735) (lf 73735)) (node (lf 3288670245) (lf 7969687068957837836296) (lf 3288670245) (lf 3288670245)) (lf 16577667271) (lf 3326217)) (node (node (lf 3288473613) (lf 1035947767908483100) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 6125039685380314759180) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14967070927) (lf 3162439)) (node (node (lf 2214797335) (lf 1053954470104891436) (lf 2214797335) (lf 2214797335)) (node (lf 125907840311491) (lf 972867686445547556) (lf 125907840311491) (lf 125907840311491)) (lf 66527500754985) (lf 83571943833624)) (node (node (lf 10625756950164884619280) (lf 1117018059967332410) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 5436465223) (lf 1974385) (lf 116557561364532))) (node (node (node (lf 92919001391241) (lf 100065759035416) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919873962120) (lf 7453232278088559411208) (lf 92919873962120) (lf 92919873962120)) (lf 66526963769429) (lf 3195163)) (node (node (lf 14027071633) (lf 1080956277062271016) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220062870) (lf 5903651739295679725588) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025113761) (lf 3391829)) (node (node (lf 720660063086346376) (lf 1053968763756265516) (lf 720660063086346376) (lf 720660063086346376)) (lf 15503777987) (lf 130857656139978) (lf 1080947482513244184)) (node (node (lf 11476983971) (lf 9371999948313946046548) (lf 11476983971) (lf 11476983971)) (lf 14966972615) (lf 1859795) (lf 126456051843083)))) (node (node (node (node (lf 1204357) (lf 1035947767908483083) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 9372063010803357253738) (lf 56628003282983) (lf 56628003282983)) (lf 8855446076609906966672) (lf 1693419988264484952)) (node (node (lf 112159649513604) (lf 8412634115505134338072) (lf 112159649513604) (lf 112159649513604)) (node (lf 3154468903) (lf 7674755336560062316552) (lf 3154468903) (lf 3154468903)) (lf 15101272217) (lf 3162411)) (node (node (lf 46732801155093) (lf 9150611973642008690728) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325167) (lf 7674755343157132083220) (lf 17114325167) (lf 17114325167)) (lf 125909316706469) (lf 3178857)) (node (node (lf 1279038238836817932) (lf 1117004865827602484) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 118761216049288) (lf 69826438324327) (lf 100066833522728))) (node (node (node (lf 2483134469) (lf 1144039659006836836) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 6272568599774962565128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1531272257522401300) (lf 140204243140798)) (node (node (lf 1302667) (lf 12214173724) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 7969660049559096819724) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3309881)) (node (node (lf 100615582834835) (lf 116560447045676) (lf 100615582834835) (lf 100615582834835)) (node (lf 14161584323) (lf 7969786158045244817434) (lf 14161584323) (lf 14161584323)) (lf 131407143297191) (lf 3506553)) (node (node (lf 10671579287) (lf 954875283403079756) (lf 10671579287) (lf 10671579287)) (lf 44535388921869) (lf 131407411994831) (lf 112159514787884))) (node (node (node (lf 1122439) (lf 819747501359038488) (lf 1122439) (lf 1122439)) (node (lf 7046766629) (lf 6125057697579801018376) (lf 7046766629) (lf 7046766629)) (lf 14161600663) (lf 3211535)) (node (node (lf 5435957257) (lf 918826688060948520) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 7969732107153134878732) (lf 12282388627) (lf 12282388627)) (lf 17114587295) (lf 3293511)) (node (node (lf 5972893719) (lf 1026937269984591916) (lf 5972893719) (lf 5972893719)) (node (lf 15369674949) (lf 792726999885283370) (lf 15369674949) (lf 15369674949)) (lf 66528037642281) (lf 83572212318232)) (node (node (lf 10805780625) (lf 8634085144969901506636) (lf 10805780625) (lf 10805780625)) (lf 6375989323) (lf 7584161873) (lf 125353654517812))) (node (node (node (lf 6198790635083801870468) (lf 1053925882802307096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90067113590792198824411146) (lf 6494019600652427411464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1549291054346960920) (lf 3391773)) (node (node (lf 1543675923) (lf 1008906383364194344) (lf 1543675923) (lf 1543675923)) (node (lf 8120606745) (lf 7453178241490100633620) (lf 8120606745) (lf 8120606745)) (lf 1013431976446263456) (lf 3227993)) (node (node (lf 972865490711134344) (lf 1117024657037197356) (lf 972865490711134344) (lf 972865490711134344)) (lf 15503777987) (lf 1071985919098699946) (lf 1143997877296545816)) (node (node (lf 15235113123) (lf 9150612001129799385178) (lf 15235113123) (lf 15235113123)) (lf 62128917192781) (lf 8523817079) (lf 136351656796280))))) (node (node (node (node (node (lf 286725) (lf 1035940071326973963) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8855473108646722584676) (lf 55528894341157) (lf 55528894341157)) (lf 14027448525) (lf 2040055)) (node (node (lf 614411) (lf 954846689523826712) (lf 614411) (lf 614411)) (node (lf 128654538793098) (lf 8191120055436793167880) (lf 128654538793098) (lf 128654538793098)) (lf 1777877) (lf 3244321)) (node (node (lf 12013707411) (lf 1026913080728567848) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814563866) (lf 7453205263087864905748) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15369789635) (lf 3440987)) (node (node (lf 85232590957989897410068490) (lf 116560447045684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14027382921) (lf 925797) (lf 123154631229468))) (node (node (node (lf 1204363) (lf 1035951068658057312) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 6272523563778688778248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14295916739) (lf 2040024)) (node (node (lf 385035) (lf 8486529178191163850776) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 5682263784414951669772) (lf 7449600047) (lf 7449600047)) (lf 1558297154224209946) (lf 3211569)) (node (node (lf 954846693886673028) (lf 8855491090059883266088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564849) (lf 738672809240461334) (lf 1564849) (lf 1564849)) (lf 15369535652) (lf 3260783)) (node (node (lf 6375612447) (lf 1117015860944044084) (lf 6375612447) (lf 6375612447)) (lf 99740291233317385788735498) (lf 110621361574202983892762670) (lf 1035920280117379083))) (node (node (node (lf 13221568645) (lf 1117019159478976523) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 6051225685288554807304) (lf 57727112241189) (lf 57727112241189)) (lf 972894631594852500) (lf 3252619)) (node (node (lf 1433759) (lf 136347495268380) (lf 1433759) (lf 1433759)) (node (lf 11879702697) (lf 7969669056758351577100) (lf 11879702697) (lf 11879702697)) (lf 12913288357382577569822) (lf 3277119)) (node (node (lf 100615985488019) (lf 136351656640556) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161633475) (lf 6494001601647080685604) (lf 14161633475) (lf 14161633475)) (lf 1108012517094375590) (lf 3383707)) (node (node (lf 14966841503) (lf 1117012566570106970) (lf 14966841503) (lf 14966841503)) (lf 114362968260804) (lf 140203773452463) (lf 131950724382764))) (node (node (node (lf 79790579942186610048679940) (lf 8412471985918548705304) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 7453223270889304653832) (lf 7046766601) (lf 7046766601)) (lf 1108007568621060294) (lf 3162391)) (node (node (lf 10805715085) (lf 1116985074618040360) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 8781415867995595816972) (lf 105015642742935) (lf 105015642742935)) (lf 53332689952801) (lf 3342667)) (node (node (lf 5972959257) (lf 1117012562409111596) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 972891875701358672) (lf 1630279) (lf 1630279)) (lf 13282196226605860028456) (lf 1008889888475185176)) (node (node (lf 2617548835) (lf 9150639015030982262860) (lf 2617548835) (lf 2617548835)) (lf 14027448523) (lf 132507124760752) (lf 136348502523956)))) (node (node (node (node (lf 548875) (lf 1008922873824018516) (lf 548875) (lf 548875)) (node (lf 92370051022980) (lf 9150666049822886068324) (lf 92370051022980) (lf 92370051022980)) (lf 16174948557) (lf 17114783927)) (node (node (lf 1663115) (lf 1116976278525083672) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 7305766411889671651336) (lf 24741897609229) (lf 24741897609229)) (lf 2040025) (lf 3195173)) (node (node (lf 14161207443) (lf 8412670153098246389800) (lf 14161207443) (lf 14161207443)) (node (lf 1432179320012783646) (lf 6493992585651732906004) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15504007331) (lf 3318163)) (node (node (lf 981871590588432522) (lf 126456051843124) (lf 981871590588432522) (lf 981871590588432522)) (lf 14564237449) (lf 827437) (lf 128652189450268))) (node (node (node (lf 1597587) (lf 1117015862219309152) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 8190984947447971807240) (lf 127005875314855) (lf 127005875314855)) (lf 1728659) (lf 1720444884563640382)) (node (node (lf 647215) (lf 8855491081263790243864) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 6272559594774731063308) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 3326257)) (node (node (lf 116558434312324) (lf 116553870114860) (lf 116558434312324) (lf 116558434312324)) (node (lf 12752126112) (lf 7453205266386399789082) (lf 12752126112) (lf 12752126112)) (lf 57731273252903) (lf 3482023)) (node (node (lf 4228112407) (lf 1117018059967332404) (lf 4228112407) (lf 4228112407)) (lf 129206375243971) (lf 132507192090799) (lf 1080956277062172683))) (node (node (node (lf 11074183301) (lf 1117021359777448042) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 7010456377123196321800) (lf 2751782921) (lf 2751782921)) (lf 14564352151) (lf 3227913)) (node (node (lf 1187857) (lf 128655075131420) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 7453178237092054122508) (lf 16174686377) (lf 16174686377)) (lf 15101321423) (lf 3547567)) (node (node (lf 1253401) (lf 1008918473160097836) (lf 1253401) (lf 1253401)) (node (lf 11953940561512599404548) (lf 8781415881189735350308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273498665) (lf 756688309341978648)) (node (node (lf 10625473221738958618640) (lf 1080992565644099690) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 114362968211596) (lf 9372026984762365821102) (lf 9328607284))) (node (node (node (lf 9740061028098951421958) (lf 9150341748868272947224) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318121808009) (lf 6272640657369000624136) (lf 97318121808009) (lf 97318121808009)) (lf 1108007568620961942) (lf 3293463)) (node (node (lf 11879456905) (lf 1008898681950601256) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220161190) (lf 5903633724897170210836) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1585320401054597152) (lf 3260753)) (node (node (lf 88520954929289) (lf 1053967664244621356) (lf 88520954929289) (lf 88520954929289)) (lf 1468229558850871302) (lf 131407411962027) (lf 1035911484024225803)) (node (node (lf 11476967587) (lf 8855473099850629562452) (lf 11476967587) (lf 11476967587)) (lf 13893198023) (lf 2023651) (lf 125356540485732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009265149542484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 9150666050922397696102) (lf 125355399856260) (lf 125355399856260)) (lf 16175079633) (lf 2039929)) (node (node (lf 79174300680324) (lf 1026920780799967256) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719399) (lf 7969885227341442498568) (lf 3288719399) (lf 3288719399)) (lf 16711885013) (lf 3260711)) (node (node (lf 1220629) (lf 8486529186987256873000) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 765693307493105684) (lf 12819292335) (lf 12819292335)) (lf 7047258181) (lf 3514795)) (node (node (lf 18143888187405) (lf 1026932871938015284) (lf 18143888187405) (lf 18143888187405)) (lf 114362498449544) (lf 69826572574827) (lf 92368305225768))) (node (node (node (lf 872488965) (lf 1053967666459263076) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 7969660047360073564168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 48933972369477) (lf 140203773386943)) (node (node (lf 1302673) (lf 1026913080728420380) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 7305577262904345001996) (lf 12819226791) (lf 12819226791)) (lf 122060489179290) (lf 3522869)) (node (node (lf 1252013892092182534) (lf 136347495333932) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 5033746499) (lf 7453250302382673575962) (lf 5033746499) (lf 5033746499)) (lf 127008828350631) (lf 3408249)) (node (node (lf 10805829783) (lf 1117024657037197364) (lf 10805829783) (lf 10805829783)) (lf 8634058124478159274122) (lf 140203907735759) (lf 9328558124))) (node (node (node (lf 188423) (lf 100065758904344) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 693629116385280008) (lf 26940786647049) (lf 26940786647049)) (lf 14564253847) (lf 3195149)) (node (node (lf 5435957261) (lf 1117018059967332380) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 6272613637970259607564) (lf 1466419) (lf 1466419)) (lf 17114587355) (lf 3211591)) (node (node (lf 48930482233367) (lf 1080976068271767596) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295867589) (lf 8781415882289246978086) (lf 14295867589) (lf 14295867589)) (lf 66528037642341) (lf 83572212269080)) (node (node (lf 10625756950164750401552) (lf 1144040757645852730) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 6376005711) (lf 62129856913489) (lf 119856096297012))) (node (node (node (lf 10268844169) (lf 918817891967926296) (lf 10268844169) (lf 10268844169)) (node (lf 96768366002312) (lf 7969741112153366380552) (lf 96768366002312) (lf 96768366002312)) (lf 53332287332377) (lf 3277083)) (node (node (lf 14027202705) (lf 1116985074618105896) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 6051225691885624573972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709958062288) (lf 3424597)) (node (node (lf 7969714099905612644488) (lf 1117019159478976556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1695943) (lf 130857656139946) (lf 1080947482781679640)) (node (node (lf 12013854883) (lf 9372026969911710318676) (lf 12013854883) (lf 12013854883)) (lf 16040714439) (lf 1859763) (lf 128655075401834)))) (node (node (node (node (lf 1335429) (lf 1053962168901124186) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 9372063014101892137072) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1728595) (lf 16712122584)) (node (node (lf 139275) (lf 9150503878454858579992) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 7969903241739952013320) (lf 4228243499) (lf 4228243499)) (lf 16711884953) (lf 3195179)) (node (node (lf 46732801187861) (lf 9371972902526925963304) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325151) (lf 909808495569223700) (lf 17114325151) (lf 17114325151)) (lf 15369781444) (lf 3228009)) (node (node (lf 1302559) (lf 1026937269984591924) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 61030076833839) (lf 918826692289069096))) (node (node (node (lf 4630814725) (lf 1053968763756265483) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 7231799291609604079624) (lf 1384489) (lf 1384489)) (lf 117112149942421) (lf 140203706269886)) (node (node (lf 1433739) (lf 112155286667292) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 8191020978444014092300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69825498701915) (lf 3359035)) (node (node (lf 10268893331) (lf 123157516910636) (lf 10268893331) (lf 10268893331)) (node (lf 15235326147) (lf 7969849208440028119066) (lf 15235326147) (lf 15235326147)) (lf 135805189808295) (lf 3187075)) (node (node (lf 12819095707) (lf 1008918478931624012) (lf 12819095707) (lf 12819095707)) (lf 42336231399437) (lf 131407411994799) (lf 125353654517804))) (node (node (node (lf 1237127) (lf 756688304174596120) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 6272631650169745866760) (lf 57727112224777) (lf 57727112224777)) (lf 16577716423) (lf 3244303)) (node (node (lf 3288604689) (lf 1026913080728453160) (lf 3288604689) (lf 3288604689)) (node (lf 100067571941522) (lf 738667311682322444) (lf 100067571941522) (lf 100067571941522)) (lf 9371954918371161129118) (lf 3342663)) (node (node (lf 2214797333) (lf 1053958868151468076) (lf 2214797333) (lf 2214797333)) (node (lf 14295801989) (lf 8781442906086034505770) (lf 14295801989) (lf 14295801989)) (lf 13282196226605860044900) (lf 918817896196046872)) (node (node (lf 15100813465) (lf 8634103159368411021388) (lf 15100813465) (lf 15100813465)) (lf 7449731147) (lf 62129454063665) (lf 126450682724363))) (node (node (node (lf 1138699) (lf 1080947480969183256) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 7010528434717234380808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1549304248486494232) (lf 3440925)) (node (node (lf 1812111379) (lf 1026920781873709096) (lf 1812111379) (lf 1812111379)) (node (lf 8120508441) (lf 693635713455046676) (lf 8120508441) (lf 8120508441)) (lf 123709555343520) (lf 3277145)) (node (node (lf 972865490711117960) (lf 1144046255204073516) (lf 972865490711117960) (lf 972865490711117960)) (lf 14027382981) (lf 925803) (lf 9328558108)) (node (node (lf 1351717) (lf 8486529217773582450784) (lf 1351717) (lf 1351717)) (lf 12396644407632502292496) (lf 8121147495) (lf 125353654517818))))) (node (node (node (node (node (lf 548869) (lf 1053954472319729740) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 9150621013826612281444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15101206735) (lf 16712130743)) (node (node (lf 1155211) (lf 1008889885857579032) (lf 1155211) (lf 1155211)) (node (lf 128654337392778) (lf 8781415865796572561416) (lf 128654337392778) (lf 128654337392778)) (lf 14564368537) (lf 3277089)) (node (node (lf 14161191059) (lf 8412634124301227360296) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 7969714097152671875092) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15369789603) (lf 3490139)) (node (node (lf 86871821664394) (lf 119858981978164) (lf 86871821664394) (lf 86871821664394)) (lf 14564253833) (lf 925773) (lf 125353654517788))) (node (node (node (lf 1335435) (lf 1035951066443415563) (lf 1335435) (lf 1335435)) (node (lf 100616656707747) (lf 7305541231908302716936) (lf 100616656707747) (lf 100616656707747)) (lf 14295916691) (lf 2089087)) (node (node (lf 647179) (lf 8855464059666025971736) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 5903624713299868942348) (lf 11879702699) (lf 11879702699)) (lf 1558295504352788506) (lf 3244337)) (node (node (lf 116558434312338) (lf 9150666016837537234984) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564833) (lf 6051252716781923729434) (lf 1564833) (lf 1564833)) (lf 1892455) (lf 3285391)) (node (node (lf 2080595991) (lf 1035953265466703924) (lf 2080595991) (lf 2080595991)) (lf 120410416455883) (lf 132507192090855) (lf 1035920282600914984))) (node (node (node (lf 10000375941) (lf 1117019160754192486) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 6125012661583527231496) (lf 3288670247) (lf 3288670247)) (lf 117112082825364) (lf 3318163)) (node (node (lf 1695903) (lf 12214239260) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 6051225687487578062860) (lf 132503030849705) (lf 132503030849705)) (lf 15101321435) (lf 3309887)) (node (node (lf 12282159251) (lf 136347495383084) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 747687705076613156) (lf 15235375299) (lf 15235375299)) (lf 1108016365720617126) (lf 3506559)) (node (node (lf 1318945) (lf 1053967669344944228) (lf 1318945) (lf 1318945)) (lf 936861435992506508) (lf 9372026984762366017742) (lf 136348770959404))) (node (node (node (lf 9739988966106397196292) (lf 8486258962213521129496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824421) (lf 7969732104954111623176) (lf 97318121824421) (lf 97318121824421)) (lf 999917878626533526) (lf 3211543)) (node (node (lf 11879456909) (lf 100066832842792) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 7969786150348663422988) (lf 135802505322663) (lf 135802505322663)) (lf 53332287299617) (lf 3178833)) (node (node (lf 5972893705) (lf 1053965465221333036) (lf 5972893705) (lf 5972893705)) (node (lf 1468216364241534982) (lf 999917871512141912) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1925227) (lf 1008889885857349643)) (node (node (lf 2885984291) (lf 9150666036628746534988) (lf 2885984291) (lf 2885984291)) (lf 14027448519) (lf 132507124760752) (lf 136348770959412)))) (node (node (node (node (lf 286739) (lf 1008922874092453972) (lf 286739) (lf 286739)) (node (lf 125355601207458) (lf 9372026978707803340900) (lf 125355601207458) (lf 125355601207458)) (lf 14027432081) (lf 2023655)) (node (node (lf 42334217805837) (lf 1143997876691959832) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 7969849198544423469064) (lf 26941055082509) (lf 26941055082509)) (lf 1777817) (lf 3162407)) (node (node (lf 12013756563) (lf 8412697174696010661928) (lf 12013756563) (lf 12013756563)) (node (lf 1432213954964701214) (lf 7010501419716539875348) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 15772442819) (lf 3342687)) (node (node (lf 18143888236565) (lf 131953610063924) (lf 18143888236565) (lf 18143888236565)) (lf 14564335753) (lf 630829) (lf 131950724382748))) (node (node (node (lf 1597603) (lf 1144037459715145824) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 5534689829625983565832) (lf 127005875298467) (lf 127005875298467)) (lf 14698569923) (lf 1720444884563509310)) (node (node (lf 81605370723245044590002182) (lf 9150666008041444212760) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 6493920523659648335884) (lf 11745452199) (lf 11745452199)) (lf 120410684874907) (lf 3375413)) (node (node (lf 1237015) (lf 125351036878892) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 7969714100451206758426) (lf 1597507) (lf 1597507)) (lf 61029808136231) (lf 3359091)) (node (node (lf 6375596055) (lf 1144039658134208564) (lf 6375596055) (lf 6375596055)) (lf 129207314784459) (lf 140203907735783) (lf 1080956278874701864))) (node (node (node (lf 13221666949) (lf 1117024658312331376) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 7305604282303086018568) (lf 7046766631) (lf 7046766631)) (lf 14967054535) (lf 3260681)) (node (node (lf 1140957193) (lf 136351656640540) (lf 1140957193) (lf 1140957193)) (node (lf 132503030800529) (lf 7969687071156861091852) (lf 132503030800529) (lf 132503030800529)) (lf 17114603743) (lf 3195205)) (node (node (lf 1677910037) (lf 1026932871938015276) (lf 1677910037) (lf 1677910037)) (node (lf 14295802051) (lf 7969786163542802956324) (lf 14295802051) (lf 14295802051)) (lf 66528037642343) (lf 756688309610414104)) (node (node (lf 87046200935750735069642768) (lf 1117021362663129194) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1695823) (lf 9372026984762097385646) (lf 112159514787892))) (node (node (node (lf 10268778629) (lf 9371702677753190219800) (lf 10268778629) (lf 10268778629)) (node (lf 96768366002340) (lf 6494001586253917896712) (lf 96768366002340) (lf 96768366002340)) (lf 1108007568218308758) (lf 3326231)) (node (node (lf 14026940553) (lf 1026913080728518696) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161174) (lf 6272568606372032331796) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025179345) (lf 3293521)) (node (node (lf 119307280507017) (lf 1080989262411497516) (lf 119307280507017) (lf 119307280507017)) (lf 12027736546106338197510) (lf 131407411765419) (lf 1035911486507892760)) (node (node (lf 12013838499) (lf 9371981933915436531796) (lf 12013838499) (lf 12013838499)) (lf 14966972619) (lf 2023635) (lf 125356540518500)))) (node (node (node (node (lf 1106053) (lf 1008926172358901850) (lf 1106053) (lf 1106053)) (node (lf 125355601207428) (lf 9372063008604333998182) (lf 125355601207428) (lf 125355601207428)) (lf 15101206673) (lf 8121147497)) (node (node (lf 918813498284261508) (lf 1080963976328511512) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 8191246156226359771144) (lf 4228259887) (lf 4228259887)) (lf 14564368537) (lf 3309863)) (node (node (lf 29139004497941) (lf 8634103139577201721384) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292319) (lf 8781415872393642328084) (lf 12819292319) (lf 12819292319)) (lf 57731139018789) (lf 3539297)) (node (node (lf 10477894764999764770828) (lf 1053954470104891444) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 118760544960648) (lf 69826572574823) (lf 92368036855848))) (node (node (node (lf 2483101701) (lf 1080989264223535204) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 5682272789415183171592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1531272257522516036) (lf 140204243271902)) (node (node (lf 1433745) (lf 1116985074618007580) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 7453151215494289850380) (lf 16040452263) (lf 16040452263)) (lf 120410617757850) (lf 3178809)) (node (node (lf 1252017190694215686) (lf 12214288428) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 13356277955) (lf 7969759136447480545306) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 3424633)) (node (node (lf 12819112095) (lf 128655075131450) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 140203907735727) (lf 12214951980))) (node (node (node (lf 319495) (lf 1116976278524887064) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 7453205256490795139080) (lf 57727649128485) (lf 57727649128485)) (lf 14967005383) (lf 3244301)) (node (node (lf 2214731785) (lf 92362466754600) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 7453205258689818394636) (lf 3959857203) (lf 3959857203)) (lf 14967070879) (lf 3227975)) (node (node (lf 1677910025) (lf 1117004865827602476) (lf 1677910025) (lf 1677910025)) (node (lf 15369609413) (lf 792724800862027814) (lf 15369609413) (lf 15369609413)) (lf 62129454227497) (lf 100065759780888)) (node (node (lf 10805829785) (lf 8412670172889455689804) (lf 10805829785) (lf 10805829785)) (lf 7449747535) (lf 62129856913457) (lf 123154362794036))) (node (node (node (lf 11342585993) (lf 954846689523761176) (lf 11342585993) (lf 11342585993)) (node (lf 96768365985928) (lf 8191102041038283653128) (lf 96768365985928) (lf 96768365985928)) (lf 66526426865689) (lf 3293467)) (node (node (lf 7674638256168252833928) (lf 1144006672784982056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557105689) (lf 6125012668180596998164) (lf 3557105689) (lf 3557105689)) (lf 123709958062240) (lf 3539285)) (node (node (lf 972865490711134356) (lf 1080992560946429996) (lf 972865490711134356) (lf 972865490711134356)) (lf 15503843527) (lf 130857655943338) (lf 1116976279532273688)) (node (node (lf 15235080355) (lf 8486511200076538052698) (lf 15235080355) (lf 15235080355)) (lf 16040845519) (lf 1728691) (lf 131953610285168)))) (node (node (node (node (lf 1597573) (lf 1080983766665396314) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 5460866824533992112136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6107603027) (lf 2040054)) (node (node (lf 253969) (lf 9150539907251877609496) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 8191264170624869285896) (lf 7449468971) (lf 7449468971)) (lf 1794139) (lf 3244331)) (node (node (lf 117108257235091) (lf 8634112146776456478760) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833775) (lf 972858890352525332) (lf 140200551833775) (lf 140200551833775)) (lf 15369781412) (lf 3309929)) (node (node (lf 2214846491) (lf 1117009263874179124) (lf 2214846491) (lf 2214846491)) (lf 58829979623499) (lf 110620845065368920025317422) (lf 981877087072370728))) (node (node (node (lf 9463472261) (lf 1053968765970890854) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 7453160220494521352200) (lf 26940786663461) (lf 26940786663461)) (lf 119311307415701) (lf 1148553160883421374)) (node (node (lf 1695883) (lf 116553870049308) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126824) (lf 666609717644263436) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 69825498701855) (lf 3506491)) (node (node (lf 100615985504407) (lf 125356540198956) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624729795) (lf 8781415878990712094752) (lf 13624729795) (lf 13624729795)) (lf 1108016365720846534) (lf 3219847)) (node (node (lf 14966579355) (lf 1053954475205410892) (lf 14966579355) (lf 14966579355)) (lf 5436448837) (lf 140203773485263) (lf 126450682658827))) (node (node (node (lf 1368199) (lf 7527028270378879615000) (lf 1368199) (lf 1368199)) (node (lf 3288670217) (lf 6493992579054663139336) (lf 3288670217) (lf 3288670217)) (lf 14966907031) (lf 3260687)) (node (node (lf 5436088337) (lf 1035920280117411880) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 7453250294686092181516) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1843297) (lf 3162443)) (node (node (lf 1677893641) (lf 1080980466318344236) (lf 1677893641) (lf 1677893641)) (node (lf 15369543813) (lf 7969876238833885413418) (lf 15369543813) (lf 15369543813)) (lf 13282160193960349040680) (lf 954846693215076376)) (node (node (lf 15100813457) (lf 8855464088253328293964) (lf 15100813457) (lf 15100813457)) (lf 6375989319) (lf 132507191877809) (lf 126453166161972))) (node (node (node (lf 106507) (lf 1116976278525018136) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 7305676339897124077576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1549304248956297240) (lf 3522845)) (node (node (lf 1812127763) (lf 1053942379637981224) (lf 1812127763) (lf 1812127763)) (node (lf 171527303921688) (lf 6051252713483388846100) (lf 171527303921688) (lf 171527303921688)) (lf 6913040483) (lf 3342681)) (node (node (lf 1269787) (lf 1144050653250650156) (lf 1269787) (lf 1269787)) (lf 14564253893) (lf 876645) (lf 112159514787868)) (node (node (lf 29140078370853) (lf 8855464099248444571744) (lf 29140078370853) (lf 29140078370853)) (lf 12396716465226540220432) (lf 8523800679) (lf 126450682773515))))))
set_option maxRecDepth 524288 in
private def p25140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb438c45eb8e8a17aa365c6cb0e551c7e36587208e1f1b2c38746ff8d961bfa378c6cb0de11c3638687288e131c3438f46bb8e1a1aea37ec7270e111b3e39386fc8d731c9c35c46878e4e1a1a00ac73f00291a3639f86ce8c871cfc34645eb8e5e17aa00ac64300292f3e06b8053179d314e18181a9053a0c3260dc05718a52f7607f805517b9304e02f8c1280f7016c03d4b9d81162e725cfc08b173d2e6e0458b9a876302341d8409b810e026a5b9c05f16e508ce02f8232876702341d9423b80be08ea11bc05f046d08d602f82348473017c11c428181160a02141c08b05050a16045828496eb022c5ba428781160a1a0a5c05d0295025e04380968133021c04c4189811206220c3c089030d2da602f8b68979f306c0324169836a01740b48bce80db139c0364c6f8a1e00c204ac08701292c1602e81b502da052a56bcad70322063c55b4ad795ae064c5824c6d852e1a9606e82bc8ceb020c0d483030cea060a34ec6a50d39305e0d48057182d13c60dc84f103c12f0e1248bc28ceb19d413f4c2f89ba1a8621484b68ceb1a8433a46c78e1a1b1a5e1c0d918651a4e1508057035230bc3498bc28d870a840d4830317860c4c349c6930e621b0a372c6cb0dc92e5e0218b9698d710341e246718e7a19c2634c07f01a60a3c01d809098cf02240df8c5e98cb06d4065421183d6084232fc37908d5196e32d827e844b015c11240af8cbe02ba631c49b09f9318607a83e70195317e07a8c5d87d2032a62dc41509f931660418c0498af1b4c3244c15982a074a62ac335187d2f8e5f180ae98a70a6c5e14c5181ea1b5a627c6d50dc31cfc37046d781160a9c065465980a602bc32c873d0c9201a400282168cbb18a42624067815e196432e873d0e62192436b8067000e0d9a626c2e506450ed604683b49813017c15480ca80db01b460481d2989706a404080ff1809312620780ca987703641ec8c3a988f0f440298bf486d3014c1b44c45815e196439e86e707fd310e029800700cd198e33180ae988318a4189413380a605440994c3f8ad20e9261ec4e516f930ee131864580a6191261cc659015d193632687310d4e0b0a61bc05300d930d605786590e7a19240344217842e087a619c1570d2d30c65c882c2985f0c0c1864c2d980e1a9a615c15101ae092414a86969853014c0334c2780a600e40334c2589ca10025e6c19d18451a5e0298bef0e1a1a5c10e800f000a2f325f7c0530ca219b45f74be397c6088a611c62906211b1639386c497ab02bc5ea81d298430ab42e846d18e621b4236ec6cb0db9307e0f6820c96fb02bc2008b7d0cb1307615685e0983730240e64c1983d6083232bcc070cad305e07f813084f70c0c13d4b6f80be2dba60acbe90d091a8639386a097ef021c0738bf698270aa41194b6f85522dba381c7410e05198633080ae8de71d043794bad837a0c8a3a1c7450e862eb203dc0eb02da01ea608c3eb0195303e1fb84dc8c8f038c323465b815e196c34e469b8e7a1a6a277c4ef08d530360f4852f0449302e398869298131a14603c7310c99301602a8be7815e2f9c09c46bd8e8a1af2601c69d0d4a0b0232ac73f0ca930065df82c097ff1a8c1614bf7809202525f2c73f0d392f8e5f286928d1f015c5fb4647810e00fc04a46418d1e1a5c32086470c921b6c5f14bfd8cba02ba322c0af0cb2197432086450c921b5c5f1cbe300d12fee39886d697f31a5c38686da97ef07a410f4bf5866a0dba5f9c15717792fc602a80d904be055c334c0af0cb2197432086450c9219a45f7c065000604c2352c73f0d492fb604683e501952fae5f380ae97d31cc43344be78cd22f96398865c8d57191c3554be3800e0da2332c73d0cc92f4e02a8bd297c3015401b80d702a22ef603280af177a19225efc7270ce92f265e4868e97bb069c0984bdb8e7a1a3a5ecc05b00f519ce39f86728da71cf43694bd7815e19cc32dc73f0cb52f565de8680831702240c54bd381fe2f46057865d0c8a19a40994bcf8202052a335c66b0e4e1a525e6c13100ca2f2e3328bc98e7a19225e3c6470d2d2f1615a82f0842f1a5c05786470cc1083e107801d042d0636044818c978707a410e418d821206325e0c2bd177f02bc3518bbd8e7a19625ddc0b5016e0c8a5dcc05f056a2dbe0f582328c5b17ec3168b6f0c35007e00f802f04192ede044818c976b16bc31c4bb38c26050c16c82ee97630d54220461d83ea07dc2fc4495892a1872039c07302f52ebe0a182f0975b17ec3174bab8832032a5d4c6070c412e9e0f88030974b181424686208e73104c2f346f58e721bd25d1c6030c3d1c063a2870097430b4416480ca973f0ac41404b9d855e0a0a39bc3af07891c4639b87390e212e6e0f682809733117c22b8112972f016c076826d00f511b619f846c972b02341f6833f07692e4e080812297231a3c39e86a28d831cf43604b8b971611aa5c7c6d9171b1c9c3354b8b8372182c26e4b89817e030c01841f183de07c42fc4b878bc217a41568b8587ee032a5c1c0eb036a05b40f04b81893218925bfc6d316fb1cf4373446d811a0fb41d8446788da17bc2334b7b86fa119a5bbc08d06722dda5bcc1b909e60fa426e4b7787860f941d84b7583e60a025b9c53b16d12dc6203841701952dbe3998b6d8e8a1d0a0c4c11103112dae499858313652da60f982af0475) (q (ReplayFast.packedGroup 6 0xdb266bc48d0769333615081b117f905660ac8136997b13842614beb81e206dc0654bd181e206e406548f5854e2e6a424c0eb108b010c5ec47438e861cca418c05d10610eee1dd83b9156521066668366907b2aec0ac8aa290630184233482781e6039455c481b87a6335c1b648138ad231ba402c53b0475195e32b80908fbb15a42d047bf81160ac406540fb81f603fc55247a580aa2f423c4c051006109f614981e7051209f23b6c3e10a520dba3a3c1a117d604da38bc2a904d60b4a382c7050e2e23d42ab89ac8e2f156c2aa88ee8e0b26d44798559135519ee24e86248bb713ac38987468b53181c30f448d885212ca096c103030d049e096801b024d0276246809c894f0d5c28e409d813a1894422448d813a123442244a588461102223c4911a0d0c1621184428333077427e4115875e32f204ec5a9013a1cd43818115104e33bc402873316da19ec18288490bf60204042807f0f7e1e242c485830332210441e81c7082213e425d862b094a164440d83af1061045608a83490f7e160c2ed4115810a027439a870301020454223881319ca206c239873316da1bcc1828849086e107467788050e0a17ec28183af096234242b94447894e0d6c223467f84de140c15b85d089db184c23743bf8c260bba0cbc2cd0bc5027604e8cf5091e1db204eccf9104e045418288490bf6112440984730c361e943c48cf50eda209c2398115013a003400080a7010201fc03c817d038e1f7408e8197077e19fc38b84ec99f333e4685444986b6112267cc49b19f1342e67c81dd022a05f403c87a49a13164425d862a9a0f108422147a58f4a0be43ee47ff859a31c228ac49108810c1e309814305dd045608a808101061ffc28a87dd060e19e2418c58d0b0620c441e85030ae534161d784b09a07184c0a18d01891e11a267fc6130286121c2344cfd86b6147267dc50700611456040807f0a29129e0408085083a108c2534cf98eda33d617d87dc8e0b33d441e46f58dee19fc0cd467d883e1c1437a84388bb732a441e451583361e221dfc67d0dea10ec2ed83bf0a2a0ffc1a6868d0dd133de2838505006133d62c187be894f129c40d4cf3837a061a678c5b7019533be2c787be8fe70d6c2204707821e061a35fc37d08810c1618285a9906216343df43058ffe1efc3f98081010a020c2c785830b12201441e88410a0616a42b986370c7212ec18483af060a206c35f8707094933b61588b9a99d7140c28f430785ae1af41834ce985ae0c1a673c1ed05051fce30687f299cb107c2534bad85622eb231fc60b0c7d338e02b86db17f62f1c5fe800b043d338604283dd0e29337e04380e50195337600d820c812f012c04b431386060c4a66dc33519b30dbc66bcc5700d133560dc80f318b91c9e02a8727171e04e2669c03901b2098c0344cd18a1215ca667c03906de333662b8c28807f00fc04b4ccb855a177c1f585ca9993042458244d389a610a425844ab837604240c3418989560622663c5090b9933162ea85290b3d330e30586389983126c27d4bcf83462f3a65fc1ad026132f621484c7096132ee0a5845102f932e630c856298df0a240f38c028d3f0a6c0f483030d3d14de2888c6e8a6314c429b85f88687122426784f486830d0c1a085f8996f1b741b3465b81060a74181865a97932f2410f4c17982e19ac10e4cb597ea087a659c03700d51a7e34f827e996301740e080ca995f182c267863a995b194c37884009957070c0a54a9b8bbe2a6a654c5030a39329e2d48576972701045c94ca58d2a328e5c6813698cb01746324ca18d0a301c6144671806a30a20c1c303053a19c434d8183001e09fa0c1c3030352060a64fc02704192e160e28b84993b173c2e68c9b8a1215e25d8c48508422ec264cc33106cd325e2d580ca992b0cc4296836a992713cc0f04c91843e323e009836e991b0a5429585d70b3d2e1615c8b849917140c2bc4c898a1215125c9c16b1725321e38a86630c921b74034800706cd321635582c2990707c410a4c2b8d321b741b5469f98561a7a640c5d9058531fe2968c7d86620dba63dc60b0c6d31e6080814a98ef10542f44c75857231ce1fa80ca98e310342f44c038526300c13e4c61980e30da62ac3d30e29312e17d8750987f0af45f086a6867b0cf419d85f89877019461ccbcb17b903f60c980fc9857302c60d4c2582a22f7233ac0e901290bce30982ec81fb03f433a42eb85d617c41794c0d84462fd65fc836e97c718641804be1980e01a2036c05300d9085e02b82168e8b015c5f14741810a30ea320c0590c811cfe0d08be08ceb0a7433a46c380ae1b0a13dc08304f51cf61ea8c248e630a5c161472f810a30fa396c08518a919761f1865c8e570a84625472980b23032393c3db17e91c8e0308c60826706840994721834230aa1b4c3d306d101a6029806880cb014c032406b80a601aa0c1c0810305087602b821c84fb020c13e4185810206121b5c05906d5024603f8090874702141d1436780b20d9a1b7c05906dd0db602c836c8443015c110421f80ae087a111c057044504e602a8138826b015409a413780aa04da098c05502610e8604283a084ff020c13f43a5810a0e9233dc7410cf51c76398871c8df71cc437d47158e7a30e236fc73d0e451b3639e86de8d6b1b3435a467f8d9a19fa389c7150e251c1e38a87068e33) (ReplayFast.packedGroup 6 0x149428f836119f5307660e85e8984330842f44de98c220bc21acc2cf058e032a049c09306b1379e024809a9a7f0d1469f4d9b9ae6150c2f28d9b16dd37862bf8de09bcb160c2c0892a9bc710542f049dd93ba16342c5895293bb25b42c789dc9bc3160c2c0894e9bbf348c28e4ddd867e0fb41d94ddb872201141cc49018c1617e2388c2f91201186e1da83e5079913ae27587110c35223e17e888e9bb310ac0184dd7828636ba6eac42d0061374e2a78d309ba317cc2f684649b9f0d5c6934dcd869214724f8c5970a9e18b2315c5ff0b2e18aa4f5c9f10b2e27aa6e5c2a1186527b62ca859b13d9372621685f89b8f10b40a384ec988b0384622486985f60be443449ef8b2627ba6e2c40d06ae0e523a3c0550e8d370e17d82f910b537060bb838d02e536fe0e3832c86b3103c1ac83cc9b7b0acc2e64cbb838632ea32dc1a90cb501b606d806c9b77036c6524d9787e2365a5e7c161179d310e06d8c429aaf0a5c6ab4c33849a30ca6a3c2971a8d36e62148d02990303846404ccd80ae333265ec3d51979206e06d881a8e4f06bc3934313853a0c4a662c3e11989305e1508c1697870a545e14d4583563512672c1af02712fae1f08ce48feb0aac5f5448b89161fd213dc29d04f51cf606f873c8e6303743984db787ba1cba396c3d90e5919760d8865c8e530a7c3944c1984d230626c9c1bf1b25362e0df8d8a8d7f182c35f4c4d8382313238bc0ed0e2d201615b880495f3163c57c4189837e06225bac2af16e936d629786409b6712142204db18632352a6d7c48f08cd36b6154823880cf019c000800d108108de0f582369b571c54006836699b333641104da98bea15126d3c1510a8d36965e58c289b4717dc1784c19808630625b7c26716dd3686198836a81d303a404c4d9f851231b2320ccd90c8136760f282410439361e1fb81c50c6a137269ec1e91a792cbe26a848c95b3361c56c8b2e9b371844280853e8caf00d432b4ca589ce1002460c0ad0156329410e40e383ca0a8410e403f81c600fa1a5c8bd11820d2c45f412d837e04b26ccc50d0061365e2b78cd6973b07cc5ce4d9585421d1232bc0cf0cae01921a6c03d0a2e0d326c9c3ef095a1372459c50f075a15ca458c8b1116622e410188c0916707fc10088c8916322c445a820511650d1e046805d05d20b8c30e85f9068e00c26c8c60f0a7d17260f5823a8b8f171c06485c89b1f0aa411a4d8d852e03845bec5dd16f9012e025809495e328d40ab8af09aa314bc6a8423f83ca08fa6c5c4ad176d36260d080dd0f49361e0ca818f159d36160d781309b07184c17a4d818a5a092c14a80dd19c60dbc00680131aa935fe030805f0c1e1512387c70f0cdd35f60f482168d1f0a6c347423f847e35526bdc1550342074a6bcc28d14f535de36c8bfb1aeb2e345fe8009026135ce280851e9ae317cc2f6846a95172a2c53c454785421a5a2a1c5470bda150a6b7c1a1154517ee2fd862a9adb0ebc2b94bd3834e2f4a6b4c60b1ad13366009800519b135ae01c8c29069a1a343254a3980ba016c51c4ccf8662333a6b3c0c30182018402e8d6709b935a6030805d084211aa663c545198e151a6b3c42908d528e65768a3902ba28be0a98a2e94730174576805b146328e40a78a3095db05840af815715d93596112866b02712a2e11f8a8a8c03180430f4d6380c2017c6b0c5010a89357e02f805d06320baa6aec1e51ab71b6c5e382209887193c36c8c4306cd35662b785710a7d355e12382c29aab0a5410b46418c82087a6a9c1e51aa30a8c10f4be197c21baa2bdc5090af5313615a8c4c9a9f02e405b86350ba1353619c83b09a97183431c4d498c3a08ca6a3c261058535162508184988306c41528c409a87069c07f81389a8301540d786609a7f0d1c2fc4d3d85360892269c04f06c610fc1cc43a7874e134a69dc319195d34e61f8856b068e0eca69bc4ab08d11afe267848309ea108435f84649a6b017c11a8027019534ce439808f10a934c62fe861a9a5f184c2fc4d2d8c1a0c6431d4d2b836e1efa694c5fb0c35349e280851c9a4b184c2324d2386a20d7c0184d218096026a64dc08d0116326a68fc8470aa21eca5e4cbc900d1347603c82769a2b02340458d149a3710341e44bb58c122ed2310c4990c4134660ee81249a2f0b342f447d38b1e1f4a68ac5ed0af1344e03c848f06f20e5a688c2cd0b4e178a66dc07902f52cae20583c895f30234045858b0b021ef464587c295ab2bfc0c88aa888230234043841107912b2e13c88028993023404484c90969200e0458acb100606440c98b0290072b2c043808b155a063c56a47d3811a022c2c1858d10051e0620f84388ebf02340448af88def1bdc3c08755023a1d7a3c0c119022e1f4a37bc74b0efa046c3c046b58d6a1bda57cc423096d2b2e043808b01122b2c595819515f1201e1ec8cda9007201c6458802994f0234044842909aa12e241fc83f0b061f02425c08d0116329a3e2c7c5109616243e147c58afa160c3e247af8ab215543d747f583ba343a3dbc7b7011a022c2c1858d1a221fd2251c4bd09451a8604680890d41344664587ee9a1f133c27b4ad983262b62686c2af03e608d2685cc271a132f2c0984cf984ce30620fdc2a903d6099c11a41f983f207ec2fc4c4f87b20cd41b78c4f074933d61ee8cef866a14bc1b74ce58a5e))) (q (ReplayFast.packedGroup 6 0x11ea591c191029a048c0808ca1164500d60c88034967b0c246df4b3185160a3c5248ced148900d60688a53006a30a432786510d0e1aac0e980a903462cf41928b3b04be0af4145828f166e33b45984ca182c6055451b4b2381a2294c59180350342054465081d29beb0f946fa4a2f837e061a0aec15d145d39a63558730945f071c5768a2e9ccf0b941964bbf85322efc640469f95622a94555869f15593996017802d05ba0cf2731c1a1182a04c25e0c08305260a245e04e6185260b0a72fc1c707160e3427e4e5d960a006c03d4e5783e60abc1194d5d8a56354c34c871f0abd338e2968d5d06dd2eae671836f001a004c10b45a587c616921d7c3af096d254615b8238910b050c0bd47b9974a255c3dc89550aaa253c2a789510a02397449587bb05f621d449c8079045a184444282ed04ea1514178831505960ddc65847b99cba1ee43dd89391cae21d403c82cd032e17a413a8c35056e10245d54e5d974a255c49582f911b539661e883fe9caf24ac5d282fb12ad374e02882149b7b17dc2f884689aff08b41754c5d8a12150261ac1d710630c5c196467f859a35cc2f485e30a3e0fac33f482f80a2223a415c053186920a613481eb04650d361dc834c904b0f7c64c481781de016c0e28c5c901b022c15780ca8fdb0f643f5c33506cd1fa60848d8a8fcb15bc6de47d78a0615d23e8c21504e51e8619481728f07017c02d82748ecb0364034462b8c9e30a2302c17b0245053e17d87568187181430987f9029e184c2f787c90186018402e805b05f61d5c243817b10622e2c2528bb106b61fa42c587ec829f1814315805d00b6008400b87650f061f943e884730f421d4c094814e8f430174399c05b0042005c39947838eca1e0c309805d00b6008400b87330ead1e0e17d86130c0a1fe23b2c6130c0a1fe430987c90c260bec24787568c5718ac30987ea8c5718ac2fb805f00ba0bc43f54733825605e2315c7d71cb220ac3d088291afe2094030805d08d611bc23887650976374c40687350e661bcc5b6862b105e395c40b841f087204743c14e578c16018402e84291cad1d9672c882b090e0bec3b24e5789aa11ba3d0ce570f42017c02d82cd04e935fe6bf87eb1cb7017c02e85f50bda0bc22f5c2d70bd539662d487ea9caf1f5c17c82f710561fac3b2849d893a2ea26b5c3311ad539561fc83949ca70acc0fc82829aef14ec70e4c8185323202189c1a906252f361528bcc9abb096c6ae4d4780aa35da621c2970cc21aac6a34bf58a5e2fd46a8484182a2310c5c681330022000c4204bd381022f4a5d3c043174d39461bc848f0731393e6b1863a9c9b18242e286389c9714746f88d2299e303cc60845b58b6a33c26fbc2ad17a1358e18e831b0195308661085e091d701e40a1848f02f1221616d82d90c22358c2808e0b1a4637dc70f47438e8634a2430c86105f60bf44754861910a0be443043cb810e02341e54e498112023425b4e47828e35c2722c611045a051c1784e4382760bc2720c5f7077d38fe2f785f1022538f62fa85ed05dd38ee29c85f89c7318442a24e378a0e147a710c20d03d62eba246c4c709192d662d38574969f38842f2488f811a223a5a4cb4916b22b9c1468b4e96932d24144828f15c12d2656d828b1691388e15382849a5f10a46974dff985e12d2578c2a705012906281851f1c46014428e41ef8bea07bc6ff415f85ee26420a7caf102be053c5204e3582f6050c0e0832299bb00ac66e488f867200c2437c86f111d1b2636586c89c6704c4004871490df0be417d886e9c630ac41414345868a0ec2717c5f30a4538b60a18baf077e38ae15a82349c530ae42e84e2786062172712c6111c3e17e26e4c6131b91388e2818579183e147a70fc2d91c3d388605b80b90ba1387e16d80309c3b0adc11a4e1b8c2610b416d85f89b07361c26e81c31b0538660a182ea9a4b349430985f705d9019e02c80669c2f12846274e15829213b232dc1e90cb5384e1b183969c231bc41ff4e0f8a9615544d84e0d840a080c4724c5b8936316a310c6030c41318e2058c62912b22544c54d998bba3002635c60f0bf2142c6cc435586aa31aa47bc50d04521512345c6f10d15223e44788f69c1718441168e098a160dcc2a24baf8c262eba4bcc58d0afe25e2703c079072d381626c86368c5f03842ec82991801176e2ed862e92db25b42be85830afe25ba701c3f11a7e0ed2624c405189137860308c7293bb37844ee4e0188d211ac1f984dc9bff14746fec051041937961598cc296f71c242b04b6786ae0f12274c3f9097613a24edc5b5081217824ecc5010a41265e30883790a8925764cb858f0b0225724cbc9d90b0625224b3cde5132e24c2251c41f094525364b385810b0625324b3c9db0b1e259a5b2c20b0a4905a60b48b7a96832d945a084e516cd37ee2c489309bf30aec19649978b1e265a30dc61b079537de10585209beb0ce41d94db3884236ca4a9c9530b02160c2be895492ef25dc2c1857d12f527964f285810b06255a4f2c9790b1e27926f9c5830afa250a504c35b1a4d278e0f8820c92ef28642c4897892a7254c4f1858f12ed254e2c3858912a525b650485890b0a25b2504ca090b1a25da44ac2fb112923f617c88fc9be3141c104851e9bdf01e41cc4cc1882a33026f6c7090db537ae04788ca99f715fc2c1892e86c3) (q (ReplayFast.packedGroup 6 0x9e40ea82150caa211c2e8859b16990d8e41c808b0f6615342ab8847109e2a0c1b142038c0220e418c82030f6615342ab8847176a213a101c3190c0202ec0588203109e01e4166832d18ee0782101c3190c0220e430685490a8a211a0e7c627011a022c5408a7d150e0f64172863514762a1407f81a7094213143878ce480531edc01481cf0b52211a0e7c7b70032009c06a854d0a9216a43d9884f059a085413b40d58b5220e201ac08d011615e2014c0bd0176182410180290c220c8a014c1cf005200d409780d508f214fa06ac6090742035224ac0bf017a331a1d0c1cf005200d409783a108f317cc23743a181162d6430f883906c715fc42641cf811a022425a8609039e02fc05d808d011230ba0e7c08d011212dc2f785f30a7e2c0406ac0bf017a02340458c9c806b035435080298052182405f80bb09ba183c01a848907420d8a01ac421090611aa014c6090a4e181c05f80bb010e00a422c84511c92137426f83a106c610cc2208d0709a62de40e78a2b006a29620e7c08d010e022423c86f90df61b4c342836d0fda02ac0518a511452295c0b28191039d0e86205839886c700a400c8e1281ab080c304808d0116022406a8a49150228ec54284a1092903561018609011a021c0448363092a03545148a23094228b206ac6090406181c05e80bb011a02241d08a51153e0f7c0d583230a4e02fc05e808d00fa184417285430b3a29cc127829b0e8a034c06a8a9b15110e8630482030c0e0e8424ac0bd01760c8c04680890c220b9471c85f30972187c41043a1866a0f6429380bd017602241b786db178e0c8c1728d3d148e128453b43638a4e181c0468089146e290c51f84a107be0cd41b1849507410d8e521808d147e022451b84a106c6293441044958ff61b8a1b1c603011a28fc0438a21005200641db83bd147a12541b142039746080a3fdcbfb06dd080e3f388390032022c01380890f6e18442a288010f66084c1018a61148a0c0c52e46098c121fec5da86011072213c2ab87b30f6e151611685450bea0bb23fdc60106321fea526c08d011212d2513c6090a122d5a303c6071746022c53f808d1526022464d884d0ad22a645138a4d1042293c31a84b4949f0224527808b14e229fa526c089149e022c53f808d149a18d4538ca8d06062002517c08d010e1324410839f1656202a513c08b14fe02345498569153202fc05e8a7116023272303ca2f0c0e021c513808d152620e42a4884f160229c4425884d1a2a2a441ca83bd081a202a68ac08d010e346c014801910160d8c1cf875f10412c060148019082a10441cc8b01072929c605f80bb011a02246178089149e02345268821085212e2303c6010c3e02fc05e80271a2a181c2e8823b153214ac5384a2f974a211a16ec02f005a0b72258c11f027a121c0bc442f805a10bc25b8a2f096137de045808d191536d627281a503a530b66168c809af30fd4632498985f22622687c37508d5234617c88649197234408d88ca99ff052c015823a995716dc2f14ca1858e08ac13a4c8996621782634c4190bd130362d98cf097f316cc2f14bf58d8e0c425dfc0e1177d2e0e28485b90ae9108e2118443096e04b42584b578b7214fa04dc04701352cc61fb8df69647182c26d863a868b10a41a24a8b96462a2c5344b23964609241218b5096472d1c12a8b56960312441b14af781b2098c2ee8e60857b074412a82bc95931084550c613028611aa54ec42119fd2a5e2238483009e110254ac3f700fd2a0e2848b588207040c08384b294eb169c6684a6b832a063c5644a67865a29962798b8294c70a841114a558446292e5fc8da0940f14b45d54a058a5a0a8460649e38c1e23dc704803092430f846da491588e21864312890a9163171c2e583f70c751a0e15982828ce319c4130825b049e2d12338c6710482094c5ab467196a2091c5a34655845a09ba240c481155516762e68c890b9d15461358e6689032bdc0c88b0088f72acc5558ab507c207941988bf4840b10fc102891b124e1524491420183fe08044d6443f887e11ec48c854f122911ee2a58555124110fe2a985590ab6281221ec04313c508161028a0d0aa2281a102c54d0aae28520eac8390f8e08143f341d1806e1202068c263186d024601b8c2880ff0ae42e6403b80562e7a01ac1c7088e10fc27b84fd087a00d40688e5f09be01fc0ea86850d062fec60386fb0caa00ec2638b76807710fc27e84f7020210f402784df0076048c19681c300ba11840a187b71cca317c01882c503e210cc1ad867108f622c4533403b887e13f427b810106fa017421e804f064a048c2308a4b0306074418a82b9056a399401881f10ce200ec2ce8a64807700ec6348d790121167652d8a6b19ea298a0e8cd0f1c69060e0a187b680ff05940e384fd09ee04040e1814d098e2ddc6878cab0c260df4068807f031a05840e384fd09ee0fa426f8a95153a016419a83d914a6067c0c181d10ace1a143408bfb0e2a0dbc14885270b3a1744550418389be067c0e886810e2a0a440c18a8303f307e4140418383060a6c5478c4d14e9293654b84a11525292e0fc8b9e857b30b415e448184aa019201ac1c7088e10fc27b804f1cbe137c0968b230322034421980351942193c354867114aa186424086fb0d0a074c05481a3149a0c945258b3104c20af2650c4330d9e) (ReplayFast.packedGroup 6 0x64013820d1ae61e9c17c87de81a7060c03e80290aa6034c28986f908ea16043ce41c986fa147203ec7b70306034c16685e900fa072424f80bf07f634b418c832d03ba050c18385f70bea14741be838917150fee0698183032e0b3403e8df7017e02f421c85d08307034c01481830a96022c2bf858d0f862a0c3e041838306034c03e8019004e0b3410a8d1c83071f6c01482f90f45034e03e83fb0052034c2aa855b0f4601e40c18019004e132401480d30aaa0fec3f740d380fa0fec41b80d300f2060c00c80270fee132611687d0887301e430143fb9bee1f121cfc3570a490d561ad852483931a841aa81c9073e11d440c439f805215643ff879e86ab182440f8df70afa2072092c22d00f21524139407d80fa0d542648df7073e0fec3ea87e1024a1df440182790f690fee1aa87cc873f127c21c807d099237dc1fd83550caa0e7a21cc0250032048a20fc41f023210e2264c3fb06aa00a43f185550fb5060e0148183106e153c4194183830600a21fdc07d06aa00a404583fb024a1df440187b50f9a09e43f08df715061f6c2a587de87f713241fd835500fa00a401280190116048c3ed839f0a962a0c3ef44c987f60d5403e8025003237dc091839f8faa1df43e787e1073e13221fdc35507f61f6c23ac40d09a50fee1aa80290ab21ffc3cc435587f601f40468025003211d43af85570246132433883550be11be63d48df70f4517c6014808b0ec21d741cf87711bee17c2264c08d010e022456b84c9165a0654566455780520bec3a54475804a0064094847507f601f4014808b05f6155c2f8c7691506152c3b7447580fa0064012812908ea00a22cec4770ee1155e17d874b0ee21d44565875a89930234043808915ae2bea1fdc07d0052009400c84c907f604a423ac2fb0df21d2a1fdc07d005216742a784750992021c04483fb0aae121456c455794121e2a1fdc75f0aae006401281231bee02fc058808d0df21e343c58dcf0be21dfc20d8785073e0fec58d46f99bee200c17d87710eb609e43a8455785f61d8223ac619005101f60148475039219542ab847503921954014855500fa1da4338c2fb0051195601487e30aaa153c3ed8dcf0fbd1826014881f0aaa20622f8c49108911326014855700521554264459d8052155e17d877488eb02ec058847503c1152600c80270429132617d876888eb0cac63b41c98fa62be43dc41838a96155442140d38f5e00a605d80b10052034c5d2882d03061324410854903c21de43af881508ea04942ab81c90f2104963af8025003204922abcb0702321e422a4c08d0112112c22784b889932e943c88ba503061de4069882d039202ec05881e109921de4012801901121f9c091811715e513260c0880087970d6c6d94183974a060c01484c90795134e046808706ae0f1a264cba51bee212c41c884f0a92211c2dc84d28307034c05f80bb011a02242648c2f0aae00d42f681831a01155e2f9803489932e941e58028892b02fc05d808d011237fa1e5c84d011a021c2c0880b07920df41e544118116155c5194343851a0a2c58640d397020d0c208880b0f8e022c0698a83109a02340438791011e1254410839f15be09e44004495811212321a1c7c70f6e20040698495068621443c8884f017e02f404380250032022c044856704f216542e68b3915ca06040c9819110422c5c59f875f1a3112563c8808b100202340448db1099216e4410884d030209e45178b348687326c42640d3817e16743d9849501a610541a18c208b3b16742bdc2cd18ed134e046808b0af5073e2f885f50a7d00a601481cf09a61f1c0318019004e18241668277042a37dc2c1884c8c13134c2cec59d109d180e11682748b3b16142be88391bee21320e7c4d3039d155e045880316062bbc0a8874a8a9b2b5457a454595a22c9c0c98afe89a716a43db44b584a2098c12e8b44839f00a413287b281a7022c6fb88390a9a155c4238a83109d00a605e80270f6e134c3018029046a16a43d9859d0ce100a63db85a9005101f61ab83ca805300a430187c709a6211c6fb884d0e921edc05f80bd011a021c03e808b0112200413c8545096a29245128a8114fe29ec069852907b22a1c2e885cb039e174c0d48c428a8b00a430187c71bee2134400827909a6211c05f80bd010e022c30482690a8a172c427859316ba2b941478b4c8a8b151429246098052180c3e38df7109a1edc400827909a602fc05e8609032e17a42e88d2d06320cb453282ea8c13134c42380291bee213405f80bd0116172c42785930c122d82301c4d30f6e00a46fb80bf017a022c30185a9059a213442388010b96213c3e382790b262a1c5b0826b0c1314b45aa46038f6e16a4301460783262b4a301c4d3005237dc4268027017a08d440087c704f21f1c3d980190116009c10687e703fe093c5a144d380521edc28084d31c71167600c8c9e8a8b0e2c2f444d3845a12de00c8027041a35ca25aca7f0a5a29b224acd1f109d11e61c68524805300a43db43a18be236a21b1c5630e3e1a62101caa90a2e2aca014c5a90052080c41c83630742213c2a488470c2208b424a43a180520d8c046808b074215e42f980790ef2021c01280190116009c1668c770f8e08542f4882d071e0e2c0918b49088a11d440a43a1909a00a4101836310a202fc05e80190116009c16688010f8e)))) (q (q (ReplayFast.packedGroup 6 0x1a3450f80d903a219243328135026e004405583668d1b056c34683d301c20d9c0068747154e038c55f468d80be056c55c868d01560f841ec83df026e2b0455b8abd0cda0adc04687cd0d5633545588aa70e621624636468d99320e2c559443982b60a540f28d9d11821a5434c8b8d0dba10e409a451786620f4c1b38517007a0cc436a868d069a2adc36e86530db61c244168a1f08fe15741f88aaf0bba207c2af482d81b601a240fc529158214b455582b700be1b743298bfb00520f4c02c80e119a6207c50f80eb019606740db8bfd052e2ac23fbc7f706dd157623f80e315760e34559833102e203ac1e98b971552080c12d8ce3155609ac5ec801d1c3a149c4ec836f11de219436d82fb16f511fe0718abb071a2acc198817115821d6c2ea8aaf172e157455440e381c611fa2aec25b100511fe1b2847107f20e42071c02901d6016c1e98059008a15740068335156e20b407183f1109614b455582b718ca032c551819d037206dc55e8ab109c2363455788470cde18640ad86ff08fd212e1e9836c905b01141e98ac10a520db42ea85290aba004407586d90db62e343848cb9047a2f6403d814d026a2a8a2aec82d158214a43b685d50db61c2465c8619047a093c12d855d15562aa42898210905b0f4c1b380e3805203ac02d83d30db21b6c5fd8b8d178e1bac0718847155e20b441b484781d6016c1568b310196319455e81b315461b3e07d8ce481c72fec37586db178e1b6436780eb07a60fdc55e84e1106e2abc30c847f029a2e5c5ec8aa9047a09ac55580e310870ca4558483781c21774200482d89c22af40dc80cb05220acc15b8aad155607a4296824b043d208655d838d1565207e0428ab701062ab43ad852d15822aac40ec56f1739202e12f8e60900714a4101876d0fef37b42af47ef84ca01aa371c3350e5a1b8c5fd876c8fd30cd41998ab507022aca10bc0570cc6085c372801307491f8e0418d7c8fbb2afc2eb87e10a5e0f841c78abb0c32158c38d86d317b61f723f0c24b157d1f7e12387df0d4e32023efc52f07c22fec60587dd86de004c6a847d581c20a8c12489208fa30f0c6fa47cf81ba069414247cd87b20f4c55b8ab9011a205a2cfc7cd155a1a3c34c86cb0b3e159c2b48ab7095a2e523e6c3f3038a016c3df80eb154e06842558aa28f73027c295824b0d1e1a64365864d0ace15a455b87b917291f1655c87c3870a2ad23e0c1e303d238c4556464d8bae092c0148295191a0f5c1f18ab9157a1f0400281e9155a0ac440b864d143d1f062eb852b04960a54618821e850b175c295824b052a08fc041800b155a087c1588699050a1b2c2b3859e847f0a5410b823f03d22aa46768aac8a9314ac3d385488f73067405587a907f21ee44138aa7033e06943e047b987da01842eb852b04960a543df8aad0d1e1a645ed86cb0c92167c2b38ddd07862acc6698385143d1ea60558ab90eb62ad43dc87c30f522ac23e1c1b103521f0655e84ad15491ee619f83ed0bae11b41da83b70ace0ffc646870d0ddd1ea655c875b156a1ea455281a703562a8c3d7c45f15791ea62568abd035e2a8c0848cf28f4f00040058bc88f3f02141e886588f3b2f0c551478b835a1dfe22f8aa28efb30dc50f4775954620f434b4327864e2ac40d481ad154a1fa455147718eb62afa3b0cb7515591d7612a8aa88eb71d6c1308c808eb714a41e986a70ea32fec1b6474b955e0a642ec823d01c22afc64286a18db619443b6800700d1193632680688caf093c55f46058b4632f437e8724894b00a42ea85d715722abc1558722847314bc19883e106dd033e06783170471115e43c84538b1e226a225c58b12b10f062c58874860b123c66d42398a760adc11c85df070a040a11cc53b056e345c11c419388a6112c2fc418388ae117430e4103878208e2067c6a102060adc29d86a1067e0fd459185d10ad6033c05d805f0a3e14741af81830b91040e5d88485084211b4252830509ae0e041ae8103096606cc0dd8604819f033c02f80bb0d420cfc29d82b7047205246bb801d01f9033e35080cf09ae064a067c6a107ea14ec15b80cf08e20b342f48c71070a0d143a483c18b9209da1decdbd077d0d2e23185f8819f1a8406781938ffe11b20c1c14901fb387c1df40cf8a7610a41fa82b716461744682823d0ace02d42e98099059a17a41c1838506fa1d2440285c9003a00ac0f18b4902560f040a6814102ea06cc1de80cf15c228ac573818315b5033e0678b5f166e064c1a540cf819e294c07e8a8e819f033c32b8c0303262cea3a4c1490e1f184c23443c19692046c1decb13146a2c4458c8abb019e31ba08dc3bd078222fc08d88b88783045c08c892c877b21dc429811d10e10ee61dc8b1b077a2ae21dcc3c107722ada37dc30304fd1be606d8be10aad1a8629d82b707ea2c8c2e885790bea07dc11d8149077d19c60a881368cab068409b460987a63292023c047025517de1dc85570ad217c637486e10745013e027812a8aaf0ee472c45498546094432c44d38c9e01aa264c2ef037a044a25ac29f0fb911d62d38c5c887300441b343fb87f62d1c1328a5a87f7096412d8a7883df07bc107418381b231ba0aec4dd092a032a069ca8b02ba12d40698a8b02ba12d452f415d9516095c12e824514dd034e1258a5a80fb2bb40ae8a308053060c03e80d30052) (q (ReplayFast.packedGroup 6 0xa8c12585d710422aec30c83630445295655482031ab91c765558abf0e3a2abc12588211576295455a8a5b155a29b442483810406149440e4a6d83d20a5455f824b029a0874532c6950d722f8a52acabf0496208455d829501c614b455c838b14aa2aca410cabf02e20e3c4248ab9070e2aa428b8ab48e3b2afc38e838f15720e1c2ae8ab48e3b0ab45558abf005203ac410832905d635e438e482195762afc312824f0c32240a38ec05b05d601ec00c8b311a49159655f871d01d620845ec8171157601ec15a805b0052159455a80e3157233546d74821856a06dc075805b047a09a41358aa9155e2afc014856501962ad453283eb1572145e28b80e310412996560847f0a52175c55c838f07ca2aec55b86190fda37b42b1471d856a06dc02d8019008601145548ab30e3a08f41358aaf157e159455a83310a2e2ae4530ccf11582175c401471d957e0ad400e823305ca2a8c11a852700b603ac0db801901960f3c0228ab300862aa42b2825b156a145c1988ab906de335436c838f157a2e3455d81af14b9159602d80eb036e00a415a80cb07ce2ae41fa8ac10baa0fcc55e83cf06522abc13080e114b2186427084010dd61c742b28cb90a4e1f341c0820294bf0e0c55c4599835a0a5c1c38a1f01b230cc0ab825f15562fbc36386ab06220b0c31385d316ea2ab40418bf1079e166456082b70a76173a52ec15b026d296e1fa80eb00b6022c69582b31562032c63282a1037206cc5518abd01f633943368bc71b3a2e6c5544a59870e2aea52bc0290a5a14ac55a8c751581192e12380a10445190e0d6805500162ff46028c0b001e0892005c009001635922afc2b50fbe2aaa1e1c29105522aac0f483b3844a19ac6a143398bb2311213ec1a10346090e55182e51561081e041853b156a016455f80cd017202d405b80b1040e287c07780eb14662ae45538aaf07a61774149828904ae300416081a50d5a2af437888b90c122aea103c1e703fa14ec55a8abf0a4e033405c803704ba01a440386490c96194455b869b0486190c3558aaf05260a2413e82070582159c10185dd06722ae41e183b2848703d455c824307a60f5c55a853b1581090e07a8ab9006e149c121881b1569090e0788aa701ea2ae401b882d0a4e07f432486510ca62f6c38486f104862aac29d8ac1157e09742ea855f1b76080c338c37f1575090e0f3829b0486087a0c1c0f515720f4c1ea87af156902460768a1f006e03c455380f51572033405b81a102a2295c5558091030608d411e81f580ca064e5e58670812303340768a1f01e22a9c52b8aab02a2068401b80b703262ad40488235047a01943248665026d064e0788aa701da287c07a8ab9019a2102048c0cd01da287c07a8ab901e22a9c52b8aab03ea07dc0a8819315760244273864f0d0e35ea0c1c3d307aa2ad40c18abc94af068414d8c32948f05340a8814b1545214e1498289057921360d781ab034a2a8c5528aa71992213450f446f856a00ac087846f0bf23724307823a88df03e4015812f037a022415a805f0bda14cc11a823b047a11bc09a866f171a1b743278a47156a371c5c28d4f0ad6214a523c1bd01120fd40658a47019a1df2237caa302b6054c0ab8abb154e287c45f80eb18e611ba529c6d30cca294c1728aa302ae04da529cb7316d22ad4528c52706d921b655d862302ce18644364a43957e177415d83f9038e03dc03a8077070e2aec0b282611485293e1ea8c3c949b033455c882701de0e0c5538a1f15762afc0b180d0949330cc5554a4781da2abc5228261157d29160758aa701de2ae40768aaf00ea01dc1c38abf157617740aa8a438bd221aa51fc567050500460088013026219ac10f4a3d8db21b6c5c68bc70262003c10f4a3b8dd61b9c5f48e32946f00a455f4a358a5a2afa519c05b01da032a518c1a3052e1c52517c26506de315c61b4a2d8346020c14e80af0d8a314c514c187154928962b782829447020c14e8bfc92b30a5414d8aaf18a22ab23c4c265157d0cf619e8788925b017c0e88065155200cc0f5803900620cf4559489b82ce226a460c36f0eda149c2968ac1155609ac70e801d17b122fe02d80eb071a06e45598387071e2ad455c833107a62afc014855d08fe2abc1fb80cb05220acc15b8aad155607a4296824b196922e60d084511545226e2288aba90ef0b9455548518dda1a1c0e9484d955e038412a803700d21924369884d15561f5443b484d955e038412a803700d2194435586490da62134293885110ef2b0443ac3f110a71fb455b4851955e095407082990e96176468682c105122ab2426cc47156e0fc43b88ac0909700dc403484787ae2b0238bc02703d62aa440f81f3157e07dc1c085210406207460481eb03e62afc0fb83810a42080c40e83850e2e033c2f0481d955a2aa455782891039207e0fb81f3155a07f40768aaf05120e0455f85210406207612b88dc84a72a8c02a8aad056a1a3440e8abb103e033407580ed154e2abc0d082531781207e2478bd8903b2a8c2388439155e03b45ec832902ed1f360f58269046910e612984388d1b0f7c3e68abc887310e4555815b103e1a341498299155a2b043f6881d156d207e02f86d90dba2e343298d430caa04d409b8aa5154e000c04f81ad035e02240328ab1157a287c15a80eb102e2e1455f847f15711a3621c8aab02b6) (ReplayFast.packedGroup 6 0x2a8c00a8aa704d6054c12d806f10c905be135838b01ea0aa455f802905d20c4411a837300862aa410189d904b623bc2d4891b0c320bec55d816f10c90dce13582a9046a0ba407a805f070a2f6409f813b146600c41f5850b0a7d0c4655f801d03ee07ac5ec8aa9040614840b7825b1576188c30c891a861f0964554430d81e2319215fc037057e2b04294881a857f00dc41686490da621d213dc0db02c236d213cc5d5157d094e00a875b0baa2abc0768213008a37045ec421395660cc440141cd84d61dc455740e3839a2ac40718ac103cf14a455f40e38a4e079c555812f01c62abc1358e1d1a1a007412940e387a6084c00a8aa701be068402c805b1782038c55686ed01162e14122cabd157e139441b42138a4e079c5558015154e037c0d0805901da2abc5e08aad00ee34320f3ca3503ca08840718694839b0e3c55c803d01d7096c55f403d80b2005455381a102a60f4c06f803d15560d9407186d901d619b45f486c70d761a14511830105fe074c0e68aad09ca07cc1578171010202bc14b82a5155e2b041358e1d0a720a0c2938d5903372adc19a836e82e3066c33c8b6d0d7a33a4186830f054a17ea075c0150caa2a9a071c015154e054c0d08ca2807b079412082a1043a1a546058d74802b2afc07080eb156a05c407182691552145c55c821301c2038c1348aa908f62acc01e80eb156a0cc413c8171157e145c55c826b00b21594558802900b611c41228aa3036a05b40a58cc901f20434552808114ce2af423288250c1e1b545b4801503ce2ab213cc47b01c2038c11580eb156a05c455f82691552145c55c826b155e00a402d8ab3066209e455181b514c109e607080e304d22aa455980eb156a2afc02d81710a2e2ae4014856515620914109c38f1575038e55f817110422aec30c80e3174a240a071cabf02e2208455d861901d62ad40718ab907162acc0708565156200a402d82131552080c1228aa300f60ba400e86231236276470e89230a522b02122c1ad14ba10e43378aaf0dba0aa44128cd51579084e0758ab5157e05c44108abb01c62ae41c58ab3066203842b28ab1008607ac03d82131546144c0d68a5d0cda19bc38486dd06c61db42938e1d158105c60708abf04b609845548aaf008633e2075c0eb02e203842b28abf0052016c12d826115522abc02181fb16de14f417783731c3d05c611e8abf02da212412d8aa881d7038455f802901d605c40da847b15660914557826b05523024410872307da2aec1e383b9122909160758abf005203840b88279158211ec2b28ab10576175c15f827b04890afe55f8ac10bae0a5c15d8ab3079e0fcc1f383ed157a2ae42f28ab7078e0ee40d8808510120ce213dc0e104d22aa42b28ab1052e06d455f802901d6016c065880d04562ab4664828903ce2a9415f869d04f509e615b8d78848b05c40708abf1042397403d8abb05d200741c286190c4635dc55c85e5158217544934171957e2a8c0b88abd117e2aec2ae80e1117e2aec2b28ab10d6e19940d68a5c82e303842b28ab1154606b40b88ac1054a18a412285610d6e1b041884245954605c41de852701c215945588ac10c5212ec0d688211576091413c870b076509e60708d0d155a05c456083e30aca2ac43148abf0e1a09e41f383ed15722adc2ea84b484f31c3436380e11a1a2ab4041817115820f8c2b28ab10c520a940d68055157e00a40758c09155e175c62085a104f218bc536417181c20fd40b8866d0d76158438b8d768ac303842b28ab1157e09ac5578599157615760ad8be2877b03842b28ab1154606b455f8ac1054a18a41f183bd04d62abc2eb83110d92168a1decac107c603842b28ab10c520a9425d8aa3035a2afc4108abb048a0ef41f38ab90baa18121dec3e301c215945588629054a2afc01480eb18122abc2eb85a30e4a1bf41d9ccbd14d9091641080e10aca03140638717077a08ca0b8c0e1157e00a4075805b056e0fd406581b30d9d03861d98abb01c20e1c55a40e187662aec45f8abd071a2acc0b88245047a2aac55f802901d6016c296833107be0dbc36d8bfb178e1bac3478aad0566158455181b518ca33c41f88ab9156e157455780e10bba155a2b0caab048a08f455f852d07662aec1c68ab3066222fc55e83df06de1b6c5e386d9171a08840078ce4876705c4122823d15562afc01480eb00b611ec55983b315720fac2b08ab50662158c5568d2b05662ac466a8abd07be28122b1caab157e158455a852d08f62acc122823d14961a3a2b0ca6d076705c4122823d15562afc01480eb00b6038c55a83f514b62ab414d81e90ac2032c63281b703662a8c5588aa50d3e0ecc36185670a4e189c2e8456182e2091411e8aab157e0ae41568ab1155e03842ee8d5708ff2e4460d417182e211ee1c68abb157e0e2c1c08ab901c62ad20b8cabf15562b0429582a3048a08f40b8847b157629541368aaf0c32158c38d8bdb0dbe298c10f864b15621f042b3864c88f72afc1c78387157211fc55a417195662afc555852b048a08f407585d50bae2ae4557826d1552080c6a986990dba1c7c1b18abb02e222fc55e838507c62ad419888c086c718642b0424595562afc075871d15820d8c5578a65172e2f645548045048a080c6ae85d508f629b61c28ab894cb2afc29582a3029a05c455d824f14ca088a1b1cabf0a56))) (q (ReplayFast.packedGroup 6 0x5642e48abf0a4e1af455e83df17fa00345174159943e056455443638452199409b80c101d6031400a8269154e2afc55484b515820d8c55681f316e62ad402c84bf15620a0c2b78ab7010a0f6451844bf833a07040de871d154508a609b80c101d61924351871b057a287c00a826b04d22a9c5578aa904522da4556836385260a24352422981d6030455f826b155e005455380dd096a2b0413480c50a4e08a429d8539156a0d8c3988e6115622ab40de81c5050635645528abd0ace385c55b43638bba2ae41c7838b1576080c1b144b5853212fa15ecabf018203ac15e8aaf04ce32cc55442bd81b2034209bc0c1026e287c15e8267155e2afc06c84b50c92034225ac0c1057a099c332825310610af609b8a1f01d62aa401b806b0c9219940fa8137157e19941298aa701fe1a7a129c1b503662a8c5ee8aa483eb06dc0e081bd154e145c551415981b20a5c15e82890ec104de060801504d620c2071caa917ba19b435d8be315760e1c1c7838d156a2ae455982030662038c35b40c1826e030450f81490d9d030609b81b5154e05840608137036a2a9c06b805303862af40e08ab101d6067405a80c500ca194460386ab02b208cc72b81eb155a2aa46cf8a23155e0f8c1ea82d31582177c55c4159829204da060c137018a030405d803700722aa455981eb046a08cc30882e3028a0cf209bc159026e2ad439281f4826f2afc3678015154e18bc5608aa301d60674063871700de2abc06e82990bae054c09b82c30d5619b20facabf0d9e0054553862f15822a8c0ce83e104a601bc55780dd053207d2129c62f158203ac05a801d03d62f64376838f04a62ae20accaa301d6067450f85650e16035c25a8abb02b219e65c6864f186d18be55180eb0cf218bc392874782ae287a392caa3002a054c55346b78bba0f4c3fb4679816a007433c86b717b119e65518a1f0e4a287c55181c702a212d455d81750cf11c960ab870a8e3f0f54415470b954e06dc55881b9157a06cc55280eb0e1618bc5608bdd0cda1b1c5e6470b954e06dc55881b3154a03ac0f98aad0606075c42e44b5943e03ac06b81510e162b0431781eb155200dc03286490cca12d40ce81bd0e3b03ec098470b943e054406b819d0ac21c2c0008003006e1e945548299053e2abc47a8aac8e17054407580d7033a1c2c03280091a111c2e2b2805301d6067406b8c3b177a2a9415281bd15611bb600a81768d9f02d40628233003a2f640a086b7802a123c0bb40eb818a192c35b882901d51ade11e864b0d6e2a8c05a813f17b2010c07546b78d9e1adc32546cf847a031411981eb01d51ade35b822f025e2afc03786c984c22aba35bc0c50f9a03ae0758aa88c97192c55f469d85a62aba325c265143d18be0628235157e35dc55a8527033a02d4325869d0d6e287c35e8abd07be1b243178aa28d930f7c0da8aa701ae333c61b8ab30c9e0e24343827b15711af60e181c503722a8c07f8aa68d6f2afc5ec838d0086276410188648d3b0314119813f154608d4293819d026e19bc5c686dd0c9e1a7450f806b000e0daa34ec0c5046604fc0378c348c97031411a8d77156a08cc293819d0c9604fc55181370cde2e3436e864f06d636841b6800715660f4c0358ab90716287a325cd77156a031411a8abf0a4e02d434e864b157a070c0dc8aa3154e03fc32a8bd90cde011436e8da11565192e6bb8ab5018a08cc1ef864b0d3f0524551469d838207142334679943e06740f58aa9006e0c3c33c8ab1036e07040de8aa7154603ec06b8d0900c919e650f81eb061e07cc5568679154e06cc7138aa48cf30c2450f81eb061e2aa401b80d700ca193c3438679157a2afc0e180ff154519e60ce84e303a5192e0ce80c5046a35dc2938ab50c5f04dc311c66f0dba0db2302c1b502ca2a9a2fdc6fd0db1166655d883d02c606d4553456582c22a9c0da856382ae2a8a2b0c3e107ae297c55a455d8c92199465f44b581fe2afa232c3e304d62afc55782990bae03746428d40826704cc55f41f59a8e1d1c041800d155a0dbc2938d0c81ff287c1328a1f01ae067407f8aa9006e07d207fc0ff1582287c06b8ab1096a2ad42328c37157a19240df86650a2f309455240ff943e035c07f8aa5037e04cc1328ab1157a18a406b819d17ea2fba25ac1c70a7607ec196446581ae067405a80c507be019c42082a5052e2ae45608aaf0bbe099c16940ff826603fc55a83e108c903fe07f813308ca0f5c25a8ab8897f175c16144b5833a287c685847b86fa2aca232c0ff010206743d24133818e02d40608a1f01420a7c1528299155a2ac45578d2b038206f45538aa301f6054447a8aa9006e097403286490cca04ca21cc0610052032c3df82b505562ab45558aaf010607a452b80d90f7235521dec2a304a20f3c1f983e707da168c55e8ab9156e036c3cf84bf08010dce14f8ac105262abc1038090862300a41888ab106e62ab405680a1052203d4604872307d60f9455a8ac1156e14a419a816f143e0ecc72b8b6f047a212c55443b385ca2a8c0ab8a2e82df07cc1358e5702de01ba188c297054a0c421b9c293053e0c465578ac101ea0fac604425b84a214b466c406f95460054553827d01da09ac15482350a4e01bc5ec814d02ee37041c7838715662ae455a833107a60dbc65186d880df2afc021804513b2011402182031552) (q (ReplayFast.packedGroup 6 0x2b0410d8aa71caa016c0768a3318121b5c1558aab155a2ac429781a30ff6288a10dcab507a6036c007801501e2287c6048aab0a5e0a8c12941f587de0fe400782ad14660e520e2c6dd1566071455a83d31931071627381bd157a0f540e1c837157d06f6273847101b60fe455f839b0bba20dc20183d7076e2b046ee846d037a32a42548aa90086117464141c181b60fe455b83b907a20ff20decabf04ae00a403081bd1562290c5c241bd8bba139c06d87310d521a1c6bd877e83770fd400782ad146e28ca0cec0db15562ad40f28d510d321bc400a8aa704f218220acc2ad182104de06b8163185104ce34c8bdb0dba19241b7800700d503ae135854281bf2afc15f8aa8818306b461940b5801e0a4414c8a33155d02965e38d3c801f030455c80db016a2aac00783d5157a029450f838f01d502960998ab514b2030455c800f07aa2af40e18aa303722a9c0df80fb01b6139c0aa8e62801f030455c80db033a037c553800f156207040de81c5154603ec55e84e502a604c433786f10e7a161c1fe400f81822ae406d813702b2287c05280df154e04cc55a80b51556015c0ce82a1015e1a1c0078aa303862af427281d3070e181455d400f816a2aac02b80c11572036c052819d05422ff46058133156a089400783870f4a06de0aa8aba814b030455c80db016a2aac04080a5154a06ec0de8aa30c862ac20acc0df154e030455c80db02b202040008009154a06ec0de8aa3156205446d28cbe82b3030455c80db026e02d4555819d157e09442a4865881c330e461b40df81822ae406d80b51556067407081b5036e287c5518dcb1561036e06d80df02b104de2938133156a030455c80b51556031c0628137143e00545538381070e2afc5598abb0a56139c560822902662ad40608ab9016a2aac02b819d03ea086c05787150dfa1b9c1fe83b708da127c26b84c11579086e0998ab5067e02d455582a105362ac455681bd038a365a0fac0c1157202d45558057033a031455b83b906660ff437586e90dce1b443708715069a0e8c14d8aa90ace339c5564137826e02d455582a1043612fa09bc527016a2aac09b8599157e094415e800103e904de0998ab5016a2aac0ce80c7018a0dfc55f8ab304a204dc01c8ac1105608a6041808501022ab455b8aa50ade06f459185d08267030455c80b515560f4c0998aa3038206d45588aa70542037c1148a1f146a19041c7c251157d094e12686408453030455c83d302662a8c0dd8aa50102067405a8aab00ae06d455380df03822ac415080af0dfa2ff45fd81c3157a031c0628a4f0ba6088455d8cbd06da2fac31385270b9e2b02110c38d157e31fc559413381822ae41108aa701be0f4c1148ab1037a2a94099815317a504ce12980c11572088455382291562071455e84e507a6037c4208a1f02662aec05a8aab033a031c151829b15822ab41c6836d15661b645fd86fd0dd6130c1fe84010c4e0ee42e987e484a702d451a8aaa8453030455c8221154e0f4c06f80b515560a8451a86428443030455c83d3016a0884555413381822ae41e980b5155604cc553822181c206cc0db8a1f154a2ac406d872a8267030455c819d01be139c0aa8c150265030605a8aab157e093c060413382aa1952060c253157e030450f80b5155604cc55181c1156208a45314133871e030450f801504a604cc5578abf016a2aac0978177172e2aa40f2822904410e3e060838f143d094e34c86dd157e030450f80b515560e141c58ab5192a2aca099cabf0182287c00a8aa7016a2aac0ce824b052a03741c2838b156a2acc2968331175630ac09942298a5a1f0a060cabf016a2aac12880c101ae2a9c0da81b3036e2a8c5528ab10aca094c60b8b8d000a134a060c0c1016a2aac128819d04522ad42968bab0a930a8425fcab10a9219e425f42298aca08a22a4c1b703822a9c0a88aa2845308a455b808501820af605a8aab04a203ac55e8c370c92301c3328ccd097e2ac2114c0b515560944060819d07060df45598039026e2b040fa829b052a2ab4557856f06f2332a0fac599016a2aac02b819d177a020455281bb0ee904de12882a30a91030605a8aab04a204dc56080a301d62af41ef8ab50182192461b83830b3103ae05a8aab033a070c0e281b9154603ac5584137814602b405a8aab033a0f8c2b08abd03861dd2099c0ad016a2aac296822281ff289455b40c18cca1a6c05180b5155606740fa8ab101822af40e181b9154603ae6d38aa68183028c05680b51556067406384bb07b62adc19f83830eea06ec5528cd71b2e159c55681e90df502d605a80c1154e00540da8563143d030605a80c1038e03ac50f826b02a62a8c0e0832c81d7058405ac0c1033a08a433280eb155e09ac1338abf143e04dc35e8053057a2af43278c070d0e094c55380d703a603fc13d84df09c62a8c55c8abb03762a9404080b50bbe2b0409983e317f902d606380b508360e0c1c483b7156a2acc1018d6a81d703ac1b1c0dd01b205665538015143d04de1148665097d03ae1148665033a03ac35386a9180e1a1c15e8a1f002a2a9c0e98015154e12fc5588137157a138c2728abb071e2ae209bc1c3037e2a8c07d8cbe81d70aec09b80c101d60d8c0ac8ab504ee07ac4028517957e12d4560415986c6287c15e8c0700a608a43328137033a031425f8ab1052e) (ReplayFast.packedGroup 6 0x85a261c1a9007603e401681e906061f8c347818507b21a4424f8ab717ca0ed42b3827e88db003c1258251155e28cc50f4431850615b42364313805a0bfc29a836502122a9403e8aab021604340128021001e032c21883a30d8a00ac26182830ba22ab431383128987015c2b384610bf215b4261453585fe0d940848aa5010200ec0d4807d1556015c016810b021a0094010800f019610c433186e507462f7c07c802b157a14d455b84a11a8a0c0c55682830ada159c2fc83a5066a118c55a4535954a14d4259c4b3076914d602b85670ade130e32d8aac886310c455e83df07b62ad455b834b89860d2a218c45f156a0f4c55c843107b22ada218c431082634e4236c4610bf10e8e17f836502122a940d4807d1556015c040803b00420094007864f015e0f3c06583a3157a11b41e9845f156911b6085810d05fe193c0848aa50352020401d807d1556015c1b280af004a008400783cf01960e8c55e86a90d2a00ac55c8c5f01de2abc50f82490586174c5268ab507b22adc21885270d1e289455644318b96173c2b586310bf10e8e1ea83df15722ad407a8a4d155d0d960108025001e033406d80cb07d62ae217fc109154a01f45558021004a003c56082ff019a036c0658ab907ce0fa41f28ab5157a2adc2508364873b159c1418aac86cb33d42fd865c85ff2b040848aa5035201f45558057010200ec14e8661015e2ff45e386fd17f60bfc55a82258a5e089217fc109154a06a40108025001e117c22a8abd157618a432e8cbd093e128455c8ab7189211b2152c52b157d08966478224853b042c08483e307c22af45cc8ab485371984075c6c718a501f60a3810d021600ac11d807d156a037629a853d0bf101f6086810b005608ec14d8ac10a4e08cc0848aa500760d9403e80dd143e0a7407581ab157a0fbc1f48ab715720e743a5429d87c200ac06d8ab907ca0fa455b8abd157e0cd4250836f0dc61b5455686e1040f28fc1d240eb8536037450f8ac107c208f429380810c89037656083e100b20d9411e8081002a03ac5538aaf157e067c06e866101c71aac25a407d821a042c015823b05362b041198021004a003c065807d143e07340778ab880fb0094010800f01960334086810b005608ec14d8ac107c208cc11e852702122a94040803b0c8a0094010800f019606ac0cf8abd154e209c5e8874a807700ac148803b053a2b04071823b00fa2a8c085810d053501f601282910042003c103829d158200ac01d80e3047616ec0658233015203e403e8077143e055c098407d852200ac01d80e30476149c03e8ab5015a188a071c29d158200ec16d80e30a663722071c2db053a2b04103803b0152028414880f9005608d411e82a5155e0a4c14b8aad156215b417282e70bf22a8c0888aa505fe287c00a8269154e2afc0a980e285ff055c1d142a5801e07ec1358aa9143e2afc17f831115710a7603e8ab5040e00ec05680a1052200ac2c882a505322ac4557829d156e0cd41ce82e51546334411a826b143e2afc0ab8529145d0e7655a823b04662dbc293823d01d62aa44258a1e853b0a64557829f155a0a94558859100fa2ad4103803b05220094015800f053a08ec1198b6f047a03ac5548a1f157e289c6ac8311175a38fc55c82cb057e32c214ec207053e2ab42b88299155e0a94558859100fa00ec050829100560b6c17282e70bf22a8c0888aa50a7e08d40fd823d04d62aa450f803702ae30ea03ec20700760a7455b827915820a9403e8ab084f300ac402856b1c3501f601282910042003c14e8ab707da032c01d802b05322abc03e82cb046501f60128291001e0a64557872315720a7455b83ed00421fd4103829f155a15c405a803b015a02a405080f905b60b9417385f9154601f4218813108da19bc13c83b71c210a7601d802b073a0b6c14e8ab105ca1664560829f173e2ab22cccaa3085a11bc089429d85b6081c152829d15822ab42b68dc8873b0e74103803b052200ac11d880519a1081e01d820715820a7c1a6cb9d15590ba61a68138840f03e410383f507ee0fc455a8abd156e0ba45518ce5069b2e3c3f642e9805600ec14885990476043417482e51562394c1a64599840e170c29383f1156e0fdc55e83f5156a00ec14880f900560a0c556829d156231342b2c7271545081e01d80ad01420a44016801b00420094015800f01960a0c5568293053a2abc5588a3301e2287c55385490a4e14cc29d8207157e2ad45548b6f1c4a0b941d9816104ca0444551800718762a922a4c5cb059e08d214dc5331c7500ee55582a115620a6c01d8aac89a70a8c560800f07d62562261c3f10ad6335a260c167157512fe1eb83f9156e0ee40e08569066617c21dec52b0546094410f86990de21b2c1de44a980aa015c43b8aa288bb0f5c1f083dd15722ad455b808d0e45100e55380cd155e05440d0800f04be03ec1d1c679026103ee07c818701f50bfe11e800f157e00a417f82cb18110d3614e8aac85ff0fd415f8ab482e3193c35c86870c921b040d68151179e09ec180817105fd064e0d68151069a064c1b4c0db18510d360d6805501b600040038003006e04c4554866f17d207ec36e852706d22ad429d8ac1057b0f5c1528bfc845309243b2421b956a079c55a833107a60dbc5fd86eb04f21cf20facab3156a0cc41e98059011a036c00783ef03ea))))) (q (q (q (ReplayFast.packedGroup 6 0x8fe0758ab500fa2a8c07c8021004a003c06680db01962ae41f483e5157a1c9c55b41c581d62ad403e8aa301f20084012800f038a033406d836315722abc1548c0902b2317c1f28ac1157a2adc55f85290e4d0716040807d1546069c01d81c501f230120e2c0eb156a01f45518021004a003c1e783e107be0f4c5608abd15720adc6788c5f019603bc2018a1e838301f45518081034e00ec02a829a821b2a8c0d3808100aa00ec07c8be682130f9c55c40eb80fa2a8c01d80f901d60f3c1f983ed07ce2af455b8ab9035e021406d8c0481d701f40868b8d0c9e070450f81c515560424557810b107a0dfc0758ab282170d8c0688abe82130094015800f02120aa4604872308ba042c55c41c58382287c0868b8d0c9e19b45e3803b039608fc55780a302110706086866f0de200541c28381070e2a9c55c8ab31576139c0e081c5155e04240dd8846847f00ec1c78005800a01a20e5c24904520016002821c821b01f4551810d035e068455e8aa7002a072c50f40af815e2b020e5c07d154603e4227883d0269043603e8aa301f204c40868746836f09443d38744821b00541c381b7154d042603e8aa300aa00ec07c810d055a0aa415582a715822aac5588aad035a020c0848bfd01b62ae41c18abf0a5634f45e383850cda287c41e8cbe835719ac69e410d80fa2a8c01d80f90042009400780cb146603340788a1f154e05440d081310f4a2e34000862a82170f445608ab70a7609e42a4410997d204e2075ccd3157d0366075867680fb00ec07c802d0212042c0868aa5010201f406c81ab15820ab415c82b3056e2abc5588aad15560d8c181805703962ad422f8abd06962adc6a283db17ad072e03e81ab15820ab455782b71556091c1598aad183601f40d58ac1056e2aac02b8109154a0ae455882b3155a0c0c0f482ad155e0d8c06c80c9010200ec07c802d0d22302c5f2867317fa09fc0c283d90ace072a0d5c07d03562abc15382a9155a2aac11f8691050a149c69e4285847e1a4403e81ab155e0aa455582a7155a0a143948ab4850b01f40d58aaf05522aac0848aa505562ac41538aad0606042c2c88b990c7e2af455f86290a56275211fc109154a01f40d58aaf05562ac41538aad06060aa455581e901b2032401d80f9005a2f94339827f030a159c2b481cb893e0ed455b41ab8356287c12f805302122a941b180d9010200ec14e86610d560d8c25a8abe835701f40d58aab056a00546fc41ab8fc2036403e8109154a020401d81ab157a0f8c15283630fc62ab41588d95156106ae14e836301b206ac0e58ab0842f175c55f41cb81b20424552808108be2ad42978d9483570d8c1428abe81b301f406480b702122a9401d8021004a027c05581ab033e06a455e8aa715622e1400a87f5056a2b0450f8aaf1556092406c89211569036600780af88722afa03ec021004a003c03e8aab01b2032c06681cb158202bc55b839d154e03cc1868aaf042e1ea455f4217804a008400780d901960e74553882703962b041868aaf07ae0bfc0668217156201f45558109154a02041d1823e873b072c560829d07390e8e0e58ac100fa0a94555439d82122a940cf807d1556072c56082a500fa2aac0848aa5010200ec0128021001e036406580cd05fe1d12057c1cb15820bfc0128021001e036406580cd00fa2aac0848aa500760f740578ab50a5e0e74553819f17550e760668313802a248450f40af8626189c0e58ac107ba0094010800f01b2032c066807d1556015c0848aa50102042c01d8b99157a06ac0574313801e085c1898ab08397003c10b8ab103960c4e0a3832283970094010800f01b2032c0668217156201f4555805702122a94040810d021600ec01686270c6618d42fc8abd0356072c55b83db015f128405786fd09890bfe01280d900fa2aac103c46d157d072e2b584b281b301f4555865700fa2aac06c8207155a0f3c02b8109154a020401d81cb156a0fcc1f683f5157a2adc56081ab094233842b486630c921b9417f41cb80fa2aac06c8207155a0f3c02b8109154a020401d81cb15820fdc1f88abd156e06ac5fe8bfb0fd9072e0f483cf02122a9401d8d510a5e1a643f186dd03560e7455e833507de2ada06cc217156201f4084810d01b60d9455c83e907ca12e40e58a1f01b2035c557825386522a9a0e5caa501b62ae41f28ab707d22af425083e71582150c00a8aa71556036c55c83e7156a14bc46981cb080e27da103c3cf00fa2aac0848aa50076081c0d5819f157a2a9c1fb83f3002a2b0455a8a1f0a5e094a103c3cf00fa2aac02b8109154a020401d86610cc61c34372820715820c4c1f683e5156a2ae41d18567198a2afa1d1c02b05050e761e7836e86270424552808100760f3c03e8aab00ae198c372820700560a0c55b8ac1079e020401d80570cc61b945fe8c0717f6159c17f84a1157a0fcc6778ab485ff0f3c1d2833506662ad4559838106fe287c55f84c104a230da103c3cf00560fd41fb83f1156a2af455b84a1066a081a10bc07d1556015c0848aa5010200ec07c802b03520bfc1b283a317be085c1e783f507ee0fc43318ab5157a2adc37284a11a8a0cd4181839d0749085e1d18bdf05fe0d940848aa5035201f45558081021a042c01d802500560c4c2938531156a2afc23684c3155a0a0c21885670ade2af455b83df0942) (q (ReplayFast.packedGroup 6 0x2acc55f802907060f9c00780d90e4609d206ccabf155614ac1ee8333047a287c01c800f016e10e455880d9155a0a9c13a40d9801e07a434785690d222f6c5f286e10c9209fc6db806b0606127c41e818d154901f6555823d143e0df4559807d1582029406c82c5155d036655f823d143e0d8c66980e30ca102961be8ab300722afc01483e700c20fe400780cb0e4631240668827155e37740348aa70bae159c32486510dbe1aac3268731156101f6030823d157e00a41be8ab3143e003c02a8aaf19a619245ed80a5189237742b7807c814b287c55f837d1566003c014806100aa2abc669864917b608f4159807d98362ab2033c03b157a0f7c55a8383154e287c0a8812f157605d4271886280ab03d40ac403b943e028c05580ad00aa28dc007803b055a317a02ac05f149100ee5538a1f155e00ec1e7800f0806032a01dc2b70e422aaa005c02d01d62ad406c8aa5021e044400583cf07c20f7c1ec83d315822af455b8ab9095a0ed41d8856b0bf218c42058d9280170364552807d154600ec07c8021004a003c0058abd014a037c56080ff07ee032c02a8ab9104e319c0778aa7155e287c0a88d8880ab02940058abd01be2b0407f810d00fa2a8c01d80f900aa2a9c0d081c480ab037c560800b157a019c555803b0042009400a8b31143e2abc02a86db0dba2f1c32981ca80ab03ac55a80df1582002c55e8135002a287c03e8aa300760154052810d01fe321c3f68327156d04d606f8ac100ce2aac0058abd0042009409a8aa7002a2cc450f8249155d04d605280df158203fc0058abd021a019c55580eb156a01f45518055007603e40d088410f4a2ff450f815517f6070206fc00b157a029408680d9154a03ac55a807d154600ec07c801b0042009400780df155e319c55c8135047a04e455381a11082287c51980ed07de2f6455b814d010a1e9209cc0a500162af406f8aaf00fa2a8c0338aab021a00ec0758ab50a5e190c4214135814a002c55e80eb156a019c555852f021a01f4551803b175606841898aa681bf03ac55a8067155614bc0058abd014a043403e8aa30076008401287e117560684553801519aa287c3ea8ab8814b019c55580eb156a01f4551803b01be029409a8ac10a5e190c55882ab05622abc55687e10abe1a3c55c86990dba33d411c8ab716ee2aca052c067155603ac55a807d154603e404f8363155e0ab4153813915822ab4336852f014904d603e8aa3007603e415c82b315622ab40d68c5881bf002c55e80d9154a01f4551803b01f212b455b808501be04d456082b9156206b4602413581be0364552800b157a12b455b849f00ce2aac0758ab500fa2a8c01d852f0c86313c558856905622ab206fc00b157a01f455180f9013e0d8c55782ad054e04e45608aad0cce1b8409a406780ce0abc556808300760aa4557836300fa2a8c15a8ab1035a03e406f81c5154d04d606c8aa501d62ad424f84ad0e5a2ada06fc015143e019c1548aaf06c601f455182b5156206b41578aad010602dc0058abd007603e43d2814d09e220f2033c00b157a0364552811100fa2a8c01d80f9021a019c56080ff180a06b42378ab080cf019c0058abd021a03ac55a807d154603e40bf8a1f10822a9c06f852706da1b645c68157026906160ab8c3681bf05fc50f80eb156a0084012802b046a08f43a581fb01be2f420bfc0eb156a01f401581cd04662afc037875b155d019e0058abd021a01f45518021004a003c55c8cd507d22a9c06581a101de287c0a880eb156a00ec033410d8042009400780cd01b6032c1f48ab88017002c555810d056a01f455181af01d62ad406c8aa50222043c01d80f90056339433786dd02fe30140418085001a2ab455b836f0a4e2e7411d857105ce17e20bfc0eb156a0d940bf410d80162aac0758ab500420094007810d019a036c1b18ab9155e0564154817f9582079c11f410d956203ac55a80f900fa2a8c672866f0dba2fa40058aab035e0364552810f00aa00ec0158c0514460034556836f055e149c1df823a8017043455780eb156a05fc560852f030a01f455181af007603e411f800b1809061603e8aa301f20a9c55681ab19c905fe0868aaf00fa2a8c0d7803b01f20ab41b28c0501ff00ac041808501fe2ab2086c07d154606bc01d80f906c6043450f8015154e05fc5608185038b054c3d241c184422aea0c2c02b010602145568ab70ade1a0a0bfc36300fa2a8c0d780eb156a00ec29787e1175504361b1807d154600ec0d78c3281b303641128ac1038a2aac03e8aa3034e00ec012800f055a0d940868a331866287a086c225158201f455181a7010203ac55a805500760f3c1f88663156e1b743f540d9955e03640e28aab01d62ad403e8aa3004200940078185156204341e783d30d1a05fc065410d955e0d8c03e810c830b03641b181c5155601f4551872b01d62ad403e8aa30042009400783cf07a6032c55c80ef02ff209c50f8721154d03661b18225158201f40bf8e3f1546069c0758ab501f200b400780c905720acc5588aad060603640e0818507be0f641e9849f157a2adc55c83b50b82303c21684ee844b091c55783630449091e12380eb156a0714555852f00fa2a8c15383c31559091e0758ab5038a2aac297823f044b03ac55a83e100fa2a8c0d3803b0102015433186dd0cc22f1c0e282251555) (ReplayFast.packedGroup 6 0x14ac6a98c0b02a62ff40d28abd07d222e41f98ab9033a2aea0a9cabf155614ac2c88085013a2adc1f68542814f00f4557826b155608f455f8015154e0a4415682ab054e2b045588aad0a56068c3f183d707c21f1201ec03d15720e1401e8ab901de0d8c11e8abf00520054553805b0016003c55a80a702a62b041f580cb056e0acc15c8aab155a2ac404181e9034635541ec83df156e2af46c586931549054e55a803d157208f455f85d702a60e2c1094153807a2ae413487dd1555029e0778abf0052016c007852d0a522aac56082b7182100f611e8015154e029c5558165154606840a98159007a2ad20accabf0bba0d8c00a8aa7048e074c34486ab1cc21cc40ac8aac848f005455384e714b100f60538aab002a2a9c0b28aa302a606841348aa906c608f455f802900b61d6c01e8ac11562091c2728abd00ee2e12123c3d303a61a2c41b4165802a2a9c0538aab157e177411e800b001e05fc03c814b04fa0b9455882970e6205943568ab50de20f4c41b40a7957e177411e8015154e0a540538aa302fe055455a81bd0d5a1bc439e87ae837b0d8c1614155852a0f4c29688370dd62fec6058c90814f0a541b1823d157e005455381a1014e2ad41e98a06814f091c11e8a59014e005455381a1052a015c55f85dd06c600a402d8a4f157a29141c0815507ae0f445608ab7170a06f45588e690ddd055614a805716f9029e00a8aa703420a5402b8363157e029c1c38abb02aa28ec41b4247802a2a9c0d08abf09ca139c55e8abb048e029c2278d811569091e00a8aa709ce2aec0d0829500ae2afc2ee8363047a0e1c1618ab518aa1a8a122c36303a5090e1f882ad1465059655380db07f2115422f8abb157a13ec0b283d50ece1d8c5ea417f802a2a9c27284e702fd08fe1e98c7c8473005455383d307ee0912002cab515560a5406d83cf0fbe2b041f883f7156e2af40028225946a2eaa002c1a5154e005450f87ed0db61b745e386530009088615d8ac107e22adc1fb8abd066a021402c80db079e07ac0f98aa9155a0a4c1108bfd17f60d9a110c1e71099073655785dd06c60fd41f68ac1156e07340f581f315522ab412b8812839b0fb455b808507e62af41fa8ac106c6002c11d8235047a079c0e68a1f002a2a9c23285511545079e0d781b104850736029808505320f3c19c882b077600cc19b8b8882e7042c55e83d501b607ec554803702e60fd41f68ac1156e2afc12e85d500d21be43298ab30de21004270867082170fcc0858173946e03ea085c44f15760fcc02f8053001e2abc22f8aa3107a042c3248c070cca05cc6a18aa50112032c0c6c137157d05ce06d82b5055e0adc5588aad158206b404182bc81f7003c0488c0881af058413e80d700a6002c00780fb155e28b40b98ab90f1201b41e983d515762ad42278abc82e703d400783cf146e302207dc2bb1679018e5578dbf02c209f40e3836300c6002c17282e705c20634551817301f624b43a7822d0edd03ee00786490cca03ec09841c598c21a9a0c6c25f02c209f40e3836300c6002c17282e705c22a8c0b98bef0d561aec180818d082224b40e0c6490cca06ae5ee80de831b0d8c730854f157d02460788aa702c22afc07a8ab901e22a9c0fd8aa9019a097461b864f0d0e1ae40488aa317c609ec0bfcabb02e3114455e4091819a03d455c81fb1552097461b86490cca03c4553803701222f74556817102b307cc5cf8ab08273214c5564137955e098c09b864f0d72059c5f14137819a04cc55481fb155e059c068413584fa074a099c037019a04dc0348aa704aa03c4557412f852a301c60581ca82232a8c0d68774821f059c61b40a18f3a287a04fc2e518462ac2008c563154600a41b18aaf01b62ae40078063021a1c8c55a80a3013e02840878abd18be0fa402f8aab08da14b40088a3d06dd043e2b18aa300520d8c55780db1572003c031810d0e462ad4051810f01f20db402f852d1555043e36c86dd171a194c6c280030fdd03ae0148363155e036c55c800f00c604343918ab501ae2a9c05183291562043c0758aaa821f0994296813314c5043650f8363155e0ab415482a715822aac556852b04a21a3c34c86dd021a2fac55a410d943e0d8c55782a9155609441568ac10a560a9c556868f0d2a1bf41558ab1021a0366005800f08be2af4314865d0d86127c06c410d95460d8c55782a9155609441568ac10a560a9c556868f17b6192434a8b8d05562ac40ab8cbf000601aa07fc0eb155600a41b18aaf01b62ae4066823d001e01740ac8ac10a56298c34c86dd058a03e600780cd01b62ae40148363155e0564560872301962ad41f2876d066a2ada075c02906c62abc06d8ab901420334007805f055230240ac8c5f0e460f945608abd156a2adc3148529066a1db436d870d0b4a159c2b48aad03e60a0a037c2a904660b94551815700de2ad411a8527001e0cc40758ac108ba333c06b825281d7149c02f800f157e03ac0148055157103ae06d83d3076501be154823305ca2a8c17082350c22149c02f800b001e35dc1a080dd15822afc037845d0052129450f87230062055c1328ab90066036c1b48c3b0ca2194c55287090de232e41ff8abb076e0dfc55983b907da12bc1d840df99e62a9206ccbb7154901f655f802900c2003c03e8ac100aa09d203ec07d156e018455584d306fa))) (q (ReplayFast.packedGroup 6 0xf3c06d800d155614e400a878900d100560028a1f0016000c01c803715662aa45b781eb067a0b8c2b2400d800a096c50f400582a6149c0068005008a2aba002c00d02a6149c05a8ab500ae2b0455f802900b6003c0028ab907d60e2c0658ab3056e0acc1988aab155a092c615868e800b00340a98527016a2ad402b8ac1157e00a402d800f07a6177400282b701960fc411c8ab70dd60cd43fd400d957e03b4557826102a62afc0768aaf01de2ae405a8ab507a6149c0068aa302fe0052006cabf01da2abc0778ab9016a2ad41e981530a4e003400ac0a7106d00360a9805715820554555853301de2ae40768aaf019a149c05a8ab5007a2afc00a8aa709be139455e800d05260a5c5568ab11cae361c1708d2e801b06841e9805902b21b4c38a800d06dd05662ee8bfe82ab02d455a8abf01de2ae41e980ed155e033405c80b702a6149c0148015154e11b414a816502a9054e05a8ab5157e00a400a8aa702a62aac2968159016e02e406680ed01de11b45578ab902aa0a541e9816582fe35bc5d54159816a2ad455f8153155614b402b8ac100520054553805b001e05640028aaf00aa0ab41218ab901962adc1e983f7066a2af41b78b7f0e79001655580b500ae2b0455f802900b6003c125816501960fac0028ab882cb2afc12580b5156a14b402b8ac1002a2a9c15982b9155a2ac43478b910e61056605a8ab5157e054c555852d00ae2b04014801500b6003c0228aaf0bba2ae41f580cb05720cb2022c0b5156a015c560803d157e00a400a8aa700b6003c02a82ad04862ae40658ab701b60f4c1fb8335157a0dbc0d284e50db22fec34386eb03a60ff40a683bb008a2f620a9c057158200f455f8029002a2a9c02d800f056e25446868e1d0f9a09f4556801d1552054c0658bd907d6053455c81590ba6177434e4159802a2a9c02b8ac107d62ae41fb8abd09ca036c1e788510801054e04180b5156a016455f80cd01da03bc5578ab905260a2412b83d31b3102d602b8ac103762abc05a80ef157200545218aa6814700c419b833f01462aca05ac05715820fd455f802900b6003c0658015154e015c56082b915620acc55681bb155e2afc15b8aab04960e1455c85dd08fe1cc202bc03d157e00a402d800b00ae149c295852915562ad46868aad070a2ae406d83d70baa02d4554804303d600c41978337067e2acc2fb8ab6816b2afc02b8529156a14ac5558527007a02d405b881f046902d655f803d00ae149c2948ab5070a2ae42ea83d701b614ac5558d0d155a0a7c0148015154e003c1c0838715662aec2738401097e1bbc1f686ab18122abc12b82890581015e05a8ab900ae2ad41f08abf007a0e2c559833106de1b6c5e38159155603bc02d800f0fba2abc0a98aad049e1a3a0a9c6d7054e054a0acc165013a015c55a83e1157e00f405a8ab907162acc198836f0dba03bc02c8029002a2a9c0078d0d155a0a7c0b7827d0cc60d8c0ac8aae82df00f46868aad157e36b411b8aaf1552095c14488de82cb015c55f85910052016c005854302ca010c0f580310a1636420b2c59100ae150c55a83e1157e00f405a8ab907162acc198836f17f603bc02c8015154e016c0078aa913b205940b78e57101a2abc20483630bae095c3d6827d05322ff20b2cabf007a02d455c838b040603bc014800f103a056660482a902a7102416940b5816a2aec02b8ab5157e1d6c55785d501b60054553838d156608fc10d8bfb157a1bac0fa80a2816b015c55a8abf0baa036c1f08015154e1824053c7510dd5028e2ab8ab680af015c1bb8057157e0f9c55c85d5002a2a9c1f98abd09ca028c501838709f5028e2c8805707ce178202bcabf00ae1b2402b8abf0052003c0768c090cae2aaa02bcabf0052003c02b8aab01462abc0768c08814700f402b8aab0e2e005455380a3157a029c55881a3070a2ae41eb8abf0bae0aec2c8803d157217943d687ab177d029e55f85d70576164401e8029002a2a9c15a881704662ae42f2827d09520f5c05340a3957e175c15d8029016a164401e8015154e016c00783e3034a028c55882b5019608cc07784a915721794053c7ad177d028e1f186290e62168c36f86a280af2afc01480b5002a2a9c0518abd034a029c5588153155e0d8c2eb80570e61054e0518abd002a2a9c0d283e3157e00a405a805b001e03b436b8aad0fc6036c53640a787c62afc0148015154e003c3e78aaf055628ca051cabf005202d400a8aa7001e028c05581a3033e2ac455284a50b3d028e55f8029016a028c55783630bae06f402bc057157e00a402d800b0d4e1a8c6058ce1043e354c55b81e315520cfc021803081472afc014805b001e03b436b8a33155a0aac558868f0d221b84005800f0d262a945db849f095a2adc1ee87e90e5d00f605380db15720e1401e8aaf001e2afc01480a3058a28ca051cab5047a00f4557826d155209ac555800f157e00a402d80a701b62ae402a8ac10a56354c34c86dd01460f940cd40a7807a2abc1368aa904d62aac0f280ed047a2afc014805b001e029c51983cf02a60a8c1508ac1156206ec1218a57156a2adc19a8d5b06dd054e55f8029001e00f455780a714660f3c1358aab047a00545538153158206ec1fb8ab5157a14b40d28baa82a72afc014800f007a2abc0538a33079e09ac555805704da2aa411e8015154e) (q (ReplayFast.packedGroup 6 0x74455481eb046601a611e8c36808b1b4c0a18045157a001400180b700ae149c081405787be1b4c1b64045800602dc002800b08b2118465d861d104e08ec1e98a50807b209c0be400380d600f455a800307e62af40d78045154500360878aba800701a4558806b00ae00f455a8061000a287c00680031556092400780451546069c0d78aa5157a02245c280ae808b011455c8057007a2ad40018aab001a001450f845508be2aec55e84e1025e1bac0e1406980d600f40348ab480d7027c556808b00ae00f455a8061001a000c5558295000a287c124836300a6003c0358bfd010a2adc1f680cb05662b0404e85270f4d02760018aab054a027204fc057001a000c5558295000a287c1b1805301062ff4035c005143e0034001812f1555016601c882c808b015c01e8ab500c200340018aab052a001450f836300a6003c1f38059157e00a406582b3155a020c0358bfd180e0112035c059007a2ad403083e7001e2afc01480cb05722ac4034c1b10f162af202ccac1001a000c5558005143e09241b1812f157e1a9c25a4057807a2ad4030800d00062aac14a8005143e09241b1800f079e015c02c8111107a2ac43df8aad00d22ae40358ac106fa2acc01c80650c922afc5ed852b0d1d01a60348abd001a000c555829506c6001450f824900ae01640888ab1007a2ad403083d707a22b0455b808d170901ae0348abd001a000c555829506c6001450f824900ae01640888ab1007a2ad40308a37170901a6006800315560a541b18005143e092402b805902222ac401e8ab500c2003c1ea83e307b62ae45608ab705722fb202cc03d156a016455e83d514bd016601e844f1569015e01e8ab500c2001450f800d00062aac124800f08be2af41ea83e307b62ae45608ab7157e2fb41598aad18362f6c324804599a611ea01ec045015600f2022c003155628d40068295000a287c12483630c8100f6022805d00ae0f6401e8ab680af00340018aab052a001450f824906c6089201ec03d1572003c5f6800d00062aac14a8005143e09241b1892115822afc159852d155a1a3c34c8bdb0dba19241b5800704510116006800315560014050403d801a000c5558295000a287c124836307a628d4320400380060adc560800d007a2ae42ec83d7055e2ab404182b515620a4405e805f06c6001450f8045155207ac02b8059156a01a455e8379021501a60028a1f00a6002c0d8871f0e2a00cc37380a280b30aec0028a1f0e960164616882c80b307ac02f8005143e002c019803900622acc1a8821080af001450f825f001901560858abc807b000c0068005143e097c15b8ac1042e0a4415b8ac1055e2ab415a8ab100aa03241b18005143e00f402b86a31015015e0418363000a287c029800f0d361b3436f8715146216840d881a9154e189c1858abd154a13cc26e827f1b26127c0098db7156d00f615b8ac1055e2ab40028a1f06c60f8455a837d007a2afa02ac005143e0d8c2b38569156e1f44559803900d2194435582171015011601b8255051230fa01ecab319a61944355880a800700340028a1f00062ad412f803c8007000c55c805f001e0f9c51b80ca807b000c55c805f157e00341b18005143e003c01480cb07d62b0407186a08007017c00683630576001450f8053001e2afc01482630bba032c1e7803d039a2ad43ad8ac104420fdc1f8823b157a2adc0f3808500062a8c1728c431561000e17487ed000602d201ecabf007a0ddc55a403d8a4e001450f800d0eb62b041f885bb156e311c36d86ab15ee0d32006caaf001a2afa00aca47154d00462708cad105900360028a1f001e00a40068527007a0044555805f01f607ec5548015156a14a4560805500ad00560028a1f02e60422008c00d0052003c295852d15822ad41568de0801b003400887f1001a001450f801100be017455182eb02ae1e843b54011801a018402f805d074237a40068011000a287c02e8aa302ae1e843ab4011800a287c02f8aab00ba00445518ab105420302006c005143e09940068ac10052001450f800f008a016455585430546005436b80cb155a0434155868f15621a545ed86fd0c9230dc06c8aa3107a06b42b081b680b301140068ac10052001450f800b001e30241e78377156a073c06d8ab907ca0fa41888ab7157a0cd43b686dd0ca6027c5b78aa9006e01640358011029a052a04fc005143e0cd43b686d90d8a02140f38645013e004206dc005143e00a400580db00b22aa45b781eb0c220cf4559823f007202d636e8653105901160148005143e003c0228aab01f60aa40fd8aa9016a016455a872302e62ae205ac005143e003c00880eb029a33fc0b382e50c262aec558844d01fe029e30e823480b3001450f8037100e2adc1f28057857e2ae2022c00d158200a40028a1f001e0a8c00a86d701962ab408682ab0d1e2ac434a8bdb0dfa19240228ab507c21902022c005143e30dc034803901b22acc1bf883c802b0a8c0148005143e003c06483cf002a190455a8723157217541de81e9155a23d40f28aa8802b03e436d8bc7044500360148005143e003c02a82ad1572032c06d83cf07ea0fc455a8ab7188e1b6c5e38015007a201c01b8aa903f60034555403d800a287c128825d155607ec5544015801e00a402a8ab9000a287c1f88ab707ea2ad462386dd0ca61b6c5e383f7157a) (ReplayFast.packedGroup 6 0x2a8c0028a1f02a20154557800d000200ec55a8003019a015c55481eb100a2afc56081c50089015e0038aa3000a287c0a88055155e000c06681d1027219443558055155e0034000803b156a000c0668b730a2d003e02a8aaf0002001450f800f0eb9015600080ab000e2a8c00180cd000a287c07a8ab900a7014c524400d800202ac0038aa30006033405c80b70162001450f800d155601540788aa702a2081c34b405580020034555805507aa2af401d8ab50156001c5518003019a001450f8aaf04921a5c227883c80ab001c5518003000a287c55c882701ea2a9c3908aae801b000c0028a1f001a2aa40298ab9104e03d45538aaf04aa018a029c03b156a001450f83d507ae2af4560853b0215003601d8ab50006001450f800f001a099c1168053154e209c1ea805480a700140318a1e808b000c06684b4801b000c05b803b156a2afc00781eb000e001450f8235001a2abc29d8ac107ae175c2b08ab9104e20f40ba841910d500ee0038aa3000600141e983e107be2ae44138039958200ec55e400f83d6000c05b8005143e08f411a800d155e098c55f400d800602dc00780f508ba2ae456083d30a762ad2004c003016e07ac11e82350c2202cc0588005143e002c170833d04be2acc0378aae8003000c05980b1000a287c005800100122aac006823d00260b84173825f04b22abc55481eb002b01140378ab2802708f40028a1f17720c3a006c0071546001450f8157001a001c55181a7154a00040058cf2801b000400680071546000c0668005143e014c334400d8016020406f4009800a287c0038aa302ae0004004800d0c91002632b8008801b19940038aa3001606aa004c003019a00143be4001800e2a8c00180cd000a287c55881ad00022abc0788aa702a20024555838f0a8d00260038aa3000a287c0018001155e03c45538151001a2ac40668b6f155200dc009873f00ca00242ae4013800a287c5b78aa9006e000c0038aa301e22a9c0a880f5157206b40668053047a395c5568a23180e0da2000c00d000a287c00082550492015c55481eb1555000600180cd000a287c029800715462ac40d6800117fa302c38a86490026072c5554013801a001c5518ab1035a001450f80530006033400087150c92004c5598015006600dc55481eb000602dc05980b1000a287c005823b0a4e00c44478337156e2ad43a08abe802b001c5518ab1035a001450f8053000603340008bf28027001450f8039002900060068ab1000e2a8c00180b3000a287c0058083010a00040048aad156e004c55481ed105e2acc02b80150c9219940ab8cbe80af000c05b8005143e08f412482331555005600180cd000a287c005800f00b20194413801480272ac40028a1f000e2a8c0ab8005143e00240038aa3035a000c0668056801b2ac400680131555015e0988bcb03a1004e0098081154a002c00781868027001c55181ad000603340028a1f00a62ff45f48013000e2a8c0018005143e002c0078827154e30945144013800e2a8c0d68005143e004c5f88aae808b07ac19e4013800600460028a1f000e2a8c0788193154d0036003821905d5001e0018005143e001c0788aa702c2004c5558005143e09340098aab001a2f6c0088c1b155a184c001800701e22a9c07a8ab9016e001450f8af103f2078c226821d157602a4036403d889a0e62009c005143e000c00380f1154e00441728ab101ae2ab4048822f15e100460038003000a287c0088aab0122183c0094011801e002c0a58003000e03c40028011001a1b4c001800701ea2ae41e98a3506d9004e007800b029600343698003000e02dc0028a1f01222dbc2938aa9006e004c6a4845b156a060c1b640138006001450f80070122149c07a8ab901e208f440d801182fa115455a400d8006001c0788aa7019a001450f800b001e19240068aab0122183c0088abb089a18740098c13148e01a2009c003000e03d455c80f1154e004455d8451157a13940068aab0d0203340028a1f02c204d2008c003000a287c003800d15560244307864901e22a9c06680b30162002c0b18133184e2aa45598b6f03d60b8c19e400d8c92001450f824d0006001c0788aa7019a001450f8161186d001e0038ab508be2af422a8abb000a287c5578011155604bc34286eb001a2ae41ea84e1038500360038ab508be2af422a8abb155e001450f800301e62a9c0b181a509c60912003caaf00222aac14a8005143e092400386490da62f6c51a821f00260daa003c005143e2abc0088aab0492000c0668007157a11440064007852a001450f824900060f7c01e81a5154e209c41681cb000e32dc34c403d800603341124011955e000c06680b1000a287c029800b001e00440a5861305ca0b8c558829704be00f455a80450c9224b444d8161157a2a9c1ef81e7104e321c000882c808b00f455a8005143e2abc007800b0022052c12f82e515620a5c00180cd00a61b4c55f8045026e2aec2288abd07be079c6d54045801e002c0a58613000a287c293822d00ae05c4436403d800a287c007800b0022052c171800308aa116c55d80dd031900465578003019a02dc05980b1000a287c0058143008a2ad422a845b08c6117c55d861d1a922af411d8805047a0dec5608031157e0f8c01985d7002200f2022c143029a2abc00180cd016e001450f80450c92)))) (q (q (ReplayFast.packedGroup 6 0x12f46dc89f88007000c2ba41cf8c2a00a46d885b90b8216fc4d5820505f6073c45341d1805209d417582cb027e01720e7cd2d09b6123c0a1806700b9073601489ff0ab6153c48889fd045a184428485410b7616f44d182fb114201e430182cb00ba0c5c09f8d7e83970d240b4409d88420272097c483025d02762238483013905962638164838b0b4439c41c385960b1402e41c1916218e20dec4d900b9029e19480a683770c643db81a280df182c26c806e80e7276c03940e781ce0262081ce03078d005e00b810282e7005c0b9416d802e05b2053c017014d027e00b809e8263005c098410d802e0432040c017010106de00b835880b3005c02c407d802e01f2034c01700d106c600b8c6a8067005c0194073802e01ca0d7c017067906b600b882e81fb005c07e41ab802e33da0aec01702b906a600b8e4e834f005c4f141a5802e30320d1c0171ac5068600b8cf0806f005c01b419f802e387a0cdc01706c1065600b8d22829f005c3df40cb802e337a061c01719a9018600b8ba080bf005c5c3405d802e032a02dc01716e100c600b803080a7107c08c86f48047005c29b402192360bec4774017974a005c01080530246066c029806100be017402d8753029e357c06f8e5b0c26008c238846a80b7005c010805302460bec061805f00ba28e40ca87c88047017c02e802305d60c2406182cd00a6018471c805a8337014c3bb80c300be017451c832905d61fe20cac32905d5008e0118053033e1ec2061c02301861e0c3cb40c38342008c17d87830345014e0cd80c3032a014a0d1c79b0e9a357c0cd80c28343008c3c187b0833f1e5c17d874c80b71ddc3b9877b13e21daa029c05d091e1cca011c23d00be016c00b8023041a014a0cec4991751066e24d805d00b607740bd4195890a35a2061c0c300c201742478d671b5d064e6b685f31a09063e2b98579056607e20c6c50703d6147a0c4c321164501ce0398d631985061e17c88dc830b0be448b41838a9a15140ca818f158d05fe047800082ef18dc19141078152047408341758f1a1e3c2ca87928207040c222417380ae10ac6ea417185f626aa0b7c2fb1c1d05b62878511020505a639b84e91a090596214846882c70d0c00040a78c722cc431d40a5814e0292096c189025a110a025c3c900960f120b0c16113c2163c4b841618b1a162c4ab415992f225c40aac5831415027e24d841518b6027c27a4133837e062a088c1110e690416247814302ee22140998079005610b408280571c59054e0a1830482a3140c2fc414b89a21d2209cc37901f104de1c58884826b051c0894133828605dc4428041025504c605e8e1f0c262f1407e412f88421102088c6f30f01043e08788cb0232045c4cf410f913e215c08e888c821b17d416d8dde821710a426a8b2f0c1634da084c38906fa35c2083c6b505bd040e08f81210061015e307805681ff0eac21740cd892e033207dc635152903e62438ac881e3183c70440ef890a1122075c421152d039602d8ba681c70fdc6c140e18636379206fc5ef1b45037620485b106ee366a06dc40b16cd035e20e85f31b9a10da059c0b312ce035c4d480ab8ffe02aa06cc2d118d1035e2c6893081a316bc6d840cd82420d7422240c18a02358429f82b7016b0fdc2e640b39bf626ca04ec09d088102be19584f8815b077c27e40ab894e10341cf83570a0e083402483cc8153047421d40a7814e28542cd8a18814f16542cb8a12814b285c50e85931435028e179814a8143140c253409f991217a204ec4f502d213da048c2d705bd021617782f1056a029a041c2b5047502060a1801f0022387c71040559c322ecc70e405380aa014a03ec5f505b60b646ef40739ac62c8c2da406f8b8618da036c0e5013101ae0b682ea80d3041c6ec406783b601ca032c22b062a3862031c51d1952141430d405986e2184c210835d0702387c2588baf0c3a00c202bc48f0cbd015612783fa80a70fec126824114d101160178281050e0acc459403b891e381a01cc2c7195500de7258df119ee348c5b240338b5a325a00ac379002708b42a14011809a010c0bc400f86f23582006c4db1c29001e0038ae915ba0a24571400b85f2222a004c5f50bda0bb2003c00716b60a345a84007851e0a2c5a5400583d607ec133820f1bfa349a001c5c70b9e0fc42bc4001800e2a8c0028a1f00122a9c0a8800100060334005800d155e0a5c5588abf03820342006c00f155600040038aa3000602cc0588005143e002c0488011156200345568373053e2aa45608b6f03d6099c29c82e1002900360088ab1001e2aac00680071546001450f8009154e054400180cd001607cc6798aa5187600cc01b8aa904ce0832008c00301ea2ae400780111555003e000800b05422ac406f80071546000c0068005143e00245538151019a0382006c0050c9500260008003000a287c0788aaf052a0a5c5558ab1001a004c12a800915510036000800301e22abc14b8ab105262ab414c8ac1052a2aac05680a9000a287c0068003000a287c0038aa3019a0612006ca530c9100060038aa3000603340028a1f000202ac007800d00a6209a007c055155e001450f8249001e2aaa006c001000a015400180f700722adc553803b156a001c55180b7143e0034555807d082e02940338ac08073001c551800507ba0f6c01c400d800e) (q (ReplayFast.packedGroup 6 0x386c6b0822f032a349a06dc31f0b6e352a056c5150a4a109421381a680d7036c01b814702c90016001806b031e001405681b5816615f45b540ad815a000c035813b031e06ce2a7857d0b1225ca056c005000601ac0c780ad05f606b6456858310f9063e30980290a0633ac65481131be2069c0d6833b031d02b6056806a8277140409d41a79be2082c0184109821233aa06dc3570816036c6548b95072104fe0ee817c80d7000c0358ca906ae069c014835106be067c084406b80d600140d9813f0ab6154c0f189b0827f0014035813e8367069c014848f0101069e0028003073e05be67589528297002428f413f827e153c2be891e827f238c2c18924819302dc064841a81830bf4474406b800a000c03585010c2200a41bc8d61045e04fc0ca81130182371a09fc13f0a4101ae00185010c2235cc28e81c906be3584117820c800b01ac2bd800300d6105463b8de301b2073c002814b015f0fdc057414b983a00a402e8c2103b233ac520801f02960ec2002c0d918ee00a403e86111ae603740d38317000a0bb20a5c4cb09f1028e2108483029501ae00183cb000601ac05141138a06386a035c029006e01f4166819701b217a40b7806b065a049c0f081b50366390408941f3832a07c60d5851c831b16ac6a641098c26140c65485f906be290460f834507e215d2072c02900fa0212051c1f3031a000c0518109081202e41ba80710c26337400f81fb089a0392084c003005201f428f81090be617b40a3808481cb00a40f880e5032a0e52084c0290a4a38dc0ca40a38006063408480d90c2607cc014807d19ba07ec0a481e100c201747338315014507ee014807d030d042601485250a3e33ac1af81ab1842051c08441f5891e343a0f9c003031a00a40b8c07d02e102d618b80b4831b000c06e802900fa03640d383171a4e0d7c6b98611041a063417641e98c2216cc118854083cf25340f2c47312b9074604a8bf7169d073e25385ed0be60d5c654840d073e373c2f08c21087a0fd46e241b185da068611a8e1d0592178a0c3c2f105de063471541719c5a00760c68bae801b348401f839a80070074001857b001903ce0ee8c5a803b000c00e800d059a17a4014816e803b05c400e8003001a0b3419685e901e607840dc81b505d639045ba80cf1c29003600681710042152c2ac88f105f6219a0b8c01d000600a40d0831702de05c41fa83f71bad06160c28583030d068600e8003001a0154035c2cd186a0cb40d08ca1056e01aa0d0c0290bd20684196401d803a000c014816f0bc10076001801d0bc100be4d182f91221007600185e3059a000c2f182c9001a00a407a85e30592052401482eb046a007401780fc813f2ecc11a400d80060034014809f036106de24981988363004c0064171805205c20d3c02900c22fe402e400d800606c4206800d0006069c01085590b1a15fc47041b1800618444ee81af95062dd423a41a78b4e17820b7c317062a03d2010c61502de0bf4010417180c217a2010c02110c905be4688888827f30641ca40f58812106402e40e3923a0be44d740b5827e0baa038c3991bb62f6200accfb01650036001822d00520de400a800d074216bc2d98071016a01740db81ae816b134426b80e280e300542d9813b0be608b400683790052371c70a81a700ba06dc038841904e201441ca400d8b620ddc2a140038006152c2aa800d0c2a08140b780ad805201fe0a1848f00f20194033888503ae01741ba8dd7018637ba02bc22704e900360018555001a156402b8615039e05c202bc0030aaa1564006861502e2004e1bc86130286123c02b8dd71ae210a47208d870a7d003600681e500fd003609d85f3045a0de41d08015005202d472380130b8a00340d8805d00e2376c1cb80f503a1016e02d80ad00b9079618c8d2d08a235fa0b7c16f1155078e17d88aa82f334b41fb8db082e305e443540fb8b1a24ca001c615000605c407d82050076074e24481e481f705c40018489039e074c45380b501f505c60f181e70a9e05c20f3c0030c2a078c244820503cb01e40ee888483c7000c0e7848903a602d42ad88650c2a05e20e9c379091232bc2678dd108ce0b9471c40b586f2184c014822d1c1604ec00a88f70a12391c6e88031016a01c4156839703a3014413841cf828600a402b83790be6375c71c84d1099a08c402e805b00ea39420e6c2cb065906be03b860282f30bec382417385b6390a07dc2fd123101fe11680f10c2200a409d8379002a17d4284850d001203ec03f83eb1b8e2e240388273035e0e52009c3770b86004a0b8c8a505f6269a001c00312d905b648c82f9135500ee0b888a680071854001855b007610fc28483791c7208c4117837900520084432848f028604e46eb8173020a030c6ed403b8006153c01d816d0a12269a0b6c54f0276269a01dc54f05f600ec4528509027708b44cb403b805201e401d85f302760414247814300ca340c0ed81d71ae20fcc02e403b80f200a4475848f02860194033888503ae01741ba80f90076386c0274003839e26ac50781cd0c2e186417d82f9114e246403c81d3000617d42478885060e071c18485da827717cc24b816d019a05e409d8022800701e401480030c2208b43018541058a0b2c2dd81d1062e0172001c07903c609d413988f5058a000a0f1c22b16ea000a0e9ca0f0976) (ReplayFast.packedGroup 6 0x7aa0c7c24517362e0a0b7c58b130504be68881868223089c5d7405980b204ba066c11d022234a2034c007019a01a409bc2f902dd01a60348007027d04c64c182f911f1027e04f8e18819b01a400381a105f204fa01ac0f90842050c01a8371019a093c05d831701f900d63098143010a00e401a40eb925e0bec43c4069831e080c0348007038101a600381a102dd016e0db8493026e04ba015c4910c2604bc05180eb1a0e0d3c091802b004a04040348131099a016a0e0c2fb01e906862c6858b1255066647e898a83230bec23b8984831f001c112414b9b86063c17e8880828305040a5405980b203e20c6c1db065905ce3058e04810b1084309814301f203340428371033d05be497858f1329052e26b8dae827f08d40fb411b85ba34fa07ac45704620f02072c613028e10b470040978842121c3f940178842121c00b40098a0615e40c687d6800f35cc0048325000d00e62f980e4800f00e4004831506320c5c0b785251c6e19fc2f481a101ea0e2c003400986aa0022038c1c104220642004c071001233ac0f3400d9c322ecc6c740099ae600240388ceb0072085c0cc8db102f2046c04b82cd0019046e10881910b95025e696860d0a3e025c71b80db0bea068414182f508a2046a006c257001900266758039033235cc6d8860d001238dc09f814b1a39002645880bd056e002417681730a460b640ca413f8a3e38dc09f41999ae600e4675819912a506c6095817c8333147c71b867f027d039e43480b280e3039c01c8ceb12a611c469d807081cf08e424480e6827f17d42f681b080e335cc33f80d9082a378c0388c2081cf09540738ceb042e04fc711811a827f07740cc85250716094409f425788f209da12acc7702dd0036137800d173a046a129c1dd0209093e07c824b1bba108a08dc12716c62d4c5758b1f051a046a0a5c3190c1a36c415688b1059a38740a5424b8842121c30981431c01062e12582f90315002e005886a83b3093c0ec424b849624cc2c78998807300e4675825311fe160447c425399d60be44c182f90b0202ca04bc0d9012e1492038c41507ea0fdc03881dd19810946074804e849f16242c38938849b262447d424b8b0e1624495423986b638bc28a403982de35cc33f82cd007237c411c42499be625042c489cc846b162c2c688da842f33ac02a41f791ba163c48341ad835a15f410b40d383ee06ac05e8234800f022c0148087000e034c3ca424787d60fa431e42458636393211dc5851381062e0c588e30b1e24220e4c24512ae161c4bd418b8b12161c46d40e181c22e6a0a2c18b028a1322041c23b01060722122c58f0b12279a034c03100d2040423442438b1a250a111c58504861634239895e843f087c1114193897616440c94221844225ec2c28970848716342c28968843f087c2c28878847f16142c688c2847308ec1374229847227b44f540458a1e0114114423993ea27bc4f94237846e162c2c68948846f256c2c789d684671f4c57c87ba843315e410c8572846316342294023806a00cc011422b8c1616fc70240ff81fe12540184229875a15e2112c2250b12161c2c2894e844b08944b7858f13bd08962c5858d12a9088e10f887c844316242c68a0c843f16242c688a6843b163c42f421b89f6134402f419184260cb20bac19102e908661598280804715d42bb808d0045085e456858910f5084e05b80c503c1084615685ca815b0d6c05641c9856e18e20dec4db0379066e07a85e8807b00f40cd40a38146072201ec5050079081e22786368347330c26c81a283d70bec44841b38e22263a0bdc1dd18c501560bd81eb00aa373c00181b3139a160c4a141eb80aa254a0bdc05512d905de1f483eb02ed03a60be810102f502be2408a6b0c0e2ca202ac05500520364039405580aa03a420a85e91bc602bc61041d1809207420c3c079030d03a607482cd0006015406c81970bd20fac2e88e29018a0b340c3832d00f207820c3c2cd04ee09d42e482b70bc503a602a800301d223fc2c188d881d3000c2a982f91319012e1f8804a80ab07ac6b981fd1a4e0d246e78a0901d2000c1668c77030e081c2398054840f24ec2c789ba84070b3468e41eb93ba1ffc074c0e91a4e35cc1af820d03d6003a0fdc2f91251003e307800e81d303a42c181fa81d3000c49f855911b10036074800c83f7000c4e3855911fd078e263809c83b3250c2c789c0839f263c17d88968393134404e418f91ce0bec42d4187927a163c4de410d83720172084c127000103b608e800080ab03b44db80b300aa2332076c583126e24a445d805585ae041a01ec3530a3900163eb8c8b0b7e0ec2001c005063200a4001803d01da00a4001805506be0d4407e4055807a000c002831900520154076c147006d015630680290a4a082408682ee807b001469d8055000603b41ab802906be0d440cf8109007a063c002860d063234b40c381c108be114405b80c900e1061e30683191986070415b82f481db015401e818f000a000c654860d063234b466181c1016e0adc29280ed05ea117c2288845072d03b62fa851c80ab063c02a800481cb17d4042405586320154661403d831e00143068003005206244ed80db00fa017407a8c69059e03b4072835f030e00a40a381ab1202116c01e40e58a3a0e6c1ca85f308aa03920c7c0050c1a000c014850106f2))) (q (q (ReplayFast.packedGroup 6 0x105406c821a8023000c0158127005e043c033805b005a077c055806d0022000401982f71bd6266a01ac02f00ce0112019c8b7011e242a018c2db026900be0ce800280270774009402d8006019c006802d0c4225c4018817b0b1e2782016c00300ce083c006819d135a25c448d803103fe05ec24d88d50066278404780f3040a2b7200ec4890c2601aa00acde704ed0046038887e80070074016800d005e00442398003091e033401c80e3002a02140494003805e004401a801d08e6184c001802d001a008403e80d900e621bc69487350de6035c0a88050809f0be417d821c8023004400e802d001a218401c809a805f0074016800d005e00e404f4035803a00b401a800b0073123c02e8081000d002e0688589001500d6006803502d9004600e802d0796004201ac00d0b12237417c892e803b00b42d4800d006a2804027801d02e100d60328613005a01fc0a1848f010200d402c80390a3d00d6016806500fe00d42d4848f019a003448d89ad12e208044e98a1113d202a404886af0e020584206800d13d2274c46a8105036e075c0ed89fb074e0182054c11d11a900d624780cd176204e401a407f80ca00b42d4800d0062016c055807f0b1e266a03fc05b0b1e242c17b889c80e32274093810f013205fc42b40658b5207242d4802d04420174022405b80b6239202ec3571b9e184c0a1848f0072020429140338c8e01b4019405981b203746b98d270a0233740f4819500ba08bc05a404f819e244a022c04501ea162402d4045924e1624472403180b2246a016c02d00e200b4032802d1b620c646968179039a2c8c0e1832d0426078406580c300ee180c2e58045044900b6027802d009e019c054803100fe06d2057c57d016501fe17d81ac809f013c3ff807f13b9013e03385a900620034075804f0b1226aa032c13b01520192033c0af01b600b601b801b005a051c03380fc81b702bc2d4800d12e201fc0aa4067859a019a032c1cd00c902be2d4822112ee02a66548ceb02260d440d3409f821a0be417d8862802b003400a4093826e04fa042c0031a521cec38987350e061bcc309800d010a264c46481b7134210a40c983090125021617c8905116a021405481c1121d026e48682f913390146068858301cd00560c28014803b16a40068a011a4e35cc028809b122607bc106801d019d026e11680f1033e39140d34085823a19f40db407181b60b34038405b926a0bdc43f4059935a0bdc4544011801a0044010404f84420bec10f404d83060904057400d8b520034026858d0f8d00ce04d817c801b003408f805904a5004e02d8252801b013402785a9023e027c289801302b20484042810503ae076c01985e306520032009c0130409027e2d4804d0256039408f85a9009e013404f858d12d5027e04f812d1c1a144c2c6815902c223144bf894712c205240a7809112ea1ac435786b309fe17fc38c87010bd61c4c28c81b7083a0d2421a816912c9053e53a8a830b4e0ea45ba81c5016a053c70c412d88663834289820f029a050c54e8487164a2d4c0968b3317ba19bc37f847c8293258408e88c4823f047c2d4804d0257163449a41218c2206ba08fc04f0b52013408f82f70b1a21fa08fc58d11c903d64da82f7115d033e4d282f71145013e0268513009e033c00c80250b521de43f388010f22048c08b80870032022c013808903aa1f1c10a818316162bd40b1830306522c3a067c04d0b5225e4072807f859a184c2f48197083216b40198317029220c472082eb00fe07e40674093875e341425581bf0e0e0bba022c613008a024c1e480fd033e051c22c834705d9039602685a90a26088203fc1490372390427640718312066a033c315062e066a032c60d1b620c640bc807080af122407a404f8cf6013403f80190a26161402b884e806300c403c806511d6054c24781d703b6019c072805d009e0dd46eb80c307250446024867480af0b3403c820300ae0852018c8eb0242047c08880f906e200c2026c04d0256163462587b482570134095858d0f2a0be43da412b8256013400c802501f504ae02685130032009c0e540fb825623aa07ac613091a12ac0b2404d809a163406880f501f61ffc0d040f5809a1634068851305f603d43ff821e821b221c17e88ec81a3034443882fd11ad034617c82fb10b10136026851302f603cc112404d8a260134107806903d6079c04f86130286041420681d703b601841ba83a703ea375c7208c0f0652179a030c06100ba179c18a82b71c31027e18c80d101b6027a066c1431b620c645d98e191c8235dc550404d8a2607ac066822311d6080c088804d042903360f58003021a07dc0fd87ff0b16163428981a1046e252c06688bc83f716342c2823f01f6258c066895e821b07342c685850219073603281cc83ef123c033410d88961ffc4be4067828601942148aa10e1e019c0a983f30219073618c8d2d037a076c0e641eb8a2600420f3c58d0b0a03ec17c88e2839708540e5411185b20442008cbb10842121c0a1861300d2004464141cb976201a209ac42d0269002e00582fd05f623ca060c0c11105031606280c70ba1070621481ca836f0604251416f82de1614121416f82de16340db416f8ffe05ba0c9c62d03261d0a07dc58501f506de0fd88d882df162c11d816f0b1615fc4df81b71a2204c20dbc131030e) (ReplayFast.packedGroup 6 0x405c804b02e5001e01880010f6e001c002860b002a005c05b80b906ae373c03b85cb0736081c1ca4017802a00c400087b7004a0014305802706ae129c2fa801b020500560188001004a0d5c005811100c5001e68b841300e5001600080a100610006003831d0636001400180290001001e6578005800600c400a8007000a08243db801f000e141428d8017001d007e00a8cfd00610056001800500620054003820b0412182c3db800f00f2123c00f80a703b609d40118e510105007e07481b0802b001400182cd0f6e31a40394005802a0094018800701c2007c00289528063000c01b8011006201a4107818f030e0892018c0370f6e00442478031176201d40ed840f00260b2c0be80e9008e03da01bc96d0022000c01b8187002500de01b8319063a1edc03780130022070c00c8d1c806f2ed44b6403382360ed2012c10b091e003a010c1a700f203a200ac9db01b206ec00a40198c1e344c1bc88f71ba50026012800300660064004867b132100260018025001200842c48928801308f40098003004a00cc00c8929006e10341ab848f001100de11e80030b1e04c2012c2f9174a000c4a280030b1227442c7858d138602ac4e540158c0200d400a8025000616244a24035806a005400e80030b12236201ac00305f224a400a858900390056300801500061edc03982d1031900ce0a6800e806308ac30581a9004e17040de402f8006272a004c009073500b60eb81a480570d44693402989160c8a012c00313a1008e064841b018e05dc123401580460534017400f974a003c008800f0006272c001858d12890046001816f1129003e012800f0c3e18942f683890a39003e0078011002a00a4001858f125100a6008800f002a000c17d858f12890096008800f174a00bc68b800303b10056001898305f6270a007c00f0022000c1ab8ca90a3a17b430f897705f600c2007c011001e1ffc0174011800600445d28898802318540118003004a073c3ff88730b1e2242000c003000200445c0889880231854001816f0002008c00880150eb200a403488911bce34cc0568855024e03b444940298002000c30a80230ffe225c012c58910e5005600188810003000c5c0802900020bec00a8127004a00ac01680688057000c00082fb0056261c5c0802f0ffe0454018c0af039d00ae5c0802900020bec0018015130a06444c08929005e0604029808f13061ffc2c481ce802b00ac000cb81000626440018b81128a00bc0148117002a191c000808f006e270a000c003137200a40008031172602740f18483026627140c08acf02b62b0a00ac003170225140178029007200d4019808f03be0b2c196801517761afc018403980062e044a2802f006f1ffc2c489d08067000c4a28029013200d404780310066111c051815b02ce31e451040358006270a019c0030062111c24180a318f228ac0ab8ac48063043c084402f8006052c0af80030296240a00ac03f002900b649489831bce05fa015c2fb000605bc0a5898b0f9602b2014c003119e0bec46340258232045c4c240238006052c44c40218006263a00ec003036500660018880801f187c2f684a680130024292851f07020d7c1c68d71001e06ac09e80d917b1003e004852506be0e3428f83811ae201ec1aa8d73073e001c5d28089004a021c3d980d3003201343c840098086327c010801d19ba30640078043174a06ac0f9851d094e33f40f6838b07020e3406c8bd9010203cc014802302820022014c073018a017c2338b050052015412681e5168100a64a28583139d008600e8cdd008600840d5851d07161782013c1a318f5007600e8ba506ae062c0e4401d803a00860218c9e803b337402181f080330404020816b0251004e001816f033100460018894801b05bc001c0030022006400684b70022006400180bf017a02ec0588d350286004c70c80df06320574681400d8032000c00687db0f460be424e88388033006409d8019024a000a00cc1d30b52000c01480bf017a00846fb8143003236c418c8d2d194e172c1838e3d1c8212ec16685e905aa147c28e832d03fa0d241be81c7171603e4238801d004e13ac2fe883e804f1f6440781070f0900763f38815020e1e4200cc0250032007407d402180060234013800d0286008418c87bd1c7a08642c188348043000c00685a91072208c4198029003a20442398d310e6a1c0c41d88230ffa009400c802704661e1c07f81b71031007605d875f04950046001801d0b52008409d8010803b000c00e85a90043008401582fd05f21d52015c77905ee1f9a010c7990e9e0bec3d9401d800600446fb8029017e02f404680250032022c2d4801d0ba2065c010802b02461bdc2448b21162a2c7458f80a5045215a42ce40218006009400c8123003a004400180bf1bee02f42e8819701de00a405d80b1010e02240f086f716120004590817515f9007600180111bee02fc05e80bb016236c418c8d2d0b960b342f48c930659004600680030ed21f6c17d80d480170e7c00340038016004c001400b8022007400580d1009e163c060400b801a004400e8021015600740058010803b000c2bd800300ae007400182250056049c309803700fa10b40a28030803b000c00e8011001a00ec006858901d5004601680030022025c129401b812a006c024803c8023000c01a80110912)) (q (ReplayFast.packedGroup 3 0xc09780068003001400980050002163400487ff000d00160558017014200142c1800c802f174c00a857d000a16140508001800200ba00ac0010391004e0008220802300044f2400d800225ea005c0011215001e00088e4800b000400189ce8003000c0008011002600141668d1d0032061a002c00d000600044e48589127d000600380010006002446c85890b1e007400288f8800f000c005800f000e076411981871a2e065c693802b071200b401040078006000400280a1049100161cf840d094e373c1ab850303a20f32000c003000a0004003840f080a06ec01a40058062000401280050c1600540198b66802b) (ReplayFast.packedGroup 0 0xba50002003c0048003002a0044002858f025e002a002c00f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25140 : (runProg 6 (evenMask 217) (s25140,get4 s25140 0) p25140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h64 h94 h96 h100 h107 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s25140 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4416 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,Z5841,Z877,Z877⟩,(R Z2055 u36 36),(R u121 Z3045 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4784 u27 27) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6823,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R Z2268 u36 36),Z3469⟩,⟨⟨(R u65 Z415 65),(R Z5099 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),Z7069,(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,(R u121 Z2535 121),Z3733⟩,⟨⟨Z609,(R (R (R Z5313 u27 27) u90 90) u93 93),Z609,Z609⟩,(R u100 Z1848 100),(R u62 (R u54 Z2780 54) 62),(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u27 27),Z6714,(R Z941 u27 27),(R Z941 u27 27)⟩,(R u121 (R u107 Z2112 107) 121),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z305 7),Z4883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z6880,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z3522⟩,⟨⟨Z481,Z5184,Z481,Z481⟩,⟨Z1598,(R Z7172 u116 116),Z1598,Z1598⟩,(R (R Z2610 u116 116) u122 122),Z3800⟩,⟨⟨(R u7 Z710 7),(R Z5391 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1893,Z2849,Z4162⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4699,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z972 28),Z6760,(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z2183 u110 110) u122 122),Z3318⟩,⟨⟨(R u71 Z327 71),(R (R Z4931 u78 78) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,Z6900,Z1205,Z1205⟩,(R Z2423 u43 43),Z3606⟩,⟨⟨(R u107 Z526 107),(R (R Z5218 u27 27) u86 86),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u65 Z1700 65),(R Z7484 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2661 u116 116),Z3875⟩,⟨⟨(R u71 Z748 71),(R Z5461 u27 27),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1937,Z2866,(R Z4236 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z988 28),Z6797,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u107 Z2234 107),Z3388⟩,⟨⟨(R u7 Z344 7),(R Z5069 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z6978,Z1378,Z1378⟩,Z2459,Z3663⟩,⟨⟨(R u28 Z563 28),(R Z5275 u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1757,Z7672,Z1757,Z1757⟩,(R Z2690 u36 36),Z4020⟩,⟨⟨(R Z806 u78 78),Z5741,(R Z806 u78 78),(R Z806 u78 78)⟩,(R u7 Z1996 7),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4300 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4541,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z5857,Z894,Z894⟩,(R u100 Z2062 100),(R u121 Z3055 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4793 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z6833,Z1077,Z1077⟩,(R u107 (R u100 Z2273 100) 107),Z3473⟩,⟨⟨(R u65 Z424 65),Z5145,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z7080 u116 116),Z1553,Z1553⟩,(R u121 Z2544 121),Z3754⟩,⟨⟨(R Z647 u78 78),(R (R Z5320 u27 27) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,(R u100 Z1855 100),(R u62 (R u54 Z2787 54) 62),(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4662,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z947,Z6725,Z947,Z947⟩,(R u121 (R u107 Z2121 107) 121),Z3231⟩,⟨⟨(R u7 Z314 7),Z4892,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z6887,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2332,Z3548⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5193 u27 27) u86 86) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u96 Z1640 96),Z7294,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2619,Z3824⟩,⟨⟨(R u7 Z719 7),(R Z5404 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1900,Z2853,Z4176⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,Z6767,Z976,Z976⟩,(R (R Z2188 u110 110) u122 122),Z3351⟩,⟨⟨(R u71 Z332 71),(R (R Z4946 u78 78) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1217 96),Z6919,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2430,Z3612⟩,⟨⟨(R u107 Z538 107),(R Z5258 u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1712,Z7508,Z1712,Z1712⟩,Z2667,Z3966⟩,⟨⟨Z771,(R Z5496 u27 27),Z771,Z771⟩,(R (R Z1974 u110 110) u118 118),Z2873,(R (R Z4254 u27 27) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4764,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z999,(R Z6804 u116 116),Z999,Z999⟩,(R u107 Z2238 107),Z3425⟩,⟨⟨(R u71 Z364 71),(R Z5077 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,(R Z6990 u116 116),Z1387,Z1387⟩,(R (R Z2475 u46 46) u64 64),Z3690⟩,⟨⟨Z573,(R Z5295 u86 86),Z573,Z573⟩,(R Z1788 u36 36),Z2735,Z4028⟩,⟨⟨(R u1 Z823 1),Z5777,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2012 71),(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4326 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u86 86),Z5862,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2070,(R u121 Z3059 121)⟩,⟨⟨Z268,(R Z4802 u27 27),Z268,Z268⟩,⟨Z1129,Z6856,Z1129,Z1129⟩,(R u100 Z2279 100),Z3500⟩,⟨⟨(R u65 Z431 65),Z5172,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1578 u27 27) u32 32),Z7091,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,(R u121 Z2551 121),Z3760⟩,⟨⟨Z654,(R (R Z5325 u27 27) u90 90),Z654,Z654⟩,(R (R u100 Z1865 100) u116 116),Z2825,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,Z6733,Z961,Z961⟩,(R u121 Z2128 121),Z3254⟩,⟨⟨(R u71 Z318 71),(R (R Z4904 u78 78) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z6892,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2342 u110 110) u125 125),Z3568⟩,⟨⟨(R Z514 u27 27),(R (R Z5204 u86 86) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1663 1),Z7316,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2651,Z3854⟩,⟨⟨(R u7 Z725 7),(R Z5409 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1919,Z2857,Z4182⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z6773,Z980,Z980⟩,(R u107 Z2222 107),Z3357⟩,⟨⟨(R u7 Z336 7),(R Z5019 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1228 96),Z6932,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u107 Z2434 107),Z3635⟩,⟨⟨Z551,(R Z5263 u86 86),Z551,Z551⟩,⟨(R u100 Z1741 100),(R Z7520 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2673,(R Z3984 u86 86)⟩,⟨⟨(R Z782 u32 32),(R Z5506 u27 27),(R Z782 u32 32),(R Z782 u32 32)⟩,(R u7 Z1981 7),Z2877,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4768 u86 86) u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1019 u116 116),Z6811,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2242,Z3441⟩,⟨⟨(R u71 Z368 71),(R Z5083 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1391 u92 92),Z7049,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2487,Z3696⟩,⟨⟨Z590,(R Z5301 u86 86),Z590,Z590⟩,(R u107 (R u100 Z1793 100) 107),Z2764,Z4036⟩,⟨⟨(R u65 Z847 65),Z5783,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2019 71),(R u121 Z2957 121),(R Z4350 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5869,Z917,Z917⟩,(R u100 Z2075 100),(R u28 Z3091 28)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4811 u27 27),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),Z6868,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2285 100),Z3506⟩,⟨⟨Z453,Z5180,Z453,Z453⟩,⟨(R u96 Z1586 96),Z7124,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R Z2584 u58 58),Z3780⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5370 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R (R u100 Z1869 100) u116 116),Z2833,(R Z4128 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z968,Z6749,Z968,Z968⟩,(R (R Z2159 u46 46) u58 58),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z6896,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2347 u125 125),Z3585⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5211 u27 27) u86 86),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u65 Z1692 65),Z7342,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2657,Z3861⟩,⟨⟨(R u71 Z740 71),(R (R Z5429 u27 27) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1925,Z2862,(R Z4210 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4751 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),Z6789,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u107 Z2228 107),Z3382⟩,⟨⟨(R u7 Z340 7),(R (R Z5058 u27 27) u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z6942,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2444 107),Z3647⟩,⟨⟨Z555,(R Z5267 u86 86),Z555,Z555⟩,⟨(R u100 Z1751 100),Z7639,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2681,(R Z3992 u27 27)⟩,⟨⟨(R u96 Z794 96),Z5713,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u7 Z1990 7),Z2888,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4778 u86 86),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1032,(R Z6816 u116 116),Z1032,Z1032⟩,(R (R Z2263 u36 36) u43 43),Z3451⟩,⟨⟨Z387,(R Z5091 u27 27),Z387,Z387⟩,⟨(R u28 Z1409 28),Z7056,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2504 u110 110) u128 128),Z3725⟩,⟨⟨(R Z596 u92 92),(R Z5308 u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u107 (R u100 Z1799 100) 107),(R (R Z2770 u118 118) u125 125),Z4044⟩,⟨⟨(R u65 Z854 65),Z5825,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2030,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4362 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4532,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,Z5844,Z879,Z879⟩,(R Z2056 u36 36),(R u121 Z3046 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4788 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u86 86),Z6825,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u107 Z2269 107),Z3470⟩,⟨⟨(R u65 Z418 65),(R Z5100 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z7070,Z1461,Z1461⟩,(R u121 Z2538 121),Z3735⟩,⟨⟨Z620,(R (R Z5316 u27 27) u90 90),Z620,Z620⟩,(R u100 Z1849 100),(R u62 (R u54 Z2781 54) 62),(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u27 27),Z6715,(R Z942 u27 27),(R Z942 u27 27)⟩,(R u121 Z2115 121),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u7 Z306 7),Z4887,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z6884,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2318 u46 46) u61 61),Z3545⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5185,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1605 u93 93),Z7184,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2611 u118 118) u122 122),Z3818⟩,⟨⟨(R u7 Z713 7),(R Z5397 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1894,Z2850,Z4168⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4700,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,Z6761,Z973,Z973⟩,(R (R Z2185 u110 110) u122 122),Z3319⟩,⟨⟨(R u71 Z329 71),(R (R Z4934 u78 78) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u32 32),Z6901,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2426 u43 43),Z3609⟩,⟨⟨(R u107 Z529 107),(R (R Z5219 u27 27) u86 86),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1701 65),Z7489,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2662 u116 116),Z3880⟩,⟨⟨(R u71 Z749 71),(R Z5462 u27 27),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1951,Z2868,(R Z4240 u86 86)⟩⟩,⟨⟨⟨Z141,Z4761,Z141,Z141⟩,⟨Z989,Z6799,Z989,Z989⟩,(R u107 Z2235 107),Z3390⟩,⟨⟨(R u71 Z361 71),(R Z5070 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R Z6980 u116 116),Z1381,Z1381⟩,Z2461,Z3665⟩,⟨⟨Z564,(R Z5289 u86 86),Z564,Z564⟩,⟨Z1763,(R Z7683 u116 116),Z1763,Z1763⟩,(R Z2691 u36 36),Z4021⟩,⟨⟨Z811,Z5747,Z811,Z811⟩,(R u7 Z1997 7),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4548,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z906,Z5858,Z906,Z906⟩,(R u100 Z2067 100),(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4796 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z6837 u116 116),Z1079,Z1079⟩,(R u107 Z2275 107),Z3475⟩,⟨⟨(R u65 Z427 65),Z5146,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1569,Z7083,Z1569,Z1569⟩,(R u121 Z2547 121),Z3755⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5321 u27 27) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R u100 Z1857 100),(R u62 (R u54 Z2789 54) 62),(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z6727,Z948,Z948⟩,(R u121 (R u107 Z2123 107) 121),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4895,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z6888,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2334,Z3550⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5197 u86 86) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7295,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2620,Z3825⟩,⟨⟨(R u7 Z720 7),(R Z5405 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1902,Z2854,Z4177⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,Z6768,Z977,Z977⟩,(R u107 Z2217 107),Z3352⟩,⟨⟨(R u71 Z333 71),(R (R Z4950 u78 78) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1225 96),Z6920,(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2431,Z3613⟩,⟨⟨Z540,(R Z5260 u86 86),Z540,Z540⟩,⟨Z1729,(R Z7510 u116 116),Z1729,Z1729⟩,Z2668,(R Z3976 u78 78)⟩,⟨⟨Z773,(R Z5497 u27 27),Z773,Z773⟩,(R (R Z1975 u110 110) u118 118),Z2874,(R (R Z4256 u27 27) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4765,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1002,Z6805,Z1002,Z1002⟩,(R u107 Z2239 107),Z3427⟩,⟨⟨(R u71 Z365 71),(R Z5078 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1388 u92 92),(R Z7032 u116 116),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2477 u46 46) u64 64),Z3691⟩,⟨⟨Z574,(R Z5296 u86 86),Z574,Z574⟩,(R (R Z1789 u36 36) u43 43),Z2757,Z4030⟩,⟨⟨(R u65 Z840 65),Z5779,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2013 71),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4342 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4571,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z914 u90 90),Z5864,(R Z914 u90 90),(R Z914 u90 90)⟩,Z2072,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z286,(R Z4803 u27 27),Z286,Z286⟩,⟨(R u7 Z1132 7),Z6863,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2281,Z3501⟩,⟨⟨Z436,Z5176,Z436,Z436⟩,⟨(R Z1579 u27 27),Z7114,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2560,Z3762⟩,⟨⟨Z657,(R (R Z5334 u90 90) u93 93),Z657,Z657⟩,(R u100 Z1866 100),Z2826,(R Z4120 u78 78)⟩⟩,⟨⟨⟨Z35,Z4676,Z35,Z35⟩,⟨Z964,Z6736,Z964,Z964⟩,Z2136,Z3255⟩,⟨⟨(R u71 Z319 71),(R (R Z4905 u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6893,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2344 u110 110) u125 125),Z3569⟩,⟨⟨(R Z515 u43 43),(R (R Z5205 u86 86) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),(R Z7318 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2652,Z3858⟩,⟨⟨(R u71 Z733 71),(R Z5412 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1920,Z2858,Z4184⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4734 u78 78) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z981 28),Z6775,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u107 Z2223 107),Z3359⟩,⟨⟨(R u7 Z337 7),(R Z5031 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u86 86),Z6933,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R u107 Z2438 107),Z3642⟩,⟨⟨(R u28 Z552 28),(R Z5264 u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1744,(R Z7562 u116 116),Z1744,Z1744⟩,Z2675,(R Z3986 u90 90)⟩,⟨⟨(R Z783 u32 32),(R Z5575 u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u7 Z1984 7),Z2878,(R Z4276 u90 90)⟩⟩,⟨⟨⟨Z184,(R (R Z4769 u27 27) u86 86),Z184,Z184⟩,⟨(R (R Z1020 u92 92) u116 116),Z6812,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2254,Z3443⟩,⟨⟨(R u71 Z369 71),(R Z5085 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1392 u92 92),Z7053,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2489,Z3708⟩,⟨⟨(R Z593 u92 92),(R Z5303 u86 86),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u100 Z1794 100),(R (R Z2766 u118 118) u125 125),Z4038⟩,⟨⟨(R u65 Z849 65),Z5785,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2021 71),(R u121 Z2961 121),(R Z4351 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4631,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z5871,Z924,Z924⟩,Z2080,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4853,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1141 7),Z6869,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2286 100),Z3517⟩,⟨⟨Z456,Z5181,Z456,Z456⟩,⟨(R u96 Z1588 96),Z7158,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2596,Z3793⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5371 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R u100 Z1870 100) u116 116),Z2836,(R Z4130 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z6752,Z969,Z969⟩,(R (R Z2162 u46 46) u58 58),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4922 u27 27) u78 78) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z6897,Z1182,Z1182⟩,Z2401,Z3586⟩,⟨⟨Z522,(R (R Z5212 u27 27) u86 86),Z522,Z522⟩,⟨(R u65 Z1694 65),Z7349,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2658,Z3863⟩,⟨⟨(R u71 Z742 71),(R Z5454 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1928,Z2863,(R Z4212 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4753 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z985 28),Z6793,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u107 Z2230 107),Z3384⟩,⟨⟨(R u7 Z341 7),(R Z5062 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z6955,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2446 107),Z3649⟩,⟨⟨(R u28 Z556 28),(R Z5271 u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1752 100),(R Z7641 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2684,(R Z3996 u93 93)⟩,⟨⟨(R u96 Z801 96),Z5734,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u7 Z1992 7),(R u54 Z2890 54),(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z188,(R Z4780 u86 86),Z188,Z188⟩,⟨Z1044,Z6818,Z1044,Z1044⟩,(R (R Z2264 u36 36) u43 43),Z3452⟩,⟨⟨(R u1 Z389 1),(R Z5095 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1410 28),Z7062,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2505 u128 128),Z3727⟩,⟨⟨(R Z597 u92 92),(R Z5310 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u107 Z1805 107),(R Z2771 u125 125),Z4046⟩,⟨⟨(R u65 Z856 65),Z5826,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2044,(R u57 Z3019 57),(R Z4364 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4535,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z5854,Z882,Z882⟩,(R u100 Z2057 100),(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4789 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),Z6826,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R u107 (R u100 Z2270 100) 107),Z3471⟩,⟨⟨(R u65 Z421 65),(R Z5109 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7076,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2541 121),Z3737⟩,⟨⟨Z625,(R (R Z5317 u27 27) u90 90),Z625,Z625⟩,(R u100 Z1851 100),(R u62 (R u54 Z2783 54) 62),(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z943 u27 27),Z6719,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u121 Z2117 121),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z309 7),Z4889,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z6885,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2319 u46 46) u61 61),Z3546⟩,⟨⟨(R Z488 u78 78),Z5187,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z7213 u116 116),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3822⟩,⟨⟨(R u7 Z714 7),(R Z5401 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1897,Z2851,Z4171⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,Z6765,Z974,Z974⟩,(R Z2186 u122 122),Z3322⟩,⟨⟨(R u71 Z330 71),(R (R Z4935 u78 78) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1213 96),Z6913,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R Z2427 u43 43),Z3610⟩,⟨⟨Z531,(R (R Z5220 u27 27) u86 86),Z531,Z531⟩,⟨(R u65 Z1703 65),Z7490,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2663 u116 116),Z3881⟩,⟨⟨(R u71 Z751 71),(R Z5486 u27 27),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1971 u110 110) u118 118),Z2869,(R Z4244 u86 86)⟩⟩,⟨⟨⟨Z162,Z4762,Z162,Z162⟩,⟨(R u28 Z990 28),Z6800,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u107 Z2236 107),Z3422⟩,⟨⟨(R u71 Z362 71),(R Z5071 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,Z6981,Z1384,Z1384⟩,Z2463,Z3670⟩,⟨⟨(R u28 Z565 28),(R Z5290 u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1765,(R Z7844 u116 116),Z1765,Z1765⟩,(R Z2692 u36 36),Z4022⟩,⟨⟨(R u1 Z814 1),Z5748,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2007 71),(R (R Z2927 u116 116) u118 118),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4562,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5860,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,(R u100 Z2068 100),(R u121 Z3057 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4797 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z6849,Z1082,Z1082⟩,(R u107 (R u100 Z2276 100) 107),Z3489⟩,⟨⟨(R u65 Z428 65),Z5151,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1574 u27 27) u32 32),Z7084,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u121 Z2548 121),Z3756⟩,⟨⟨(R Z651 u93 93),(R (R Z5322 u27 27) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u100 Z1859 100),(R u62 (R u54 Z2790 54) 62),(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z6728,Z952,Z952⟩,(R u121 (R u107 Z2125 107) 121),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4898,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z6889,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,Z3551⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5198 u86 86) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z7301,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2623,Z3830⟩,⟨⟨(R u7 Z722 7),(R Z5406 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1903,Z2855,Z4179⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z978 28),Z6770,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u107 Z2219 107),Z3353⟩,⟨⟨Z334,(R (R Z4962 u27 27) u78 78),Z334,Z334⟩,⟨(R u96 Z1226 96),Z6926,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u107 Z2432 107),Z3620⟩,⟨⟨Z546,(R Z5261 u86 86),Z546,Z546⟩,⟨(R Z1735 u36 36),Z7511,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2670,Z3978⟩,⟨⟨(R Z779 u32 32),(R Z5503 u27 27),(R Z779 u32 32),(R Z779 u32 32)⟩,(R (R Z1976 u110 110) u118 118),Z2875,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4766,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1008,Z6806,Z1008,Z1008⟩,(R u107 Z2240 107),Z3428⟩,⟨⟨(R u71 Z366 71),(R Z5081 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1389 u92 92),Z7038,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2480 u46 46) u64 64),Z3692⟩,⟨⟨Z577,(R Z5299 u86 86),Z577,Z577⟩,(R (R Z1790 u36 36) u43 43),Z2758,Z4031⟩,⟨⟨(R u65 Z843 65),Z5780,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2016 71),(R u121 Z2955 121),(R Z4346 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4584,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5866,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u100 Z2073 100),Z3071⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4807 u27 27),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1135 7),Z6865,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2282 100),Z3503⟩,⟨⟨Z440,Z5178,Z440,Z440⟩,⟨(R u96 Z1584 96),(R Z7116 u116 116),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u54 Z2572 54),Z3763⟩,⟨⟨Z663,(R Z5367 u90 90),Z663,Z663⟩,(R (R u100 Z1867 100) u116 116),Z2827,(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,Z6744,Z966,Z966⟩,Z2138,Z3257⟩,⟨⟨(R u71 Z320 71),(R Z4915 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z6894,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2345 u110 110) u125 125),Z3570⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5206 u86 86) u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u1 Z1672 1),Z7337,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2655,Z3859⟩,⟨⟨(R u71 Z736 71),(R Z5415 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1923,Z2859,(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4736 u27 27) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z6777 u116 116),Z982,Z982⟩,(R u107 Z2224 107),Z3373⟩,⟨⟨(R u7 Z338 7),(R Z5045 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z6934,Z1235,Z1235⟩,(R u107 Z2439 107),Z3644⟩,⟨⟨Z553,(R Z5265 u86 86),Z553,Z553⟩,⟨(R u100 Z1749 100),Z7577,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2677,(R Z3988 u90 90)⟩,⟨⟨(R Z784 u32 32),(R Z5580 u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u7 Z1986 7),Z2884,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4773 u86 86),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6814,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2255,Z3446⟩,⟨⟨(R u71 Z370 71),(R Z5086 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z7054,Z1393,Z1393⟩,(R (R Z2501 u110 110) u128 128),Z3710⟩,⟨⟨Z594,(R Z5305 u86 86),Z594,Z594⟩,(R u107 (R u100 Z1796 100) 107),(R (R Z2767 u118 118) u125 125),Z4040⟩,⟨⟨(R u65 Z851 65),Z5787,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2022 71),(R u121 Z2962 121),(R Z4356 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4636,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),Z5872,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2083,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z302 7),Z4857,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z6870,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 Z2288 100),Z3519⟩,⟨⟨Z459,Z5182,Z459,Z459⟩,⟨(R u96 Z1589 96),(R Z7161 u116 116),(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3795⟩,⟨⟨Z705,(R Z5376 u90 90),Z705,Z705⟩,Z1871,Z2838,Z4148⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4695,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z6756,Z970,Z970⟩,Z2171,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z325 71),(R (R Z4926 u78 78) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u32 32),Z6898,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2404,Z3589⟩,⟨⟨(R u107 Z523 107),(R (R Z5215 u27 27) u86 86),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1695 65),Z7366,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2659,Z3866⟩,⟨⟨(R u71 Z745 71),(R Z5457 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1931,Z2864,(R Z4232 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4754 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z6794,Z986,Z986⟩,(R u107 Z2232 107),Z3385⟩,⟨⟨(R u7 Z342 7),(R Z5067 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6957 u116 116),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2451,Z3651⟩,⟨⟨(R u28 Z558 28),(R Z5273 u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1753 100),Z7642,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2687 u36 36),Z4008⟩,⟨⟨(R u96 Z803 96),Z5739,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u7 Z1993 7),Z2897,(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4781 u86 86),Z194,Z194⟩,⟨Z1046,Z6820,Z1046,Z1046⟩,(R (R Z2266 u36 36) u43 43),Z3454⟩,⟨⟨(R u1 Z392 1),(R Z5096 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1414 28),(R Z7066 u116 116),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R Z2506 u110 110) u128 128),Z3729⟩,⟨⟨(R Z598 u92 92),(R Z5311 u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u100 Z1845 100),(R u62 (R u54 Z2774 54) 62),(R (R Z4060 u78 78) u90 90)⟩,⟨⟨Z864,Z5838,Z864,Z864⟩,(R Z2052 u36 36),(R u57 Z3020 57),(R Z4400 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,Z5855,Z887,Z887⟩,(R u100 Z2061 100),(R u121 Z3048 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4792 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z6828,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R u107 Z2272 107),Z3472⟩,⟨⟨(R u65 Z422 65),Z5142,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7078,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2542 121),Z3739⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5319 u27 27) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u100 Z1853 100),(R u62 (R u54 Z2786 54) 62),(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4655,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z945,Z6724,Z945,Z945⟩,(R u121 Z2119 121),Z3211⟩,⟨⟨(R u7 Z310 7),Z4891,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z6886,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2320 u46 46) u61 61),Z3547⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5190,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z7293,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2613,Z3823⟩,⟨⟨(R u7 Z716 7),(R Z5403 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1899,Z2852,Z4172⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z6766,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2187 u110 110) u122 122),Z3326⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4937 u27 27) u78 78) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1215,Z6918,Z1215,Z1215⟩,(R u107 Z2428 107),Z3611⟩,⟨⟨(R u107 Z535 107),(R (R Z5233 u86 86) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1704 65),(R Z7499 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2664 u116 116),Z3885⟩,⟨⟨Z758,(R Z5495 u27 27),Z758,Z758⟩,(R Z1973 u118 118),Z2872,(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4763,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z997,Z6802,Z997,Z997⟩,(R u107 Z2237 107),Z3424⟩,⟨⟨(R u71 Z363 71),(R (R Z5073 u27 27) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z6988,Z1385,Z1385⟩,Z2472,Z3689⟩,⟨⟨(R u28 Z566 28),(R Z5294 u86 86),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z7849 u116 116),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2719,Z4023⟩,⟨⟨(R u1 Z817 1),Z5750,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2010 71),(R (R Z2928 u118 118) u128 128),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z5861,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,(R u100 Z2069 100),(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z267,(R Z4798 u90 90),Z267,Z267⟩,⟨Z1088,Z6852,Z1088,Z1088⟩,(R u107 (R u100 Z2277 100) 107),Z3498⟩,⟨⟨(R u65 Z430 65),Z5166,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1576 u27 27) u32 32),Z7086,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,(R u121 Z2550 121),Z3757⟩,⟨⟨Z653,(R (R Z5324 u27 27) u90 90),Z653,Z653⟩,(R u100 Z1862 100),(R u62 (R u54 Z2792 54) 62),(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z6731,Z958,Z958⟩,(R u121 Z2126 121),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4901,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6890,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2339,Z3563⟩,⟨⟨Z493,(R (R Z5202 u86 86) u90 90),Z493,Z493⟩,⟨Z1659,Z7303,Z1659,Z1659⟩,Z2632,Z3833⟩,⟨⟨(R u7 Z723 7),(R Z5407 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1905,Z2856,Z4180⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z979 28),Z6772,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u107 Z2220 107),Z3355⟩,⟨⟨(R u7 Z335 7),(R (R Z4964 u27 27) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1227,Z6928,Z1227,Z1227⟩,(R u107 Z2433 107),Z3633⟩,⟨⟨(R u28 Z549 28),(R Z5262 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1740 100),Z7518,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2671,Z3980⟩,⟨⟨Z780,(R Z5504 u27 27),Z780,Z780⟩,Z1977,Z2876,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4767,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6807,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u107 Z2241 107),Z3430⟩,⟨⟨(R u71 Z367 71),(R Z5082 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1390 u92 92),Z7041,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2485,Z3694⟩,⟨⟨Z581,(R Z5300 u86 86),Z581,Z581⟩,(R Z1791 u43 43),Z2761,Z4032⟩,⟨⟨(R u65 Z845 65),Z5782,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2018 71),(R u121 Z2956 121),(R Z4348 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4622,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z5868,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,(R u100 Z2074 100),(R u28 Z3080 28)⟩,⟨⟨(R Z295 u78 78),(R Z4810 u27 27),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),Z6866,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2283 100),Z3505⟩,⟨⟨Z452,Z5179,Z452,Z452⟩,⟨(R u96 Z1585 96),Z7117,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2576,Z3764⟩,⟨⟨(R Z674 u46 46),(R Z5369 u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,(R (R u100 Z1868 100) u116 116),Z2830,(R Z4126 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,Z6748,Z967,Z967⟩,(R (R Z2157 u46 46) u58 58),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),(R Z4919 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z6895,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2346 u110 110) u125 125),Z3581⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R (R Z5208 u27 27) u86 86) u93 93),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u65 Z1689 65),Z7339,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,Z3860⟩,⟨⟨(R u71 Z739 71),(R (R Z5427 u27 27) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,Z2860,(R (R Z4196 u27 27) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4749 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,Z6787,Z983,Z983⟩,(R u107 Z2226 107),Z3375⟩,⟨⟨(R u7 Z339 7),(R (R Z5057 u86 86) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z6940,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2440 107),Z3645⟩,⟨⟨(R u28 Z554 28),(R Z5266 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1750 100),(R Z7586 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2679,(R Z3990 u27 27)⟩,⟨⟨(R u96 Z790 96),Z5711,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u7 Z1987 7),Z2885,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4774 u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6815,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2258,Z3447⟩,⟨⟨Z386,(R Z5087 u90 90),Z386,Z386⟩,⟨(R u28 Z1408 28),Z7055,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R (R Z2503 u110 110) u128 128),Z3715⟩,⟨⟨(R Z595 u92 92),(R Z5307 u86 86),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u100 Z1797 100),(R (R Z2769 u118 118) u125 125),Z4042⟩,⟨⟨(R u65 Z853 65),Z5818,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2023 71),(R u121 Z2963 121),(R Z4360 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4640,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,Z6713,Z940,Z940⟩,(R u57 Z2089 57),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z304 7),Z4866,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z6871,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2295,Z3521⟩,⟨⟨Z470,Z5183,Z470,Z470⟩,⟨Z1597,(R Z7168 u116 116),Z1597,Z1597⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3799⟩,⟨⟨(R u7 Z707 7),(R Z5380 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1879,Z2848,Z4160⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z6758,Z971,Z971⟩,Z2177,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z326 71),(R (R Z4927 u78 78) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1204 u32 32),(R Z6899 u116 116),(R Z1204 u32 32),(R Z1204 u32 32)⟩,Z2411,Z3595⟩,⟨⟨Z525,(R (R Z5216 u27 27) u86 86),Z525,Z525⟩,⟨(R u65 Z1698 65),Z7433,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2660 u116 116),Z3868⟩,⟨⟨(R u71 Z746 71),(R Z5460 u27 27),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u54 Z1936 54),Z2865,(R Z4235 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),Z6795,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u107 Z2233 107),Z3386⟩,⟨⟨(R u7 Z343 7),(R Z5068 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6976,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2454,Z3661⟩,⟨⟨(R u28 Z560 28),(R Z5274 u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1754 100),Z7663,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2689 u36 36),Z4012⟩,⟨⟨(R u96 Z804 96),Z5740,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u7 Z1995 7),Z2914,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4782 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z6822,Z1049,Z1049⟩,(R (R Z2267 u36 36) u43 43),Z3458⟩,⟨⟨(R u1 Z398 1),(R Z5098 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),Z7068,(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,(R u57 Z2509 57),Z3732⟩,⟨⟨Z599,(R Z5312 u86 86),Z599,Z599⟩,(R u100 Z1846 100),(R u62 (R u54 Z2777 54) 62),(R Z4080 u78 78)⟩,⟨⟨Z875,Z5840,Z875,Z875⟩,(R Z2053 u36 36),(R u57 Z3029 57),(R Z4403 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25140 ok25140)
