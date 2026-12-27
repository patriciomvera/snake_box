import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s31641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424633) (lf 8781478932684030279718) (lf 155653)) (node (lf 1044936280432214152) (lf 1026922976333217816) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 40136939708425) (lf 954875276826345544) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 7231916385199915925512) (lf 16040943791) (lf 16040943791))) (node (node (lf 9195012228) (lf 126452897726492) (lf 7453376422963449479230) (lf 9195012228)) (node (lf 1369155862660497452) (lf 102262098051100) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843434573) (lf 9150639019429028773972) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577847487) (lf 7010456379322219577356) (lf 16577847487) (lf 16577847487))) (node (node (lf 83418980840616371454885892) (lf 1116992772206690358) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 1053936878321745964) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410617757850) (lf 1103509461987557396) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 7010591491709087449108) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 981902375571374166) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 9150422830154240180278) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 6272523563778688778248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 8560181045397803286550) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597573) (lf 9059926040) (lf 828755795293700138) (lf 1597573)) (node (lf 26941055131685) (lf 1117004865827602456) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385855918090) (lf 117655261069384) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 7453367386077380771848) (lf 974899) (lf 974899))) (node (node (lf 94567463469188) (lf 981879286095626284) (lf 909835981749305414) (lf 94567463469188)) (node (lf 12148170899) (lf 981902372551442460) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 1035947768579670106) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 7305739392490930634764) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279848181766) (lf 112159246352456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 8633913994989921583156) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 1103509463061299236) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 909808493958610964) (lf 3211569) (lf 3211569))) (node (node (lf 125906229436579) (lf 1117018059967332363) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 954863184077553718) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 7231790284410349322248) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408215) (lf 7453250302382673575962) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 116553869885451) (lf 828759093828583472) (lf 1409392645)) (node (lf 103915460010125) (lf 1035953265466703896) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 136347495825480) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 1044909887320735752) (lf 2040053) (lf 2040053))) (node (node (lf 113261375733894) (lf 954862086377865268) (lf 113261375733894) (lf 113261375733894)) (node (lf 101716973625493) (lf 9150395803058917769260) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531270608053633044) (lf 1103464381204840456) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 6272568606372032331796) (lf 3260687) (lf 3260687))) (node (node (lf 32437673615379) (lf 9329049672) (lf 32437673615379) (lf 32437673615379)) (node (lf 846779546229620890) (lf 7896161325630509187124) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 125909316706469) (lf 1103490772168654896) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 7453223278585886048278) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952352403462) (lf 136347495825419) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1035927977370370102) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 8559964864919107715080) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424613) (lf 6789149506826970382372) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 94567328481308) (lf 8560145035292481929272) (lf 1105927)) (node (lf 4228243495) (lf 98960878764060) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1053954470507790412) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 8559955859918876213260) (lf 2023607) (lf 2023607))) (node (node (lf 14161191059) (lf 837769595577647158) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 1116987273641525292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430036119) (lf 1103473177566429196) (lf 14430036119) (lf 14430036119)) (node (lf 3162395) (lf 6272640663966070390804) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 112159246647372) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 8486529193584326639668) (lf 12819325111) (lf 12819325111)) (node (lf 61029808136231) (lf 1103492972668338246) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 7231952421693516349462) (lf 3342661) (lf 3342661))) (node (node (lf 15637733513) (lf 963869282075574296) (lf 15637733513) (lf 15637733513)) (node (lf 56630687948871) (lf 8043735281518988918842) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726093) (lf 6494001586253917896712) (lf 15906726093) (lf 15906726093)) (node (lf 3539307) (lf 891802891542118436) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 286727) (lf 3539321) (lf 7305793449980110340134) (lf 286727)) (node (lf 90067113590792198824411146) (lf 112155286896664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 112157702848584) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211049) (lf 792708307516522504) (lf 7584211049) (lf 7584211049))) (node (node (lf 352267) (lf 9329049628) (lf 909831584642318398) (lf 352267)) (node (lf 1369155862660481040) (lf 117653516124188) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12396576851988690042896) (lf 9150566962934502342742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1949886) (lf 6789149493632830849036) (lf 1949886) (lf 1949886))) (node (node (lf 116558232961156) (lf 954865381221548043) (lf 116558232961156) (lf 116558232961156)) (node (lf 1405154423445291032) (lf 7527091336166825705524) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1576312102153994270) (lf 1103490770423824406) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326247) (lf 828743701605318676) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 1035945568885194763) (lf 1351717) (lf 1351717)) (node (lf 6644359235) (lf 1035927976699035702) (lf 6644359235) (lf 6644359235)) (node (lf 8781695141208057757862) (lf 7305541231908302716936) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 6272631660065350516762) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 94560952975371) (lf 7453367404769078444074) (lf 1204363)) (node (lf 1351106279510458404) (lf 1053958868151468056) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509478091) (lf 1053962166686400584) (lf 129206509478091) (lf 129206509478091)) (node (lf 1666396739890462770) (lf 8781532959386884407304) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 94565516541963) (lf 1071965570347958342) (lf 253969)) (node (lf 12550824099) (lf 1117010363385823260) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 8634112179761805312100) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 7453340366678639755276) (lf 3260681) (lf 3260681))) (node (node (lf 117657878806662) (lf 116553870278667) (lf 117657878806662) (lf 117657878806662)) (node (lf 32439015923739) (lf 981883680853655604) (lf 32439015923739) (lf 32439015923739)) (node (lf 8634112179769926238370) (lf 1103489671985922086) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 6789095455934860443670) (lf 3391797) (lf 3391797))) (node (node (lf 12148056197) (lf 126451354222603) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 8486466144289054965814) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196222757368004680) (lf 666607517949919240) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440987) (lf 7305739400187512029210) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 119856096296984) (lf 7305793455477668479024) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 1053968763756265496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495239061920104460) (lf 954875278705459276) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 8486322023603420708908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 1103483072902791176) (lf 14295802005) (lf 14295802005)) (node (lf 3195157) (lf 7305586274501646270484) (lf 3195157) (lf 3195157))) (node (node (lf 120409073868947) (lf 954875280248963148) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 8634031088580233429044) (lf 12685107373) (lf 12685107373)) (node (lf 130307497435301) (lf 1103512762401538096) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506491) (lf 7305658333195195957270) (lf 3506491) (lf 3506491))) (node (node (lf 15503646887) (lf 128649974218776) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 1116992771199991862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307900334283) (lf 7305604282303086018568) (lf 130307900334283) (lf 130307900334283)) (node (lf 3359079) (lf 7453250307880231714852) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 100064886702108) (lf 8560172056890246201400) (lf 581639)) (node (lf 11879702695) (lf 1035926877187244060) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 963886876006727764) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 6272568601973985820684) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 954863182198259723) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 8043735273822407524396) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040023) (lf 1103492968776024076) (lf 2040023) (lf 2040023)) (node (lf 3293467) (lf 747678907372978196) (lf 3293467) (lf 3293467))) (node (node (lf 1335331) (lf 1117004867103031372) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 8634112153373526245428) (lf 1564847) (lf 1564847)) (node (lf 108203214755541699262988326) (lf 1103512763877933126) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260743) (lf 8560117995003019984918) (lf 3260743) (lf 3260743))) (node (node (lf 12416491657) (lf 98963563118616) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 8634040099078023069754) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 7453232278088559411208) (lf 15906480301) (lf 15906480301)) (node (lf 3342703) (lf 6789167522324991524902) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 891803991053746214) (lf 286739)) (node (lf 129204227498147) (lf 125351037042712) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101532530700077023300) (lf 1026937269984591944) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7584210993) (lf 7453313342881852227592) (lf 7584210993) (lf 7584210993))) (node (node (lf 1400971) (lf 810742500255236140) (lf 891820484667686980) (lf 1400971)) (node (lf 1466419) (lf 7516782620) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150611998930776129622) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 6789167508031340363788) (lf 3187075) (lf 3187075))) (node (node (lf 116560313360516) (lf 1026922976333217803) (lf 116560313360516) (lf 116560313360516)) (node (lf 12416639157) (lf 8486322028001467220020) (lf 12416639157) (lf 12416639157)) (node (lf 7181475939) (lf 1103509462390210586) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 7305793440084505690132) (lf 3260715) (lf 3260715))) (node (node (lf 55528357404677) (lf 1053962168901124186) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161584323) (lf 7822338321638029361206) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 8560027925209495666714) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 100064618266648) (lf 891806190077001770) (lf 1597587)) (node (lf 97318390292645) (lf 1035945568885194776) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 1053967664244621384) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007219) (lf 8560181037701221892104) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 1116987274916986924) (lf 385055) (lf 385055)) (node (lf 31339638464533) (lf 1117018059967332380) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 9150639028225121796196) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 8560172032700990390284) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301653) (lf 125351037042699) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414162721943142426) (lf 98963563282484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 1103509463195516966) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 7453178242589612261398) (lf 3522869) (lf 3522869))) (node (node (lf 125906229436549) (lf 1117019160754192486) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 8634058111277509328950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016103) (lf 6124994647185017716744) (lf 16712016103) (lf 16712016103)) (node (lf 3211615) (lf 8560117997202043240474) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 128651921014808) (lf 891809488611885104) (lf 11074084997)) (node (lf 1433647) (lf 1117021358502264856) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 963882477960216652) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 6493920523659648335884) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1053941275965161483) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 837764096207568940) (lf 34638441930775) (lf 34638441930775)) (node (lf 65427317907527) (lf 1103492968507588616) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162391) (lf 6272586620770541846548) (lf 3162391) (lf 3162391))) (node (node (lf 981886983751221386) (lf 981896878281670732) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 8412679166894570913844) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 134702523088952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 6494019608349008805910) (lf 3244351) (lf 3244351))) (node (node (lf 12416508069) (lf 954857684640038936) (lf 12416508069) (lf 12416508069)) (node (lf 43435608825923) (lf 981886979388538938) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407411765419) (lf 8781343808202534502408) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506535) (lf 828752496758816804) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1630343) (lf 9328721948) (lf 8781541992974418231352) (lf 1630343)) (node (lf 12819226795) (lf 954863182198259740) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 16712130793) (lf 7305586270103599759372) (lf 16712130793) (lf 16712130793))) (node (node (lf 29139004465171) (lf 1026920779659116598) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 8412679162496524402732) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905995) (lf 1103472078591655956) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440925) (lf 7453250299084138692628) (lf 3440925) (lf 3440925))) (node (node (lf 3422871587) (lf 1026937269984591883) (lf 3422871587) (lf 3422871587)) (node (lf 12819308721) (lf 9150639001836842729524) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777063) (lf 134706147213392) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408201) (lf 8560145016600784257046) (lf 3408201) (lf 3408201))) (node (node (lf 15637881009) (lf 963870381587218456) (lf 15637881009) (lf 15637881009)) (node (lf 127008023109831) (lf 8486529196882861523002) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856897071) (lf 6494019600652427411464) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391859) (lf 7453277330577507614758) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 126452897726475) (lf 91265773994022) (lf 1106053)) (node (lf 8633913991695816810634) (lf 136347495497752) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829174317131) (lf 1117009263874179144) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454063665) (lf 7305766411889671651336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 954857684640038923) (lf 107758448410692) (lf 42334217805837)) (node (lf 3959873587) (lf 1026937269984591900) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 1053959968065929302) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 8560054939110678544396) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 102263910432826) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515701) (lf 7822257255745224917044) (lf 1515701) (lf 1515701)) (node (lf 15772459235) (lf 1103489671851704356) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 7453376399873705295892) (lf 3457325) (lf 3457325))) (node (node (lf 11611185315) (lf 1035953267949748324) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 7896161326730020814902) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 6124985639985762959368) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 747682206847385626) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 9328721944) (lf 8560199070791429079082) (lf 872488965)) (node (lf 130303739125925) (lf 1026940568519524376) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 126451354222664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859795) (lf 8560199052099731406856) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 98960878764043) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 1117021358502264860) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 46734814781461) (lf 1117019159479058534) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 909804095912099852) (lf 3326221) (lf 3326221))) (node (node (lf 1261038683667218440) (lf 126453166161992) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105015911211163) (lf 8412634130898297126964) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727093284) (lf 134701583564842) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522871) (lf 6272631657866327261206) (lf 3522871) (lf 3522871))) (node (node (lf 10846928735012479320070) (lf 1117021358502264843) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182403) (lf 8634103147273783115830) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 7231799291609604079624) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 7453376403172240179226) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 9329049624) (lf 8781560002974881234992) (lf 13221601413)) (node (lf 7449485359) (lf 1026915279751708700) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 8486529206778466173004) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 98965375549492) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 981879282807144492) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248573974) (lf 1103512759717183496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293463) (lf 6272631656766815633428) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 1035940071326973963) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1432179320012849198) (lf 8486484157588052852788) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 61029942616103) (lf 134703328395332) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 6789194535126662774806) (lf 3547567) (lf 3547567))) (node (node (lf 11879637129) (lf 1116987273641295896) (lf 11879637129) (lf 11879637129)) (node (lf 56630151028807) (lf 102262098165818) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458493610) (lf 7305649318299359805448) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3391851) (lf 7305793448880598712356) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9739988966106397196292) (lf 117653515763723) (lf 8781695115361749106744) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 1116992771199516700) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 8634112170965712289876) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 6125012663782550487052) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 1053942377691824182) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 9150566939844758159404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698561738) (lf 1103489670777962516) (lf 14698561738) (lf 14698561738)) (node (lf 3195173) (lf 7010555462912068419604) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 116555749425163) (lf 11476967587) (lf 11476967587)) (node (lf 1548465) (lf 8043618185729653817398) (lf 1548465) (lf 1548465)) (node (lf 131407143526567) (lf 5534653800828964536328) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 8560172038198548529174) (lf 3162443) (lf 3162443))) (node (node (lf 1044936280432230564) (lf 1116992771199516696) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575865442438) (lf 1035930176393625658) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503516619794991923246) (lf 7453250292487068925960) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539315) (lf 7453313359374526644262) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 7305766428382346068006) (lf 286725)) (node (lf 1400875) (lf 1035930175722176536) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 981896874993221704) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911055) (lf 7305703361494888349704) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 126450682527755) (lf 891817185193279550) (lf 1138699)) (node (lf 11216124826914795126800) (lf 1116994970222805020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 8412697199984778100822) (lf 62127843434569) (lf 62127843434569)) (node (lf 2015470) (lf 7453178237092054122508) (lf 2015470) (lf 2015470))) (node (node (lf 117110136283283) (lf 1116992772475125814) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 9150638997438796218412) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909938767) (lf 1103472078725873686) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 7305739396888977145876) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 981902375839809622) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 954863182198407222) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 6493884492663606050824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 909809593470238742) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 1879244811) (lf 8560118005998136262698) (lf 1204359)) (node (lf 26941055131661) (lf 981901273039798296) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 1117010363385823304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 882780299124572168) (lf 811091) (lf 811091))) (node (node (lf 112159649513604) (lf 1026915279751708683) (lf 909835982688829510) (lf 112159649513604)) (node (lf 12550856883) (lf 1035945568885194780) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 9150621008329054142554) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 7453313345080875483148) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 112155286896651) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115755) (lf 837768494254080052) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 1103512761596231716) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 81370169344020) (lf 3244337) (lf 3244337))) (node (node (lf 12148121765) (lf 1117018061242564708) (lf 12148121765) (lf 12148121765)) (node (lf 46734412128323) (lf 9150539923744552026166) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738633) (lf 7305577260705321746440) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490135) (lf 8560054946807259938842) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 116557561364504) (lf 8560118009296671146032) (lf 2483134469)) (node (lf 130303739076749) (lf 1053967664244621336) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 8043735291414593568844) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 1071931485487611912) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 963869285364187188) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 819749695013699628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681532436) (lf 1103472077786349576) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293455) (lf 6789077440436839301140) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 136348502523976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 8043735278220454035508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130307766132933) (lf 1103492971191943216) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391803) (lf 738672807629848598) (lf 3391803) (lf 3391803))) (node (node (lf 15503515811) (lf 136348770959472) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964839618) (lf 9150620988537844842550) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630361895557480490) (lf 8781325793804024987656) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457381) (lf 7305658340891777351716) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 98959536390155) (lf 7305793459875714990136) (lf 73735)) (node (lf 7449468967) (lf 954862082686615580) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 9150639015030982262860) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 100064618414134) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 918828889500385324) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1103475376589717516) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195163) (lf 6789149498030877360148) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 112157702848523) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 8634103146174271488052) (lf 12819325103) (lf 12819325103)) (node (lf 65427854647335) (lf 134703462613062) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 7305739397988488773654) (lf 3162439) (lf 3162439))) (node (node (lf 12416589989) (lf 1026919677798285336) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 954865383100809274) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726061) (lf 6789149491433807593480) (lf 15906726061) (lf 15906726061)) (node (lf 3162479) (lf 8560181053094384680996) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 882796791798988838) (lf 155659)) (node (lf 90068884478223274941366282) (lf 116553870278680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1117004865827602504) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 8781442887394336833544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 614411) (lf 136347495137291) (lf 8560199081786545356862) (lf 614411)) (node (lf 11879702701) (lf 125351037042716) (lf 11879702701) (lf 11879702701)) (node (lf 101553901283135817486237712) (lf 8486529212276024311894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510730430) (lf 7305658327697637818380) (lf 16510730430) (lf 16510730430))) (node (node (lf 116560313360530) (lf 954865384912748602) (lf 116560313360530) (lf 116560313360530)) (node (lf 1405189058262908952) (lf 7822239241346715402292) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12913148743045081579550) (lf 134700241387542) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162411) (lf 8560117993903508357140) (lf 3162411) (lf 3162411))) (node (node (lf 55528357404707) (lf 117656804786262) (lf 55528357404707) (lf 55528357404707)) (node (lf 97322144410151951708749891) (lf 1053942375476953142) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076843046387410583718) (lf 7453115184498247565320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 6493992588950267789338) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 94567328481304) (lf 882798990822244394) (lf 1335435)) (node (lf 1351106279510458380) (lf 116555749425176) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206375243971) (lf 119854284357704) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023669) (lf 7453376393276635529224) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 94567329038380) (lf 111056983294026) (lf 385041)) (node (lf 12550824083) (lf 119854284357660) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1035953266137808996) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 116557561364552) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629418) (lf 1026919677798449204) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 1103490771497566246) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7010456384819777716246) (lf 3424565) (lf 3424565))) (node (node (lf 15369412773) (lf 126453166243942) (lf 15369412773) (lf 15369412773)) (node (lf 55531042054213) (lf 963870383332311094) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196226605860044872) (lf 8559955857719852957704) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473755) (lf 7453313352777456877594) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 125353386082328) (lf 7453367408067613327408) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 126451354222616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495237412451287052) (lf 9150539935839179931724) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 1035926879402246196) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 819749697698054188) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1103486371437723656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227925) (lf 7453160227091591118868) (lf 3227925) (lf 3227925))) (node (node (lf 102264984453258) (lf 954875276826345483) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548469) (lf 954862084565925940) (lf 1548469) (lf 1548469)) (node (lf 9003074085041039229124) (lf 1103489673193881656) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522875) (lf 7453232285785140805654) (lf 3522875) (lf 3522875))) (node (node (lf 127005875298467) (lf 7516422168) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 918836583665827898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307900137643) (lf 7453178234893030866952) (lf 130307900137643) (lf 130307900137643)) (node (lf 3408231) (lf 7010555471708161441828) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122439) (lf 102258473926667) (lf 891813886658396216) (lf 1122439)) (node (lf 12819243183) (lf 98963563118620) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 8412697198885266473044) (lf 5302214727) (lf 5302214727)) (node (lf 8121147497) (lf 6493929530858903093260) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 954857686519414828) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040021) (lf 134699570298892) (lf 2040021) (lf 2040021)) (node (lf 3326235) (lf 6494019607249497178132) (lf 3326235) (lf 3326235))) (node (node (lf 2617548835) (lf 963886877550231636) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 1035926877858742324) (lf 12819325111) (lf 12819325111)) (node (lf 128108608643271) (lf 134703731048522) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 7305766419586253045782) (lf 3293511) (lf 3293511))) (node (node (lf 15637880997) (lf 1116991671687872536) (lf 15637880997) (lf 15637880997)) (node (lf 118211393151171) (lf 963872582355566650) (lf 118211393151171) (lf 118211393151171)) (node (lf 1067481769849749676) (lf 747672310303211528) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3408241) (lf 7453250308979743342630) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 9059893259) (lf 8560181054193896308774) (lf 548883)) (node (lf 129205167038635) (lf 126450682888216) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532526851584983048) (lf 1035944469373550664) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129856716849) (lf 828737103596027912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 819749699509993516) (lf 8560181070686570725444) (lf 1663115)) (node (lf 3691421747) (lf 136347495497756) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8634112172065223917654) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 7231889365801174908940) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1026922978950807610) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 819754095744565300) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7453367392674450538516) (lf 3309867) (lf 3309867))) (node (node (lf 10773132750418740527108) (lf 119856096477274) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 8412634131997808754742) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243941) (lf 8781280757807751200776) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375445) (lf 6272640667264605274138) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 100064886702104) (lf 8560181056392919564330) (lf 1597603)) (node (lf 97318390292621) (lf 1053959967663112216) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 125351842578504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 8781541966586139164680) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 819754097556504628) (lf 647215) (lf 647215)) (node (lf 1387139475112869924) (lf 126451354222620) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569875) (lf 1117018059967430756) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301641) (lf 125353654517832) (lf 31337759301641) (lf 31337759301641)) (node (lf 105016045559979) (lf 1116991671688036404) (lf 105016045559979) (lf 105016045559979)) (node (lf 1603338648727339076) (lf 1103512761730449446) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359031) (lf 693636811356061718) (lf 3359031) (lf 3359031))) (node (node (lf 8412526040113556504708) (lf 128650377510923) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 981884781841825846) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16712016101) (lf 6272568599774962565128) (lf 16712016101) (lf 16712016101)) (node (lf 3244383) (lf 7453340374375221149722) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221568645) (lf 128649974185995) (lf 8560181059691454447664) (lf 13221568645)) (node (lf 3288719403) (lf 136347495825432) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 9150548943038434689100) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798647) (lf 6789068428839538032652) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1053941278180196404) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 9150422824656682041388) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 134699301863432) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 6493947549655459119124) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1026932874287022156) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 8634040095779488186420) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041038983332) (lf 1103509464403476536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277119) (lf 6789167513528898502678) (lf 3277119) (lf 3277119))) (node (node (lf 11208532105) (lf 963864884028997656) (lf 11208532105) (lf 11208532105)) (node (lf 47833655337027) (lf 1026922976333332538) (lf 47833655337027) (lf 47833655337027)) (node (lf 129207851638955) (lf 6272631650169745866760) (lf 129207851638955) (lf 129207851638955)) (node (lf 3309929) (lf 8560118002699601379364) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 116553869918219) (lf 909828285167910968) (lf 1122313)) (node (lf 16040452267) (lf 1026920777309929500) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 8634103163766457532500) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 7453160222693544607756) (lf 16712130745) (lf 16712130745))) (node (node (lf 29139004497941) (lf 1026920779927552054) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 963864885774172204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1103475377126588436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473693) (lf 765693305882492948) (lf 3473693) (lf 3473693))) (node (node (lf 6644097059) (lf 1035944471588290644) (lf 6644097059) (lf 6644097059)) (node (lf 1564857) (lf 1116991671688364084) (lf 1564857) (lf 1564857)) (node (lf 135805324288199) (lf 134705744511070) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424585) (lf 7305793441184017317910) (lf 3424585) (lf 3424585))) (node (node (lf 15637815433) (lf 1026920777309929496) (lf 15637815433) (lf 15637815433)) (node (lf 963883583311200390) (lf 1026922977138868282) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110620845065368920025317422) (lf 6789167505832317108232) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424627) (lf 7010591501604692099110) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 9060614155) (lf 7453277332776530870314) (lf 1138821)) (node (lf 8633913990596238000266) (lf 954875276826345496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 981902372551442504) (lf 58829979623499) (lf 58829979623499)) (node (lf 7583965233) (lf 7453340364479616499720) (lf 7583965233) (lf 7583965233))) (node (node (lf 80999653353768227677749252) (lf 954857688331354156) (lf 1044942872669454404) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 1053958868151468060) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 9150639020528540401750) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 1116994971229945914) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 7896044232040197341236) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 1103490771363348516) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 891794095449096212) (lf 3506477) (lf 3506477))) (node (node (lf 12148056227) (lf 1053967664244621323) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 6272559592575707807752) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490133) (lf 6494019610548032061466) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 112159246352408) (lf 8781559999676346351658) (lf 1409359877)) (node (lf 130303739125901) (lf 1035947767908483096) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058124478159274122) (lf 1117019159478976584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 74773099577352) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 98965375221812) (lf 1433735) (lf 1433735)) (node (lf 1387139475112755220) (lf 136347495825436) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 186922681647172) (lf 1117021358502314090) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162383) (lf 909804096851623948) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 128649974579211) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 8633995059783214399540) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 130307766132963) (lf 1103509463463952426) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227961) (lf 6493992586751244533782) (lf 3227961) (lf 3227961))) (node (node (lf 10847144907794593103878) (lf 1117021359777448042) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1026920778115612726) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 7305586267904576503816) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 8781541976481743814682) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 136347495104519) (lf 96763332132912) (lf 11074183301)) (node (lf 3154468903) (lf 94565516541980) (lf 3154468903) (lf 3154468903)) (node (lf 129756131049612) (lf 8634103159368411021388) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 1026915279751938092) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134471) (lf 1103463281961631756) (lf 14430134471) (lf 14430134471)) (node (lf 3326231) (lf 7305649324896429572116) (lf 3326231) (lf 3326231))) (node (node (lf 156132597465100) (lf 1053954470104891403) (lf 156132597465100) (lf 156132597465100)) (node (lf 1432179320012783646) (lf 8634058110177997701172) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 65427989127207) (lf 134703328510020) (lf 65427989127207) (lf 65427989127207)) (node (lf 3457347) (lf 7305703369191469744150) (lf 3457347) (lf 3457347))) (node (node (lf 15637815463) (lf 98960878764056) (lf 15637815463) (lf 15637815463)) (node (lf 56630687899719) (lf 1116994970222919738) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062978719843958954) (lf 7453223270889304653832) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3441003) (lf 7453367401470543560740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 117657073008668) (lf 7305793463174249873470) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 102259413696540) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1035944470044786772) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 6272586616372495335436) (lf 2007229) (lf 2007229))) (node (node (lf 83417800140907063963435012) (lf 100064618741814) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 9150611975841031946284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698561690) (lf 1103490770289606676) (lf 14698561690) (lf 14698561690)) (node (lf 3227941) (lf 7305703368091958116372) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 116557561593940) (lf 12013838499) (lf 12013838499)) (node (lf 1515697) (lf 8412553067204515938358) (lf 1515697) (lf 1515697)) (node (lf 127008828350631) (lf 5682227753418909384712) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 7453376400973216923670) (lf 3195211) (lf 3195211))) (node (node (lf 1044931881714614408) (lf 102259413696536) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466157489704943750) (lf 9150620990736868098106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943847) (lf 765686708812726280) (lf 16040943847) (lf 16040943847)) (node (lf 3252619) (lf 828753596270444582) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 7453340380972290916390) (lf 548869)) (node (lf 58827831877675) (lf 102262098051096) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 1035940071326974024) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 7453277314084833198088) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 128652189450268) (lf 8560181067388035842110) (lf 106507)) (node (lf 11216124826914795126800) (lf 112155286896668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 8634058128869695373398) (lf 62127843418185) (lf 62127843418185)) (node (lf 16510730430) (lf 7010501415318493364236) (lf 16510730430) (lf 16510730430))) (node (node (lf 117110136283269) (lf 102263910105146) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136281) (lf 1116987273641852972) (lf 66524279136281) (lf 66524279136281)) (node (lf 12913148743045081579550) (lf 1103478675795738646) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260711) (lf 7453313349478921994260) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 1026938371845161046) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 981884780365283382) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 6789032397843495747592) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 8560199059796312801302) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335431) (lf 9328361496) (lf 7453340383171314171946) (lf 1335431)) (node (lf 24741897609229) (lf 1026937269984591896) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 1026940568519524424) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 882780300064096264) (lf 811059) (lf 811059))) (node (node (lf 918828891447050372) (lf 1053936877918584843) (lf 108857960038470) (lf 918828891447050372)) (node (lf 12282388643) (lf 1053959967663112220) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 9150639022727563657306) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 828739302619283468) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145171) (lf 112159514787912) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115739) (lf 9150422829054728552500) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772442819) (lf 1103478676869480486) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 1044916484390387732) (lf 3309873) (lf 3309873))) (node (node (lf 11611185285) (lf 1053968763756265483) (lf 11611185285) (lf 11611185285)) (node (lf 55531042021443) (lf 8043744286519220420662) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642313) (lf 7453151213295266594824) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 8781415875692177211418) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 117656804573208) (lf 7305766433879904206896) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 125351842578456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 8486457149184428113996) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 8781695088973470040072) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 963869282075574283) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 7822239236948668891180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 1103473177297993736) (lf 14295916741) (lf 14295916741)) (node (lf 3326223) (lf 7010438369321756573716) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 136347495497739) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548475) (lf 8412670159695316156468) (lf 1548475) (lf 1548475)) (node (lf 130307766132901) (lf 134701986218032) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440955) (lf 6789149499130388987926) (lf 3440955) (lf 3440955))) (node (node (lf 12282355879) (lf 4832067608) (lf 12282355879) (lf 12282355879)) (node (lf 954875284410613892) (lf 1053942375879884854) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407546245323) (lf 6125012661583527231496) (lf 131407546245323) (lf 131407546245323)) (node (lf 3506533) (lf 7453232293481722200100) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 98965375057948) (lf 7453367412465659838520) (lf 188423)) (node (lf 7449600047) (lf 963869282075574300) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 8486466160781729382484) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 5682272791614206427148) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 918834388870463542) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 1103483073171226636) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244315) (lf 7305658332095684329492) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 112159515082828) (lf 6375596055) (lf 6375596055)) (node (lf 1564859) (lf 1026919678603984948) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118798918) (lf 134703462727750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 7453313350578433622038) (lf 3211591) (lf 3211591))) (node (node (lf 11879620745) (lf 1035926877187244056) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 9150539925943575281722) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 7231871349203642138632) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 909817290051633188) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 8560172046994641551398) (lf 286731)) (node (lf 90068884532267570048622602) (lf 117653516124184) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729259970569) (lf 963886874261880904) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913457) (lf 7231952413996934955016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155211) (lf 136348770959388) (lf 8781560010671462629438) (lf 1155211)) (node (lf 1450159) (lf 126450682888220) (lf 1450159) (lf 1450159)) (node (lf 12396716465226540220432) (lf 8634103164865969160278) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 991345) (lf 7453232280287582666764) (lf 991345) (lf 991345))) (node (node (lf 954862087049461892) (lf 963872584167505978) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1405189058262892568) (lf 7896026217641687826484) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1859683) (lf 1103475377529241626) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7305766418486741418004) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 1117010364392734806) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 100063074910262) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 630578719991365640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 6789140494130157486106) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 98965106622488) (lf 8560172049193664806954) (lf 1597579)) (node (lf 1351104630041640972) (lf 1117009263874179096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314784459) (lf 1117012562409111624) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007267) (lf 891787498379329544) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 1116987274648551468) (lf 385035) (lf 385035)) (node (lf 6863008549520194945170) (lf 1117012562409111580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 9150621013826612281444) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217))) (node (node (lf 117659959222406) (lf 117656804573256) (lf 117659959222406) (lf 117659959222406)) (node (lf 1414164371814629402) (lf 1035926877187407924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139264581) (lf 1103492970520854566) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 7231817313704694988822) (lf 3473717) (lf 3473717))) (node (node (lf 15369281669) (lf 1117019160485757030) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 9150548930943806783542) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 5682272789415183171592) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 828746999200677914) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 125351036649483) (lf 882802289357127728) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 1117019159478976536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495239061920055308) (lf 8043744298613848326220) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 1035926877187244043) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1103489669972656136) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 675621313334919188) (lf 3277077) (lf 3277077))) (node (node (lf 119857170497674) (lf 963882479503720524) (lf 119857170497674) (lf 119857170497674)) (node (lf 1548461) (lf 9150539922645040398388) (lf 1548461) (lf 1548461)) (node (lf 9003074085041039229092) (lf 1103490772705525816) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162431) (lf 747680006884605974) (lf 3162431) (lf 3162431))) (node (node (lf 8486322024707295297670) (lf 136347495137304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839556) (lf 954865381221662778) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407411962059) (lf 693629114774667272) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424615) (lf 7453277329477995986980) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 102263909990428) (lf 891813887597920312) (lf 1237127)) (node (lf 16040468655) (lf 1116991671687872540) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 8486484175180238897236) (lf 6375989323) (lf 6375989323)) (node (lf 8121032761) (lf 6789077436038792790028) (lf 8121032761) (lf 8121032761))) (node (node (lf 7748434236364146507923) (lf 963870384875814966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9150539918246993887276) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644751572) (lf 1103509461450686476) (lf 16644751572) (lf 16644751572)) (node (lf 3375389) (lf 6789167512429386874900) (lf 3375389) (lf 3375389))) (node (node (lf 2885984291) (lf 981901276328181844) (lf 2885984291) (lf 2885984291)) (node (lf 12819341489) (lf 9150620987438333214772) (lf 12819341489) (lf 12819341489)) (node (lf 128108608643239) (lf 1103509465611436106) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 7453340372176197894166) (lf 3342663) (lf 3342663))) (node (node (lf 15637717129) (lf 100060390408216) (lf 15637717129) (lf 15637717129)) (node (lf 127007486173379) (lf 9150548933142830039098) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 747672311242735624) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 6789194543922755797030) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 100064618266635) (lf 909818389563260966) (lf 548899)) (node (lf 6862972516324592599178) (lf 128649974579224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12101532530700077006856) (lf 1053958868151468104) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7584161873) (lf 828737104535552008) (lf 7584161873) (lf 7584161873))) (node (node (lf 1155085) (lf 94562832187403) (lf 909834882237677636) (lf 1155085)) (node (lf 3959857203) (lf 112157702848540) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1035945569556414550) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 30238247673875) (lf 1035930175722176523) (lf 30238247673875) (lf 30238247673875)) (node (lf 1515703) (lf 9150404814656219037748) (lf 1515703) (lf 1515703)) (node (lf 6913024067) (lf 1103478676735262756) (lf 6913024067) (lf 6913024067)) (node (lf 3375405) (lf 882786896194338836) (lf 3375405) (lf 3375405))) (node (node (lf 10773348923200854310916) (lf 1117012562409111563) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 918834387058524214) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 5534689829625983565832) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 6789149501329412243482) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 102263909990424) (lf 909820588586516522) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 117655261069336) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 1117018059967332424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 909801896888844296) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 837768496066019380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869908) (lf 1117019159478976540) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8043744303020015894674) (lf 1053968764158951526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260685) (lf 891789697402585100) (lf 3260685) (lf 3260685))) (node (node (lf 31337759285257) (lf 126452897726536) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 7822338320538517733428) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727339044) (lf 1103490771766001706) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408183) (lf 693636812295585814) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 128652189499498) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 9150566945342316298294) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080093924) (lf 6493929528659879837704) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277151) (lf 855768597904474138) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 128652189450264) (lf 909823887121399856) (lf 10000375941)) (node (lf 3288719399) (lf 94562832187420) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 981896876469731404) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 7010429357724455305228) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 98963563118599) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 954857684640268332) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104422856248672278) (lf 134699301978120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 6789095454835348815892) (lf 3227927) (lf 3227927))) (node (node (lf 156132597514260) (lf 1026932871938015243) (lf 156132597514260) (lf 156132597514260)) (node (lf 34638576148511) (lf 963869283820683316) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 1103490773108179006) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 7453250300183650320406) (lf 3309887) (lf 3309887))) (node (node (lf 15637733541) (lf 1026915279751708696) (lf 15637733541) (lf 15637733541)) (node (lf 56629748359235) (lf 1035930175722291258) (lf 56629748359235) (lf 56629748359235)) (node (lf 1071986469458690250) (lf 6789140484234552836104) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3342697) (lf 7305766427282834440228) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133852209157) (lf 116557561364508) (lf 1044936275599687736) (lf 40133852209157)) (node (lf 12819226791) (lf 1053942375476805660) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1026937270790029396) (lf 7449862223) (lf 7449862223)) (node (lf 16712016057) (lf 675616915288408076) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190542357) (lf 1035927978913873974) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 9150548925446248644652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 1103478675661520916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 8560054943508725055508) (lf 3490077) (lf 3490077))) (node (node (lf 3422904355) (lf 1035944469373550603) (lf 3422904355) (lf 3422904355)) (node (lf 1564849) (lf 837769591081353270) (lf 1564849) (lf 1564849)) (node (lf 128108608413863) (lf 1103512766159634536) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457353) (lf 7453367393773962166294) (lf 3457353) (lf 3457353))) (node (node (lf 15637880969) (lf 1053942375476805656) (lf 15637880969) (lf 15637880969)) (node (lf 1035941177349128326) (lf 9150611983537613340730) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143666798638) (lf 7231889363602151653384) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3473779) (lf 7231952430489609371686) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 136348770959367) (lf 7305739408983605051434) (lf 1204357)) (node (lf 8633913991695749628042) (lf 963882476215304216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99739700883462732043010058) (lf 1026938369496236104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577312605488242360368) (lf 8560145008904202862600) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81000833945388945089052676) (lf 963864887317676076) (lf 1044942872669569092) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 116555749425180) (lf 12550840499) (lf 12550840499)) (node (lf 5839151171) (lf 8486529214475047567450) (lf 5839151171) (lf 5839151171)) (node (lf 3350935) (lf 792710505600253964) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 1116994970222805003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622837) (lf 8412553066105004310580) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 134701180911652) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 891794096388620308) (lf 3522861) (lf 3522861))) (node (node (lf 15369281699) (lf 125351842578443) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 8486457137089800208438) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 6493920521460625080328) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539285) (lf 6789167515727921758234) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 112159514787864) (lf 7305739412282139934768) (lf 2483101701)) (node (lf 97318390243469) (lf 119854284357656) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 128650377510984) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1044909887320621064) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 918833285130780683) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 6715425585324827770924) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681647124) (lf 1103458883646619656) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211535) (lf 1044912086343876620) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 9060614216) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 918833287546896436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474425541) (lf 1103483075587145776) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277113) (lf 6789140491931134230550) (lf 3277113) (lf 3277113))) (node (node (lf 10847144912192639614982) (lf 136347495825415) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 9150611981338590085174) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 7453160220494521352200) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375461) (lf 909811792493494298) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 136348502523928) (lf 7305766438277950718008) (lf 13221666949)) (node (lf 4228243499) (lf 1116987273641295900) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 1035940071998275660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023655) (lf 666609716033650700) (lf 2023655) (lf 2023655))) (node (node (lf 10403094675) (lf 1116991671687872523) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 1053936877918814252) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 1103464381473275916) (lf 14430134423) (lf 14430134423)) (node (lf 3408153) (lf 7453223277486374420500) (lf 3408153) (lf 3408153))) (node (node (lf 2080595991) (lf 1053954472319729740) (lf 2080595991) (lf 2080595991)) (node (lf 1432179319744348190) (lf 981883682330198068) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 57731273252903) (lf 1103509465208782916) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 7453277321781414592534) (lf 3195205) (lf 3195205))) (node (node (lf 12416508041) (lf 918833285130780696) (lf 12416508041) (lf 12416508041)) (node (lf 47834057990211) (lf 9150503897146556252218) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071985919098699946) (lf 738665111048454152) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457387) (lf 882795692287361060) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205138888510980100) (lf 119856096296988) (lf 7453367415764194721854) (lf 9740205138888510980100)) (node (lf 62125695672337) (lf 963872580610506780) (lf 62125695672337) (lf 62125695672337)) (node (lf 130855776895174) (lf 9150621005030519259220) (lf 130855776895174) (lf 130855776895174)) (node (lf 1941693) (lf 6493947545257412608012) (lf 1941693) (lf 1941693))) (node (node (lf 83418980732527781374738436) (lf 100063074762763) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1035922479812231212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698496154) (lf 1103492969312894996) (lf 14698496154) (lf 14698496154)) (node (lf 3309861) (lf 7453277320681902964756) (lf 3309861) (lf 3309861))) (node (node (lf 15235063971) (lf 1117009263874179083) (lf 15235063971) (lf 15235063971)) (node (lf 104466222612656) (lf 8633913996089433210934) (lf 104466222612656) (lf 104466222612656)) (node (lf 135805726941383) (lf 6051162634893771505672) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 891795194960723990) (lf 3244363) (lf 3244363))) (node (node (lf 1044936279761125512) (lf 954865381221548056) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453701) (lf 9150639005135377612858) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994831) (lf 8560054936911655288840) (lf 131407411994831) (lf 131407411994831)) (node (lf 3375481) (lf 828753597209968678) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 8560145025396877279270) (lf 155655)) (node (lf 58827831894059) (lf 1116994970222805016) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1053954470104891464) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 792708306576998408) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 221195) (lf 7516422155) (lf 909831583702794302) (lf 221195)) (node (lf 1369155862660497424) (lf 116553870278684) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 62127843385361) (lf 981902374027870294) (lf 62127843385361) (lf 62127843385361)) (node (lf 2015422) (lf 7453223273088327909388) (lf 2015422) (lf 2015422))) (node (node (lf 98966046916740) (lf 918836587893719098) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279119897) (lf 819754093060210740) (lf 66524279119897) (lf 66524279119897)) (node (lf 1576312102422429726) (lf 1103489670912180246) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309863) (lf 828743700665794580) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 1035945571099918422) (lf 15235113123) (lf 15235113123)) (node (lf 5570617411) (lf 1026920777310076982) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394278) (lf 7231754255613330292744) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 1044917583902015510) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 94567060045848) (lf 7305793452179133595690) (lf 1597575)) (node (lf 26941055082509) (lf 1035944469373550616) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 1035947767908483144) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 8560172030501967134728) (lf 679987) (lf 679987))) (node (node (lf 112161729912970) (lf 1053936880133685292) (lf 1044943972181082182) (lf 112161729912970)) (node (lf 12282388627) (lf 117655261069340) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1117012562409291866) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 8560117989505461846028) (lf 3227913) (lf 3227913))) (node (node (lf 100065692762246) (lf 116557292929096) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576050203) (lf 954862082686779444) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 1103483074916057126) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 6272586621870053474326) (lf 3375413) (lf 3375413))) (node (node (lf 15369347237) (lf 126452897808486) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 8412679167994082541622) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 666607517010395144) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391835) (lf 7453277323980437848090) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 117653515730955) (lf 7453340386469849055280) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 1117018059967332376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495239061920104516) (lf 8634031101774372962380) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 981883684142137396) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 8412535047308448284716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 1103478674856214536) (lf 14295916693) (lf 14295916693)) (node (lf 3178773) (lf 7231799298206673846292) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 136348770959432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107381) (lf 8486457135990288580660) (lf 12685107381) (lf 12685107381)) (node (lf 128108474179749) (lf 1103509463866605616) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 7231871356900223533078) (lf 3473723) (lf 3473723))) (node (node (lf 15503581351) (lf 125351036682264) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 9150639002936354357302) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407546245291) (lf 7231817306008113594376) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539301) (lf 7010528450110397169700) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 100059182235659) (lf 882806687403638840) (lf 319495)) (node (lf 11879702699) (lf 1026919677798285340) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 8634040113371674230868) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 6051207673089068548108) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 954863185621057590) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761493) (lf 1103490769752735756) (lf 1761493) (lf 1761493)) (node (lf 3277083) (lf 7453232284685629177876) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1117004865827602443) (lf 6375858207) (lf 6375858207)) (node (lf 1564855) (lf 9150611980239078457396) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118798886) (lf 1103509465343000646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 828744800177422358) (lf 3227975) (lf 3227975))) (node (node (lf 15637815461) (lf 1053941275965161496) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821735768226848774) (lf 8412679170193105797178) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 7305658325498614562824) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 90166262366244) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 7453376409769309945894) (lf 548875)) (node (lf 90068884532267569981440010) (lf 119852807815192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 981901273039798344) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211025) (lf 7305739390291907379208) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269899) (lf 810742494416699403) (lf 891820483728162884) (lf 1269899)) (node (lf 1450157) (lf 128649974579228) (lf 1450157) (lf 1450157)) (node (lf 12396716465226540187664) (lf 1026938370301657174) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3162371) (lf 6494019602851450667020) (lf 3162371) (lf 3162371))) (node (node (lf 954862087049461892) (lf 981886982677020730) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 8412535051706494795828) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 1103492969715548186) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 7453340371076686266388) (lf 3244331) (lf 3244331))) (node (node (lf 55528894341157) (lf 1035947767908483083) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1116992771199664182) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 630578720930889736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 7453223280784909303834) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 98965375057944) (lf 7453376411968333201450) (lf 1335443)) (node (lf 1351106279510409228) (lf 981902372551442456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509461699) (lf 1035953265466703944) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007251) (lf 891787499318853640) (lf 2007251) (lf 2007251))) (node (node (lf 385031) (lf 1116987273641295883) (lf 385031) (lf 385031)) (node (lf 1482805) (lf 125351842578460) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1053967664647323748) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 882782498147827724) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 125353386082376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814563866) (lf 1053941275965325364) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 55531981545509) (lf 134701315129382) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506485) (lf 7305604289999667413014) (lf 3506485) (lf 3506485))) (node (node (lf 125906229502117) (lf 1117019159478976523) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 8412697182392592056374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257893) (lf 6051207670890045292552) (lf 15638257893) (lf 15638257893)) (node (lf 3539291) (lf 828747000140202010) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 126452897726488) (lf 7453376415266868084784) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 128650377510936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 8634040108973627719756) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1053941277911760948) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 837764093523214380) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641470535) (lf 1103490769484300296) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293461) (lf 6051225691885624573972) (lf 3293461) (lf 3293461))) (node (node (lf 119859250946186) (lf 963882479772155980) (lf 119859250946186) (lf 119859250946186)) (node (lf 12685058221) (lf 8043744285419708792884) (lf 12685058221) (lf 12685058221)) (node (lf 9003056068993060733092) (lf 1103492971728814136) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211583) (lf 8560036930209727168534) (lf 3211583) (lf 3211583))) (node (node (lf 11879637157) (lf 94562832187416) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 963872580610621498) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 8559982879317617229832) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457383) (lf 7453313358275015016484) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 9060286492) (lf 8560181064089500958776) (lf 1368199)) (node (lf 11745452199) (lf 100060390408220) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 981901274516242516) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484920) (lf 7231799293808627335180) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1220629) (lf 981884783653765174) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8043744281021662281772) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1103466581033435156) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 7010528441314304147476) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 1026937272333533268) (lf 2886000675) (lf 2886000675)) (node (lf 1564861) (lf 1053941276368257076) (lf 1564861) (lf 1564861)) (node (lf 131407277777095) (lf 134705744511056) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375433) (lf 855766398881218582) (lf 3375433) (lf 3375433))) (node (node (lf 12416589961) (lf 954863182198259736) (lf 12416589961) (lf 12416589961)) (node (lf 127008023044291) (lf 9150566947541339553850) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 8560036922513145774088) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359091) (lf 7305703377987562766374) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573195) (lf 909818390502785062) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 7516782616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 116555749425224) (lf 1663051) (lf 1663051)) (node (lf 7584161841) (lf 8560117987306438590472) (lf 7584161841) (lf 7584161841))) (node (node (lf 42333143965709) (lf 918828887084204043) (lf 8560199085085080240196) (lf 42333143965709)) (node (lf 3557187619) (lf 1117004865827602460) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 9150621006130030886998) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 765688907835981836) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 1053944576715079738) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 837768491569725492) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 1103483074781839396) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8560172037099036901396) (lf 3440941) (lf 3440941))) (node (node (lf 10773348927598900822020) (lf 1117012563684425818) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 9150503894947532996662) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 5682263782215928414216) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 7453232287984164061210) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 9060286488) (lf 909820589526040618) (lf 1089541)) (node (lf 95119232770189) (lf 1117010363385823256) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 1053968763756265544) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023603) (lf 909801897828368392) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 98965106786356) (lf 1433739) (lf 1433739)) (node (lf 11363446580124630417428) (lf 128650377510940) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1744981) (lf 9150639029324633423974) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 8560181039900245147660) (lf 3293453) (lf 3293453))) (node (node (lf 1261038683667218452) (lf 126450682888203) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 105015911276699) (lf 7896125296833490157620) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603336999258325028) (lf 1103492970789290026) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 8559982887014198624278) (lf 3424567) (lf 3424567))) (node (node (lf 56628540137507) (lf 1117021359509012586) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 8486529194683838267446) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 6789077433839769534472) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 8560172040397571784730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 9060614168) (lf 909823888060923952) (lf 11074117765)) (node (lf 4228259887) (lf 963864884028997660) (lf 4228259887) (lf 4228259887)) (node (lf 129756131049668) (lf 9150566957436944203852) (lf 129756131049668) (lf 129756131049668)) (node (lf 2040055) (lf 7231790286609372577804) (lf 2040055) (lf 2040055))) (node (node (lf 3422740499) (lf 98963563118603) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 963864884029227052) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 1103509461182251016) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 7453178241490100633620) (lf 3277079) (lf 3277079))) (node (node (lf 156132597514252) (lf 1035940073541779532) (lf 156132597514252) (lf 156132597514252)) (node (lf 11732412989545260630046) (lf 9150548929844295155764) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616135) (lf 1103490773510832196) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 765694406333644822) (lf 3350935) (lf 3350935))) (node (node (lf 12416589991) (lf 94565516541976) (lf 12416589991) (lf 12416589991)) (node (lf 47834058006599) (lf 1053944574500208698) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458690218) (lf 7231862342004387381256) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3359083) (lf 7453340379872779288612) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40133852274697) (lf 117656804573212) (lf 1044936275599802424) (lf 40133852274697)) (node (lf 16040452263) (lf 100063074762780) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 9150611997831264501844) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521933496) (lf 6051225687487578062860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46732801155093) (lf 1053942377423388726) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 8486484153190006341676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 1103483073708097556) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 6789194534027151147028) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 1053958868151468043) (lf 11208532131) (lf 11208532131)) (node (lf 1548473) (lf 7822257256844736544822) (lf 1548473) (lf 1548473)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490121) (lf 882787995705966614) (lf 3490121) (lf 3490121))) (node (node (lf 828759099600830600) (lf 100063074762776) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575395639430) (lf 8634112156672061128762) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503521126143398363182) (lf 7305676339897124077576) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3506547) (lf 7305739406784581795878) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 7453313361573549899818) (lf 1335429)) (node (lf 1417261) (lf 112157702848536) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 1035945568885194824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 7305793433487435923464) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 963864887586111532) (lf 8781695121958818873412) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 1117009263874179100) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 9150612001129799385178) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 7231952416195958210572) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 1116994971498381370) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2039993) (lf 8486340042399976734772) (lf 2039993) (lf 2039993)) (node (lf 15772475619) (lf 134701181026340) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 8560181044298291658772) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 125353654616164) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 8634031089679745056822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 6789068426640514777096) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359063) (lf 7010528444612839030810) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 116557292929048) (lf 7453313364872084783152) (lf 4630585349)) (node (lf 130304007577741) (lf 1117012562409111576) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 1117021358502264904) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108019663920054450) (lf 1071931485487497224) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695919) (lf 954862082686615563) (lf 1695919) (lf 1695919)) (node (lf 103916265447573) (lf 810742498443296812) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 1103463281693196296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 5682272796012252938260) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 7516782603) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 9150503893848021368884) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 128108474425509) (lf 1103489672657010736) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309881) (lf 7305649325995941199894) (lf 3309881) (lf 3309881))) (node (node (lf 10847144912193109417990) (lf 136348502524016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 8634112154473037873206) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 675614716265152520) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391845) (lf 909811793433018394) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 136348770959384) (lf 7453340390867895566392) (lf 13221798021)) (node (lf 7449468971) (lf 819754091852234780) (lf 7449468971) (lf 7449468971)) (node (lf 129756131000460) (lf 9150621000632472748108) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023639) (lf 666609716973174796) (lf 2023639) (lf 2023639))) (node (node (lf 12013707411) (lf 1116991672963498036) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 94565516771372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 1103472078054785036) (lf 16577650887) (lf 16577650887)) (node (lf 3490073) (lf 738671708118220820) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 112157702848519) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 9150566944242804670516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 56631493189671) (lf 1103512763743715396) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 792716003158392854) (lf 3227973) (lf 3227973))) (node (node (lf 15637880999) (lf 954862082686615576) (lf 15637880999) (lf 15637880999)) (node (lf 56630151012419) (lf 7896161328929044070458) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906726117) (lf 6272640657369000624136) (lf 15906726117) (lf 15906726117)) (node (lf 3506539) (lf 7453376408669798318116) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740205143287027277830) (lf 125353654517788) (lf 8560172060188781084734) (lf 9740205143287027277830)) (node (lf 1369121227842879504) (lf 1026922976333217820) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535523156041) (lf 1053958868554301524) (lf 44535523156041) (lf 44535523156041)) (node (lf 16376496316) (lf 6789095450437302304780) (lf 16376496316) (lf 16376496316))) (node (node (lf 83418980840614172431630340) (lf 100064887177270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 9150620983040286703660) (lf 1515577) (lf 1515577)) (node (lf 120410617757850) (lf 134700107169812) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 792714903646765076) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1117009265149542484) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 837769593765707830) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 6124949611188743929864) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 891795195900248086) (lf 3342667) (lf 3342667))) (node (node (lf 1044936280432230536) (lf 963872580610506776) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259987013) (lf 1116994970223247418) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 6789194527430081380360) (lf 16040943823) (lf 16040943823)) (node (lf 3408249) (lf 8560118003799113007142) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p31641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c13082d91eba36f47aa8e7301920c9c0b782230e16083a8f8c72104fd46de8f8920102be47d49018ff11fd637a47a58ff904ae032409991b722a648163db8754a407057c1309203240a38147ae8e9b0266030c897520584c2057c8fd8f551bf20324099912ea3f7098403391faa4070984033815f010e407c7b2832701aa44840a391a9a3521c1a900d005208e386c7b6905f04aa032409991ff82ba47f6169912ea3f7057c193912106be1c0c3fd8750a3f314048fbc6350d0d47d68f98f4b05a23fe28f9c2d9059e3d928f8cf971f66372c7d38fab1e62098416c80c90266058c897477f8eae1dfa370c80b0dc147be890820521c146068c0820ea17b024485e41bb80ce06ea360c6c1016946be03391ae989b134c62651eda2be027a8f5c28d01811b363f286cca3d3184c24551d580e247528f3c7630d45479610f827ea3c715948f0c7f10f95451e8a380b4a3bf096c890477b901a1dea8eec09104ce030221bc093086d47562708128a293018c05a86bb10161a8c03e800322491d9e05a9149023d1afe05a86bb0d7e202c3fd86a30ece47541f1443b812610ea8edc06f04d203028ecc40b091147460af808723a1475e03191d5800a01f28e9c2d9225d474606a82d922f1470e8e1843aa39f00e404f51cda2f61c3a8e4c46300c60e148e451cb80c6472620283e4a38f1a9c3fd91c58e460a1a8dec0c908e215748de478b8f16122a8e1c02701811b1636280b4a38302d435d880b0d4601f28dfd17b0f1d46f6203869780c61a5a8ddc6bb0169449689281ba8fe3203c3f88628a327464c38351b980b6433a8d8c063236146de1938356a36b45ec39151b380c601fa8d8c03d00f144be03191530f6e1c1c0dc8011000644ba8a9c0630d561b648a95147a28e06fa3a9c7e50ea546be06a815d01120c9c16c8143233e452c3725133802e02d48998692a35b1edc3895139812244e28d5c15f010e46aa3afc7fb0ebd1db63ab876ca3570d5c0a1875523531edc37451a7a22a46128afd15f0169469635e80b4a26b0c9c05a91350285468e03180c3013601ec8d0d17b0d65467e06a811c84130c9c104519d811208223a1c80f0e85466e3f28710a3331e443ab86b8a32f082c04d91958e26464e3db86b69537023411e916a8d371a6c3c849c9939203cc07b8a9a939328a407c89c88d3f1a7c3cd47a7901e1e9a400c8031001464636180b48f2b203c3ca518f852a0ad286fc29506591c2e38590df04fd46360b79167a2ce44828c5c31506f946263fd87032241461e0e782f4a30b0a54159518380da0b940935177852a45da8c0c0b522661c328bfc80b0e1545f63fd8702a2f71fec353517180ce45c28bcc065016a452409151778566443c196474190221d028bac70d229a0a0a8b9c04f219545c601d8078a2df2034358516d8a6a44a631491290f7945ae02b80a0a2d30224033816f22ae459e105870122cb20343865147a28e1c0a8b1c06722ad458605a809d22bf1aec40586aea287031411382828d3b023402680a08d3702d434e86c48d231bfc38386910d361a8c3b59142a2bb1afc05a4697816a1aec35f86910d2e1a8c3b39143a28601f28adc7fb0ecd456638387b70ed5455e0b781baa2ab01940648133016a1aec35f86910d2e1a8c36a915380f2000408e4285850a02d28a8c09b04fe453e358914d901a1c828a2d1450169452e3fd86d4a2931b548a3c7fb0d7d451636090d702390a1636182850e4b1a6c3925143800a0f9288dc08d22351b4640586d0a28301e488ec0b5223a1a8a89fc7e50dcd4386870827ea25744ac37f513d82ba047289dc80b0dfd1b8e40686e2a27305e410e476390161d8a89bc0b5226b1b8c899c80d0d79053e047814ea263036c09346d78dae1f94382512f823a01e4896c6d12257202c35146c9901a1b22894c8110fdd448e0489122a24f1a6c38347d9901e1f62892c707016a1a6c361512384e20862890c16f0371447e13f80b50e3e447640586baa237015405047398356438a0a8c08f02a11a863508738a21f443c3a051198302060c31f469f8d3e201a88bc13f02a944563ff8729901e1ca2889c64705360b12888c17b00691cce4088732a21f2044393510d892a12f2885c11b05bd1fce3f986288f4b1bc43cbc8030f2d1bb63d288110dd9442632b86848dbf1a7c36f47ad8f5a1eec3a4510790221e92882c7930f3f20443cf5103867a0cfc1548216a2030ad487fc72f0d3e1e6c25e50fda1ee18fa87dc2b521f31bc4395c8030e5543de01780310a5143d61388214a1e709bc10b50f18bc210b422b50ef892612ea876c01d00620f12875c33d068202440bc8271042d08d60bc8235042943a61b2833ca1cf0af406f8106a1870e5486150e5812611dc1ca843aa1c7191c18c834b0585438637f90df90161c7a86ec34906811d36405874ca1b70d3433f50d98ed2435e3f286d6a1ab15ac2b9863ea1a70d1c14e82c282fb02e405e803482f705ec0be863ea1a301c423b83f2a19f0b0408350cd88c61232865c06b0101432606d8108a18f12243b1880b0f15431632b865d0b69430e049847708654306038838d07e942fe25684af0c7a18bc16181b1034200d285ec273043142ee0bf82148f7f203c3df50b98c5e42de2f4867ea16b106c27b50b381d60532858c4a7095200d2857c17f04de0732856c3db0821) (ReplayFast.packedGroup 6 0x19c8ef46e981aa019489e46bd812243ca35dc09121e91ac602d90e6846b024411a4433812610ca052c08d01491536321854c858f191c1634435812610d221cc0930871073603781cc843b024410e42158122085210bc091042d086604882188d4f024485d421b8122086a1fac07107e904b6036812c8147023405140a1811a0282053c08d014d04ae036812a825301b4094454b8c86152a2a9c6430aa5153e321854e8aa3190c2a844cb8c8a132a162c64705890b2632382c88587191c16146778c8219da240c08f21650536047814c8297023c0a543f780e20fda1fcc07107f10fce03883f28687191c8694127872a434205ac0532195020603790ae80ff01fc05a9005204a05bc7d98087208e09548988f0f01023aa406282230082054c8cb4081a2623c3c7d980811c36411c812806d025a049c01d80c901a605bc043825500ce138484086bd2111049e0b09088816b01fc8cf8343016a3e9c7f8901b1d36021c0af8261064e05bc10787130f6e1ba48db40b5824e3e8474a8feb1bf2057c04391311de2095c036812d0e0605ac7e480b5026a407c270902f206e46f490c40b582a63fac6fc80c900ce057c043803b04ae45c435186a50d4e202c40687fb0d761ac439180b5013a120414347038192019c0af80870076034c12b84e1205e40dc35ec471016a449435d86bd10162034351869300fa0f5400b412784ae02240938f971b963a0c0b780c90dcf088c36a4127a262095c036815f064e1b9c093825701120c9c0b7820f0e1a203435e870f0ff61c0c34a806702be00c406791212416032405a915708c2155490b81530076005c1ef83f51d65485e2aa84611cb600e400b83df07ea3c62905cda502a6362a373c0891d1a3b9c11180d302a608343738142a26301b4898434380fe482c7d3901b00da049c00e80e501b60d0c4e4520ba33e01fc9058fa1242e37e290dc5e10cfd485e90b8feaa43307ac81c521780da049c06d8ef1007604b4033815f010e095c06484e1205e40dc23880b50d76202c351807d242b101481a52138e5a1c663f68718a4231384817520ba41601fa907c0c922e1482e0368127003a039406d83431392343c59052098a32176a903c67f0bca0c640d94b21811a028c05092030bd20d3412349c9811a0c9c05180a10bd20d3433f86470c8a18b467e85db13922c82901c08d014602842f49201848219fa8dbd1b723f301b409351b7810e033c06d814302a63bf28cfcf8500fd46261a785e9048d459e3a8835ca29b059c7df51218112057c193920902850206036804d0101433e8a6870c9f0b01b4093801d00da020203fc07f1f0a40148238fb3204a3db40b7808704aa019c1ad8ea90446082c38787fb0e06433c7eb81e920be0b4c89050cf84aa021c0b7822304161c4c3db86b7018a010c04d815322e63c3a7c2cf851f4e3fc480d8f5d010e057c193826102de0b64906820e9f0b095c1ad919f1f0a3e847aa8e95010e057c16c86c30e0f3f2437fc05121951b0e062806702d6089c02181b90e0e1bfc3db880b0d861adc38f80b5013e0a0c240c48120693e1612b808902de459c7988e73064e083c387870d0ff6203437d87030e42433c11180c502de019c0f48f410086455c14181950b2607d47c2516785b205bc044806704ae4624741822322cd462616c816f0112019c12b83272311467e12b8feb1f2e3d2c746808902be0c9c06a8223041a1c4c3db86e90286054c8cdd1731dcd46362f48456a19f019c12b91f522411d560af806705b2467a1adc04d219501fe3aa835b200a411c7d990251c363db403f92008e17151c1e3407f819205bc043825500fe04bc787911b043e1b56385820a80ff03540ae80c902de021c12a806722d645a410585550e1e1c343fd880d0d4e1b5435e9171236201e403f811f016a3c3c7eb803707ae11848679081004600c41fa516b811a087c110916b1fad1d3e043920a86b71d541ad8ff11fd63e5c193815f04ae466c281c089011a083c106816d043e45ac7e2435b8eaa098428182d91e623d54043815f064e05bc107870d101a1d3c1ad450384c2019c2818dcb1f4e3e8479880c9011205bc0b19121225e1c0c09787fb1dae1c3c88d821f0415140e1308067010e481c0af8261011a406c7aa8df9019244bc0978ef100aa446c05185e90a0647e43438bb10c66176a3aad1b70eaa46347f88feb1f2e3a3412b8089064e057c111820d23371c34406874f04ae0d6a8c6c2d924063cc23aad1b7231a46dc8cd808702be1d547f88feb1d1a095c1938223041a4836386880d0e9e0d7a3aac15f010e019c13087551c0a406c7ae8e9b064e05bc06a80c30072083c387870d0ff6203434a86d50e061af400b8123038202d41bf83df099a1554230904f07f701c41fd475584c2019c0438755240f0c9c0b79189841e462438747559eaa37e40648503a06e0354130806702be021c1ae87510eaa1fec3db86d50d86048c28180b4a36f40148238fb3204a386c7b68ea900ce0954043816f0192057401c822304161c3c38687fb101a1a9c35e872100fa02d41418483210d46367cb8fa71d063e840338261010a088c8c6519ba336481c8db520b828e4826373820ea40f13f418f8bb50d1a2eca8cdd19b1f2e0b64798519b810e057c9018ff11fd63d2c7468257064e03541118147041a1b9e8cd86e6a407)) (q (ReplayFast.packedGroup 6 0x47e401781b303fe16cc2a2853f0bb62942106cddb019200240b78089002e45ac1b991bd019233f409a8d4f041a45447e74cfd8192083476e8cfd22a147b68bd807ca2d747b402b916b2407087c050516b819245aa8f6c37300e607da8ecc0c904a6088489e51cb8d321c9a6edc0091bb6472c06680c51d71472e0b78089239647646c54ddba3da0d6c668820d1bb6015c59052018c260a1a8f7c38107c947b6066835b1c69477e2f18246a3b3088c36a51d18e0a1cf418451cb8dfe472a8e7cea3233e39ca8e6c47b0181472e0b782498112083436a82231d0d0916124867d048946f688d821f0da945d61299175041546ee04486d48483015c12080a0a37305848dbc4712321468e01780e5058a06ca8cfc2d3232f1c0c36b86e8a32b151c1e45171a2f646ca8b5c253011209fc36a8723000645a68bd8078a2cf151c8acc38d0791455e35591478e4a09fa89ec16d007a082c8e68078a24b010c0b6809b232a082a879c21f0d390836044822121e5002600b820d1d1a03141118253011244747e291251dce054c020809b0d661abc8bd917f0416002437f8de900f204d40978ff91e960b9409684e1202e403c0b084710f75449674683731ff245cc6f4911d1f8a016c01c80c50446094c13f872322f601e40998f4b01b643242738128a24344b403c511d818a088c04490f382da1b52121c2430cfd411e1c983910c7d090e02b824308aa0292696c243240120360b087ba8d8701e489686e8841b1c1c7fc820d1f8a015c6969202841b34b410686c28e0f0dcc00b46c3a1ea3b9a358c65f0d05120e3998726841b094c110804700ff05b4158820b03261bec387401780fe0b2c1068017208d0f460a990ba85f709540628043044e203200bc07f041a0bec7d083d11d2a0314812815f010e095403382cb07ae37e401c8017224e44ec35591910e3e01f414384832069005e8128e95002e37e4361901f04aa0b2c0dc81bf02d63f2435880c502be021c12a8067026a1c1c88e920e8d633bc406d86b1102343cc09446c3807203140af808704aa019c4088701224e45bc355919100fa43847e486c3013a11fc81a50e1818a44ec38f8255044e09fa408c255059606e40df816b1f920b2c01c80c502be021c12a8067228e1c1e01c80c504aa057c38388110d451c1e892807c8d87054c8908ef087af1c1c062825502d6089c87081b8802f40941798f550596021c0af80c504aa005c89e87fa802f0b2c062825502be021c06a86c31bf200e400b816b1f9215540f590390ab2157481d902f08f6459c8a58123099a0fe200bc06703721c1489390d70d5646440918461099a01f400b83d706fe0fcc81746c384aa07a43618fc8a243036c8dc42fb841a05bc12a83d100fe0b2c17d8e830446082c869c70f22fa1c0a17dc16f04aa0bec107820b064e088c75443d1841a01fc165904706b6083403f90d31f4237e412a80c9224240940af80871a6e0b2c87a8ef101a60f440b58fc922a3015c9015147a2ba46448bd872500fa0a1c2cd9218a27b40dc2339034a24b11842aa83d9205e13841fc43d19a6e43d4778803b0192095403381b90e02449c355919108c201f4349837f07a2439c8175121a04a057c69b82cb1eaa44bc0978ef121eb015459050d3841a434c03f50f38cce0bd2869c16f04aa0b2c86987030e0245948b5820aa1cf13841f950d3859605bc12a87030e024594107820b064e087c1108f8f21a3015c05050bb81a61fda823d0471f4e406c12e832702de42ce10782fb8e1e45f40dc42f385e618dc17d50af837e45641f248118e9a0d72106c07f05963e5c8028feb1fe20c9c12e815f10223a34111920d041920468028feb00fe0b2c7cb815f064e09749068502901f019c8f746d584a61b52406c08522a1202e04291ec9007019c89247fb80ce451a3fcc25523791a4603486908fef09748904209811208223fac0cb23b11fce12b82868fdf09848e847ed810a468a3f4c46523951f9e04291ce8fcb096c8b4407d80c601f203cc06300f101ee031807a8287021c0a141b980ce06e204fc085013d082e044820a828b021c0a24147810e051a1f2c06907c9026e042809a883f022c20f43e380d20f8a1f4c06907d10f9e03483e6837b019c0de41c180ce07020dfc067037d048e0328122823f019408f412180ca048208ec06502391076045841c8843022c210409d810a0272107c089041d108e0458422841b022410647e390061fca3e6c8030f991dce40187728e6f200c39b47c190061f023c1c80f0f051bbe40786ee8d2b1fec34a473b8ff61cea37dc7fb0df51b2e3fd86ca8f77202c8dd468f90161a3a3bcc80b0fc51d6640587788e971d643a547318eb21cc238ec7590e391bde3ac86f68f471eec3d1479b8f761e6a3c4c7bb0f111dde3dd87768deb1eec37a438b8fda0e2a3eec7ed0fb91f3e3f687ce8f0f1fb43c347758fda1dd23e1c7ed0f851a6640886988faf20443eb47c990221f223abc7570fd11f563ab87d48f731d5c3dc47918eae1e423b0c7570ec11ede3db87e68fa71edc3e9473f8f6e1cfa37ec7b70df91ed63f287b48e7b1f9439e4693901a1a4a3aec80d0eb91be640686f88c531fe4314475b8fee18a2389c7f50c511a663f7862887171d6c1c540178d32005a34ac695002d1a4e34980168d1f1a3c00b470d864e057c12e83568e07) (ReplayFast.packedGroup 6 0x83c387917b236201e47a0803922790f7612d91ff207e44bc16c905f01aa0f740f18fd687bb096c89782d902de0224033803d23621a8c368913b0f761a3c08f916308c20dfc26683dd0aaa0fec840513d953639ca892c21f047a44f47eb428b80120dd414550d38bfe1a0a825c5190a953f3e7a0919f1f9d1fde00d90ca8517005c004828b1f66372c12d816f20963a0c0f2837b1f1e3eac11287f6a0ab034408e86d9224e1c0a825c25b02de1a740f7821f1f561fde10582cf21a50a2e00b80090516096c0b7920b0fee386c19383d1235e083c6d28dbd0e1e47d489847f784b6449482a825b02de0c9c3fb820f019e1c3c8be904b23ca47e2905c09504b605bc0a98fa71c36482c8d1c327041e48343884fa79f4e3c3c02781ef20be467c8d18f6c9f4f096c0b7832702be083c388875306f63e9c1ab82cf1e09412e0f7904aa41b1d4c7d351f5a2fa47928dbc0d303de417c365820d20ab07947eb475584b605bc19387f7041e034c3878f0522fa0b3c381428b8516005c12d816f0112019c82a8e1b1b160c9c0af808d041e1c3c8b2914b234a1d542308dbd20af01b40605055802e096c0b7808900ce0024035904f1d520c9c0af820f22ca469423080c1106a0de419f504f851e1a72825d1f50e0540fe0af815d1ed90a2e1458016a00b452c3aa428b8012096c0b7828b06f640147548ea320370c9c0af82cf241a083a802c69d1c3638447f8c2cf23f5005e0048375002d3f360618efd807201e2281c25f22b9005e00b8de90a063a340618feb1f2e401477e8f971fd6005c6f485031d1a030c01c800900f2054c77390050d461d347d3c37b0e1a0b2c89891f49dfb3bf435180790002000c3fb4efd864e0974370917f1dfa00441074f5d86f6002277ec32702be050a281c009002e3fac7cb85031d370dd480245039bd22a6c7e2803d04ba0c9c281870f22f601e46a1c0cb20292c86084811101be0b0a3fcc38107c5005e0048375002d1e2e02087f88e0f133409440179fd63e5c0049005002e3a3438381e51f891c1e0b683d12335005e7f59005002e3fe400481e51f8a0bbc77383d7851e446a177c25d008e43cc03f401783de002638380091fe23e9c80d8d43207e019c12d8087002e0bbc7028133026a3d7477e90f52262036c74d82cb0252030c381905709c2449c0b091b7209d0bbe590901b06b63a6c7f8825b05dd005e0048fa71fe21c1c81f801707ae381480d919f1eba1e2c06590548f1705bc043825b00ce1e2c74d803900f21a8c352913b22fe45bc364870304160b2c11291311f9a3bf406981530d1e03f404e837f096e10f41d1904b00be0f123c5c06d02de096c0339057011a021c0b0921108c211d43c55211a34a1eec8b286a3041601e410f803b22363bf2901c4e1025200c41f951e585961c0a1ebc00907ae2c861ad8e9b018e41523fcc22500fd0f5e004901b1fe23e9c12d835b1d360bbe865804f00a23bf47e681532249083602382b101f5002638380170012019c12a820d1a6e3e8480f808716420f5c6fc80c9026604d47aa8ef121ea44c406d8e9505960bbc17481290072137427090370c7e40bc0b084710ff246443dd9039224e1a8c0dc807d02d610047e4902900b614fc26491d1a08e0f221ebc35b1d2a407c8e88f5507ae0b2c7c251d9803a432a8e8c131237345cc77846e985a61ba2590c20d164203140648e9519fb0d6c6fc4b2180121c1c1068fa123722c8474a8cfd02c240da67ed01f1bf200e403c86a304aa47fc7aa808700ce1eec67e801d23a204a267ec06704aa021c80f8df9007201e435187bb08c244ec8ff8f5519fa06fc2aa91d1025200c41fd902f08ca40d28e8d03708e2484267ecdf9007201e435587250d4a1b2480f82cb23f244c40678ef102a603ec1588cfd1f912c8610680091f421c1c8dc8b20a38f0bbc174863ea37b0e2c3894b21a03e37e48de8d37164133f615782cb0606479467e51bd810e019c01b805500ae016403c8ef11f9240a435280d302d60ac436486f90d2603fc1d2c3a5032d46e6383820d203e3e841ad8e95219600dc02780511de23f240698153044e0ac4687c09b01f61b2c359420d801205bc1068223018a46ea106c707041a3a0c7d591b91a1e43d476b813506b6372a8dcc20d1d06343c87a820d1d0600241ad8dcb23b23e3c02b816f04aa3b5c90786a322fe480c10551a381b647e408382cb055e45ae8e88702a24b08948925151852a0caa82cc44501393b761e485e508b500267cb80091fd53aee8e3807c9d0f0e341e24ddb80660f1a674c6410cfd279e26981228f17030413c90588dab1eec3c545418e9618a2124c5db0a32149c0d9420d841a376c0048017049203240b7806704a60224373854106e63a8c0998e732262036c16581290e06138475d912723723aca2a0c16f0dce33a406491d91d0e016c1b991cf2262036c17782e9059604a438191270d5601e401f8ead208e1374264863f0a820f22124c017041a376c004816f0dce396c12482cb0e06449c355920f0daa04bc1728e72849300240b78ddb002e1b9c106824906e61b52373c0c904a6022437346d59cb604d47514249802e00241b980c900e605bc129808906de1b54124821f0446396c8e78ea3241e47e4351801d01ca468c89d82c5037233f40ff83030a8a14fc2ed89e69a9f058489391b699fb))) (q (q (ReplayFast.packedGroup 6 0xac405a902906b63a540a98445013a1acc36586fb0d2a0e94080407f802e00240b882ef00fe030c1bd81411d063eac1eb81351dad05061bd814107ae3a8c36783de80ff01fc11e91731b9508f6388807f9eba05c412d8009047a372c76b8fab03ca01fa11ec00906ea00240b88f5d04b60b540f2823d001205c47ae904f05a91c460b8800906f60dd48b982d48e1f1c3c233847121411c3e8558465214515f62bb857d0c7d156e2ad86c085df0bbc0b8801700121c3c3888ed704b6019c044837506f63ecc7d58133059e3cc438180db224e04a47df914d09c246442388fb88e2304d41bd8faa8e1f00241778171002e050412d816f00ce02241ba837b2346417c0998f6d01b644c409482cb09c242243818d4f210105061ba837b04b61c3c0a0837b0e1e05bc12d8327041e1c443a9815f06f20d5c19f82cb23e647e400e89c88e1f417c09a8f0e8d9f096c0b7901a8d8f198434142ef801205c412d816f05de45cc3638dca85ab096c16a46c786ea468c70d42ef801205c40b7806705de1b1c6e58e3706ea0584233813d1c351b1e004817106f6096c0f286c71dae3eac03fcf8f008e01fc3c5821f0d3a3a0a363c00902e20dec0f2835b06ea096c11e42ef84b638d479081e51fca07bc839878b1d720bbc1ba908687a30e641cb863e82e305c46f48d43001205c46f4801707a23b9c7ae8ff902663d2c06d812909c2403c363840520291b1e00b81711bd23d747fc81331e9600241e88ee701b6405c09484e1201e11c47cb8161099a018c74d808904ba04f436280150a831db41f143d1826a0dec7fc420d8112097489a4171a33600240f28fc502da3e5c1ad8e8d07a23a6a09ec08904ba0c9c8c04017827a05c400b8df9019640d20b9c5410655005e8b9800906ea05c47d0820d1d2a3bc409e80ab002e0024812815306f6407c1678172841b413c004417383ca3f240b5820d037244ec3634171827a05c406581731f791a8616c90548ab71ed428443df86ea3aa20b9c00906ea04f40b880cb0156005c0b9800886170de433f417382de421c193820f0e1e45f438182cf06f641ca0b8c13d02e2372c1ad8e83018e3ef20b8c00906ea05c40048017027a02ac0778fa706f60b520b8c01702de002409e80ab02e205cc18583df03ca08f60a08f0f1d52417c3c58fd6828305bc193823d02810f7e0b787551e1e46dc38790f304150c2e00b816f001204f4055817103de05ce70d90bb1b4905c61bd82d503ca0dec16a920b02e205cc827903f1d510b560b78e1b2036384211ec2cf216505ce0b78fcf02e6473c023869d043e082c03f870f20be40147b241739c3636f416c919682e33e9c6d2413d80120dd4350813d1f42005c004902504c20b5480f82cf0dfa3f240b881e7207105c6812901f059e05c477881731d2a00e403c86a90e7a19b4185417384c20b3c37e8fc9047a446a0b8c261059e1bf48ff8f5502be021c033827b01a600ec03c86a30d4a1b8489d87bb22de1b240dc81bf08c205cc0b885590ab640ec13683df1d2a054c0a2809b01fa1254114871d0c510f7e03682db811a030216ac13d002e1a840048fa1204a1b3c74a803900f21a94364916f02be019c04382610d461eec89d91d31eaa078c0f88fc9207205ac37e81bb05960b5416d855d07be40bc77880db09c204aa367d0250d9e3e8237ec16b236244ac0dc46cf811a09840af91d31eaa01b4043806703c607c47e4903902d646c4351913b0f7606ec2308559207609b406046a1827a005c0048df91f4207bc67e8e95203e07940f98fc9207246e4021816b010e019c06982b102a6083436386cf0d9a1a3c37e86b506fe065c04e852b0a6210f48148053078d128623d83f4892f0a6c161420d81a6083209ec00906ea04f2145c02923f104f61458017001204f47d984970d421c4c25086a28e273bf474146a1851604f40048017092e3ecc741803904b605bc756807904161a8c112913b1f1e1c0c16781e31f55128612d816f227645fc3818355041d125e7d9825b02de0dec7d582cf0e061c0489391650d56082c03c821f0076446c76b43dd8cbe1a1a1d1c0390816111403d838ba34202720a0cf411d4504f6145801704b605bc044806700120f7408984a102be1a84754803900f21a8c352913b22fe45bc364870322c6083c10582cb0ca60ca409e8141044a44c404e868f1fae3c3c21e837f0a2a03f425b849707461c4c83e838b00be0f2c2ae854721151a860af825b02de0224033827b012a449488d8f0f01a600ec03c86a30d4a44ec8bf868f0d921c0c8b1820f041614543298329027a03f424b86990c521c5435082df041a08ba250c009002e0a2c1ee825b02de022403384a11d5a083c19383291d5200e403c86a30d4a44ec3dd916f0d921c0c8b182cb0ca60f7c8988f0e87bf1b841ef4ead84b60224033870f22ca45ec8be91a500f246cc8b18461007e00e41ec85551d5a430475944a18012005c14584a107ba096c8928fda9fbf17842ed4fdb811a01b412d808900ce446c787803b00f21a8c3dd8461018209b484684752111128612d816f0112019c193820f0e1e459454d917b22fa46948d880792366458c230803f07b215547ed90c11fbd0f7e06981530d1e051404e80fd0a2a0f7c25083a3237940fe0b791fb059e0b2c75191311e830f4478243dd84b605bc1ee8f6d064e) (ReplayFast.packedGroup 6 0x244047887d027e3a3c4638e4f044e2302463c84306aa212407988c6918323047778ed905b20744770487d9cf63c9c7cd8f9f05b2089c7c981d11f1121960468091011e21a4432829910fa3b4c1988e7b1f361d14113872b23093b4e10f80930036024401582051cfa221420c8101036521f6412809301220f7443d811b10fa0814193888502023b4a43ec0930122023c7aa84fd1eae13cc43e4ed390ca087c046801b012200ac0d9887f031e3a147e34e77831e39da767c08d011e392411182251da6078c7674e819cca39e416c8e809d1f02340488e8f02a63baa73ec08d011e08941108e7c9d0b3a141118fcaa373144429a51b78d1a22228d7c68d133d468e20d85bc9d8b144410285be86ab024c04783549183468c1b98ec4908746bc460882f01f2210a460c0f501e623028d7c82510ca03dc43a51a39d820c9c75f510b8caa442a04bc91f012e22348d0c13f233f265c8cdc093011e13f28cbc72f0f363eca882c655023603d426a910509793e2e07b91009da30ad440ec7310f39025e04b888c88330234048808f1cee3e241118f8a86ab129427f4353840a3e7a04bc09706a60234014801b0122023c18c885f020e237c0798e491d9e08947684353811a00a400d8091011e078c18c885f020e237c0798e491da6088c768409792060a64458919b06a60d54458808d0122465c42f88b1069a2074049808d010600a400d8091011e078c0d1824b020e237c2f185e901e626ec4b48e491dae3b4c04b8419223d466e17f808d01220cb43a2872b051e09140c491850632237a8cbc28f048946061a6808d01220a3c1255175840a0cc42df916d8fba1d1a8b4c7c30a6533f62358cfca29b144c3f1513d8c8e26ba89ac64f05320c0c15a848305bd44be3468918a24b016405250f3830a061c31f50dd8112094c8c850bb80ce05ac34750b381aa1d9a855c1110875428e045846d0f754236130816722b9064e0b58192846708cc052508b8672052a844c44f0cfd421e23d83f8a103099c118907d82f2085281ed03d06ea4172822c37b06e6411282fc5a30b3e30e282ac5990b3a165461949538a2214da490d04f12420eac4a9504f875a0e9c497503f888210fc72b503b8a1e144c5dc50398bba1784219503788f61a0a00bc5b9002d40d601c902f88820272814c4f3083940962c081cca03f45a4359501ba342026a80bc5b90be940560488271018140162f085d69fd71a4c352476780ca1d9a7f2c05f00693f6e332863e9faf094c13f90cf23393f3e2a885e50bce0292105c25302da08841054fc988e6155c1f24fc581c604aa7c7c4771f1d3efe19c86ba9c6f02642268e3702b13ef627383c49f730d84151833a9f6b143c29a4fb3892612f27d3c7c90f793e86287916c822312ac27d410b822200740854f9784e608d27c7c39507e90f3629987c10fb50f0e1e1802107993dbe1c783c49edb18cc2a64f4b8e620aca7a0c63b0aa13cc6216823c9de30a741a04ead8f2a1efc299862309753aa625284ca9d3b199c2724e95869606ac16449af869619fa4d4c34b058926961dd8550931f443c8c74989842643724bac7970e89256628c85d4926f10b427c49158a3a00d23c6c75d0f19233628e851b0069206625284f885b70b6c75689a885b726a416d87ab0fba1e1c04580850bda23344d289151032256248ac9a905b61ebc3a585e1010e022448a8ef10cfd24563208e9c919b022c04485c091070d2433f42db9352022c04280891312263c7a08959110613f427c862f0c6a18e434386830bda0b6c4d285c10fbe1e2440cc449090a24da16dc2791032022c04280890bfe23342e382db1d2923362ed867f066601fa441c9a91e6225d404380851e963aa434386830b8a1a344d786410cfe24541a58749119a220c37a8f6581f205627aec71d04593d2e4d48ead08f23d2a7a0c9a91d5a3d0427c842d084e26a47a5c60704f23aa43434f418c6a1a0c2f688190106021c045808501123d044d285c10fc21bdc0ab88829e8318d4343868304f217fc0604f3193523aa425284fb09f21914343868304f211e430385cd0c7e0cde19b8f2b81d2052a4c4c08701163a0c27b89750936139c4c44f0f8426175a48ac08701120d44197836512293bf6109833a9de30d141a58915119a3b9e14a83309d73022c0448e9a9d670a3c1be4ead8d063aa632b8e9d8d1a26ba74dc5110b853a3618f86769d07125427b4e378f0e1bca70dc0670ed6456c893915d001a06ea6fcd1e10acd372e02c80a29a9f372c0ae8d4e9b97372c79581651f69372e0b1815f02ce3cd26a7c16102be3dba6a1d16f0ec934de06580c301923a7267ec385080e27261f2878ba3ce01f23aac6d10d5d1c4e01f80c9081a01f2388c51f0ba91b3e02680a287bf038c8fc43a581c6052a177c65f0d090ba6074829d02950b560b182d9023908f625584f882e303740a54141818e0114222809e8203177c904407f8296053c07584f8802f08840b691748013002400b807f1fd604046fc8fa1010e0dec80f8133026a3d5477880db226204a4266866709c2137481b902f02c211c41eb8e950072485406180671a6e01f435187630f760f9c1f182610aba0dfc1c09025207240a4174805d099218fc29e83c8820340d408080c706b63a52080c1e51f9205ac0338fa1206a07bc80f91b903ca3f2404380d3008e)) (q (ReplayFast.packedGroup 6 0x20748c742fd85460bf27a5c84f106e0f6c4224f418bce06bc7a082c29e6b01bc036829b05f13cce038806f0a2e162a793c06f00da0d9c179476581ee3eca2d4c16b0eca1dac37c91270fa6065c0de83030b513be63548769080a0f8c002807a9ddf095470d4eeb84aa200a770c13323f91a4634881ba9dbb087410b82a31db30d2419e4ed382d63b3e13181ba9d971224763d1ed0f1d3b060be83f49d7f1144747c38f08653a16069815302893a06279814686bf059c132835e9cfb01940b29190873b0e7431f4e7982c6048a686c42704791f962b0808b0b7205bc40181bb0fca1c2413e87570be52a6623c85cd073a10d2533c7dd0f5528963eb872691ff192c326864f0d1a23fc4868baa938f0d147dc48ff87ba1ac413c890d178223fc47d8603018114b639387310d322024296866e9323264451289c701ee2a62512c0f301f228924c8c9e314ce03d45a2498380520302376c6ed02ad25b61a2867e92bb197434142b78756130c3cc879d0f861cc429b8625056d25461d5894f8a2214ca310c61f0c424402486c66106ce1a1a485c4ab09f23e3c27248e587563ab2470c623097214da455c51902023e5c2ea489f885a117244dc5970a1e14cc442c44710ff1e243e2487b8a9a152c02f8f6e879b14441e685bc90eb17bc28985bc90db03bc16448619fd23fe42dc90009057144429a85d99e961f1a20cc08d01220a3c145c1a304890926124828b225e247a1aad0231d4e088c821428b8492238414580930052006c04784e910da2434275890b021220d424980f50236441475f8ecb09e613f44874249851609241aa84e90832227c43080930052006c04784eb0212226c415849301ea046c8828ebf1d9613cc27e88a08833025c274828b083221ec2ec8885040a00a400d809109d6042441290cb02363b047a981351b651766274887b012600b4014801b0122040443f84eb10ea0424412887121960f2408d83ab1d8e36e409a8f608833025c20c84e905162544277813f011e02344558099012213ac2ec88e512ca25744a7883d040a046c793496581260234016801b1dba1162472c01b2196024c0168091011e16dc0808e6500120f244a7883d023623924a8c4e9136a2594102899109d63994145808d0052006c084919b130625b44a88849013203d408d8e469323024c04784fd132126d61a889698cae1a1a4b2c4e905320cac3a287972336260c275896d10920db607a8fb286ab09241aa8097051622c44468965233e22c44e1888d053202dc048802b011e04fc4b489bb040a3e7479382d305a23e4c7cf81cd06da3e8c2b881db1f4a18447cd436d8122023c1028d0d0c2e18247cd917506da144433f85e5134525a6458809300360244015808f0202178473289a30bb6191428f867f128e26c42da834b0b2e237c0d9818f1f21259614580b701260234048802b011e25a404c8965040a26ec8cd8997027e22ac0e689af8a3e17ec2ee4965811a024404791a11cf523be1a8868491d70d2c16148e5811a023c4498951124a13cc6d68f3308163cb2449c8931cea10fc73748938882110c7bb4419816e00ac0e6841910d3196433b45d99f5e3cd41698f98883302dc01585b1039909261aa8903012e0a2c20c84eb11d621a409f8641112600a400d808f049220cc08490cb01ea365c0998ebe8833466c477435586aa1a3447f42498126023400d8091011e3e7473f82050132089447c88e51f1a17844d7824886ab025c20c85d9236e0d5432289651d0219fa4b2c68d06aa02340478993027e39f410289b50bc2259404c8e791cfd39f63468091011e39f2740c67d06963a143468e810126023400d8091011e264c46c89b5027e0c0c1248e7f044a3e32740c68d0122023c7404e858d1a024404782051d0323641818f9d027e264a2ecc419236e025c145919b0bb21a34048808f1cca264c4da813f040a39f67ce8e79860a21622ecc68d017202dc049808d005a0244015808f12ca264c04c813f1cf622ac10281cd136a17ec28f90390bb13996049809102020234016801b0bc23a02460c5ed0d1122ae73f8e6505a639e23adc75b11231e6c25d48438f361d6a20cc68d1155025e145831f012e10644608e7d11260c64448882b05320bfc421889b1d0a3e2a421c35511420c64448882b011e218442180f3027e3afc08d84e7113d3a16049808f0922125427f88a09d030f2422e4e7d851e0d3417f808d0122092c12285e30bce0624346899f136a144418c88d9230a1cb43e1853511e7168c4a048c78f861cb2460c31f225e025a45ac1a7048921f614980f30569219614982b4908700a400d8319020d106618f809705161064470864f05fe024c014801b01220c6441a88b50526041c43680f3056a1c9c397879f0f36210c4858355121e139c486811b093613547608ecb09e63b3a421c093097a3ecc24a890d047a243a20cc319043e0bfc1458093011a00a400d80910056023c083837b06e60ddc432887d040a23044638ecf1cfa210c20c864503a206cc9038e81020202644ae48c78052006c083808d027e0c9c4638e5504463be2460c205043e024c046801b012200ac459883311f203cc0808ecf036623cc193818f1d0921f61bb837306f600a400d8107043e0234048802b10fa22cc41980f319e6393c7758099044e23949038ed890fb00a400d8107011a) (ReplayFast.packedGroup 6 0x1bc03582dd9bce08e66f283fd1bd501d6038806f00ea0f54205901104720f54205807501ae01c48358f1b22c60afe15f867e84730f54206840b00ea01c425f855b05ba05bc0b5823903d63f8211cc0bb00e2006401290331fc608e416082170bbe06ca2adc0711e3512fe1ea840b01ae01c48e544538d4601e216ec3d5081a102c03a8071214e19d40f581f107aa102c03a80711fc241441ea840b00da01d40388f7d007e0e2405e80270192095416e855503761c04893916f07b239f423684750e1e42a42e28435087a114c75a8499844e027a1ecc81b0d1a207a16ec0bd017601c40138019004a16d42f285df0bce10d43038217014a4284854903105ba3ad21eac07501ae0e24038806f00da418c7888d571ee640240b2908f0196119c2079093057e19fc1ec81f1209209541ea81b905b20dcc83d43d980e201bc804816b03d63f621eac07100de402412a806122fa449c8ae90dd010a409c755823b22350b762dc86e681b32014908407581ae01c420291cb05ba01dc203840508020e2423880d700de01b47bb900b1e2a426c0b284d30cea036440b81eb03e201d216ec38901ae100420382dd09a611c4422816509d2139c42e883f24221ffc3ca84bf0932125408f83878a0a1ee436d42dd80da3d847bc8675036f2174346885680eb3f74826816b00e90366011801909ce042203ac07507aa3baa06bc02700321c2c06b83c5099203640db8405070d06de035802700320f1426490391b4d036606c8675004e006406b83c509920e24385806d036e0b742028ecd09a62634346898a85bb06dc00c802701ae01ac1e284c90e160e240368d9509a62534035898b090a369a0dbc019004e035c1e284c500e201b432f84e481af3c7438582dd01ae06dc1c3c4071e4906de0358da681af0b740358da701b219d41c4870b05ba035c269816508e201bc0f881b71cba11447748eff1e42022c1c28074836f10f406b816503e20e1c77f40d780da3b3203ac2550192101c030920922ba01d48ad80d707d200440db9178870f030c01c806f1dd201841ec8ede85bb0e24385847101b201b40358405080636546d584d300d63b941c3806d1b2a059421e80610ab61a6c06682dc8d371a6c246455b890e156a772c085011635dc2288da48ab701ac1c3806d1b2a0594030855a9db7139c4c5470b81b20e240388f1d1e3601c40358da3081e3c7c77d867500da3b240b28467019601bc77280610e16482c8ae917d1e1a16d42aa81eb037605ac76d4f0d8a8e3b6c0b581b905b20dcc786470b89de01c40358da3081e3c7c77d867500da3b240b28467019647cc030921522ba1b148be87b90a0a133427684c509f21c2c8f6c37721111c2e038806b1b46103c78f806d1d9201bc7728027003247b4385811b1db605ac0dc521580e20064042808b1cb23c64906c45101453bee03780711dca09540f88efaa41702f403880850116396475f8f189b3f1e7439882ba81b301c403580d90992367c78184051e0d036690580d91e0d482e906806b080a482a284c7b90a114836038920ca42323fc337520d81b23c0a905c0d91b3d1a7e34f84baa413032412a87bb0ece1a8c0008078a40f134c4c585a51319458e6b1840b1aad3f0e0b788029d17096c8b147e7819201c40378fc31d1600f4113901f0fcd474e0b191d2a3ff202c413811911390afe0118019057e041a1ecc25502d6089c405809f07b21acc8be81ba9bbf01bc035825504a6377a6c0c0bb00d6009410f82151ba635f41108d809ba7088c1138dd2a3f717ec34251f3804e0064322864307910e268f9838900d647ec71d83fd1e3a38928fec46500d601848fe8df50112096c3dd86af23fe46d405e806b004e00642f285e70a8a029421a8dd71b0e38841128441013d47fe2ef91b4a3fb02ec035802523fa085c2ef85cb236a022c71051fd8bce08ec8da80851b0d25be71a84431b1925264908949075225ba8fdd1f300d601c471751f3a3e610042058071214947ce8f98388a3eb009c00c83c90bca0f128f9d1f3080a3c7484c51f380e2424478ec4c901b10bf633382fc87130e240388f1ca3db20ec242885687130e242028f22a3cb009c00c8d998b5e0f221c4c06b1b510e1e035806f1b32095416ec1f11b390b5e2b0826322ba456c1f4801307120e1c8bc82dd05ae478633786990ff93bbe1ff8e228b1b3bbc1f441178a2e153206cc0230032042206bc25500c246948c88eeb0d26449c2b1855f01ae03640dc8699022e1ff4337885c8b13163431985889dbf07ac76f51cf8bd2436a8a0c0392281472e83591bd8802419a8cac027003246528dbc00f07d146d62da81f103d615547008dd7234305ac775519f870a1072859c15d2165255e4a683db12ad44ce0c78538a25f204c3b351059f72383a880c07100d6383c2018e16a07301c40358dab0806368a4e4c015000627227e5c07100da01ac6e084031b751d7601f807b07621d743524fc78a1e14ca7dcc4050816418a7d2c0711f4a3ebe202840b1e213e96038806b1f47368c1fe8da0822f045c08a91329f3f350c04e4f9d8cb60c5c33b4e41880a100c7204f9b86363e6632b86769f2f179c33f4f938cae3a3279ac65b06263cd27c8d1cb056517662ec8fb49f1b46d414146d783821b5c0914f8b826a04bc7b34f89803200942f285e903653dbe07b87651eaf)))) (q (q (q (ReplayFast.packedGroup 6 0x469211cc08500de01ac03081eb03e20ccc6f08e091c0a37c425f8165070a08e2199c06b00c2377c6e991fe85af01dc04f8241018e02142018465080a47cc05e806f00d6018401384e709d60ccc6f78e4102ca134c4c682d71c8a47b4219843509de17442828dfd0f6a096c3604333813e47cc8f6802723e600641e382438a861c2a120d1f3004e0254120801923da0f12120c02700320f148fa845a846b0ccc11a423987b2469208cd19d235a437207fc06f00d608e2078c4950d3d035e46183db1195027e03a80f100d601dc036809f1b6e10147c5409f80ea03c403b806b025e355c04f84d31c29027e03580f100ea04bc6648e13013e01dc232806f1bc6385423f81651b0a03fc185896d01ae37fa07fc0ef0cfa47d416484e710ee03cc461409f8032009c0788075025e44042a383c7087a01ac07f8d85018e01dc232811900de378c06880bb004a09042f485e1089e085c70881e71be612fc1c2809f1bfe088c8f8424180d603c403a812f1992006401290db227a06ca07fc06b01e201d40978cc901fd046603580f100ea04bc66480410092011c6c28e0d1baa03fe120824281e301ac078807500da36dc0688e1300ee11941fe8e0d01fe059426981191bfe33240c991f50615064e2738844823301ac0368db700de378c12a80cd225d03fe078806b1c29027e042806f00d6378c05d8061004a1dec8b7869307b2107c0b58df30b6e375410b821f0462027c0628dfe81e303fc0648077080a41040388077080a472c07f80c31d4a35440788455061503fe03a803b00f201dc203840520ea1a940c980ff00ea01dc202806d1ece03448f986c922de00ec01380230032114c1e283c701e212dc2a18ea506be0462229c023087a113c2288ea5013a054c08cc1191f5903fe03a8077080a01b47b380d100de3fec35286c90d4600ec0308027003241cc045838521760f647e89021232a151c25b83c701fe0abc3738f8908b50bee0b284d3023d064e03b8405237904664b6814a80ef01d4036807100ee3d8c08c812f007641ac065845300ee046403a806d00e23d8c09780d120d6032c836816508ce064c1a8903d00e201bc7fb806b00c2009413d82550f7602240428087203a3a847d481f7046e3efa0c9c06d00e23d8c0378ff700c20bcc82e826105b220548a240f18032028a03bc7ef23e601d408c837b00e201b440b81eb01e204bc03b8f7d1eb63cfc1b98f6b032611fc738419380da01c4037812f1e9200ec0308085044e0bec07981931efe1bec233908c88ff006405080a305ab115486d40f1823201d41bd80710fde205c33a803b00da1bf406580790d461b4423f80f11eb6034416a904488ff01c440b81eb06f600ec0378fef00da01c40378f490196204c03080790d460dcc801825702c61eec23f846310761f9c228900e81e3032c42e85910076483c35186a50d561b4437c872503d62584327866f100a1f3c1b98d81227609540b581bb102648042b285150a1e42ec0cb80f110413606038806d1e7e3f5406882d492c30c5441846fd80ea046403887ef102e19d442e859107420dec037901120a2104412a80c90eea20140f5866f1fc2193c37e481786f6205c0978373102e01c403789612026429c829908504aa032c8e9496180e201bc207901120a2420c12a80c923a5205e038806d1efa103c7c047ef823201c417e80750cea03bc1b987ef07ba13b23f7d1f709950bf617e840b081a429a17ed08f081e424a08cc07100d601d4707811905f91b9e00c8487846e02821ecc08902de1a4a17ec07100d601b46dd80d100de01c40358de700da36ec0118e2f06f60dcc0b28e031c3238b412a80cd05b2119c3f791791b92205440b82fd02950d7e020815301f9046603580711c5a01d40368dbb01a201bc6f38e0f199e02f401380190dce046c08c8e2f08ce36041bb867f06be17a42f385e3078e10d470f83d71c560f6421f81f10b6a25847018555090e09543fd435f88ce01bc038806b1bce36541af825504c241121afcda100de01c40358de70176018401286c122ba44fc3a9917d0e0637dc10a82170642172c2e38e2b1c663a041af8dc9067238626d0c0bb00e201ac0128089011637dc71585cb042d3656038806b019a0dec7014d8180d601c4667867509d60f5c405d1f50e170ddc33f46e780d601c42668e0f036e13ac1bb806b00e2333c276867507ae47d433f469b8a96156e31c84ca8a13128c26543d780e201ac1ea8e1f1c5a102471843d58e1e389c1fe8e3c871336341fe8d86857f38041fe8e0681af02140308255018a360488f407580ea035c1c480bb00e201b40358061004a0f546ca86e70a12387c6dd8da3057e059471683d708ce10246c48e31010a0114063844503e2380c12a869b1016184c10f82231c6637dc2e382168a131b9c036806b08e214246d08db902ca0afc3878e2307ae156c7138d87010a031c8fe80431bae15148da450987fe0ff423886e700d60184385881f1c7a059426982bf07ae36340f88e070a12021412a80c50d890f5e1eb911b047643d26cac07501ae355e038806b1c1e38341fe8e12997f01c403786630b1512fe12a84be903f01b40358db910370ff46df470f88063bba385c06b1f4a369a373c06b004600643238645021a32fa2adc06b0046006433a84eb021236aa25fc25b1be10f5603a80d700e2) (ReplayFast.packedGroup 6 0xeb422587850f821e5c26184bb01ee188c4708533031e164c2cf82db1052178c34846bd810e021404489770bc6177c44c8971031e08b438d86f502ae21ca30ec6110d26022c04284eb0c3a177c37385e30f721f8424283a908921e143e086bc8fc31a344a247b98b42167c4a246bd8a72063c35e46e78d1a268230ec68d1371184604580890dce1a4c04580850fbe1e2422484850d1a184430e8945011602143ef87890892121422584eb12620eb4494461d8bce2252308c08b010a022430885c10fc21f7c38e87890c3a08aa308c08501121ee4308822a8f73022c042871b0f12183c22446938d2617944b1868d12ce1c2e2d98f928d271a4c33e8087010a02244aa85e90bc2228c4ce899b0e1608ac13d85630fc21d2c34689a1063e0df41a88365065e2442385c08b01121c543eb86e78b8221d42f6895d05b51a4e04280890d261b9c4b185e1136622a437eceb9031e3d743f046e78bd2258a349c6930dfa1b9c2f489228dfb1a4c0428089031e08b438a87d71d72248c2f0893a8dcf1a4c44a46bd8d1a22ba34fc2a305e91a4e349869f0bc6178444b469f8d261684346869f0bd2256c4b38eb90fb61f044a884eb12951a7e45288af1d721f6c3e0895109d62262349c5a1010a02240c7822d0e2e1c543e087d70a723ae41d5868d0d2617844dc84eb12ed1a4e4a584eb12cd1a462c689b88a47235c45c8523117a17942f088c911a2168475c87db0f82254445f868d09d62372291c8b911ae148c46483a90d21148e04580851172235c24284490f021f5c2ef852311a11a46045848511360b6c346858d11b919ce2d88f988c3b186c224452391ae148c2b1c08b011218442e0452391ae022c044852311a2187416d85630b8217b44ae45638fc21c743ed87c10ac6148c4688085011208ac44785e70bd2232445e85110ce518762b1852311a2022c04280890bde21d43f087d90e3a1fac30e822b111e17a445e84851171158e29188d1010a02242b188c90bce179444788bd0456022c04280890e2a1c6c3eb87890b82182c22445638b22164c2cf82db0ac62372291c0850112178c447822b0a461c5c3e085e1117a177c464858d05b6143c2c986738a660ea445c458d8b62158e32c8e8c8a471a3446e45158c76162a25fc5190bbe153223fc29d068e0cf222ac47904e61744303445393921a42227c5a10b361694656442b880a0bf21ecca190b32284a1ebc341046243aa1eacb2b182203e454543d398fa0eb462f43898b2616842cf8c3a866730d482a8c2e832700e40c942d782d609840dc42bf894a13ea13ec5230069090e2b784a0836f05fc35e41938186406c03c4139826a01e207fc04b081214c41d840f1869e3d0204fc5e10a4a10ac2ea407782ee073203ac059014101862b08ece808f01b40358061013e01dc013801901e203fc6df84031f9619d40f88db5008e47d42a184e7078e11542f481eb1af236bc11388ad104e04e444e404780c201dc07891f321b6018407f807701e201b40358dbf0806027c7e5867500ea07c46da806f1b6207ac6d7816b008e03340138019032635e411388ad104e04e444e8fbd09ce10f41e484990a561acc37d81948327006405041398c9a19bc40386df027103fe03b806101e201b404f8075007610142038f870cea01b40378f4d23e6009c00c81eb1e8605ac0f88f5f019209543858543078e16d421e84550aaa39d40dd9193093103c6036881f080210147bb406180ee018407f8401080a42640b2807501fe04bc03b84070802034423884d305f621140c986db09d220fc3dc885d0a0a03c40db424187fa38ea07fc07500ee027c03080ef01fe0dcc1ee40ff848202f4035802709da191426584a504860ff42328e2502ca134c13e870b01fe17841c2843b1c4109f61fe80bd00d6009c00c894d0866388422080a30711090e05e806b004e008c71d8e2302ca11c42698381130203fc2198e3509e605346e640ff81fe0f5c035870b03e217942f4898b057e16d444e855504fa1632120c06b0cea0f520dbc66f0c9e0f741b3883080c3090404f81b700c201dc03a81eb04864794097881300760344037819307a6134c80c8fe721761a8c90781f120b5090e04f81b7048219d42c88061074201dc0358027003210543ba88051c76134c12184e71b31090e908898c8483090403083a1036e164403a812f082a1dd4402806f013e01ac6f5867500ee38ec269824309ce261c4c685630cdd090e04f91f31015090604f91f300ee3d2c2668193101508e624a84ba836f018404f807700ea06dc097824109d608e403584e7240e38ea120c02700320f2412085171e6632fc33984ec848301bc0358239048215746f5424192e603d4440423980d638f20dbc1b709d6027c0db867300ee009c00c83c91e6613a47a5406180c201dc201840523e6027c0358239048211fc6c8424188ca47cc037806b0cea07ac3858455089e150c0f885b51afe363c6be8d831b1615540b2816b019a09540458802847301dc201840523e601ac23f8d91004e00641e3809f23e6090a030c07700ea034404f804104820b5c2738027003201841e382390b5e255c2428edb07b6269a11cc403080a01ac71c8e410882134c4a64061818e0254042840308ca101405d806f00d60184012843d08b617a42f08217047237bc71c8dfd1c820e1412d83d902ca)) (q (ReplayFast.packedGroup 6 0x42ce24a849317490e6e1cd8432a15304a417c452184ba0c9c290505189a642ca408c81105e54136703904d08024142852c7d70b7d428617c909981ce18fa847c667114542362a6863b0585421614f82a10069187e15282a7006912ee30f84baa1071214856507b81be038431f506d8bc619fa32cc5ad0cb2162a09ec16f0279418e24d84f69eef0d8c0604db99eee36e42028f72a0bf16542cf8b6a9eff0cec34282030bda3dfa82dc68d16dd41661138192a0ab2bfc0c78b6ca0a70e341fb504596e6168459950418a2216f27d6c4791f5940f60ff86ff03f140e62cb8cb8a067011c4a15031892a124c643502ba01e0b0a80dc3ad2035409e1a883dc913317bc44c5025960a063c5b94fd19fa208e2810c1d505f13ed6288818f05263ed280ed1290fd5406e1d58c0aa0270eb480950199ec219d47bc50138756300a533ca67216927ce4f98b0f060a278a4a9c9530565148606991aa84fb198c31f852104f914b6327852ca01f066c0d480349fdf06a4163493b92763dfa08cc253023114b614983030d321d6c29687fd056614c43374f9185260c0c7c84fe7903a13027f1c3ad075630227edc29306021d92241c48305693f567ea87c492a7231c4a94fd58f3608e27e8c8d112a50ade07b82b69f9712547dec5a11b553ed634c87bd23713eb604991c29f4b0a4c18080f705693e4e14986550fc53e2e34a846f0efa10723bbc7770f89210e32a88429f1306241614f7f8a2216fa7afc18f10551b7639486dc9ebb01c48e644b5806612d2223c41b088d32fe0c78cbe9e971f143bb84149e87234429c4f41875a36ba79fc273042d3cce242844690ef03dc43b4f2581ee25da78ec4930eb53c462f689a69e1b039c0954eff8356153a77dc4ad0c7d3be63cb82389ddf144c1d3875a9dd718dc33b476581ee1d92708c3651c213ba61d390ee9dcb17b43414edf8a2e153a722ce4509ed3b6e3ff866e9da3391485a4ecf8f0e1e62765c49521693aae00f803307893a8632185171fb53a7628e819d0aa13a5602388369d03011c45b4e7585520cea738c479134d391609d89549c83144c2f785be9c77193c3268b0c9c7316942cd8b6c965b1694596433d867a0cfc04882a88557023c048833e85530aa415580349c230cfc19e80911c2125564aa8e0e9c33197c7074e118c6e384270ac267042d38461b29103067e09cc3424e0f86ca1a1a704c9431202217418080469253124431389290995381628e85171d8137fe23d83f29b1f0e3c21c4caf995e167c2d28c30995f32bc2d18c3c90770d1441d8d8e9bef426485284011c7537ce07988809be302646ea4deb8c4a0ae26f3c341067a09c410b49f386060c1c4f94de18c760cea6efc29306020aca3e6c72b0f820ae43e685369bab0a4c079830121f605626e9c51d033a15326dbc11b1ec51f361d080ef0995159e16787db0f9a159a6d7c891129d36ae1d58951112322443e24da38b223e62603c3ad0756301a6d0c0f70979367e02f83c89b330eb47564d95805e085a6c7c3650d2136163e9876a9b0303e44ac895292af255c3e24d7d8cb60c5c17a49158526194c34c43bf8aa615341df89149aaf011c4934cbf85260aca617c8c705752586332896093931bd40aa47659da21d924d9c59712a1269e32b86828897112c43f85369337231c4a7498b80ae02924c3c29306060aca1cec39b073926062c88e8c92ef0ad44ab872e92e70264225497188f203024b1c63509f525663e287c70e621e6c4ac82b892c307242c5495b834e091a4acc6270981255e3cd84c292ab18dc35346918d221a1a4a6c65f0c7d248e1a689229297167c2d18b30928b167c2d08c3e927f0d34674493b8fb61f044a747ad8f5a0cc2498c031004204320a8c02f02a124a607782b492470a3c1274911895a00d2470c4c111a31e6c3e248cb8cba163a464c1890aa122f63ff87290f2a0ad445cc627097920ee1b2883a91570a3c0d3824e914b1f6c39582ba914712bc31f489d895e049474e46d5819a1b5244dcee7221e461244cc3db0ac9225e3f187db0b85225607c8fb2911f0eac87748818606219243bcd9f0985214e2d08950909b05fc137821c90771a24343865d08a920a640086f0904f164c2ec482181963b2a3f2c2530fc908360af820c827b057c09e481f81963be240bc0cd24011a86033908c8933058c3504139807604e21afc0d306bd010e02184988e1f101c38748158cfa22aa409c1611d01202e2ca905e900f031c82c480584d603021d1c0c70745082612e82088fdb00e43f647ef81c647523f5c5931f691b9e13b90248d7b0c6474a46a7868a43a2349c5df12b108d613882348c2309bc3534523a06240ac2008dfa82af055c30885df133a148c3498085011602242f188a9031e08b435e871a85b7015c0d941578a4618444d98693087a1b9c45485eb05b61bcc4438087010a055a3f3c437086a12941c784ca8fc3158422946e793661b9c34947b9810e022477342db8116021404487190f0e1f74116844b0b8606241d0850d0a26153c2d782da8dcf022c04285e7133a3ae43ef86bd8f12112c1d4893e8d2318dc19d46118c22148a30ec18f0459184630886930c3a1af434886e70bbe24ec0458085090a0e9c22487850f2e130c07b88528dcf022c0428931090a0e9c22487850f2e130c07b884c8d231844349808b010a) (ReplayFast.packedGroup 6 0x45604c844c81ab0d341a282488107142c6d188df1206018c049808d010600a400d885f23f20c04446810701e624e41b981151d863c0c7298f0501aa1e2a08ac06301260234041808f1e523eac73f8fa9022a1e2e08d8385018600e4203878b1fd522d624d891485fb164420382fc8a17142c45a89618b223e744d889c30b36251a285c8b50a16164428b896092270d9448948b5916a1ece3d98938916b22d428589991b8b0d9412448b58a1602340488913116a09224ccc08d012222d249cc09725ad142e3fb850a8f670d9414782488a2b18dc28a47b19c9614c472b450b8a164a043d88e2b0b223e723d8c5911f3a26c2285d2811332142c2ae89388a1702dc01581cd0052142c8fc8db08a1702dc01581cd1bda023c6e2815d012637a41c2846b005a006c26984f30a161ecc3d8915b0ef60f8c20e83ff087a0f1c6f252d989920f2296bc913247e0922489c091011e244a940c091011e164432e9281012e246491f8913049124660e4858b0c760bd204bc091011e0c5404b8913868a0cfa482c913123216844824ef18122023c1a38ef0a503164496b8f9925014b5e940831706ca025a940c9a3138616844a34dc98cba147c9404999a5ae16340478dc90126266296bc93925ae24cc2c98940a5af165c2cd899e9c57268c2c989c2933313f471589969273266449c85a113550efe2f283bea5ab3e3c22d52d3806600c415652d18bca152a967c49b08363e4c3ed85bc8ab70eec2ad89a4a59b109c27c52cb8122024c08052c984260d24051824c833f14740cf89a4a0bf335c82f8d6ea5874b0c5a64d67880a102c6b34d1b880a346a963c47b20ad4ace320864509d9359e9598d66a0bf10146b34b61a0be2d842cc8b64a58b03440b2811ea5870eb459f52c1819603246a252bf82d606f295ec44d10fe14e295dc62505654ae6066827ea56f143c894d1290a654ad634689e8a567357402f929c9a93098c12a8d48a56305ac957c25503754ab660b868d18314aae23290c704314aa622883caa54f143c48a52a581f22cfa7cfc0c7043211047cf52a382a602728fec0cb23f94a8607c8a92a53f014c8ac529d8c8619148ac529b8b42286294cc31505e94a5e4f5818f148d4a5654f80f714d94a4e8fc802f03994a4614a928f840a0cc2946cfff1ed20b64830528b86ca25a2944c5fb0bad4a1e28083a509c93ace1a683671d654a161b2837ca50743cc10b48ef8bda23ba940c5fb0b09376e00f8ddaa4ff069c2f3854c8c3f187c01a527d8bf6269a93dc65d0bf6161a44cc59b113149e6031806500d236ea924c0c90c32492293bd157236149d6322867e809b013405252738bca154a857c55d04c242ba3f0c4730fc149c6139821ca4df0ea4299526d8c4e135a935c9a31162063c46f5269805e1aea933c02d078d499606a811ea4c743cc10a5261867201fa715ce2f09e638aa92fc4ef02994976111825304fd496e01c807a9daf106c76b52598132276292bc4051d9149560a5924f803a493a929c2990659494618189e89cf702240438e7a9faf05b41108fd6a49f00c41e3524d806600c41569046a49729dc3468a78a23f02241298221223d49261298286a0bb15540b581baa007400c7fb82d920b9400e16982d120051d863b086b8a48f038c094439588ee0e541fd47d58ab23b4c38487d50b4d16a62ae85a907c9491670d83e52487003c920c015100548662ef9218a45b145c91645f988ea17e291fc34d1d6548f61ad81f6a477036c095523981f22192571cda315c62b927c6c0c91f1a01f291bc29306061d92571c68d15c548d6231848a9edb017c0d94da3863e368a775c31d03563bac161867d1ed948ce1a382c6a46303d4261522f8bc233a27b6cf6d0ced125e1a58496a45b16bc2a6522b8b1a0c7c2d98f9d010207e2914c30f2225125e1878496a44f0334233911ea44b15842ac906ea3d303348f451c180c64702911c5752181488621f80fea43f024413780c0843311ac1c283e2830f086410a81870ba948761b7867e93cf05944f352198a32175a3b8c7950ee1485e1a88686a42b032403e520ba1f2055284dc4012135482614a86989fd73fac03e44838526120c1704efd86923bf232cc51700e201bc32c4f0f8bc63c3a903c27321e63b72455c34d1155207e232881ea403096440b49a58bca2692021c0c50085227e2f0889ea1eb0d1c87a480f81b604a2103c207101d47fe16782d68fe7095c8c887250fe51e2e001801508d6101c3c583e2a3fb102c01f807aa3eb195c341827912d147ce1a781a30585181632e86050d09479607c918e97630d3c33f4b7d80ba0f1247cc2a1058923de47c88f70d0d29d688b90f9231d23de47b88f98cae2f1c3468bc491ef29d41b28b7d11ee23e48f689f50d062f1423c807f09fa2ec43d291e5173d1e9624a80f5097a1e9488b51f18d0e47b61b480c0a3cb13ac3468bc688bb0234049845ca3a7023c04984fea39b3e3c22b51cb824a0be230fc61f211d470e31a863701d946d628d83b90a9515fe2bf863ea357125426051a58cca162a8cec05d02193bee3338efa8453081411451959fa63a9c1129022944b28942df51938e62202433751458772129c26548a38cc6228a0a8c151042943a604990e8a25f099c10a5101840a0caa403c045100d43ee0bc821aa1eb0a7416250e9871e00d285dc0d1023d))) (q (q (ReplayFast.packedGroup 6 0x395c72581210ea23e12090d14b22fa1d7c00582d7099a393409381e11cb6397473083832441002e038816300ca048473c8133001600040088d77016a1bfc7258fc30ea2481437d917d05ae39340f081d91cc239443d88257032a0884727921f08c246447e4c0cd1cb93f0e0998d7702c63e1472881d91c9a09841ae4f8584ae0d723fbc47b00d6024413980c08ea748141ae470583da392c0fa8e5323fe45f439187050ea607cc72882cf04c2258473187f71c9e264e139809100d639743c680c08fef07b4725822104fe02a41ae450580d6141472c89611cc609e43fb80c08a0b01ac80a8e4f03da392c0f98e5104b605ac0fa81b5132606e43809165041616dc38287b51f0a398c2dc8e5b1f86049c87284ef099a13847238e5f02ca1412702cded08ee01ac7c28e631c0a098c0f68e4b02d606d472d8e5d019a184c05a903f03ea264c0dc87090f2243327c2c279048611ec01680c093270b2c7268e5305a63e1472341c19cc6184c23480cd0aaa094405f84cd1f92391c0328163038239341378e4f132643720e0c16300ca0b6436b915d22f245f400881c08daf002c00686d69f930fbc87346d58c261b527e1ce631f7f11d472f4fab9c8e3ea61758e549f23039484c4f3b82da096c0dd4f21a25601f2782d1f91c8d389e26684d31c4d39fe0b281611cfd227613a8cdb005e03a444e863f211e198c0e6489d806200bc13a8579039a128444e4f018266048277bc4071cc13bb630982829daf0dc47294ed58b6e0872763c40707ca479c8d94ec1811209748ae4ebba08e3f923c6c16b04aa033423c8e5f1cb6022c23280691b461e343b5915b224e45740dc816502c20b2c73fce4707be392243bcda300d23944066803d00fa1a8c3b1913b10ee393412a816b0fc206e473182cb08f2397c72d90a3043205940b084cd1c8e3f1472448779b463944066803d00fa1ab43c886a30ec6118473f8555132e398c23c8e5f1cb6022c10c84cd09a6391c949924705d6392472a815f10ed39fe23080cd2392396c23c8e631cd7184c2474e67807a2b8a715c03d19f9389e0958e4692c339744b08e0583e639423c6c78d043137b60f08e4c9b0b134c72f478d899a397c2698e4723b204a22d4c3811b4611940398d85009614c472880cd0c3216a42ae8e4d04ee37b423c8e5b10aa1e349104ded80d60302571c0cb00f916a657183e4809702d472b83811b4611940f28e4b0f62012c0f78e530b5237a60ec8e4c9b0b02d472b83811cc626643058e5103ca36126e2c0cd0c32123a6d1c40507fa35dc4bdc0b51cad25864b0897a9b0b155c72b87b107fe3f24571cd850b4d271e0448fc29387005403049b1933239843f089ab83da35da3f0c0cd04c610143f045f384aa019c401919123420a140b4816f0f6e392c10f8e4f0be608d47df86bb0b6e0cd46f3499f8116118c8a4497b92f635da4ccd2010aae096430984650e3e1de42fb49979ca209643098465019a10144bd8e61132e1dac35591d71f91265e2ab89938f6e17da4bdc259019a10143f08e4d0c260754725803d1d75258612c8613019a07840f68e4d1c961584769917d2389247e8fc891981c6245e724891382c2397a487c0611cb1241e3058e5c920b263c86f48f38586444c02d81089177137c26d863e916301dc10048ab915608941108e6a9157399c1118f3a914f138c31f48a1a07e3c52444c8891e42110c72e4889888a10fc72d487784ae4702438c0cb1d8e2152434c055021d216602c86430c8a0e3c9544855887e48d2424d1bf00f520f68cc848a9073016494e483584be405a419c01307c512660978498905f44f40854825880a0ff4713478b8a26468a2bbc13f22e9142e3278f9088bb43fc15c431d839207fa04bc5e5012d045e24a80f50979025e1dd845c80e701cc2c88097063a15dc2858859060e1e2c2f289410b3a26ac28b811725a206241d083bb10ee25ea3c5c50b00e623cc4cf45778aee01ca18ec09700e60c742bbc8d90b4a22ea18ec097233601cc04980290036024404781070aee4b2c417878b063a0c1c4e38825106a212441e8855027e3b5a417c073105e169441c80f310e120be42c80f311111e2e00d8029012e041c8cd92cb0126024404780831daa3bb4782878b06ea0de419f8f01064e243c483841b122d1e2e0468e5301263c140488eed25963bdc4cc8223114e228420d8ae28aef006c0148097020e466c039808f0a1621644c98889060e03cc0418ed5027e244c482450b8d1a01ca1a9c5e711550c7618e882f060620ca18ec307060a22ca04bc41905360d2c20c8497061e025c0148375039e204204bc36706f9020e1b9809680e701cc05c802d010613a41f940839386020c28588b0810701cc0418351017200b41ee83f281072234048831d138e247c041808f0d8e466c1b385fb132e26ec09f83528a17020c03980b9005a16444a383f30b421ac44d1857724fd0c764e18073005a00a400d8591128e16844d18e0524fe371449c408380e600b400d802b00523b02039c07312c21064041407381061644039831d10d101ce2c8850b00e6020c3c584199de21064124478b9de2247c188829b039247cc2c491a503fe07f445885ed0a1a147c13d8189137608a410290a50e29020e2c88083062a1e2c332836712311e2e6d189b1010602e405b89c30b26268c96586070d8d) (ReplayFast.packedGroup 6 0x392405682eb1caa057c07280e719b60bc431f82cb010e02ac12d8e631cba11948c8920502be02ac017870d06ae393c19085cf24e1096e034815f010e02ac2399191240a057c055835c802311cc0088d77132e10140ed86970aae3982118c0ad05d603940738cdb05e218fc09280310af6065434540ad81ce03940178cdb039a02b472c81d98af6160c31f40ad81ce039401781cd01c6392405580ad023b0ffc72e40ed88460c8476a40ad801635dc66d80af1cc611cc2aa8087025a198c31f856d1cc2101c489869681570944118825b1cc600bc05680ab0bf60732055c2a70596096c73180ed1cb208c405680b10156033c66d81d91ca2094c12b8e4f1caa173c17582ed05c618fc7238e5301d639241438133023a1b0c86b803d0d52392c8d981d51ded07660e781d91c9635dc3a68e5c84b703b472c80ad016602ac128802f0bda099412c8e551ca2096c72d838504ba0bac1718e471ca607640ed8d771cc204cc2ab8ec684bb39640e681cf0aaa16240ed8e4b1aee38ac730425b84b239440768231015a0944017825b039a076c6e4425b8462097c72785d304b239441328e55015a02ac66d82cb054e0bac17682e30c7e391c72980eb1c92073c0ec8e4b1aee00f409986c281db00a4128802301da257c72d40ed815a02c405580cf04b60b2c153825d1caa0bac171836b1c8e394c0768e6304be09647278e512102392c0ec8d77026600f4890811c81db00c42c08195095e2274076425d854e08c4056803119b6099412e8e631c9e16042e7908f03290dae1b5825b882e08c40568251006200740118029005e336c0e686e70a3e1c442ba85831cc61a4c2ee85e10bc6398412c82151ca20aa448381cf03b218fc72e8e4b1aee42c4207803d10e20f2c72b4231815a094406780230052096c731826504be096472a8e4f1ca221340db8339064208c47248e4b03b6076473080c11aee00f472e840f02da2b8c72c86a308ee1b8472f88131cb5048e34a812284b702b412880cf005e096c23d84791cba396472f8e5b0af207341658da30afe391c26989e70d2b436410c457f805e02b41288579039a336c07180e705e20bac72a92070f6115e6301825b84a2008c4c140af8af215fa056c0230052393413082551caa39444028e4d04c6398c23c8e5b08f639641c28e5f04b6393c12a8e5104c2395405780ad04a2033c01785ff042e087411883210672392c724816b10261b9434a803d050d1a0634085cf0c7d22ee34186330ba9060e23c85cd215506064bd8cdb0302060c45d497b80660fda0dec55904c606ec3848757037921560178f050aaa21540e18e4c90ab1fdc015802510aa02240458e4f1cb6099c4afc47701812156131846907fe05a440147f782ca397a3eace4b03aa39823a6c1db1cc201cc3a691da8f630974727474d88f605b472c470583b6398237cc0731cc116260f981d90b1116a60448221050914163c8848887ff032c143435987fa1fe2179d0f304390a1e0058d76838b09640e24281819246c213fc4d307cd08262c0908683cb0b440eb8e52838b183414341bd84c611842fb419588f60fea0b6c465007a103c57186ad0f22032c30a848e824309dc0f081db03aa15c46bb8e511c9600f40258e59080a2b8c35186ab22fe1d343b1872510ee35dc69b8e5104ee181c2db820b1c9e020422a82cb1cb608646c28e4705d6395412b835904fe0c8410f8610809700f42b8847b2182012c72b85b708162b8c351917f0eb2082c72784551cb622242318383083d012e13b847b0c0d00460ec81e11ca22664730400b83ca398400580111cb2074c2d48e4a8023002c00881d91ca100460f28e6100e6002c008804b1cc602d41798e550c1a04847308e630c1a095c72b846108ee397c72e8e5b08b222240b384090116257c36a41218016074c72582f31caa095c0f28e6100e601ac060921f038a393c1ef822102da392414090cf0411012e13b92c68023391c00582f31caa07740ec8e531ca20b44090400b83ca39847268505016a397c0088e590fee432c37f8e4f004200dc72587b102de12846ff855509c23a2c72387010df206541108e5103de394c169800a8023397c05a8e570a0a39340f28e6100e615741ff838108e20f943b5915b224e1e3c7458e4f04e60044723905708f2397472d804b1ca2033430c8854802339340f28e610aba02d472b83ff0702397c23883e50ed6449c7458e4f0ed2435c282801105a6394c0f481ef1c96264c7284011837a00444f34505816a398c3828e5703ca398472686ff0a0a102472e470583ca241c73045059c961ec43ea41e583ca396428287051ca907966f681e51cc6090c4b0c021219507960f68e4b03ca39540fa8e5323fe45f439181f31ca2480472e470583c21c14726450592c2398c1798e4d03da07cc7258e510a0a1e3472e42f383a607847258e6105e639642d4ce5d0b5225ea179c06b00e609d40608e5d08f6398c30584771cb602d472b8459207e102460441e59c0a1412005c0b503ca07cc76f800b05af0dd472a400b816a07940f98e610f62395c17f811306a20b5c72c800b099a076409382f308b222245c942d783e6398405a8e5708e20e041ff90af1bd1002e0f28e4b00161b640ec912705ae39323a9c40d0ea30fd41c68e568243058c12b81211aee0324099875322a504860b180b50dfe)) (q (ReplayFast.packedGroup 6 0x396c72f8e5d0eda0e142698da307c500460338e47002239340c18e51015a008c01481e51ca23f240338e4702ba021c0898e590156033c6c29178815b3f2409e8e63002239340338e4702ba044c72c80ab019e00c405f827904e6395472782d9064e02b4107814708d613bc72d8601087504f608e813c832b0b641698ed71ca904f60898e5908e6004472680671c8e05740438195027a39420cac0671c8e0044726819505a6394c0898e5908e60574055808700ca4644893856103c63b4c72541958226396423980671c8e05740558087002239342b087fa802304740ca8e63010e019c723815d0156044c72c80111cb9065604380671c8e0574055806504b6097c36090d702263964067802f04ee0734165819484bf044c72c825d88ca397212dce5d023a15540338e4702ba021c0898e5900ca02ac23280110d8a398c3b685711cc2100c118c27f1cbd083e0338e47010e057405580652322481438641e588c203020cac9e71cbd044e0ca81131c9a16042c186828227019c72381830225071616c83731ca90656018819507e906fe05580811c9e02248e0419582260b2c0338e47005e02fc0e68e4d03070b641698e5506e6394a089c0671c8e02ac06780310226118423b8e5f1cb639740b2808b07fe45e426683f70226397c0338e4708c2059472e83ff015611dc72d808b00ca46443db912708f6398c2aa81831cc215d40df8e4c8307182c2fb41139cba397c1ff803107ea15541f984af099a019c72380ab019e336c0b2846722f2021c36b8e491c9a03a40ec40e780fa000c0dc40e380ce079472340ad8dca45f40b782d90371019e05580cf0062336c07180e501ce392404380ad1232044c731826d04f209cc13b8e511caa393c7268fc9064e019c0e281951cb2397c0c18e5b102611b489b4195815a044c73182771c9a06541398e4f02de02ac1368e510376157473082791caa1c0c1678e5301c639241938fc903d63f5c7254195815a044c73182771c9a019c0718e4904f239541398e4f064e05bc1368e511f92246405f80870156033c018870122fa4594371915d041e051c23585b70329071605681131cc609dc72682731c9e05bc1368e511f9209e472a80bf01c6392407380e50156336c2aa857d1cb208c48d481ba822702b40898e5104ce09a47278e4d038a1c0412d85551d15096e0e28701015a044c72882691c9a099c727816f121e02b40898e5104d617b405f803105de0fea0e2c0e31c9202b40898e5104d639541338e4f064e09a4726816f123202fc05580cf00624594371820f028e16dc2dc819589de10ec72d4113832a39640898e4d015a02fc01881c709c20fea0cac1131c9a06546bb806301c6392405682751caa09bc72783271f92246404380ab08e646443928fc91fae07143ea419581c6392405681131c9a09d472a826f1c9e0c9c7e48fd703a6392a089cfc91cbe11d4089413d9f9215848d08e4b13623972089c91900ce038c7248087015645748ad9191224e044c72c856100c21fec00a82cb07d213340964113815a02fc90140ed807e1d42056c029004603040568e4d04ba03b4727816f08c204f403380e31c92021c07381130156033c12f8e5908ee11ec72f85011cb6398c0b084f30b724644362880304b61d3c893877f0ab21c0c0ca8e610d7a16cc5ad91351949097e0568e4d04ba03b4727846100ce038c72480870156097c73184791cbe396c0b084f30d821ed4283425f88c2038c72480ab0ac2244c4e3425d827a39540058d7701920dd472840ed81c639244898461015a393403380e31c92021c055801d0d8246448ae86c5227e449c8ad877f01da398c12f84771cb239742b089c30fd2097212fc0e31c92021c0558461015a393403386c1227e1b143bf80ed019e00bc72d825b043a0c844098e5e84bb432c6bb425b9cb6118404380ab00ce1b143bf85b70d2606542798e5e832b1184018801d084610841c1843d078e395a076c461019e00bc23d84791cb2397c72d84f310260e14076413d815a393403380e31c92021c07280ab019e00bc1a8815f04b6047412f913f027a118423d84790d8a396472f8e5b0efe13cc4098385064e0974211413d84be44fc12d811d01c639241a880ad1c9a039c072802f19b604f42aa857d1cb208c40ca8e4e8463057c05580cf006205bc19389c71d16051c235870109de396c8b2843b0b6e083a0cac5fb046104f612d811d01c6392404380ab02be02b472680670062039407382f10d8a1dfc12f913f06a2033c0178cdb1cbe04f472d84f310260c9c72782310b9e16dc31f8423070a39642718194827b392409e84fb087504f603385b70ba204f472742f199b6397c238846d1cb2396c0c1c1950306229a12fc03101ca039c12d80e31c92057c04380ab015a3934033811d0d82397c66d84711cb215f4250425b823a096a12ec5b70462393a12dce6301c639240af80ad1c9a019c04380ab04ba3efc8ae915b04b613342708e590ac249041f4425b81c6392404380ab02be02b472680671f7e46443db80311cbe096c2b083f71cb1096e05585f90b6e096a12ec25d0cc61994096425b81c639240af8351015a393407280ab005e096a12ec5551cc6038c724815f06a202b472680e701ca02ac0178cdb0c7e147c12dc2311c9e3efc4e34231843a3b6410b40ad823a08c472c806901c6) (q (ReplayFast.packedGroup 6 0x393c13b8e63017e02dc037800f1cb616e400887131cae017c01a838d072639642ee84070aae071c61b40179f92002c6bb81d500fa392c3558221228d000672e806f005a3f2413d800b1aee018c0258e6100e6186420780c108c200dc00b8e591332398c08c8479039a397c72d82cb028e022c0008e4705d61fcc72a400189a6048c10c80010eda1ab40594037801635dc730802d1f92003c0768e590b0211dc1f88e631cbe396c0e481c3025600dc09e40ed8aaa002c6bb802d0c323f244cc8e6308f217f472d91c90ed61c9492482891c9e087c0db404b80963964016827b001635dc4cb81211cc5012e016800b1aee003c2ba8e5f08ce012c731818104b207340ef82cb028e394c7c78e5b01164554076404b805a002c6bb81d50096392a01bc1651c8d00b672e8e51022601c401680371cc207c40f381db1ca6392c726811d0d4644ec79d8ed31c9e398c23d91dc823b002c6bb83ff001e46c409980ec8227044c72c40b3880a2b8a016c0371cc2079c72581f11ca602cc7268555051a39740898e59005a0ffc23084771cbe396c04583751caa1a848be91fe822700dc0598e4d1cba002c6bb8e6103ce392c01e81f11ca6101457186a3227647fc16b40eda3aa391a016c071018200b41fa40b38e0a00de0058d77006e1554089803700e615642ae8e631cb2019e1368f5c806f002c6bb803700da01bc0388e47023a393472c840700ce03b447a82d31ca6078c725816b007a01f43518763227606ec059823081db00dc0058d7700e23964203806700de3934036811d1c8e0b2c0768e4b03c6394c099884e80cf002c6bb803700e23964203806f1c9a01b408e85910a2a019c165866505f2078c72580eda57e00f47904067806e01bc0058d771c9a01b472380671ca604cc169883080cf00dc1b8800b1aee01bc726806d023a391c72a826102c63b840334037837e398c03980371c9a06f48ee80c11c9e047413580891d1639548be8fbf0d42397a01bc0ed037e398c03991db006e39640e7816d1c9500de230800f07da39740e2803702fa072c42a41c5801635dc72e840f0c160ffc57186ad0f22123a076c00b1aee03b4089ce4d04d2073c725816d1cb2044c72e416d801635dc0b68e5c81db06fc731800b1aee098c0de91dd1c9e0474745913b0d4603b472c8473038903b60058d770ea6002c6bb80ed00f906f6131800b1aee118408e81c51cb211dc72e8e5f1cb6182c207899f037a05840b3816f1c9239547278339210205ac72541c5880e114a0dfc073001635dc1368e5d01820ffc230847b08f2396472d8e5f2392022c3b5915b224e33f401e8e4b039e39343508e8b1caa393c2ff9081046a0ce419a83d6832b04a4723417f859603ae16c8f0481cf396400791d4815711941fe91ee80c3396472680ab1c9605ac0bf8e6300c245f439192008157095403483ff08c2003c4d88e6308f2396c72f808b070a368c055924523221eec8ae855d224e1a8c8ad8e6107c6389c16580e7135502ae00781651c8e002c0558d7704321dac3b691270d5a03ac073417f84f602fc3c688771aed046673184791cb6397c6d18385011605a403483ff08c2003c0da817702fe392c7278253044206542d4919122ba046430c91ad22b6082c1f183e50b76389c26884cf09a637e472383231f5106560a38e7e802f394430c8fc908f611dc7318e5b032a05dc0bf8e4b002e393a0cac4771cb6397c23d8e631f92003c0e68147050e04f6207813c828f05940b38faa827b018c045825908c21b548e0903f006e0e340be41139cbe0ffc66d81cf1c9600f4089847b08ee398c72d81db1cc2103c305807d10e21a8c72b86d1071a0fdc26684e109b6137c723911903ae05940e68e5305963c02089d1db03b61be2075c2cb23f103a628c855081c711540458e5a815f15bc86082430c0e16d41cc85df0aa102b61c682428157003c383406786f6394a008c06f243e393c351877900e603048ed82771ca2398c306846f1069003e0898e5904ba397c0088e4901c6003c165802f015a393413a81cd19b603ac07480af12b9003e0568e4d01c609d40338e4702ca044c72c84d30022392407580e90156033c0178cdb13ce1b6c3b6811d22f20224045800f1c9e396c1f483390aaa21340e685d305da18fa071c11d1caa04f40898e59019e019c72380e313ce1b6c3b6914b015a39340b284d3002239240748065015600bc8bc8ec1001e393c1f4826f0aaa073433082f6827b038c0898e59019e019c72389e70db61db40568e4d02ca134c05581d7027a39441f18fc9001e45e2071c0ad1c9a019c72381650226396426980ab0596038c1688e511ca63f240ee81d1027a35dc725803d00fa1ab40df91c10eda15548db413d83be077473084071aed02b608e81131cb204f4731856100ce391c0b284d3015602b209ec13d1ca2019c72381650226396426980ab019e09b408e8147032a45e20a3c0111c9200c401780890116393c0a38e5a827b04f414341838ba249c209ecfc900ce391c0b281131cb2134c0088e49015600c401780ad0ac2398c09e80890116393c72d8273028f11e42e8821d029210ea09ec0671c8e02ac0b28ee11ca6044c72c84d3019e07148bc40ad9c36490c1f44011802204f47318023005209b408e80c1027a398c0338e4702ba021c0898e5900ca02ac23084790d8a) (ReplayFast.packedGroup 6 0x2b34560830113b11c3657f8b050b262bea382c041018a088c06981531a1d115e1a781a3059105b68f6816c838b0eb44ab81c480eb116c03a84568e0743bc3b884108233069c08c46f988f23a3a375c5970a1e49ba373c81d22191b968c9918e87eb197c1c6903707e91b8e021914f22851b8600d9266834b017c8b341998332069401a46dd9eae443236bc6d7252a03d40798b4c8daf28b44e680f913d505be0b78a528dab252c82246c583b6213412246c3a49e132a360c081039a09dc90c46bf953213e235ac81d079d1a5e40e82b88d2b12ac0888f2b12990e9648583a502210bce31b86310c7a0bca345c14b09fd18a6155910287cb147c1f24603880620922fec0c524b917e623491e88bef11ac8cf45f5881e399a1acc46506b117ce18a8eb28bb3147c93d45cf8186496a2ddc5df209516a60428e7a8b1316cc775457f88e241422bec2a7214115e623987e48acb0d147084397871a0e5c2654387870e42ea2a0c12708b50cf61a2833c8a73016c888451582ba4992283d10520d5138e287859509c5140693783a91e95138e23690ee89bf04ec27f44db8532442a268c46d111d1286093918c891717a444144878916416c5b884e916a6269c2f684eb16922cbc4b48b6f09420bc42438b691676166c267cee9074e1e643ba90ac8943416c5b88969119e234c8f6448ba0b62dc42758b4909d22d4c4d385ed12d22cbc5b788cf11a6121459d91ed090f19045b782f116d219441ed859b090e2d8c28783ab08a63e9c29944878bca487223ac3dd005a1ac2236d1690f31114e28785970ac9113e2f3834d051e256a21dc0f90985108e07c8154884314d446383ce883b021403180c322810ffe40891f887cb17ec38885dd0bc618421ebc4c905110f4602e92d8850f0a1c4558e68846b046c11a43cf852a0ae21d7cc2f0fd50e660fb839384ea07321b8c41b14ce16f21b5c367037103a62ef80e886bb0d14942435785321fc219cc46509150cce02283af0ec20272193cdeb0a690c8e0c787bf0e524aec29a43139fc6305c1d48c48861f143c328862885ef146407385e501d2227c02b848685e31974177c6030d050bae2ca85d885b3388c2208e2085af224c7ba428980ba24c41e44287812a22ac79c82271ea109fe1e883f284df007c017810884d701748e842638cba1a1a130c2051c81097e070891084bb16fc8b6832a84b7178c49f424d80aa028a11ac0f3060204dc36e886484630c4c889420f8bb6093423c8ebe801f003c22781e50b46167465541e5889e0794659420b8c56473a0f2c52b089e40e20f1c033042a086c139809e83bb178c10983490499072e2a785530c7619f416341c5875a14ca0e0c3bd099506fe1a5849700b648a20dec203065506ee8309023064e3ec20dcc34b0536125c187918706f906561b383dc830300c4010810682ff05fc07a80f714d505fe54e80f3169505f6049806f04ee25c20b7cabb01e62dca0b6c67d06f905460a88ecd1ece04d46df415182a2369c0998f0682a304c40978e12828f190c7cb41458a3e14642da413d9f3a35f40ed837c82470a540c79291040a18740a982b8824303e47ab84c2823b191c5d841198bce1542089c5ed243103b62d1853881d7178c10985da81cf10b47ef40e382a243d405bc0dd029901862f381a7245900de23381670f7500b613c80c0800b119c063844109e60514375913f0efe1ad420e80050139005e2798c4c80230d2c914400f8666202c1c48c40801b134c791400b885217843884003853a48ca000c00100221fdc72340019cba005c0018e5900e200b40008e4d04aa002c6bb8fc9001e018472780371cae00fc205804b23821a8c045800d2276396c0dc8477059640540758e54806f000c72c838d00c2393c0488e5d00063964038802d006e0fd480a80c107e6395413981c0806f397400b80031cb200b40008e4d1f9211ec23b8e631cb6184c04580b707ee155401b85f31ca902de01680011c9a09547e4800b1aee018c00b80031cb211dc72d808b0d8a1d5c72e847b1cc6184c142821f017e01847278cdb0bea16dc26d84df2505018672e80170006396401680011c9a09540058d771f92018c04489c721ba45742aa87b722f6012c72b838d1f1e128472d8e630b72184c2fa404b807e102c5714037802e00b40008e4d04aa3f24007817f0ff5005e72f84671cb9004607380039cba0f3c01680011c9a09540058d771f921f84030840508ca398c22985550022393c0488273018201b472387f701c6018c3dd915d23821afc351917d000646cc08d81b880230004726800b1aee00b43f08e63079e01840088e5504f2005c3fb8e4720ae023c48b4017800239340b7808908ca002c6bb8405005a09547e48063001e1eec8ae86bf0d4645f426691b30372046c0ca4011800239340b7808908ca002c6bb8405005a09547e48063001e00448ae86bf22fa13340dc82d903290046232800b1aee101401680011c9a095400781631c8e00440dc870922761a8c90a8005025213342a0401182c6391c165891e800300b413d800b1aee000413b8e631cba00444cb8e5880233974000826f1c9e094405f802d001635dc00892231cae00fc2058016802300040168e5d04de393c1288fc9001635dc730840f006e071c7258f8f002100de01e822122ae01f2008c177005a002c6bb800104de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c1e184d51855043e0c283250736215c12d810f134d12d601784b4821f18042e38215003e00bc087431397a60c4c5e6432580e20c92271c80d17b10c9641b832525590e6e31a90d307350c960c2800f0b6a138c24883c30d020eb47db85d3188230e4192864b0a1e41fc894836705322e322e9cfb70d1a30b409f8a9289c70f0c5e98bcd17a22f6c5ea83ad09c62f3c417839b0b9717fc3584313875a2f442e98bd8830b06141898e710cae024c42543d5813204fc73b410f95b644f454583d5021e02943dd4313906e01c418943299df21e12189c185218620d495685cb0b6a003c1e18495107e2f646208c3918660c4c325850f1f6e40b41949128907f16d400783c30d020eb47db883f108921be3468c3a908b0eb42e9cbd50ba33f5438e45cb8ba2174c2e592ad0b6a003c1e18495108a310461c8c330626138c287864b1aba30848948291129921162da800f07861a041d68fb72126427c4228611201a15845ea883f827e20fa422c3ad1aba436a0c2c185108a215c436c657124a214242bc9af10ae30946078c2b184e404c38e87c50f3613a48778c1a90af26bc1e1885709aa195c495885089ab195c1d684d5187208e43cc87c313023f1a26ac49504721e643c987c30f3e1c742748c1f142624345c48655023604b426a8f2d09e63dd242ecfd51f8d215e499865710a3212c2ff89a6909700648f84845830a20dc4d783c3108a20d20c2c1851096190432b910921e6180412d8214909720dc0c288351096213e32e91fa90970f0c422c00f0b6a1a0495683ad105d0c965ec8c4118720c9432592b6907f1a34549480d8d1a2f6a0c2c271030a19e42f192630cba195c862880d106f302c3468c08901b203441acc2b10631a34616480d801e0f0c417880d10621a3460b4831875a1a02417d09d212e13cc7db4681986a061e3468c32830b09c41e18831042a061c0c285fb0d021904417483184b60f0c86d862d0baa17ec417c00f0b6a35b46888d731aba13cc6129013181d20b61098de101d52096052912500ae03a2409c18f104d204621680e724c213f2406cc19203630d22e6c6390c6613e42e686829007276c0c78a108f8f105c4b944d1a54230621f0c01920550b663008684842f383c31a883b09f1035e276865f02220f7c48540bd8cfa20ba05dc65d04c61a0c1a885ed065618942df40718bf62572037c5e508bd01b67c8812880d70b646c340478802402a013c513113100960d785e72119008e2f0913c8033011c17f80190d1a215c793830511f5006602382ff0032008c27483e11e4e3e6441888ed09d616342d9881111e9008e02382ff1e4e240200cc04705fe01c403680230032035c1a58027137e00944c684e70cbe139431e81090589009602382ff10ba01bc1f084cd023602f401283db0f8e26b2012c8ad10ba02ec036806b004a26dc10b8883123608146d984ed07c21344023406f80de01ac147883489a301b42008405026a200c2648ecc817b011c17f807100de01b47a482cf10260dd47ad861b1ef9009e02384e906960f84037806b004e006427584d112d621142c685890792261405e83ab05a604cc6f244d1808e0bfc7cc83e109a2046c2c685b3017b13ac32b80bd0176009c00c83c91006203491786070d05200e038806d00d636e232cc4931f79134627583e110ae20fc24984d10cb21f1c4258fbd10a1134602382ff09d620fc7cc859107c2213c08685b3109504361d5850f09a1035e16583e1008e0bfc41284e90b1a035c1808293109e21143298f990b6613ac4258803107d035e023858d09d201c4036806b0046006441688c301ae046c6dd84eb026a043476448259c12236a117c099045d0f864378825124e011c17f894309d224b4249802700323c9c7cc883711c60c0408d865510e222dc2c48935069624bc1e4893d0a1e0f8416686990f7a1e4c3f58fb3031221b21f0c07100de01b40358f491b623d1c1f0803f209e20847a64825906e011c17f84eb12860c1479388e2808f011c412903310df1a3449e482589d23a542758d57008e24b418f80230032209479a88e302360424023806d1d8603d443748259aae011c496807100da008c00c810d1d0203dc4124883853a0cea43bc46507c521c62d8894290ab02a403d4835834607da412cec31e06134c784481d8c7a0b12409c07100de01b4405481187b6238c478807100da01ac01380190792239c1d58e1f02663dca406c9211292249a405d0031ed5071628781c485a30b441678f4e8e9f1d3c80348038a1e1fee1d58f1c8f8f01c4037851f0bf6232a38ec50f0b2614ca091c7bd0f8e1d0438e873102451fde25284808fe70ea495e47e98caa308a3f2c4790d0510ae2158e3d2136429a301c27105e510ae21586031c611a6e2f283bb0d351f866578cb1128a32ea3eac08f01811eee04c80008f6f2ccc3468b308d2f1a3461c443b887603e434b47b5a37203663e180d88f6342c4265461f9df6187a2bfc0870afd0b5e44982d71ce611147c1478d8082054c817477f88d239aa3bcc0eb08f23c3a3b5c3a91e65046628c81188a4f132408542118bc6149c10885d68ec30594913441d825e10720a0c3591a8605023abc08710191d4e6028c45075631623a8d1a70cdd16562ca8dae86770d941a2833a8e9f0b4c7b8474da0f248947ff471382fe272c07c89e88e23) (ReplayFast.packedGroup 6 0x2864549835106ca2f6c41b92530e8a1f0439b84db05fe0cb43ea4837827604fc15f8c2c9007431440147b1966603cc43e82bb171e17cc3d847d586962434340810f0b6a30ec3f5818921c60b2431b829f020a1a1c1c987d4906b046c7b448318cba383a417ce6d1e7a08947a942d786ea1a1a035c2d700d604cc406c80d105e110421f8e9e905f41942228ea280d701ac4b7843f088a362a406cea520e6110c833480586ce092436a42ef8cbe0bba401c5b50fd30bc442547e381de1b923d8c7b116651f5686581fc84ff4b4c13f47b1831e2b82087c10f25161ec2163c26f058d1ec60878e1909d9038e10b836508fe220c14e831906ba47cc14680e2803300643d8475b80321f5230fc0190c3d14e600c8538833300640cc416d803205b219ec019067911d600c847484bf006412f427d803209f23a8c0191d7500b600c802c8e97006446646e7803247aa36ec0191ce91b5600c91ec8d6b0064874466b80323dda312c0192109183e00c900e8553006415443bf80320efa2e9c01923b9174600c88048b8f006485f40c18032030201ac0190069167e00c90b08b2b1f643e5411d8bd204721d2c65f074914be287865120390cbe102825c821f0cbc087852d80fe006432b8687233639c48f6432f821e14b44a3832e8a5b1a340878941065f0cb4197436b9b323b6a197c90d01ad0cb600c865d05e247c203fc07f09f90cae398830e843b03e418186dc830f0d4486f4185860e0c0c4f64173843a49c41388684821f043c0c28187179a30445058173164e303c1928ad5031e0a542748c0d09362a1c09f80f305721c9c3988741061e4a441968c13182a0c9e1a8884e864b19048e74173981e195c1a5890d0d0e2e0c1a8832515aa0a64274922f181a305424d8172864b0d2c32090b6830f061c6158bd915221e9450b4187830e043c0c28325064e0cac1b58b2915b2283c14a80f7031e0ae439687c30fd60cba268c5e125110dae0878185030e0c94193832b09a224341b544d1939e276c4e2880301f21b9c1e7436b892a0dac26884e381ee0c0436e44d194c226d4248436b95862c1c0c780f70d6a3682195cc251656284407b86dd060224345c34327821e06140c38325064e0d2c32b836b0d0e0d44320832b15b22e1414c84d1243630a2268c511040a09742f7832f8b1a309a195c34b0cae0dac3438351092a13a4917832b05320cbc50689c5142a195409f85110fc61d14929432f85321254197849115122a3c0b9c6550a2208140b94491827e045c4ba9252865f125456e8a5515ae1444421811686572b0c53789ed171604fc08b820512ea0cba193c6570d0e0d441b58c25170e0a64545813f065a1d043c9811714210c965e98bd1159e12541928b1713f6063c07b831f1f3216446d087990f3a1f0c3988326864b2f4432b831b06d63e645ba859114f627ec1a5831b092a045c3cc87930f8613a49178bcf17ae195428891b90d32062414888ea830f061432091cf021d0616956810f064a16440078185185a2f6c61a8187121a2e3c1958ae1001e19743438c350b22003c0c384d10da90cae2968bda830f19744868491171e2b8414c8a93027e1a0c03885ed187e14448ba4185801e0cac0c3859f1856125432e890d171a1a1c1a88a91027e494c3a28071030a144461e449186320a3c0d1849086572f4c2cf8bd8864b043c34084e3064a30b4620849506562ccc14a852d15c2063c2ca852f0d0d1656324865d1876143c80e452f921a2e3c268c18f06a22a4c268813f079e443c929452d869a42dc5998c2d1526134409f814f09ab042c677432b8c8e0d2c4868b8f216e2b8414c84950cfe178461f8511040a0cac1a883dd1432308c32a869915261e4c08b432b85320cac12e87450bda1f8c35887e8864b043c34084e3064a1a346158b3109aa24345c644d5892a193c181852d086f19bc3a887ff0a5e3ab2192c4e30c8e0d2c3468c2b092a24345c682990cfe17842f48c3d15be144410281850e8a0cc409f8a90862719841b541858532193c3f1410f821e300c5e58c0114121e94542410f821e06141928313181e404c614858d1856309c27485931836124c6d74313864a061418984370a221354543813f0b2a126c2748c0c8b2b0dc485a85ed0f5e4424363874b06a2494c5c144d588360eb411c87990fba3c448204437864a043c0c28c15180e163461e85d1186d0c960878185062630946088c31064a3b2c3d7874b086e17b488486c706a2494c5c344379d961ebc3a58657092a0dc4312921706590c9609f8a8a862716341894185906e4ab408781850cba0c9434083ad086e30ac61e8c41092a144426a866b1fa21d6c0c48291052a438c59844d588360eb426a44379062043c1e181850d020eb42ca87e108360bc421b8615212916561d685950836253c1e6860f110916563468c3e8923124422b44d59dca0f32248d17304010c965eb8bd317a22f645ed84950b3e3d020c2c681075a06146158c3d188230e424a8594821f0c940878657011e21421eac5ff10950c960388837255a003c3408185075a30ac42e8c38830b21bc1d6871d1faa20c2087c32524fa0c944368325062606141cd8857021e303c608825b134e2b5430085c720fa085489e801f164e02941ea8a86821f0c940c2839b09220f0c08783ad0ba6135461388910e39174e0878185064a)) (q (ReplayFast.packedGroup 6 0x30c2134c269039921f6123824f010248f2416c099040608b2402cbbb176e2ee40138ba68907193c24141c18c7a07023d8c365100914b610b852c8f1b031c3c6477f819a1dfa1fac3f520a50efe19a83be8c0718dc3d845d7860221f228dc34910590ede32f9036866b146c1db4317866a180a107c20f0bad04f618b813c815f11ec05748b1853623ca241c303090500160b08004910b103c6b348818bc64b2236ec0c924ed0aae15586dc804f194401348718b5e233a426d06920de0ff483a445780ba2c82095d23b02560a844d4428b8632115c08287d5051e22044388885109a0a2a456c5af1dbd224602a804f0d8a07da442c28f0f5a0c640d1810510e2028c36248818346462442688718346215e86581f68fd305c415f47b18c7a234c27d428b8346231c145473987562e42135c64704d63fbc8e843118dda0a6c332831103920d9c17a46ed88320cb2361c493053247820e0c29f0206070431244a9823649b488544a798ce046c51443e186320d2c31e84a9094e0f8235fc1a70d2f0a3c10041a183420b1a336c299251d16765dd8c75148a48dc64745998c9a193c5d3455385262dfa2a6c64f0c962eda29cc8b103fd142e0798a74898f0a648ba4337866e0d3e0b882c4858f0a7c163421d80420282012c6690b221fa410e800f004a0d3c3f48669001e087432385910d7e14e42cc8885187a131c60480990cda1ce418c863d0c6e18ec14e86c31dfe142c47844c78cd2131c00745398fd21a5c1a7c7e90cd2003c10e85910a7200961a78319004914e62d2859d0fd22bf4559821d0cd2003c65a84c718ba02642c88739063218ec14e829f1dfe224410d866d0a17449445644c78356215c150873887b30a64197421d843a153408783d90bce128e32290da87b3087425187e90a9a1afc43888ed060619a42638599110a30f460485130132139c61083d910fa3754393813b122a0afc3d844c78a9a1fa434b44a38a9a1fa443888ed021e08742c885e507761a6c44085530a72131c06e850d0c660624285868d094613ec3d88c208a9b1fa443887e90b3a16942d18cab043a19142a685e721b515362d2859d0fd22acc4868bc115fa08742a68c5d01321bb42b2813b1baa292a376c5a50b3a1fa410e8ab3121a2f0465a854d18ba139c64a8afd01320a4c448820514961bb46ea8ca102760afa2a6c5a50b3a24345e085a3195616442f283bb0d3622042a69273098e041c06e850d09ce06242858c95093613ec650421d8fd2164410e88e7021e21c447185e7034e154c1d086bf0fd223b414983031139239e10e87e9121a16442d185a50b3a32ac5b58bc118f6179c0d383030526154c1d08ab3113b03e44bb421d8fd221c444e821d0fd2238c3f488ed0606043c35f8697247216643938c3d068a386410b85651186441c8188c2b027642d4604489d8fd221c410e87e90b4a24342ce8bc105260c0c63d85a319562acc07c8977068a0e9c4618c5c8d7f2a342cc8a90843b1fa410e8870874b18cc35f421d91ce1fa447187e911e223b418186970b322a4410e889d18560e9461048f1912216645ea48ed921a2e242cc8b8c91cf239c3f4887091cf16742d287e911ce0c0c559889118f6087444e8ca1074a3252473c59d0b4a24345e048e39826166460b48db8bd249d2469c3370d0d233e28b8880919b2c4c465c30713ed072e03981cb0d7a1ce4387c3b9053e040a17ec2fd0e1e387c2048e2c918f0d6c10048c38c8622de2f2867e915b081474848ab80ba0422453c10b0001227e11c8b5c8fd3197403987e8913b479407c91969133198c177c2ef1095224e0e3903c91232fe42ce8bd8910b16742cc8ade8d7f18e435f868287b30f6450b43b7876e4b42441c66909d91d2e90c81010bfe10ca284d07b02110b8e10082e303f5128e2f28509239a1d2c25148578bca215a440c3bb25a121c64378599165921be598859d16d5072e0d581ca90db12a428e485d967a121c20d8b5c8a3b06b40ce8034839701cc2c8854f0396146c28e81028a9b00741e0854d0a7316448da864300e6152c31c86330a711d2e06d810700b6153603985910aa615341e0874a90af01cc2c88553076e0efa251c4a309c921167549255057d13fe252868b01ba13fa172c2e505f1210e32284a50c7d20fe02784ca85cb0a6c172812901b60b12081c105020514e629c84ca8afb168c0874103820600d2256c57d2151117624980f908b909f6256827c906f0a741a290e3063206a487590f51013037408447d5853a0c648f947ad8632115a39bc2050dd91b0e879821a890312040a680b70d85137e20b84de8ddb106c24d813f0f5a13da340c6ed09ed0c3e1a884da821f043c275810f061e310450b8a9111fe1cdc3db830701e624345c688810d021cc4404866f04c6003a3d8c49b18551cde50b8c41021e139c6108a91128224345c68803060a046c34083190d0e1974007812d1ed11a062738c2106a20d945ec84db0e6a1d0c929813b027e0afc615430f8d02043c3468a931432139c61187370f6e03cc4868b8f06020a4c32a87b10e4e1cbc39887330dea442c1a8830f17b620dc0aa430f842e30b424d8699061e144461d884f187d1cde08784e7184628645498947069624345c7811b10061cdc0718bdb106e0c6434386370cba0b14007812d02e23cda39bc947121a2e3c08784e71846) (ReplayFast.packedGroup 6 0x10047be421d87320df2070c64702120a8407090fc83c7078c33881c505fe08741a585890c8e0b1411882c9054210640f381a90c1e0df4050921d0bd61164212884a83c70d2c0e282ff0b2a16241e4803102120b240f388b102560f0c10e8837071e052c0f1837f014210f405a858d20a60abc098872307b21b6486b873f0d520c34283848d8a5a1232098c2ff22f61cec283830d091a0544063852d0e421dec8b781311b4a118c29d4131826201049518dac8a7736946d490291b2d14b629681311b6617f46da43d9838a0bfc10e858907860d2c2ca83c9071e259401881090592079c1be81d5116204ac050843d016a163482982af0e4614ec354873d061a05441ec81350266495a2cac05d00be0b2229dc2ff069616241e18965087a02d42c69053079200cc018838f1162042409583930592079c28383d98ce2212c23083d88a0f0bfc69b8507027204cc92b815087b30bfc1a582c903ce04ac10e8837066e448c3c786b307b20544246852d026236b43c68dbc8a5b366c2fe8d9c891b35e4098800087b30bfc1a582c903ce0b14148812b043a20dc19b912306a216242c682af0b2a186c063848d07b214ec29689fc8c37381c6e68dfb0e0a369a2e3cfcd0b8e102c2078eb08b8f3af42068eae8b5b0ff42328db91cfa38922cacd791afe1ba46bd456d8a4641342fe8d8c8a0f34dc7e68139000114062f580a108b106be0d78501081e102470645019c2e102c83443d18dfe432c08282c8865f141c1e891bd1c2506c626483b503610c6e0b590e1255d0c3e2f292748207040c16242f9a10e269a0e2c1c509d90b7e2f782f8838b0714187426b890a14020e2c32f06363e642c8865725160b7c0e2858d0b120874343835104d60f642b68c8b15e22f9c28985ef040a097414c8ba68adb214c3de87d70ada2a8c52b826114f915b607a852887b328c44e989f113fe144c2f783d884d70d2c32b831b038a1a1c1a8928b1f32087489185890b1a0cbc2c882df0256124c29d826b1f7a20145bd8bb70b2a2b1a135c493023619547a9826b0ada0db453f820514b115b63cc87930f9e1ccc26d88ec84d714441d58f6122520a44135453b89263ef447389d514821654500432f8cae0c6c7cc928b05be071429d8b9917be0a6434383510636163410e8c65065e2b9a29dc2df0a760c6c0e2812b06363e6494581c50b1a08742d6811b0ad916b65ce8b77158a009c2cac59504c115b618d865705ae3d6430d8f668a770c6c7cc8657251607144f789fd0d0e0a641a8852d8636163410e8a2713a20cbe28985ef065d14a61d5895712a10b7e16f830f8b12043a16fd28b0cae071429482df154e28d45d58beb0d0e0d44248852d190d0b7e18d8f990b22071432b928b0696124c29d830f14ee2a0408d86550d0e0a641a882df0e6a1e544048ee9155e230c54a430f89260c6c7cc8591038a0db46d587930e66195c945858917e62eec18786868a77124c2c88a0513ee0a6432a8dab148a16b44618a4b1dde287a294c31b038a04ac32b928b06962a745158ba118d22f8c08d8687066e3ca409f852d18dd129e1028aec87a33ee41fe8e0c85f30f6c8f141c18a220eac0e040f181e2121a0e5c2c3058a016c86441a1a0e240042ae9078833f12141d38114824b0eac7a1888e81e3067c18c80f080af121402b40f1824a30fc65d80f109ce06843f0890d193629445e3812b106906860e5913d0bca318c242907481e3049427681a101e224345e341a194a22ae464080f5187e32c43f083ab1e1641a402e83d100620422078cc81157229444dd834b01e2171c0d083dd17fa0d4419b849109f63292092c313024a0a2c5818a5113760d2c3238bc709ce326c095867f0236200c1a585450a8614ec475834305920a7c10d81051f9e20ba092c9bb0696191c27684a7178e125c00881bf0536199c458826f0062049430f82f90a7e15b429444a799022ae4528834b07ba38641a8833717fa04442488ca483733e7432d829b092e0c6c1a581b903aa0b920d7d0751c26103483340f181e206bc22bc457059108761a5828f0f5a1f540d188911641067e27484eb038a067c5e28a4f18fe326461e88cf0926195408d84bd0f261e7c26b83db0b1a32d20cfc31b09d213ac0e2812b0b1208741e1819f173e30542538c73188e0ea47b0419f8b12087427581c50b1a13a4381865701c6043c47b86870b420d443b88aa5189e28cc0cf8c92843b163418d84e909d6071409588c7173e305463384a718f20f6c08e8f63024e0fdc829821c918f13ac0e285890b1a0c6c274812b0cae038c087852d1f3223dc343859106a21a0c84388c7154a28cc5f487a51909231e3b88a43118e36da3b8c8e5021a1cd452484db17ed133e24284ce8e0732a462d8c8d1862231c20ac59b090a0e9c38141c586360d2c24b80110536196c4588f9d01b640820cfc0f5012f164c0e24057874e03d420a8771098500662ad80970776179422f80570032067c05048ed97e6009c5f848e7948a009c52048c98a1a2322260c189045909de13b8684869f188c26042e985d20d3a471c56905a6135a10ec21d08b1202628887bf0fe246e41488f88868f144489441c1853244a20d8c1c1058906861a381a1053a0d0c87a8de703622022469c061034e179c43e48cf949e03d455b4713a1ee25320bfc71302fe28aa463cca907b6))) (q (q (ReplayFast.packedGroup 6 0x2618c80090dfe00241a591730591002618981bf034606fc18c800906960574008815102120b1431e863705420a7c2728319001213a41a581ab0c1e0fbc0d44109802205740df805b06960c640a8800909d206ac0cd825f0352198c095401182ba0044004831906960b1414681bf0542183c31b863d069603040a883eb09c900460ae81bf06ea079c14683190356016c54d81cf001213a489880c109ce042401880cf01ba0f2423f8d4f2102043c0f184cd07e206bc00781d9002204cc08f912d0b8d06fe18c80090412106447586370c7a0d2c16481bf226204ae09584e484130dd41ee80088257191c104805b057a066c095856b0af607fa104c2010aea07da0dfc34b037d07666fe8def1b9e3fc470e41cb8bc6436a0dcc4011fc106a62da82fc82a344c447c91f8802300446e0412b914609f401a41059f5e3c542008f1a81e3102c202904881c73e8c6d3406b911222847894023827e281a00bc0310791002618c800880233e1c2058f78801300241a583d100120d2c08281cb020a005c0d5801100461b82008c0f106960024082819b01c600440ff8595002e01ac1c6812b1b920bf2095c0310696191c14d81d90ea1038e2ca8093071e01aa008c0e30012005c082801108320d2c0cd859500d6149484085dd09920b1431b83d48023041400484c9002104160788151002e00241a585bb0256125c47582c9040207f420c863d053e043c082828d00d607340dc812703c504ae078834b033604ac0d4831305f90766176837c835303c409581ff033606a400b815100120d2c18e889308320f8403581b9024e37220dcc51f0c8e0e7c0ec858304120a7493185dc8257005c0dc80f10b7604aa0dcc28d033606a40788151002e00241a5831308320f840358525073e08c40dc80e3225d08c6292839f07da03020a8c1a30d2d03c600b800901e2054426480230d7a1b8440141cb89920b22078c017001205440a280f101d216d41a588eb053e0b240828497083201ac31b863d068644f42f183e503ee44bc2b0839f0b8a163a0dcc127061105462758008813f049c8438692802f00241a5809f002e125c47582c902ba0a7c082913d00d605441da870f0bd5054600b88eb0c6e027c24b815d02a206e423c884a8373005c47586370d0505460a8801703ee0a3400488eb03fa0d2c04f82c9020a18f4275849702ba0a7c035863b0c6e0e7c057868282a3002400b88eb227a0d2c1648105053e18ec31b8497013e0544100821d0ae21a0a0a8c1db0a9e05420d8c2dd1bc505b616980e19b7208c407040178012005c04f805f0696132400882c502ba18940d8913d077217aa0aecef10491005e1a5809f0012005c08280f1035644f40a8c5010257049c17a410394a6168452340f1801206ac27580f10dda16d2078c1ab0b6a075417240e1903636ea04fc28b001101ae3128102802f207426540098696191c18c8009002e23ac16486370c76013c28440178dfe00262ab831901c20d2c2ac8009092e0b1c22b82010afe03a42da40098356038418c81a90336068c00b8009021d005e1e183c9071e178404f80310a4a176c139855c8013156427682f90c8e155c27681a303520d2c18c837d243a038401180a503360cdc33881b90726106433481ab025616dc93c832f008e072c128827104f20d8c0b682e907b216a4215824101e2031400485c90a1212340a8871f0e4a119c3ab8e7d0b5a3cba004c32f07b20904023807f00d6002400b815d07fa0b0c1698dba82bb36e470f8dc71c5237d40ae8578839711f42e2868282db0cbc157830d0e761c8c1a5825104e209e41b182e902da03c42b688170a5905b6186873d0d5205b41378fcd039511f606085ff08f916262f189228abb085408490f48aaf0c64070834b051e0a342ab8497058e115c47580e90c6e15640e681fd0b6a25a486987b08ab31634276455789da079c7cd442f885e15642ae9070885f3fdc2ab900087cb071c060842f07c915fe2c6821c8ac3049c2b785dc86ff03a435a8100866f3e742c682fc8613421c2ee42dd9fee10147fd42419c4a090471742c38e722e4a0e5c03f05a639ba0e2c05d079106fe475829f043905b68b583090e7a1aa47e68e9308163a5a098cfc11d1208947f440f19c02381c7018e0b1b0611142b0875281c3038407884ed06320d2c33b86370dfe0b0a078c0e106960c640e240e189da3e6c276834b06320384871829f0c6e125c2c682d70439011e02382dc81c30d2c0f383190356068c0e5883706fa06a405083370336086c0df812b055e03c40ea864709da48742c68671037217ac0708419087a0b14312837f021e0be40b684611ce20024098877d083d06fe44181be86231a345ca41cb8cd20c442da41bf837e13b2095c34b02560a6c0e542f583c6043a172c34b0536199417a829b0cca0b9229dcdd91bba0ff46eb452d9b26370c6e88e3f1c66390c063857e808f011c20584052011011e02390108a0f00ec01c80008857361c6c683fd1b11109670083fd1c050bf60ff839306f907160f682c9009e2c820dfc589021e071417f81bf1f31078e17e842a837f078c8b981be87b304cc1188db8802f38b471a8dcd002e36fa0dfc671037e1a1a137c30d0e7a1aa403c8fcd01963ad42008eae837f0d2c0e282ff0b1a078c13785890ce203840df805b07330dd410e42318816) (ReplayFast.packedGroup 6 0x1940c483a901b203b2184c68d14ed0b263468a6a84df105c10185da836b0c8c02a41a981e619343724065921a00241f580650352139c2be868d07d600942c88669148a2d945578bbb059203cc24181b50bb2003a0d4c1a907d609bc219868d0b3909be03283eb0af906a61f58065004a06a42fd86b0835319a4007406587d609bc273800900ca1a344f98599232606a2032c3eb00ca09bc346800906d610b418481bf11fe19bc3ff87bf0e520e644a7842b143e2e542eb8a948733293c55b85d717890c2600481bf11fe27a4589866f0ffa0bc418484e70e6612d45aa835106ca136c591436b837e23fc1b58edb06ff06fc3948323073d0dae0df88ff157e19bc3ff87fd09ce1ccc131883106a212ea137c00907ca0daa032c00907ca01920dfc8cd060a09ba032c00907d601942a6866f0ffe1ca434681a9948a2abc5b285d7177501961f5806506d610b4004868d037e19bc3ff87bf06fe0e644fb89cb0352293c1d083b68733139c0df866f0ffe1e9c39483b5042e0e6407985d7056a2e545d98bc50c4e3b421dac4e70cde1ffc394819b073203cc2eb86e516fd0dfe27387bf16d6121c7e3837f0742085c1f6436b80120fac90887ff0e521e541b589910d1a0ed45b2436b801248443ff87290f2a1a340bf83b516960dac59e406580ca0de600483e484df4944466406584de0de41f586690b6a3f4c0538ea709ce191483b812d20ea3da4063846700ca059426383750616134434485ff0bd5131e81e90430102447c811437987d6131c1378377010649d418685ea84df0024053866924221ffc3ca80d70d1a05fc137837889a30a343d980c0898f0dcc34444bb86461a345918b551626136c4f444b592720302257c52b085512a628f84d0894f1954254449980ca1d82086c5a10219125e0ea86c4891b258c341447f84261a4223ec13f1645115e24991e088671a345b240eb81d61de4219419b894a1fa40cd83ec885b19140e5436b875a12ec1b5442b8752043a212c02f02991066969839c87df1a340bf43ed8fd23aa21f5c90d04610f961f2868d11990f963468303060a27a21f0c89f16950f663468b3c87ab1a345a543d181f2188445e866e8783125407c8fe724710ee6321867e876b219415a88b917410de65a5910d16b908c611882cd8bce0ab632190da84df0de40bf823904de29dc04c8aca84df0a4c1818329056908e6085817f000108c6346826f046200241b186430cd20b341da8379055a08e21bccc49172a0de454a43b5971a305c5488379860648e4194d115242108e61948bc5174229dc5658bb3074e106c11c8ecf12e50ca618192110ffe1ca40bf8864859b2d2c5358b3d16620e9c1568b3d16ba0ca41bc42ad8c060e9416384ec84df1a34118800906c60b3413782ac859b197441882f10492212a156c4e711fe0e641568c6118a2315459e8c5d172a126c1818513122a0b321ccca7715562a9c5598a6b156e0a4c24d851306064782166c7fd24210ab627388ff059a0e84156921107320ee43d087cb076a2dac5ae8b5516622c4c289849b07b6238a1dcc39909ce23fc1bf83b711950ab627388ff0ffe1e9c156837f076e2ecc5d5841b093642d4722813f16fd0ede39483030526175c49487f10a26292a1bfc7a716d62d745aa8b1310ba144c24d8e4506ae2c8a156c2ad0ffd0b3627388ff06fe1f2c3ff921107320b341dac30311950b365b58b5d16aa2cc458983790a26126c1ed87810ad20b3434c4399890e0c0c47b437f8e521e0c1568379073e25cc20d8bb30bae28f21bccabf10ba25ca156c729090e23dc2eb8a4e84df129410b84fb029620640b8802f003a1f9c23c868921960dbc1b983988463002411884e701d243b475585190c86386413782ad058d08c644183790bbe49d41a2831924321a24934823086f3177c321837912da09ba1bcc6430bbe19fc07483c1097e16bc14f808106ee0de442b420f8692084c10741dd910201640ee426f8bbe03a428c8eab21da0cdc300826f042a0dfa1cfcabf14b62b2c6f989d6870f3b9c198829916250d8e2c884bf00490d2e625809915d90d0e0b28386866f48643498215017e3a3a18ec4b5223109c6138821a86334b2c1864313947e106c51040558ffe4842001c05500050c3630085ff01810c261b4860485eb3cc432f84ab0d621a1c13c8607076e11e494342ed86623a0c1018101882e0402174c68d17410b961728bad0ca22f0a172c6530caa325a16fcaf50132314a16ec42d10290b668118f0b1ed23ffc70b849920c10b4e2c885bb00490b265dd8a450236323a078d04d01e21092163c4ab12990b16249829905bd0b0e08d83db1ec50af68fa86068337066c927868a8543176c2ea860120f90a7e3a5838f02010a6e257871285172bb46258099153d09de0e6839304ed09f685e91230d0909c610a86bb05b109be010801f0c0217fc10a84330bb50156440805503b909a688d845e816700f4059425f8cbe13b2118c4a5044b052c27d4109821210ca104c49b03fb04fc27b41d98b9a24dc40891f6835719740d541bf8c96193c3468bc0835f30fc605841b185906ae28f90050c22161a0d4c94f1f8e29220d1c3df057d066e4228d8e82db0894581415d9902129c5f24151865e05b4023412b840209a40fe4103820616942d18a44823f04fc26341098bfe1a22008d10d18f9)) (q (ReplayFast.packedGroup 6 0x2bfc2b08bfb027e154c33645698bae29322b0c4db0abb190c4b644db858e328c0088c97093624345e1800916da0a4c57f8ab50bbe179465b8c5f0836026439b8bfb0aca04ec3404011858e328c0048b6d156a24345e18a4d01e6175c397879b09ce0042163c00916da2ad457f890d17860b1c26d81111e6204ec2abcc5f1be2293226dc90d17862bfc0048b6d058e129664b8a4d156a175c397879b06da31f425281d909f6317c09d8df0858f00245b68ab515fe24345e18cb7042e2fec10282c70aae325c2ae8019149a13fc18085d7082e1cb439387dd0e66170426d85ed06a21a222aec21717f632dc57f82050aae325c4868bc300122db463e85599fb629322abc90d178600245b68293156a044409d83310aa729343a2872b0bad0b1e3218aff156a317c04c890d178600245b682930c060e941638a4d192e0c046ea876502760afc63e454f860229322a6cfa5149905fe57f820516da0a4c252851120aa1f343a287db02fe19b2296c34d03120a3c8ef4121956a14b41d083bb024231f2296cab501d20bdc0c48ca3230a04fc24d87271136441c080c203020213da294c00916d91496486830117450c464c881ab0dad09e6317862b0d061a1c13c83108a1324344f94503899246721b5c36b16cd0f2626283c88877022428142d1a51a0b443a743d1979206ac5dd43c18d1a0772194c329078206164868185121a2e3c1808a1887830ca400487b68653083c2d9810e841f0bfc7cc41dd952214240ee820f0a3e3104194851f041e31041e0806503120aec0798a1683bb147c62083c100ca06244868b8d130e1cb43c3810f0b2200942dd83a10bbe14640ee86451812436c4b68adf0f8e0a820eec51f18820f040328189041e305c07c82bb0e5e1e6c44a850707a216444868025171a043c28c85df0b7621ec1d0823d03b90f4628f8c41041e0f421e0c5250782147c6208525182e0ba46198591121a0d8c21d80248a4b0ba4619851f18820eec16982e918661794321820f0a3e310447f896d00321f8c5ec443b8b762e340c483a108750f06107851f18820f4460b420f8a3e31044868303171907761e08c2a81cf179c28c821301d2083c07381dc8a3f195c280810e8a130024598450798420ba460e868d0e16308a280c5b31d19137e1028a25231d10ee149843a898f101425dc50700f512d62838078895b155418d449f82f200240d9449d869a0bfc14788d2888f144485a83710f521eac3e087870a66182c2234483831e120a13fc27f07e5120e0048b1488ff118c21f87f486730ff419c44718da21d8c269847110660bea00bc01d002d115e0a68de688a725841fb4397872e0fda1f7c3ef0dad10de94b89d8870f18d41c34433a19602d441f42bd857a269a120cdf70482101420590908333066412241058cce0412215c2031c81109e2138cb288530f6c75b442796ca0c1c522442383da154220ac3db08290fb604c80a700010f664ec8a2102161b5c05387bb13990f5609d842282b743e40ad43b598fa03e455a41878276061a1cbc181072d0e7e1b38968873b168429442a794ba03cc4ec42a3827e437a082c2a72395038e08280e280db01b487b8128827b0a8c1b0834502790e661ce843880eb17842148074870f18e431e84ac86ff238438e409187560242091c18f02450dae5b9859316d902461ed865121de1e643e780910d050d5e7ec8fdd080a14ea184c6610611092e02d81b2812317b4229408d812202341254311a3a64b34060430986c21a7a174c52b021d0a7623d8688835700241f2805580aa06a6295857c832317ec0d54055801201520bfc4df1d3501560bf805501b2062e32291ce80ab062c346837f00a9062e0bf81a90b6e19a429584e7021e1a34589818b1062085c2b28b550b6a2dac7e2814d07b627a4018811b07ee3e020c5c0d9035205fc273868d162638ec288843d11ae2afc5aa88d5164648443da820505321ffc0c8818b0fe21f6424e849f093616fc7c58e9a82ff05fc06c826f073e05fc10b836a84df082c707417f84de0a74174864f07a21a340bf42e987a20ba214ec26f01b20d5c184864f052617a48c091cf0cd214ac346831108ea0bc414e426f86ae03642f481a90a220e1c8c0826f07aa193c3468b230d862d521c3c68d16250d5e1cf80d9049206a4288921106d61ffc3ec807f082e109c2de86d5118109be23a8d0d06d506a606c81a90bd2128c0d4839904de1a3463f83d1156d09be1a6826f01b239940da868d11fe03b418883d102ff2f8c0bf86e486232a745408aa7086e115a164c5e91cca436c318862d062109be1b2847e836b172c23a41a9876a09bc0d481b50d1a2c020d4c0d90c8a17844b684e7036a1a345688a5b15e606a44eb426f876a121c32280d90bc225b40ec84e71c7648443ff87430f4e1a341648b2316262d545ae849b027e0d5c27b83870a1a09ba1dbc345243618ac70743b587320e7e0da868d15d60f4452d439981b2121c0ec836b8d1a0c8e9088b4b16ba1ffc24a879502fe12f2188cefd0ef219aa14ec10b02fe16d468040d98a56002406c40eb853a262407582eb8062053206cc57d06460364175836b00ca062418882930d1a20ac63042eb80e20c8c06c82eb06d70c0c18842eb80ca0624188829305d61a3462e4123824646e2191c3d901b315f41f280d881db0a542a940d9821e) (ReplayFast.packedGroup 6 0x31c23380b101bf13847a240b1810a0114771800501a205943b382510eb502a66f18127099a0114771803b000a3e54054843d08a23fec0618e89018e3d140a980b1013902a609381112185019e05480b501520e347fd80451dc600146f1803b01960fcc23080df1ffe103c424806681bf02a482985b109d9019e039848f1b8a182c7f68067200102a67fa8ffb0152378c276867308a502a600283bf00bb47f48df847e808b349c054811d008a3fd402e84c9071a22ac8ac8b7d01be17942a092d50a2e228a022cffb22e6378c0cb8044823b093488d80a9023a139c26484a0823b093488d811d021502a68b98de31fee3fec0d88465019601147fa84c9030610f424480a90f1d060e0228ff5019600146e58b7d1d120e3c2e78ff90d5a11042824045800a01148fe91bf0fe9036e05a8de2818713840d840b38b9e030c1c540b18eaa1452054cde3000a45c2022c43d088a0934744401588b2463434e40059ff600547fb8465000a349c04d80451bc606c405480db008a02a40588d27000a026c00a8ff7043e436c696823f1fda455c059410589ce141a022c0151fee11940028d270136378c0d880cb008a036e88d80a701423b8c21e801d00b204bc2448ff51e8a1e3c1c0812922b613341f140459a4e001404d8de3019600547fb846500d234b486d8fc1047608fc022409b8d9e473c34e40459fda447c7f44015800a0d6c0028d27002a3b8c12691cf223500566f180151fea04bc7a284e1076a04a40188d27025a0e1c20583f71d42043a00ac0051a4e0054771812f1e8a1384014c90d0259005612682d52235001600a8ff5000a3d1405a8de3025e3b8c2648182800b0114744809b101e04b409492471dc600a40678f9502a63ff40028ff901fe1b1a04dc4e11d12036c8988ee300820f7c7ca8153008a47e40cb801d099a031c7fb806901363fe47cf90cb0361026e8988ee300820f7c7ca815323f2033c018801d005e04147f9815f041a3fa4133833d013504168fc80290ba2197c3f240ff84da11e482b40db9d12011406d8ee3020a0b2c693837506123fcc1ff814b054a3e540a985211fd2099c76e912f0bc60c2a06dc0151fea002406d8502808b00547fa80b50089013e063883d0139011600a8ff503fe07dc2a3805f1bc601140048e891a4e0f5c771812f1e8a013c7fb846501fe10f4220834f078d03fe01c8820809f0e341da84e10792013a022cd27207a02d46f181b103ee0e340d284c509923b8c0978f45076a138402740159d12031c222801507fa102c2048ff71bc63ffc0f690cb03e63f040108fed044e010c12186b720021c9412c8eec802b3a2400a8de3088a01140cb8820809f43541fb40159d12432c0108051009e3f0477183331ffe14c42228045032e115437d875f01fe00541d94455888a031c3c7848887a704a47a24333888a031c0f98fed00861ae43c885f92002090c7fb84650911065e2338ffc802b005407b8196842b11141994141816a3fd492384cd0fde07b40f98ff706b63f047f68e89044e05020c1c0090215026e04282150306087c800809b04ca457a1dfc1271ff10ed607291d4869f0e3c7fc4335899a0d62059cde301663f02179c49f1fd10b1e680867e85530cd428e83be82ff0d34461412185520bca008c34f02fe04845fd8011069a082c16388c311b6122c3968cad059218c43ee8f7f196d0d3e0bf812117f6004462f8187196e0b1c3939107042e38646518c970836126c72242c7956a00245b6890d0ad22f0a0c3c83b0a3505fe090836517f5048600882cd024200245b6817f194631f44868bc309c62932090c011085a04820bfc0110242178c1a6817f24ea31f20bfc529096e24345e1817f0ab2325a0bfccad024224345e1829900223cc425586b118be0b1c296845509f10486656890d196e048463e817f082e00245b68187069e0b9411e8cb7024200240bf8011069a328c20d8c5f0bd2328c5b68321156a0ed40a7813f09aa19fa0c3c495030e328a1a7c511121a2f0c90487270a99061e249823d192d05fe65c812118fa32b465b817f19460d3c65b87450fb641042f6800916da12340c3868882ff32dc24a834f0f5205fc27b434f8f82214c61d417f827e2ad2090ccad196e14444868bc3053200441a68cb900122db446d8c5f0242328c2738c9705ca4b3c24d8609069e0d1a090c32100220d3446d819a80232ad40048b6d002232b482a8121196e05fc63e8d81075630ea0bfc121196e00240088cad15fe24345e18b6d1876139c64b83d3194605fc10b8bfa87a7195424d81e51f690d3e1d48c3a824300240088cad20aa2bfc4868bc316da0a4c1e98c5f058e048465184e70949048657f8ab500122db44868bc307a6317c04c834f17f604fc09043d3869e2fec0048011195a41544868bc316da0a4c55a8537194604fc26d83d3156914de0048b6d15fe24345e18f310949136e90582b8869f0d3c1db8c5e869f00245b68ab5069e0f4e0798a4c869f2bfc55a800916da24345e18293002232b482a8099068a0ae4396872f0e321bd430e8159040604ec1b2833e858f10f463e83b507a60ae44ac872f0a6e1e6c1a740118c86136c4b682c719462ad44868bc300122db457f8bfb027e00442ab41219baa2932008c553196e004464b890d178600245b6854f0241154e1638ca3121a2f0c0048b6d156a)))) (q (q (q (ReplayFast.packedGroup 6 0x124c20b889680ab243402a807907d601945ae8b1311fe139c1d2808f03462d5440c8b3113d2018c093811b0cde1ff4399879f00ce0d4488584a705220f6c421865d16d5019e1318b6b07b63d8c0f58f8080cb01540328a6b09ce2d5424d864500f62d9403387a91002023c049c0632421023e012807110dd019e59e84ef00ce121c42e90b51c8a11f2033c5df0cfe25b4033407b921a036202ac05500f32d94034c90d0355019e40a8b23082e07f202ac06700c60152033c8ff07760b4c0318067105219ba033cb5d003203bc1dd85e514d6191422f809502b204fc4b68b2280ab019c5b2890d00a9019e32291cf157e17941dd896d05ee3aa459184ff090e00949088205082e1ffc3a187d90b8602ec2898b6a80c724340df405da3f2039414d4059a56a27aa022c6570121010602f83c6806f2aa41ed8a92805b00cc01081b280272d841b5400b87be3c3427d4007806e48940d040059ff6004c7fc80071fea0e0c01b8de3000a032c205843f05d21d72003c02d071a001c2668dff12ba414a003c02d008202b41c68013000a349c02e800720a6019c1f9800b0ae615ac1de84c5017202fc31f8a3302422182003c05d0082004c0228ee3047a139c02c8e8908b6001c2a18153002e05347ca405989ce00b402c9159059a028202ecffb005a010400280630a0e01742428a3480c702b4358405d800a2872020cffb1ffe00dc6f1802d081e141c06f8005006e378c7ff840f008a3b8c01d80cb00f61a8c36890bb02ca3ff201bc013008a3b8c00280b506b63a2440684590012001c4ee815301f23e5450d87f7086500b67fd8037005a3fdc0098ff9008a3b8c693804101363a2400380c708824aac0a984031f2a05047ff40419ff6004c7fc8ff708d6378c0d880131ff2011477180050076032c02e807b1fea1ab43c88489087a11046e58e88806f1334014802d806e00b40098ff91fee0104369877b0bee13bc7fe84f31f2a47640a640419fee3d140228ee301a200140c140379e8a3fdc0098ff9008a3b8c0028de3007601040d88037043101067a28ff709a63ff201bc7690eda435c3568855217500b67fd843d00263fe4220843f1d12372c7fa40139ff601a401b800500263fd40208de323fa1ab43c886a30ec645ec065806300d200b474480ab00f23d140949247003a3e54043808f02c23ff2047c46500263fd4049915d04a2030423c9001087617c412c8fe906723fb421e823280f301a403c800500263fd40208de323fa1a8c368818280f3011477180cf01a20f4a034c0131fea001403486a323fa01046f14069899a004c7fa87630da20d647fb80db1ff90106016835b1d1100b60098ff5005a13340208ff71ff6031c222835908ca0ff486340418082031c7fd4041805a13847a28ffd08ee13340228ee3000e054c7ca8ffb08ce02c2016c0451dc600b47ca8153000d00b69238f451ffa011477180d100263fd40028ffb005a00de0938ff6805b0ff423282fb09a61b6c3b687f880270114771800500263a2401681271fee3fec00380c702a63e5405a8de3036212ec35192471e8a11c47fe401380b24832003c09d000e07fc0038fed013a378c034801300be011477180fb01a63e540688f45000a151c01b87ed043e088c17940378186491a003c09d1bc6004c7fd8007081e079c7ff4007813a378c034801300be011477180fb01a63e5404780d11e8a001c0678ffb018e010400280b30b9e11048bd8ff90d6a05e47fe8fe908ce03fc1ba90011fe6059c21d4013813a004c6f180050325004e01b8de3008a3b8c07d80d11e8a004c06780691ff6031c0208095000a04c42e980790d461a943b1916f206a3fe405484771fee1c1c43b40fb9ff6031c0228ee30082001404e8de301f63fe480f903481f702746f180691ff6031c0228095000a00b40938ff7098e1a8c3688ffd05f600a47a2409d816a01a67fd80451dc601040028ff50746201c6f186b322b61b2c03483fd1fee02740cb80fd096e019a034cffb1fea201c35986cb22b600141d18de3008a3b8c0208143096e12e40cb80fb00d23fdc04e806680d3201c359875f22b61abc222808500d204741c0835901560ec43478651031a164c14b8fa0832f011477180d101a63d147ca87ef248e0cd47fb4143900e1acc36580c70082085400980fc823b119408e409d818e01147718041000a13847fe8f4501b60344369916f0d92201c04e80fd1fea10f425b80531d0d047622283fd009d036e0228ee3000a133427092c51e8902a605481b0806f378c7e0800520b23fb2016c4cd008a3b8c002802d015213847fe8f4502ca42ec86b86a90b9e036a016cffb01b6031c08e8ff708ca01147718041099a001440f807b0d9a44fc35186a50ec645bc1f180131ffa00b47ca816102a60d7c742809d0fda050c25b84ef087a087c1908d8f1d560f0c37c8336805b13347fb811d018e00140228ee3008201ec23286a30ec60f8c00981971e8a3ff426e8069010a024c1ef81f308f203040168251006e3fca0f9cff708ca133400280451dc60104063807b0d461d8c1f38069010a40042178fff03e63fcc132803683e7349c8e3853d021d065e002881f21ae060e17d8ffc823b02d40d840a99ffa047405a80a8823b049c08e90c309de3fec26680451dc6001423384e106863d1208ec127099a11dc2288ffb1d12) (ReplayFast.packedGroup 6 0x2dcc2d780110156237c4868081036a02c62ef80b1121a2c5417f8b57025a027c08d83db1e9213b4167880b06de49d2059c5df0ab902ae4868711162a0bfc24380ab164a0d7470785650c6e0cec10b84251c2902ae10282990ca6144c2f782610ace0972054d23b1e1a132a053c90d093902560048b1280cb24340d589f28047243417f806500ce008c7cc89f88047019401182ff00ce3e644e6402385fe3e64004802300ce0194510809501430d342f4820b239e383c93a8279140e053c36b810b147e04fc677409580ca019c04a8a470046288452989eb0526276421b80a109ce28dc0538a3f093614bc00888310322281c528929b0245029e4ec885f042e07645038a51065a0e2409140a180ce019452989eb0dae0ae439687c30e321fac00889d9106206445038a510452185c091409580ce01940118a2114a627ac149885f0c861794166896d1ba6025451686d7021602840da84bf146e062422e40a1940e2764528821b040a3bd430a8ef2812b179434d808f877609a2011c20f0046019c03282ff14a60d3442f843d121a2864004828f11a6291c08183a9011e10b4528894f0f7a139c19687c9146e009c008408f8dae042c1e18f168047019c03282ff00463e644ec402380ce01941078a5300120264033843d014e083c049806513d602540c482b1086e12fc50c848500460e8427388ad011e0042011ce3702760afc51f856500450256032800900ce27ac14980990126025404c806700ca286424280a1148e040c3f940a180ca019c00489eb1432121405080ef10be02648a280a904f608bc38d8789089a0e84265886d115902a6032806710be0bfc44982f10181028604c815b0571025604c806700ca0044004809309ce023e51b809314320e5c2cd842880cb24341bc806509ce002403284e9011e0d1404a8b25121a0d3438880d500c61b5c08580a901420fb404d40a189d2243458a80a116be409c24840a189564b3423a4095921a0194274808f069a0024388834501aa018c0798301170202ac34e809501322e5c5e480a1177a476415440ab921a0194274808f068a0c045c0806301e60d34004871101aa19f417f8bc901422ef46e980ab002204ac0c483cf0e5a1f7413081b5178d02ae032890d011e035444c40a1831e0f3c39687c30fd6027644c8010811f002403284e9121a023c04e88df0602240a04ec06509d2002404780b1121a02748b990cb09ce007402986d70152028415480ab19f20eac5b383011779028603284e90012023c05882ff22e6139c054835b01261b5c8658053003a1bfc031890d01360e9c04c8cf91e2e1c4491f828f06a609142c481e521160c5c035866302220e6204ec06509d2002404780b105fe243405080b3013a48fc14781ff040205dc1c981c701820fc427383c303c502ce050806509d2002404780b105fe2434059923f051e082c85c81ff040205dc1c981c701820fc427384e503c6005c8fc40b389d2243405980c706022f245de86e71a1a01d42738bb501862f1a063c0b309d22d9c5b986e71a1a01d42738b5f090e030e7e580a881670bfc486837d03fe080413a807702ee03047b683f103c502c60c28b328157243490d832901560c042438b73073a2d9a055cbc717920e745de40a98a4a2d32050c08f00ca13a417f80090c861afc45b809d921a1c4403180a70136026404a409b921a2cfc1808b96812b139c049c6d7114d023e03284e905fe0024031890d03560c1c182850911662c1c04786bf157a230c0538b090132024c2d281be812700240328d91026a139c453408fa1961bfc00e82a904610196004808f00ce083c180806511be0cb2047c06700ca083c03cc90d12060cb2033c009121a0f92032c009121a0f940048065041e018c486801105ca2c545d6806717460db43c9879d0dee023c148829500f22e02047c49308ba1a640c485130a1e2f1c25f8bbc80f30f543534067841e018c004890d00ca2c540798bad00222e3c1cb83db00ce3c7c2cd8bc880cf083c032890d171e00241cb84c922e6078a032c20f060a0c040048b3306020c14107800916ae046c008890d07b613b41cb806500ce05bc71c812d1f010196486800900222d5c1ed84ed072e48ec0328f8080cf00440048b5707b63c7c032ce3916e5018e0318301060a00245364063921a29e4183800914bd01560328b5d00aa2d2c031879714d6045c4f4406380ce2c8c03c8063121a2c4c14c806516ba01545a5807b027e29aa03dc7a90e8a0bb2031c063090e019c591806516ba01e402a8b4b121a2c4c535813f00f61d143d4866d1d962afc0bf8b3c80f70094400921080cf01ec03c8067090e069c073407b80c629ac55f8067090e019403c805500f60d8c169818907420f843cc8719076e2cf4416829e80f7019402a832280cf16dc012806500f2190c1a288b710ba01545a5806516ba125472287a91002024a032c21700f20b3455f8067090e01941f58b2321f608145358b2300ce121c032802500f20fac0c48b3d0c8601545a58abf131602641168e990e2e1c5429f88ff121a1a543a087d701762c4c5aa8b6b0532124c8a6406780f2177c32190db00f201941f58abf167a0154535898b013208e2032c1d900f21794321896d1646243458982990c9e2c8c24380790c8601545a588d9239e2afc102832d16d60bd42898b5500fe)) (q (ReplayFast.packedGroup 6 0x191c33c86450cf6190c46e897d134202ac38d861c8007222c0428089069a10b42f1897d01561d24053891d0262084c001867f0c8e032c67188dd029221a407c8cf28007259c4458087011602144ca8e830f5e1bdc7b288dd01d6000c2868519031226841d6844a814f0d343dc80a68157222c04380850dea3d94053c8dd0c8e19fa04fc08501121bf204bc00911b901e64c787b880c700240ab40578742022c04280890c3a26844b983bb12cd00360318079001a0c0418280ab09d6008c02b83290b6216cc274890d04b648bc03a80bd07f2025c5a8899107b6046c0968ec8812f00341808305015601e4917834509d6015c329832909d2143c04b8b2316962d5414c87fa812f015c2878023001a0c0418280ab0b6213a403c825b00ea0fe4917834509d60ca42c8890d012a0f6c08d810d1632298c005812d01ae2d0a04acb410186299203cc00d06020c1405584eb0046015c19485b30b2213a403c8b6516a22d142678b3880f300341808305015613ac02b832909d2143c03c809116822cdc0938096812304340578b3480f32d2c5aa80e51679018e0068301060a02ac27580230ce2015c32983290b66164427484870016383c031809100f22c8c5a590310381024658d8b4f16820a6424a83ab068d01e62f7800d0ca60c041ed811b004e1f2c3e887bf0fb21e8c4d9904109ae13642788b4280c7144c3298b1d16ca2d441628b4480af008c0068301060a02ac3388e0f001a0c0418280ab004616c42758b47163e29a44b4800b06a212445ac400d801a015c04a83290046164448684e909d6018c2d985b117522f045db8659024a2efc0c7825b1591018e2d88b9c80af0254183800d00f20042006c06309d6029c04f8063012a042c19480230b66024401185b309d21644486800d16f62e9c5cd865107b60db424987990f261dd43cf920909ae40ec099841300ae1e941d08b9321e22eba006c2ff09d203cc2aa80230b22243428780c317322ddc2108189031e2b141a6828f025a0be443e800d0bd212145c840c3875611b491840a780c6029c01140af87521bac3bb8128814f19c4707409f80c60254011890d0b6629cc01185b30652024427484eb121a002c04f80f7075642cc1bf409f921a29c2048c4e9121a2eec5d5867109d602445d0409b921a0bfc0fb821d003e04dc88c406380c60254183817d014e04444868bc900162ed404d8b81027e03fc04f90df0c92485a04dc90d012a0c1c0058bb501e6008c0be8329014e240c17f8e19068a0d941ae80c3175a230c14681e7018e2f1c3148fad07b6026c057841b016e3c6204fc90d060e002c5da8bc906520c8414a813f01fe4a4486f8ee7178e0d441018113013d03fe09f832101e60c1c48687450e8e1d2439587970fba1bd407f826102b206245e3809901d2045c5cb83bb1745027e486800b176a008c48185550b220f745d683db0936478c2898bc7013e002c186814f1f7505f62aa81358b6a008a04ac023121a04d45888095160d04d62c685af00ca02aa04ac90d004604d42d984e9012a2c3c2758b0d021a2c2a09ac135015505e615582eb067d05c61ab853b081606e20b3c2b30255040e081814282c333dc33f415f854e2b020add2110ffe1ca415d81358d1a04aa093c135024d054e69b80cd018a36320a3d1b90012063c0224145828a051c503414582a628042c68145140627f40a1859707563f1c3e2879b21de13a44ff4145828a28040a9c1470e16281a0a3c68d140905162758069140d050e08783c10e1628620a0c293102504de1c883c8826310b4164412b80aa2dca084c109087104a62cd9082824f1684135412181f204fc90b8904823b0a3c22781a72455035e0a7813f1e5d01260c78511052a08148c2889b12a61cb439380490e321f743a0861d045216fc2e19151018a054c221826508de057c8b040c181e6482c2eb40bf9d8a23bc880407f851e0d341b0918a801b3c6c0068ecc807f0b7c554400ba336085c48680bf0daa0cb423a800b00fe03044b486870d1205f430082730c6a18ac27d8171029600740188435219613b426580192112003c2da837700460b6201cc039007e3ac205fc2f1017e035c486821700fe11e43f28689001218d43158225243a0dbc1b98375005e0074865821d003a00bc0d985450a71035e4868217069a051c08e8121025213e409382f1086239c40cd80d6824f466c094834d024e41b4315884a825309e48e74127842e047409084f9086a00c40a541218966052a08ec34d09f613f4246862f096242e423c81cb08690446486871081ff0f3c4868b8081fb2d7c55685d7176903ee5608af501f62b32067c0cf159903ee149830102360ad439786df026d016615c890d052627e2022c04513c61c2c02c4045a56a01144f540e793d21a344f589dd01f6039c4f240fb8d1a16344f540e789d613a44ef89db082a2782072c88f11a21baa022c9db008a16344f2404589d213ac4f0804513bd037e32b825e81b70d2c04c92a481b30c4c52840d3944249644e640d1885e1d32067c4831779032e33d8631068102ae00480230156237c40140c786ea1a22061c36501630c3434440ab8012029c011859116e616bc00880ab0bbe05144868711162a030c90c8601018e2d5c09680b10236073403b81db050e13b474e89a51b95031e46f81b48187008c05380090b22) (ReplayFast.packedGroup 6 0x241fb80df099603bc02b884d00c500ce39483eb031200cc018845700f500d602a8009006a06048a280de806b015403783eb035a067432f8661025a062400586690012032c93a834506de00d407780790a8e04240118815004a056a03cc3eb031219a4004806700f1032e02a806f07d606b40ce865f0cc204b4319800b00120f14085854b006a07ac0f3835c806b09240a791c3006901be02a8633019617942a890d100dd01ee346866900f5032e1dd80de818f177c21185ba8187177c2dd81e70aa10156063890d0356030c334800f0d1a0f44557800900aa48443ff87290bae2912063c90d0356002428440c3921a06ac8d7832c817b002433492110ffe1a34394807b80f60152059c29d07f502be289837081572b4c3468ad0813b25fc0da8009169a06545d182930d6217b41ee83511c322f9410f897f1902057412e85130139000e0018498814f000c8d040a1800639f204fc0030d41025e0018284812b318c572820517b902463a09107027e040477340598cea0cba022c657008a01642808a3880b3023c2748045001200343858c83063e16344868c9d05f22ebc09682c2808b13ac02280910a5602544868657001201645a14095811e002404a80970b1a13a45ac810d169d025e0478009012e027a04ac095011d027e00682b6812f023c0c7858d09d22bdc0868aee808b0114048c00916ba24345d98293011e13ac63783ab147a0034792404589d60114275852b0cae17cc048805980b2383c5f04091811e17cc048809589d21634517810d14750246004800d0cae02442748e0f012e2e92048c009001a023c1d585a109d614ac149889d00120034274812d064a0f0c80c811b1541011604785a1001201142c68b5909d20c9428780910129023e04781dc812f3f6c7b78b78811f1a3428f8c2c81170d940c340899baa009a043c00d004d01ee076816680b3303c63581ab18e20c7c14a80590b1a31b44098ae9051e0d34413818910fa17a462183c3075212148334059855e00345114049829e053400e8178804f0024013804907b2009c02480d300f6002c06c8a3f144227345288a5300b2188c0a1848508921e0488390b5027604fc2b2814480b3294c013804901a601ec00580d9147e2884004804509ce28dc24d8143090a11243c28f93010d012603d8027001603645108a51059a291c2888a530286040c1d4876b10fe14ca013c009139a028403d8a51009205141a288c3148e009c004804513b210dc02c404980160024013804913b201144e6807b14a228fc09f929113921d22024c027001217a40c5810b00160c844e68a3f027e436c0a78cee804f273403d8a510012011442d80ef0dae00645238027028a01240c589d8804f01ec52880ef00121b5c00c8a470a22139c51b81430c8a122c21b8a53020614d43de87c9004e021202cc0590e5a1f0c08181468093000c09180490b22008a043c90d13f101ee00480450112291c045814500f6062405386d7079e1c9c883808f012e027c04382dd147d029e03d8189001201140458145052a0224523885f014e1cac02c82b301de06b40ce859f0046151c26540a78112291c2ef807b139a022c0a285190f52023c00584e7054228fc51b84170411021e4e6808b028a04fc03d8089148e177c28c885f054206d420b9063146d01ee04789d90112291c25f859101d20e844e68a5300f60eec0a18a21090a04543c2877300e2139c208801107b628da03dc089148e03a41d089cd001201140458145052a28b436b8087027e46ac3cb807a813f0224523800901a6209404940978112291c2ef83b8811f022452385df0559022e04480b3148d0226038852b026a24344fc80110012011414989cd14a6217c40989d9069a178c04481b5146d02260048045052649d4516923909260caa043c00b147d0216418801080b72cfc53680991581015e02b82c100b6145c08581070c8a197483d405781de062417f82c100ae149c08584e703d616ec02d810701ba0afc1cb81e903c6018a03cc2d302b5018e0ee868d002230fc0d78b330bde144c45285bc80af0b0408581a70bca023a001c057000601e402b80630006021c908800911ae000c486836311fa06240d380851151021e0018009121a015c3348087060604aa043c05711f902160018085011208b4909898680c7015c031800300f301a44ce406380121ffc39486ef121a000c043808511ae23f4181898710ca062407783eb0ab6221c7b2897880af1a34001c003001213ac043808500ae22fc420800d10e603cc03c8909027a37544744057801213a402b886309d2002402b882309d2002402b800d01ee01e4031879d0e623e94435813d10cd018e07b84e91f6621e202bc0570de21cac3cb806301f212f43138493056a00344234063808a0db44624057810e02147b2815901ea0112001c88b000626e44e080a7115e015c4be8097010e02140448f650de61c643ee85630455015e44580a7115e000c4dc809f1342190c031808701160214044800912da237448e92910e8e1c643c387dd00ae08b446485c2814f027c4d0864300c6436a04fc063000626e475c87df013e22bc1a680ab094625f204fc09f012d000e04b888b000622bc043808501120abc0ab80a7068a24743dc87470e921c643c386f50c3a3d944d0897d00ae130407440a7800622bc33f80850112))) (q (q (ReplayFast.packedGroup 6 0x190c32085b5040101764868177007218ac13b404f8072008c33d8067009e05dc0e8890d05f9013e01c806719ae009432086430046331c6698619196626f43238013019a19ec33c8201198601ac812818f049e091c42c808119a20b8c17384631996330412b8163012d00e602e803900ce335a01cc039043e017c323804f0aea15c40ef81d5008e01dc0368d7100d23542036c647080a35a46a6806984b2003436e404f80464b0401c821f00be01746b7804f1aea1604036404f8c5a18ac32385ed04b2184c2c2828300f21c8c690917b110a07448d9800d1aa500e60e1805f00ba190c33d86410c8a19e4323807300de15d42c08d6f1aea0964234861300f2348444281d11eda0b6c1258d5300723574676845f058e109c7c68445009e01a406d40798c260964321864500f2102c6ae83c3107210f43718cec80f300f490a86ad0f221dfa037c07300be0174036857103be0754023807700de35a42028d7080ef346c68e406f808e190c31686450cf2191c0378d631aa211cc200800d1ab20a041e186a30d4a10f43ac916f008633ac42c85d51ad606dc1c2841f0b7234e2037c6430c82191c202861300de3532039c05f00ba190c320864719ae334c2b881df03aa33646648cc30c2601be2138069204901b682f804680bf01740118d471a8a331c2ba8d41080a011a02ec05f004601740e880511a79017e02f802300ba331c6a2840f0aaa34542fa86ab0fa601b202fc02300ba18546a2405d80de017c30686191ae2160402e8d6280bf017c037406d8b5606a42d3405f8c8619140238059080e103c6b18d5922b216041e1883900be35c421e8ceb00da3472037c6430c8a334c30c804700b2100c6668ccf078620e48ac8581087a32f402f8cd9198601b612c86e280d7330c2988ccc80cf077c02a40638c82191427084ec80c31904321800e80bb101c023405b80a2354202cc40d0812334a02bc0511a9501560288cc880474acc01180518c8e0034321864100ca009a011c62b0c62014401183752531008e02881c900450146011805103ae076c6a9807300ad014602a80230c5a18ac02384d107e2162c0f8805080ab07bc321867b0c82191433c86470216015202bc62b05dd008e01186410c8616d2011c6430c82003c011837b1aa50156188816080a333246a884051a99011e28f83c1065200245998a93008e3064087800b01be30b40908bdb009b0d144618020808f043c00580510a3201345ed800916662a4c1948c2d008e26940c491850e4e024424d8104808f2a4c0238ae1181602640268bdb185a04fc0048b33121a02245c7405180122ccc0268bdb052a011c5708a930652077461f80511816002c61687370209014600c887101de004428985ef09bd01361a2804703ba043c1b2830f07ba002c93a8c0b0a0e30b42ef849b187e20c42b28011027617bc0574047859a043a020c061089e10ac008403f8f3e1ccc14988b502360b842af84d6806b17bc967402f8a1e144c658402b863a09da010ce0f00060094005800706ca243470c8027068a002431b833b0d4e02dc0a6801d0062028c21c80210dae024c0158353079601ac59f8b9718a63f6c625402b804a0024145805b007e3f6c07d8b97013229e2010c00b029a00bc93a84810d12179c79f40038cae383c001401f80b2078a001c9a712d20dcc486837506de163432b8641000e002428082bd08f6007c0158003249a010404d40038b1a24344b4836f06ea0dcc4d38f99000e0af423d801f0056195c280810f004247d43208241021e03c4004814501ce19fc2f5821f006a03840268077227234b4023815102a609544fa82070006148a026c1f702e2125c158824d01c500d602e806c803f163400382bd0172195c280896906ea0dbc00f4021934e25a41b9890d06ea0dbc2c68657000e00240068501057a02e423d802b003f0d6c865801f003a00840b981990bd633a2015c6570a02043c3208009065e376c92680410439001e038800706e6020c058401b804a009a003c02b003616d4003402b8cae383c486825b0492214200dc007121a006c0058319243200ac34980810a8e0e3c0fb8375021100ae90c85190bbe04640618e9d06ba1aec344401b8a3202d406340079f32008c0128007121a177c6e986c1259600440da83190d260e540684007804a3e64008801b069a17cc14785e3011a48fc1b48539036a0c3410881cd0056008c003402b872a22ea00dc0251f3200442db8009004600d400d835d208600ac02a81ff009a014475381b3093e03140b4902306aa46ea02ac1892086074c0bb86111c2e0b6c81180c906aa46ec5608afb160a05d4413402ba08608040fc8fd3009a1844753911d2045006e01a80231f320094004828d06ea006c7e9926b121a0b5c0da80cf0c6e00ac04081cd0676007c017814b014a06ec8ca8ad2805704b4168401b8046002401681cf00aa00ac00d81b280ab0dd40128f99002206d4059830d01a100d67cc800e804b015416680248067230c1b783dc804b015401288c306de015a012c03300aa190c005800907d600d403180250bbe1464150839b083205ec138874a804b015401a802500c60fac0c480670179018e1b3805780661a1a01ace0f0067015403783eb0cc2192431b800b0cd2002401a867d0bbe15142a48025004619bc3ff80330046062432e865f0c6a) (ReplayFast.packedGroup 6 0x945ff4059804a2e0202bc02517c901560128acc80a700945e4404d804a2a0a025c025158101260128a6c807700945544027804a2a7a00fc0250012121c55c800b000a0124013803301e60aec393801f09ce326c24d803b17fa04fc8bb890d06a22f1c1318655007e004201dc02500760b345818027157200242438345121a15944618bc7027637c4631401f804a00242438ab9004e00cc02480f305761cbc3cd8c81003e0db45fe8e1919350126012803b004e01240268bfc809300940048487157203cc019800b000a00ec09f918f0e4e1cbc3a086f5059a3b9c0b68158807700940058005157201245fe8009090e009c01d850a809300944868bc7001600140018ab90012121c70c8c9b0936009c2eb8727254e021200fc0250016001400484871572007c640402f857e001200ac3a7008d000e558800317ea00240058005002a3244273803b005d005600580050936000c5fa813f00122d9c14a8027007603cc48282b506a21c9c3438263121a1924008803f1779000e0248003002901260278014805f00245b38c77003f037c09040159562009c0048b6701e600ec0108bf5001629d4002400380122d9c65989a3121a2ef41b2834500a2002c1ee8cb10aca0014648849b065a00440178f930fb610ac02440018e160e7c32b868709d213ac00580091c1e0c7c2c680010006012c05a8d9f00ad000e8fa89a70cae1a1c1cf8e0f00aa0924186800b1f5a00242748053008e13ac1ba800308b20054868801e80a711ec029405786ea07da02ac6570d0e0dbc01c85e90005007e32b801f03c60bfc48685b1000207da015c00b00090006000802a80a7000413f40518002486a027c001239d012e000924c808b00044b6404394f21954554403d8002072a01dc065010d00e6000867e80670024006402d819e2f245de83af1629008e5ab80f31551005e2cd8046801f12140234005921a023c0078045002e327c0028bb500122d7c0118af9010e16841498141197e3d7c008872d0e4e329432e87c30e8217ec899868507520d441b28c5717de06f42544023801e011400b8c9f000a1684011834d11b6315c1d48023001e011400b8c9f001210b40138ca5133603f2011c00f008a005c64f800916be2ed41498c71011e0eac0438f25004d005e002800f008a0b34004801718ae009c07e872d0fba008c438800100220eec00685e515f22ed404791cd12da2fbc0198261191202a4652811b07b616ec07481eb1ec5008e0048045001e009c07e872f0f362d7c55680f3002e315c6388fb30066322200bc045001e0b3457c8045001e2ab40048b5f176a005c63884e7191208d40134017811e01140078aad001200140cf87850e5603f4013400f8d1a00160228025194d00060128005001e1904322864703d245cc865835b00a607d436b8679004619ec12786430c820b1c6788cf519f20004298822715f50016028800f0c8619146a88047000a10242018d4b253e3532002c0231a7a003c32186411aa607b42da8d1703c21554002831b06b63392007c0470072003c01186430c82191400b8cd3198a00b4666803b03f6330c2da816b0aaa4abc18d8709197a1db441c8859199e33442328385008500ee3218645002e00b46668cd31b3e0e3466784030076335a016c01719a6102466b802d007707ac02a402d802e334c1fe8ccf0812335c32186410b6a15bc66c84690aaa00e4066800f198a330c03180a71982059466a40178072003c01186430c82191432392c1007634bc00b8d59080201646b18d6f0b6a155402d81eb00c6347468592b122761a8c8d8812f021633fa00bc00f007634bc01192c10c86190432286790c8e0f0c00b803d1ac6101c6b785b50aaa012c0f58d9f1aa20e3c016845b046e467469c8cff1d1644ac09c404b8c8619046b785b50aaa00f46b1800f1a5e00e43228d1d25620c6c3848ceb0eda21646b5838508d6010e27684cd07d100f632186450786003c69780390cf20e3441c8d9f25aa33ac2568d1c807700e400786430c8a102c202840f007634c46948d2b078620e40d280ad087a33846898d3304b2184c371403b880a102c01c86430c8200ec44285b503d6155402b86430c8a19e432383c31b3e06941c7802d1a9a116c11b800d126234d467d8e8b2256483a01dc03904aa102c00780230c86190432281fb03ee16d401d80771a320e3441c80ad00c6071466f8d231a3e340c678846902ca107201dc55504aa1014205802325824ac4380917d2276449c8b786a3236200ec8b1856f00c6357c68384690142356a01dc6430c8a191c1e18017051210f4021803b19f6339c09788591a1235848c184631aca027c6aa403b8c8a191c3218289078619e441c8541000213840978cdc8073003c01186430c8219146a28cc71a4a4b0401c86a32276011c2058405081e34fc6a08d47034a02b42da8d151a92417201cc0230c8a191c01c807d0076042c67a40398046012c69f86430c8a19e420283c31a820e3441c81c50a8233d425a84e1025e3412007c0390c86190401e804f001e35ba027c1df00b500f601c805d00be00f402783150101013e0ef80610046351c69082211a7500f602f81df00ba008c02792c1007219ec33c83150102091c0338d471a4234ec01e825325721c8c8bd807d0096417c1fa8d5c80cf190c32080250e19017e02e80230072)) (q (ReplayFast.packedGroup 5 0x3e004805f001a00142f984e7059a0164039800f00050096000834d000a00a439786f500560094010911700b900a6004800100be006c0068005231e2194018802880470004011801a806309bc03f806c8053013c02e40178012005c02f40238012017c1a6800d000a00ac01285f30042037c00e86870e4e1cbc1a887410f360a8c02e801500ad003e015849b0526219432a87270e664a9c34c910b00221444007401d80720ad200cd24b0546016200bc021000a463c432890d00b1005600a84c28027194c0048049001a126c01f40058002001400483ee801f0c9c00f400589d603bc27380090036008c015807d0936003c024890d00c2004c00f80050106006400885ef0a2600cc00b857700c5005e275801f0bde0124002802b068a0d942b2813b24be1fdc057801d0062132c03582ab07420eec00b8203005100ce2f7802b09d60a4414c80630d4e0cec09d87f7040602bc265806b07420eec00b80299276000a002c02b09d6013c002401989d601ec196401380e213ac01e84e70036008c030811b0caa012403d802b0936004400383b700ea022c03184d7053204fc3d087430f4e0cc427b8203082e212c3198fde801f13ac07784e70012006c011802b093601f401980f3121a492c021811b006a000c1668083002614640388011002e00fc01b87270ede377c0c480e9134a0e84034800f008d004e166914509d6139c486802b003e00640348013083600a432e883104fa04b402682051ea900a6275800900220e5c01b80291ef500d6275801b01e6139c486924b0526010c004807d0056008c019806f0e6a442c1a880350106050465f80110e5a1c9c32e8831109e1f743a0804d0112007a01ac4eb00ee00ac027842d00d2007c1968511006a0042037c29309d6139c00d8023093600cc39487f1197e1444041842d003d017e015804f009200160028063027e01ac095803d059a121c001805f09ce01bc24d84af088d017e035805f0102125422340478822011a045c3db008d01062d08046802713bc21c400b823a0102002c349004a0234001806b0116007c095800b000a106c4188011002617bc25783cc811b023406f8e0e811b179c1a4927481130a5405f4039852a0a4c02c40258bd200e2001c0250005010e0128042805b00940164023804a008a043c025013901060128040810b009404a4083804a057a01bc025006d0046012801081030094961407d804a05ba03dc02511bd01e6012890280ef00944464073804a2fb2037c02516ad01b60128b9680d7009459f4069804a2a5a033c025157501960128a5c80c700945924061804a2c5202fc025169901760128bdc80b7) (q (ReplayFast.packedGroup 4 0x1c00f80030012002c00d800d000a2434007801300aa014c03c832d0022144c01685ef09be1794022805880270024000800b0006001c007890d0056007c00d800d000a219439687270e5e1f7437a801304920cb40088513122a030488b84f510ea016a009c95502760302007c90d0056007c03d804b00c204ac19680110a2617bc08f8063068a0d944aa86910d12497c1398d94800f002c486800700a2035403a87b10161000e00580090002006c0068003001e007c03280090092004c486924a8027019c034800510ca1cb439387dd0e8200ac010841b009a21d410280bb0021003e0328069001201240068005121a492c43287270e5e1e6c01580710022004c01d84e7002a021a001c0010036000c00f8009001a0124002890d24962194393807700560cb40da8011002600ea001c00100120124005806500360034007804d068a2434461924b0006019c14980411ebd003e03b8005231e1cb43ee832d00ce0984008400b8002003c005804f00d1002e00780010036002402f800d000a005c396872f0fba1e6c005801f085a0054013400b80ce002c001802b0a22106c2de88750bda25740084017a31e2194026807f2495003e004800100360034012843d002e009421e80010046006c00280290042003a014c72f0dea445c017813b02a9) (ReplayFast.packedGroup 2 0x78001000e004c00180090016006c006800500560084486801d00721cb4393872f0fba1ccc3a0879b00220d441518019221602ac03984e7022e021a008c01f0d12098c2f680110a261e2c04285be801f001c001800b0002002400740138002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31641 : (runProg 6 (evenMask 217) (s31641,get4 s31641 0) p31641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h96 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u108 (R u80 Z2487 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2493 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2498 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2499 80) 108) 112)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,Z7596,(R u1 Z5 1)⟩,⟨(R u84 Z1022 84),(R Z4820 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1822,(R Z5653 u100 100),Z1822,Z1822⟩,⟨(R u127 Z2866 127),Z6831,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4102 u78 78),Z7776,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4976 u78 78) u120 120),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2033,Z5784,Z2033,Z2033⟩,⟨(R u127 Z3255 127),Z6923,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z465,Z4362,Z465,Z465⟩,⟨Z1397,(R Z5307 u120 120),Z1397,Z1397⟩,⟨(R (R Z2347 u111 111) u125 125),Z6162,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3500,Z7128,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),Z4590,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5429,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6719,Z2658,Z2658⟩,⟨Z3671,Z7276,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3974 u76 76) u78 78),(R Z7647 u104 104),(R u65 Z23 65)⟩,⟨Z1077,(R Z4857 u76 76),Z1077,Z1077⟩,⟨Z1895,(R (R Z5677 u100 100) u120 120),Z1895,Z1895⟩,⟨(R u57 Z2941 57),Z6857,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4224,(R Z7818 u104 104),(R (R Z294 u72 72) u78 78)⟩,⟨(R u121 Z1271 121),(R Z5021 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),(R Z5829 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z6994,Z3339,Z3339⟩⟩,⟨⟨Z518,(R Z4470 u100 100),Z518,Z518⟩,⟨Z1447,Z5336,Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6394,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z7158 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z899,Z4687,Z899,Z899⟩,⟨Z1712,(R Z5470 u120 120),Z1712,Z1712⟩,⟨Z2678,Z6740,Z2678,Z2678⟩,⟨Z3718,Z7337,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4011 u76 76),(R Z7692 u104 104),(R u1 Z40 1)⟩,⟨Z1119,(R Z4889 u76 76),Z1119,Z1119⟩,⟨Z1928,(R (R Z5705 u100 100) u120 120),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6881 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4276,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1328,Z5206,Z1328,Z1328⟩,⟨(R (R Z2161 u46 46) u58 58),Z5962,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,Z7041,Z3386,Z3386⟩⟩,⟨⟨Z611,(R (R Z4504 u100 100) u120 120),Z611,Z611⟩,⟨(R Z1498 u125 125),Z5373,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2596,Z6506,Z2596,Z2596⟩,⟨Z3589,Z7209,Z3589,Z3589⟩⟩,⟨⟨Z943,(R Z4723 u120 120),Z943,Z943⟩,⟨Z1758,(R Z5500 u120 120),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),Z6762,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3778,Z7491,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,(R Z4056 u78 78),Z7739,Z88⟩,⟨(R u7 Z1146 7),(R (R Z4940 u78 78) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z5747 u120 120),Z1977,Z1977⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6899,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4316,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1365,(R Z5256 u100 100),Z1365,Z1365⟩,⟨(R u108 Z2224 108),Z6050,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3441,Z7095,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4542 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1580 96),Z5403,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2632,Z6630,Z2632,Z2632⟩,⟨Z3641,Z7249,Z3641,Z3641⟩⟩,⟨⟨(R u84 Z1006 84),(R Z4790 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1782,Z5543,Z1782,Z1782⟩,⟨(R u126 Z2806 126),Z6807,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3809,(R Z7547 u104 104),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3864,Z7605,(R u1 Z10 1)⟩,⟨Z1044,(R (R Z4838 u76 76) u100 100),Z1044,Z1044⟩,⟨Z1830,(R (R Z5660 u100 100) u120 120),Z1830,Z1830⟩,⟨(R u64 Z2883 64),(R Z6836 u111 111),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4112 u78 78) u120 120),(R Z7784 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z4993 u78 78) u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2052 u48 48),Z5794,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z6961,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4383,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5316,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6206,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3506,(R Z7134 u111 111),Z3506,Z3506⟩⟩,⟨⟨Z864,Z4603,Z864,Z864⟩,⟨(R u1 Z1675 1),(R Z5449 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2662,Z6724,Z2662,Z2662⟩,⟨Z3677,Z7308,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3983 u76 76),Z7661,(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4864 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1900,(R Z5683 u100 100),Z1900,Z1900⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6862,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4243 u120 120),(R Z7826 u104 104),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R Z5027 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z5853,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z7003,Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4475 u100 100),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1464,(R Z5355 u100 100),Z1464,Z1464⟩,⟨Z2556,Z6418,Z2556,Z2556⟩,⟨Z3564,Z7178,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z904 84),(R Z4699 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,Z5476,Z1724,Z1724⟩,⟨(R Z2690 u20 20),(R Z6745 u111 111),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3737,Z7355,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4020 u76 76),Z7705,(R u1 Z44 1)⟩,⟨Z1125,(R Z4894 u76 76),Z1125,Z1125⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5714 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1340,Z5217,Z1340,Z1340⟩,⟨(R u108 Z2177 108),Z5990,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3413,Z7046,Z3413,Z3413⟩⟩,⟨⟨Z644,Z4514,Z644,Z644⟩,⟨(R u126 Z1535 126),Z5378,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2605,Z6530,Z2605,Z2605⟩,⟨Z3595,Z7220,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4747 u76 76) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1762 u100 100),(R Z5506 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2751,Z6772,Z2751,Z2751⟩,⟨Z3784,Z7506,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4064 u78 78),Z7746,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4947 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),(R Z5758 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z6905,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),Z4331,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5269,Z1379,Z1379⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6078,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3447,(R Z7102 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z811,Z4548,Z811,Z811⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5408,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2637,Z6650,Z2637,Z2637⟩,⟨Z3647,Z7255,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z1010 84),(R (R Z4796 u76 76) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,Z5555,Z1791,Z1791⟩,⟨(R u126 Z2818 126),Z6812,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3825,Z7568,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7613 u104 104),(R u1 Z15 1)⟩,⟨Z1056,(R (R Z4843 u76 76) u100 100),Z1056,Z1056⟩,⟨(R Z1839 u44 44),(R Z5666 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u64 Z2887 64),Z6842,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4192,(R Z7800 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R (R (R Z4999 u78 78) u100 100) u120 120),Z1235,Z1235⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨Z3318,Z6972,Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4399,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u84 Z1422 84),Z5322,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2512 57),Z6286,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7145,Z3522,Z3522⟩⟩,⟨⟨Z883,Z4636,Z883,Z883⟩,⟨(R u65 Z1694 65),Z5454,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6729,Z2666,Z2666⟩,⟨Z3696,Z7318,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u76 76),(R Z7668 u104 104),(R u65 Z32 65)⟩,⟨Z1103,(R Z4871 u76 76),Z1103,Z1103⟩,⟨Z1911,(R Z5694 u100 100),Z1911,Z1911⟩,⟨(R u121 Z2953 121),Z6867,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4248,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1302,(R Z5045 u78 78),Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z5858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7014,Z3373,Z3373⟩⟩,⟨⟨Z549,(R Z4491 u100 100),Z549,Z549⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5360 u100 100) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z6442,Z2576,Z2576⟩,⟨Z3570,Z7182,Z3570,Z3570⟩⟩,⟨⟨Z910,Z4704,Z910,Z910⟩,⟨Z1735,Z5484,Z1735,Z1735⟩,⟨(R u84 Z2701 84),Z6751,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3752,Z7360,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4034 u76 76),(R Z7713 u104 104),(R u65 Z64 65)⟩,⟨Z1129,(R Z4899 u76 76),Z1129,Z1129⟩,⟨Z1957,(R Z5722 u120 120),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z6890,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4299,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,(R Z5232 u120 120),Z1347,Z1347⟩,⟨Z2206,Z6006,Z2206,Z2206⟩,⟨Z3422,Z7056,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u79 79),Z4524,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z5384,Z1553,Z1553⟩,⟨Z2611,(R Z6550 u104 104),Z2611,Z2611⟩,⟨Z3609,Z7227,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z998 84),(R Z4774 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1766,(R Z5524 u100 100),Z1766,Z1766⟩,⟨Z2761,Z6778,Z2761,Z2761⟩,⟨Z3791,(R Z7526 u104 104),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4076 u78 78) u100 100),Z7753,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4956 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3105 108),Z6910,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z446,Z4346,Z446,Z446⟩,⟨Z1387,Z5279,Z1387,Z1387⟩,⟨Z2306,Z6114,Z2306,Z2306⟩,⟨Z3454,Z7112,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z825 1),Z4567,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1637 96),Z5413,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2646,(R Z6686 u104 104),Z2646,Z2646⟩,⟨Z3653,Z7263,Z3653,Z3653⟩⟩,⟨⟨(R u84 Z1014 84),(R Z4804 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1808,Z5572,Z1808,Z1808⟩,⟨Z2832,Z6818,Z2832,Z2832⟩,⟨Z3835,Z7582,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R (R Z7624 u104 104) u111 111),(R u65 Z19 65)⟩,⟨Z1073,(R (R Z4847 u76 76) u100 100),Z1073,Z1073⟩,⟨Z1874,(R Z5670 u100 100),Z1874,Z1874⟩,⟨Z2897,Z6849,Z2897,Z2897⟩⟩,⟨⟨Z267,Z4215,(R (R Z7809 u104 104) u111 111),Z267⟩,⟨(R u57 Z1248 57),(R Z5015 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),(R Z5811 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩,⟨⟨Z500,(R Z4412 u120 120),Z500,Z500⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5330,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u121 Z2538 121),Z6370,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7152,Z3531,Z3531⟩⟩,⟨⟨(R u84 Z891 84),Z4676,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z5464,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,Z6735,Z2671,Z2671⟩,⟨Z3712,(R Z7329 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4004 u76 76) u100 100),Z7676,(R u1 Z36 1)⟩,⟨Z1109,(R Z4877 u76 76),Z1109,Z1109⟩,⟨Z1922,(R (R Z5699 u100 100) u120 120),Z1922,Z1922⟩,⟨(R u121 Z2961 121),Z6872,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4267 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5052 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2145,(R Z5866 u120 120),Z2145,Z2145⟩,⟨Z3380,(R Z7022 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z571 u16 16) u44 44),(R Z4496 u100 100),(R (R Z571 u16 16) u44 44),(R (R Z571 u16 16) u44 44)⟩,⟨Z1487,Z5367,Z1487,Z1487⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6474 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3579,Z7203,Z3579,Z3579⟩⟩,⟨⟨(R Z938 u20 20),Z4715,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1746,Z5495,Z1746,Z1746⟩,⟨Z2735,Z6756,Z2735,Z2735⟩,⟨Z3757,Z7377,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4040 u76 76) u120 120),Z7722,(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z4931 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5738,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4304 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,(R Z5250 u100 100),Z1358,Z1358⟩,⟨(R Z2214 u44 44),Z6026,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3428,Z7083,Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4535,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1575 u32 32) u63 63),Z5392,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2620,(R Z6610 u104 104),Z2620,Z2620⟩,⟨Z3620,Z7238,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1002 84),(R Z4782 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1771,(R (R Z5529 u100 100) u120 120),Z1771,Z1771⟩,⟨(R Z2769 u125 125),Z6799,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3803,Z7539,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4087 u78 78),Z7768,(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),(R Z4964 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5779,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z6919,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1391,Z5290,Z1391,Z1391⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6138,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3489,Z7119,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z4579 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5423,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2652,Z6714,Z2652,Z2652⟩,⟨Z3661,Z7270,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4811 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1816 u100 100),(R Z5578 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2851 u63 63),Z6823,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3841,Z7591,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,Z7598,(R u1 Z6 1)⟩,⟨Z1023,(R Z4821 u76 76),Z1023,Z1023⟩,⟨Z1824,(R Z5655 u100 100),Z1824,Z1824⟩,⟨(R u127 Z2868 127),Z6832,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z194,(R Z4103 u78 78),(R Z7777 u104 104),Z194⟩,⟨(R Z1205 u20 20),(R Z4977 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2036,Z5790,Z2036,Z2036⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6926,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z476,Z4364,Z476,Z476⟩,⟨Z1398,Z5308,Z1398,Z1398⟩,⟨Z2412,Z6178,Z2412,Z2412⟩,⟨Z3501,Z7130,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),Z4592,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R Z5444 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6720,Z2659,Z2659⟩,⟨Z3672,(R Z7278 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3975 u76 76) u78 78),Z7650,(R u65 Z25 65)⟩,⟨Z1079,(R Z4860 u76 76),Z1079,Z1079⟩,⟨Z1897,(R Z5678 u100 100),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z6858 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4231,(R Z7820 u111 111),(R (R Z295 u72 72) u78 78)⟩,⟨(R u121 Z1274 121),(R Z5024 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),Z5830,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z6995,Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4471 u100 100),Z519,Z519⟩,⟨Z1458,(R Z5337 u120 120),Z1458,Z1458⟩,⟨(R u121 Z2548 121),Z6398,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R (R Z7164 u104 104) u111 111),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z901 84),Z4688,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1717,Z5471,Z1717,Z1717⟩,⟨Z2680,Z6741,Z2680,Z2680⟩,⟨Z3722,Z7341,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u76 76),Z7695,(R u1 Z41 1)⟩,⟨Z1121,(R Z4890 u76 76),Z1121,Z1121⟩,⟨Z1931,Z5709,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6882 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4278,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1336,(R Z5210 u100 100),Z1336,Z1336⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5974,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3388,Z7043,Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z4506 u100 100),Z620,Z620⟩,⟨(R Z1499 u125 125),Z5374,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2598,Z6510,Z2598,Z2598⟩,⟨Z3591,(R Z7210 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z947 84),(R Z4724 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1759 u100 100),Z5501,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6763,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3780,Z7494,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u78 78),Z7741,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4942 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z5748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R Z5265 u120 120),Z1372,Z1372⟩,⟨Z2235,Z6054,Z2235,Z2235⟩,⟨Z3443,Z7097,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4543 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1581 96),Z5404,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2633,(R Z6634 u104 104),Z2633,Z2633⟩,⟨Z3642,Z7250,Z3642,Z3642⟩⟩,⟨⟨(R u84 Z1007 84),(R Z4793 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1787,(R Z5548 u120 120),Z1787,Z1787⟩,⟨(R u126 Z2807 126),Z6808,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3818,Z7550,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7607 u104 104),(R u1 Z12 1)⟩,⟨Z1046,(R (R Z4839 u76 76) u100 100),Z1046,Z1046⟩,⟨Z1831,(R Z5661 u100 100),Z1831,Z1831⟩,⟨Z2884,Z6838,Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4115 u78 78),Z7785,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1210 96),(R (R Z4996 u78 78) u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2053,Z5802,Z2053,Z2053⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6964,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4384,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R (R Z1419 u20 20) u32 32),Z5317,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R Z2427 u63 63),(R Z6214 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3517,Z7135,Z3517,Z3517⟩⟩,⟨⟨Z871,(R Z4610 u120 120),Z871,Z871⟩,⟨Z1680,(R Z5450 u100 100),Z1680,Z1680⟩,⟨Z2663,Z6725,Z2663,Z2663⟩,⟨Z3689,Z7309,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u76 76),(R Z7662 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4865 u76 76) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1903,(R (R Z5684 u100 100) u120 120),Z1903,Z1903⟩,⟨(R u121 Z2949 121),Z6863,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4244 u120 120),(R (R Z7834 u104 104) u111 111),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R (R Z5033 u78 78) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z5854 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,Z7009,Z3357,Z3357⟩⟩,⟨⟨(R Z543 u76 76),(R Z4476 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5357 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3566,Z7179,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z905 84),(R Z4700 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1726,(R Z5478 u120 120),Z1726,Z1726⟩,⟨(R Z2691 u20 20),Z6746,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3738,Z7356,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u76 76),Z7706,(R u1 Z45 1)⟩,⟨Z1126,(R (R Z4895 u76 76) u120 120),Z1126,Z1126⟩,⟨(R (R Z1949 u46 46) u54 54),Z5715,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4294,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5219 u120 120),Z1341,Z1341⟩,⟨(R Z2187 u110 110),Z5994,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3415,Z7047,Z3415,Z3415⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4515,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5379 u120 120),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2607,Z6538,Z2607,Z2607⟩,⟨Z3596,Z7221,Z3596,Z3596⟩⟩,⟨⟨Z958,(R (R (R Z4748 u76 76) u78 78) u120 120),Z958,Z958⟩,⟨Z1763,(R Z5521 u100 100),Z1763,Z1763⟩,⟨Z2755,Z6773,Z2755,Z2755⟩,⟨Z3786,Z7513,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4067 u78 78),(R Z7749 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4949 u78 78) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z5762,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z3076 64),Z6906,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4332,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5274 u120 120),Z1384,Z1384⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6082 u104 104),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3449,Z7107,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z814 1),Z4554,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1592 127),(R Z5409 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2642,(R Z6654 u104 104),Z2642,Z2642⟩,⟨Z3649,Z7258,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z1011 84),(R Z4797 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1802,(R Z5556 u120 120),Z1802,Z1802⟩,⟨(R Z2821 u120 120),(R Z6813 u104 104),(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3827,Z7572,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3895 u76 76),Z7616,(R u1 Z16 1)⟩,⟨Z1058,(R (R Z4844 u76 76) u100 100),Z1058,Z1058⟩,⟨(R Z1842 u44 44),(R Z5667 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2888,(R Z6843 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4196,Z7801,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5000 u78 78) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z5807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z6974,Z3319,Z3319⟩⟩,⟨⟨Z493,Z4400,Z493,Z493⟩,⟨Z1424,(R Z5324 u120 120),Z1424,Z1424⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7146,Z3524,Z3524⟩⟩,⟨⟨(R Z885 u20 20),(R Z4640 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z5458,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2667,Z6730,Z2667,Z2667⟩,⟨Z3707,Z7320,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3992 u76 76),Z7671,(R u65 Z33 65)⟩,⟨Z1105,(R Z4872 u76 76),Z1105,Z1105⟩,⟨Z1919,(R (R Z5695 u100 100) u120 120),Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z6868,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4256,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5048 u78 78) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5860 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7016,Z3375,Z3375⟩⟩,⟨⟨Z554,(R Z4492 u100 100),Z554,Z554⟩,⟨Z1475,(R Z5361 u100 100),Z1475,Z1475⟩,⟨(R (R Z2581 u54 54) u58 58),Z6446,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3572,(R Z7183 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z915,(R Z4711 u120 120),Z915,Z915⟩,⟨Z1738,(R Z5485 u120 120),Z1738,Z1738⟩,⟨(R u84 Z2707 84),Z6752,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3753,Z7364,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4035 u76 76),Z7716,(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R (R Z4901 u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,Z5723,Z1960,Z1960⟩,⟨(R u57 Z3033 57),Z6891,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4300,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,Z5233,Z1349,Z1349⟩,⟨Z2207,(R Z6010 u104 104),Z2207,Z2207⟩,⟨Z3424,Z7057,Z3424,Z3424⟩⟩,⟨⟨Z657,Z4530,Z657,Z657⟩,⟨Z1564,Z5386,Z1564,Z1564⟩,⟨Z2612,Z6562,Z2612,Z2612⟩,⟨Z3610,Z7228,Z3610,Z3610⟩⟩,⟨⟨(R u84 Z999 84),(R Z4775 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1767,(R Z5526 u100 100),Z1767,Z1767⟩,⟨Z2764,Z6794,Z2764,Z2764⟩,⟨Z3799,Z7529,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R Z4083 u78 78),(R Z7754 u104 104),Z141⟩,⟨(R u71 Z1171 71),(R Z4960 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z5775,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3107 108),Z6911,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z452,Z4348,Z452,Z452⟩,⟨Z1388,(R Z5282 u120 120),Z1388,Z1388⟩,⟨Z2310,Z6122,Z2310,Z2310⟩,⟨Z3455,(R Z7113 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z827 1),Z4570,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5415 u120 120),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2647,(R Z6702 u111 111),Z2647,Z2647⟩,⟨Z3654,Z7265,Z3654,Z3654⟩⟩,⟨⟨(R u84 Z1015 84),(R Z4807 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1813 u100 100),(R Z5574 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2848,Z6819,Z2848,Z2848⟩,⟨Z3837,Z7588,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3963 u120 120),Z7637,(R u65 Z20 65)⟩,⟨Z1074,(R Z4849 u76 76),Z1074,Z1074⟩,⟨Z1879,(R Z5672 u100 100),Z1879,Z1879⟩,⟨(R u64 Z2898 64),Z6850,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z268,Z4216,(R Z7810 u104 104),Z268⟩,⟨(R u121 Z1265 121),(R Z5017 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨Z503,Z4414,Z503,Z503⟩,⟨(R u96 Z1433 96),Z5331,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 Z2541 121),Z6374,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,(R Z7153 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u84 Z892 84),Z4679,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z6736,Z2672,Z2672⟩,⟨Z3713,Z7332,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4006 u76 76),Z7677,(R u1 Z37 1)⟩,⟨Z1112,(R Z4878 u76 76),Z1112,Z1112⟩,⟨Z1923,(R Z5700 u100 100),Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R (R Z6875 u104 104) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4268 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5054 u78 78) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5869 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3382,(R Z7024 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4499 u100 100),Z599,Z599⟩,⟨(R Z1495 u125 125),Z5369,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2587,Z6486,Z2587,Z2587⟩,⟨Z3583,Z7204,Z3583,Z3583⟩⟩,⟨⟨(R Z940 u20 20),Z4716,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,(R Z5496 u120 120),Z1755,Z1755⟩,⟨Z2738,Z6757,Z2738,Z2738⟩,⟨Z3763,Z7382,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4041 u76 76),(R (R Z7724 u104 104) u111 111),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z4934 u78 78) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5739,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z3048 121),Z6895,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R Z5252 u100 100),Z1359,Z1359⟩,⟨(R u108 Z2217 108),Z6030,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3430,Z7088,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4539,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5393,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2622,(R Z6618 u111 111),Z2622,Z2622⟩,⟨Z3627,Z7241,Z3627,Z3627⟩⟩,⟨⟨(R u84 Z1003 84),(R (R Z4787 u76 76) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1773,(R Z5530 u100 100),Z1773,Z1773⟩,⟨(R Z2770 u125 125),Z6800,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3805,Z7540,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R Z4088 u78 78),Z7769,Z163⟩,⟨Z1182,(R (R Z4967 u78 78) u100 100),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R Z5780 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),Z6920,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z461,(R Z4358 u120 120),Z461,Z461⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6142,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3491,Z7121,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R Z4580 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5425,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2655,Z6715,Z2655,Z2655⟩,⟨Z3663,Z7272,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4814 u76 76) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1817,Z5579,Z1817,Z1817⟩,⟨(R u127 Z2862 127),(R Z6824 u104 104),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3854,(R Z7592 u104 104),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,Z7599,(R u1 Z7 1)⟩,⟨Z1032,(R (R Z4823 u76 76) u120 120),Z1032,Z1032⟩,⟨Z1825,(R Z5658 u100 100),Z1825,Z1825⟩,⟨(R u127 Z2869 127),Z6833,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4108 u78 78),Z7780,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u32 32),(R (R Z4991 u78 78) u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2042,Z5792,Z2042,Z2042⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6950,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z486,(R Z4376 u100 100),Z486,Z486⟩,⟨Z1404,(R Z5310 u120 120),Z1404,Z1404⟩,⟨(R Z2423 u48 48),Z6190,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3503,Z7131,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),Z4598,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5446 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,Z6721,Z2660,Z2660⟩,⟨Z3674,Z7281,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3976 u76 76) u78 78),Z7654,(R u65 Z26 65)⟩,⟨Z1082,(R Z4862 u76 76),Z1082,Z1082⟩,⟨Z1898,(R Z5681 u100 100),Z1898,Z1898⟩,⟨(R u57 Z2946 57),(R Z6860 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z296 u72 72),Z4239,(R (R Z7824 u104 104) u111 111),(R Z296 u72 72)⟩,⟨(R u121 Z1276 121),(R Z5025 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z5833,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z6996 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z535,(R Z4472 u100 100),Z535,Z535⟩,⟨Z1459,Z5338,Z1459,Z1459⟩,⟨(R u121 Z2550 121),Z6406,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,(R Z7165 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z902 84),Z4695,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1720,Z5473,Z1720,Z1720⟩,⟨Z2683,Z6742,Z2683,Z2683⟩,⟨Z3733,Z7342,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4014 u76 76),Z7698,(R u1 Z42 1)⟩,⟨Z1123,(R (R Z4891 u76 76) u120 120),Z1123,Z1123⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6883,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4279,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,Z5212,Z1337,Z1337⟩,⟨(R u108 Z2164 108),Z5978,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3390,Z7044,Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z4507 u100 100),Z621,Z621⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5376,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2599,(R Z6514 u104 104),Z2599,Z2599⟩,⟨Z3593,Z7217,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1760 u100 100),(R Z5503 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2748,Z6766,Z2748,Z2748⟩,⟨Z3782,Z7495,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u78 78),Z7742,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4943 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z5756,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z6901,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4328,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨(R Z2241 u111 111),Z6062,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3445,Z7100,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4544 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5405 u120 120),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2634,(R Z6642 u111 111),Z2634,Z2634⟩,⟨Z3644,Z7251,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z1008 84),(R Z4794 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,Z5549,Z1788,Z1788⟩,⟨(R u126 Z2815 126),Z6810,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3823,(R Z7552 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,Z7610,(R u1 Z13 1)⟩,⟨Z1047,(R (R Z4840 u76 76) u100 100),Z1047,Z1047⟩,⟨Z1834,(R Z5663 u100 100),Z1834,Z1834⟩,⟨Z2885,Z6840,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4116 u78 78),Z7786,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z4997 u78 78) u100 100),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2054 u48 48),Z5803,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6965,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4388,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5318,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2507,Z6246,Z2507,Z2507⟩,⟨Z3519,Z7138,Z3519,Z3519⟩⟩,⟨⟨Z873,Z4614,Z873,Z873⟩,⟨(R u65 Z1689 65),(R (R Z5451 u100 100) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,(R Z6726 u104 104),Z2664,Z2664⟩,⟨Z3690,Z7310,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3986 u76 76),Z7665,(R u65 Z30 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4866 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1905,(R Z5685 u100 100),Z1905,Z1905⟩,⟨(R u121 Z2951 121),(R Z6864 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4246,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1282,(R Z5034 u78 78),Z1282,Z1282⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4478 u100 100),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5358 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2563,Z6426,Z2563,Z2563⟩,⟨Z3568,Z7180,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z906 84),Z4702,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1729,Z5479,Z1729,Z1729⟩,⟨Z2694,Z6748,Z2694,Z2694⟩,⟨Z3739,(R Z7357 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4027 u76 76),(R Z7707 u104 104),(R u65 Z62 65)⟩,⟨Z1127,(R Z4896 u76 76),Z1127,Z1127⟩,⟨(R (R Z1950 u46 46) u54 54),Z5717,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4295,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1343,Z5220,Z1343,Z1343⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨Z3417,(R Z7048 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4518,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5380,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2608,Z6542,Z2608,Z2608⟩,⟨Z3606,(R Z7222 u104 104),Z3606,Z3606⟩⟩,⟨⟨Z969,(R (R Z4749 u76 76) u78 78),Z969,Z969⟩,⟨(R Z1764 u100 100),(R Z5522 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2757,(R Z6774 u104 104),Z2757,Z2757⟩,⟨Z3787,Z7516,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4068 u78 78),(R Z7751 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4950 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z5763,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3089 64),Z6907,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z436,Z4334,Z436,Z436⟩,⟨Z1385,Z5275,Z1385,Z1385⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6094,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3451,Z7108,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z817 1),Z4560,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1634 96),Z5410,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2643,Z6666,Z2643,Z2643⟩,⟨Z3651,Z7259,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z1012 84),(R (R Z4801 u76 76) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1803,Z5557,Z1803,Z1803⟩,⟨Z2825,(R Z6815 u111 111),Z2825,Z2825⟩,⟨Z3830,Z7578,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R Z7618 u104 104),(R u1 Z17 1)⟩,⟨Z1070,(R (R Z4845 u76 76) u100 100),Z1070,Z1070⟩,⟨(R Z1844 u44 44),(R Z5668 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u64 Z2895 64),(R Z6845 u111 111),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z247,(R Z4207 u100 100),(R Z7803 u104 104),Z247⟩,⟨(R u57 Z1242 57),(R (R Z5009 u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z5808 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨Z496,Z4403,Z496,Z496⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5325,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u57 Z2521 57),Z6358,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3527,(R Z7147 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z887 u20 20),Z4643,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5461 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6731,Z2668,Z2668⟩,⟨Z3708,Z7322,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u76 76),(R Z7673 u104 104),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z4873 u76 76) u120 120),Z1107,Z1107⟩,⟨Z1920,(R Z5696 u100 100),Z1920,Z1920⟩,⟨(R u121 Z2956 121),(R Z6869 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4260,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5049 u78 78),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2131,(R Z5863 u120 120),Z2131,Z2131⟩,⟨Z3376,(R Z7017 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z560,(R Z4494 u100 100),Z560,Z560⟩,⟨Z1484,Z5363,Z1484,Z1484⟩,⟨(R (R Z2582 u54 54) u58 58),Z6466,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3574,(R Z7185 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z917,(R Z4712 u120 120),Z917,Z917⟩,⟨Z1743,Z5486,Z1743,Z1743⟩,⟨(R (R Z2713 u100 100) u120 120),Z6753,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3754,(R Z7367 u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4036 u76 76),(R Z7718 u104 104),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R (R Z4925 u78 78) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z5729 u120 120),Z1969,Z1969⟩,⟨(R u57 Z3034 57),Z6892,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4301 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R Z5248 u100 100),Z1352,Z1352⟩,⟨(R Z2212 u44 44),(R Z6018 u111 111),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,Z7058,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4531,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1565,(R Z5387 u120 120),Z1565,Z1565⟩,⟨Z2613,Z6574,Z2613,Z2613⟩,⟨Z3611,Z7232,Z3611,Z3611⟩⟩,⟨⟨(R u84 Z1000 84),(R Z4778 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1768,(R Z5527 u100 100),Z1768,Z1768⟩,⟨(R Z2766 u125 125),Z6796,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3800,Z7532,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z156,(R Z4084 u78 78),(R Z7761 u104 104),Z156⟩,⟨(R u71 Z1172 71),(R Z4962 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z5776 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3117 108),(R Z6912 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z453,Z4350,Z453,Z453⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨Z2313,Z6126,Z2313,Z2313⟩,⟨Z3456,Z7116,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z828 1),Z4571,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5419 u100 100),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2649,Z6710,Z2649,Z2649⟩,⟨Z3656,Z7266,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4809 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1814 u100 100),Z5575,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2849 u63 63),Z6821,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3839,Z7589,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3966,Z7645,(R u65 Z21 65)⟩,⟨Z1075,(R Z4850 u76 76),Z1075,Z1075⟩,⟨Z1893,(R Z5674 u100 100),Z1893,Z1893⟩,⟨(R Z2901 u54 54),Z6854,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z269,Z4218,(R Z7815 u111 111),Z269⟩,⟨(R u121 Z1268 121),(R (R Z5018 u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2097 57),Z5823,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3328,(R Z6987 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z514,Z4415,Z514,Z514⟩,⟨(R u84 Z1435 84),Z5334,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),(R Z6382 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z7155 u111 111),Z3534,Z3534⟩⟩,⟨⟨(R u84 Z894 84),(R Z4683 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z5468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z6737,Z2674,Z2674⟩,⟨Z3715,Z7333,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4008 u76 76),Z7690,(R u1 Z38 1)⟩,⟨Z1114,(R (R Z4880 u76 76) u120 120),Z1114,Z1114⟩,⟨Z1924,(R (R Z5702 u100 100) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z6876 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4271,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,Z5193,Z1322,Z1322⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5954,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3384,(R Z7029 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z602,(R (R Z4502 u100 100) u120 120),Z602,Z602⟩,⟨(R Z1496 u125 125),(R Z5370 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2589,Z6494,Z2589,Z2589⟩,⟨Z3585,Z7205,Z3585,Z3585⟩⟩,⟨⟨(R Z941 u20 20),(R Z4721 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6758,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3775,(R Z7383 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u76 76),Z7734,(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z4935 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),(R Z5744 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6896 u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4307,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R Z5254 u100 100),Z1361,Z1361⟩,⟨(R u108 Z2219 108),Z6034,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3433,Z7089,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z716 7),Z4540,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5394 u120 120),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2623,Z6622,Z2623,Z2623⟩,⟨Z3633,Z7242,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z1004 84),(R Z4788 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1776,Z5540,Z1776,Z1776⟩,⟨(R Z2771 u125 125),(R Z6801 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3806,(R Z7541 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4092 u78 78),Z7770,(R Z164 u20 20)⟩,⟨Z1198,(R Z4970 u78 78),Z1198,Z1198⟩,⟨(R (R Z2024 u104 104) u111 111),Z5781,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u126 Z3208 126),Z6921,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z462,(R Z4359 u120 120),Z462,Z462⟩,⟨Z1393,(R Z5304 u120 120),Z1393,Z1393⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6146,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z847 65),Z4583,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5427,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2656,Z6717,Z2656,Z2656⟩,⟨Z3665,(R Z7273 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4816 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1819,Z5582,Z1819,Z1819⟩,⟨Z2863,Z6827,Z2863,Z2863⟩,⟨Z3858,(R Z7594 u111 111),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,Z7603,(R u1 Z9 1)⟩,⟨Z1038,(R Z4824 u76 76),Z1038,Z1038⟩,⟨Z1828,(R Z5659 u100 100),Z1828,Z1828⟩,⟨(R Z2874 u120 120),(R Z6834 u104 104),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4111 u78 78) u120 120),(R Z7782 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4992 u78 78) u100 100),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2049,(R Z5793 u120 120),Z2049,Z2049⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z6953,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4380,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1410,(R Z5315 u100 100),Z1410,Z1410⟩,⟨(R (R Z2425 u48 48) u63 63),Z6202,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3505,(R Z7132 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),Z4602,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1674 1),(R Z5448 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2661,Z6723,Z2661,Z2661⟩,⟨Z3675,(R Z7285 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u76 76),Z7660,(R u65 Z27 65)⟩,⟨Z1088,(R Z4863 u76 76),Z1088,Z1088⟩,⟨Z1899,(R Z5682 u100 100),Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6861,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4240,(R Z7825 u104 104),(R (R Z297 u72 72) u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5026 u78 78) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z5835 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z6999,Z3353,Z3353⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4474 u100 100),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1461,(R Z5353 u100 100),Z1461,Z1461⟩,⟨(R u121 Z2551 121),Z6410,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,Z7176,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z903 84),(R Z4698 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨(R Z2689 u20 20),(R Z6743 u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3735,Z7347,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4015 u76 76),Z7699,(R u1 Z43 1)⟩,⟨Z1124,(R Z4892 u76 76),Z1124,Z1124⟩,⟨(R (R Z1945 u46 46) u54 54),Z5713,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4284,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1339,Z5216,Z1339,Z1339⟩,⟨(R u108 Z2166 108),Z5986,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3412,Z7045,Z3412,Z3412⟩⟩,⟨⟨Z625,(R Z4508 u100 100),Z625,Z625⟩,⟨(R u126 Z1533 126),Z5377,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2602,Z6526,Z2602,Z2602⟩,⟨Z3594,Z7219,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4745 u76 76) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1761 u100 100),Z5504,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2749,Z6771,Z2749,Z2749⟩,⟨Z3783,Z7503,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4063 u78 78),(R Z7743 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4946 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z5757,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z6903,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4330,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z5268,Z1375,Z1375⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6074,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3446,Z7101,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z4547,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5406,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2635,Z6646,Z2635,Z2635⟩,⟨Z3645,(R Z7252 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u84 Z1009 84),(R Z4795 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1790,Z5553,Z1790,Z1790⟩,⟨(R u126 Z2816 126),Z6811,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,(R (R Z7558 u104 104) u111 111),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,Z7612,(R u1 Z14 1)⟩,⟨Z1049,(R (R Z4841 u76 76) u100 100),Z1049,Z1049⟩,⟨Z1837,(R Z5664 u100 100),Z1837,Z1837⟩,⟨(R u64 Z2886 64),Z6841,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4191,(R Z7798 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z4998 u78 78) u100 100),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2055 u48 48),(R Z5804 u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3317,Z6971,Z3317,Z3317⟩⟩,⟨⟨(R Z491 u78 78),Z4392,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 Z1421 96),Z5321,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u57 Z2509 57),Z6270,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7139,Z3521,Z3521⟩⟩,⟨⟨Z882,Z4631,Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5452 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R Z6728 u111 111),Z2665,Z2665⟩,⟨Z3691,Z7314,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u76 76),Z7667,(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4868 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1909,(R Z5693 u100 100),Z1909,Z1909⟩,⟨(R u121 Z2952 121),(R Z6866 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4247,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1288,(R (R Z5044 u78 78) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z5857 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,(R Z7011 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4490 u100 100),Z548,Z548⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5359 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2570,(R Z6430 u104 104),Z2570,Z2570⟩,⟨Z3569,Z7181,Z3569,Z3569⟩⟩,⟨⟨Z908,Z4703,Z908,Z908⟩,⟨Z1734,Z5482,Z1734,Z1734⟩,⟨(R u84 Z2696 84),Z6750,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3741,(R Z7359 u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4030 u76 76),Z7712,(R u65 Z63 65)⟩,⟨Z1128,(R (R Z4898 u76 76) u120 120),Z1128,Z1128⟩,⟨Z1956,Z5721,Z1956,Z1956⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨Z1346,(R Z5223 u100 100),Z1346,Z1346⟩,⟨Z2200,Z6002,Z2200,Z2200⟩,⟨Z3418,Z7054,Z3418,Z3418⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4520,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u126 Z1544 126),Z5382,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2610,Z6546,Z2610,Z2610⟩,⟨Z3608,Z7225,Z3608,Z3608⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z4772 u76 76) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,(R Z5523 u100 100),Z1765,Z1765⟩,⟨Z2758,Z6777,Z2758,Z2758⟩,⟨Z3789,Z7525,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4074 u78 78) u100 100),Z7752,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z4954 u78 78) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z5765 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6909,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z440,Z4340,Z440,Z440⟩,⟨Z1386,Z5277,Z1386,Z1386⟩,⟨Z2295,Z6106,Z2295,Z2295⟩,⟨Z3452,Z7109,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),Z4566,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5412 u120 120),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2645,(R Z6682 u104 104),Z2645,Z2645⟩,⟨Z3652,(R Z7262 u111 111),Z3652,Z3652⟩⟩,⟨⟨(R u84 Z1013 84),(R Z4803 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1805,Z5564,Z1805,Z1805⟩,⟨Z2826,Z6816,Z2826,Z2826⟩,⟨Z3833,Z7581,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3939,(R Z7620 u111 111),(R u1 Z18 1)⟩,⟨Z1072,(R (R (R Z4846 u76 76) u100 100) u120 120),Z1072,Z1072⟩,⟨Z1871,(R (R Z5669 u100 100) u120 120),Z1871,Z1871⟩,⟨(R u64 Z2896 64),Z6846,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z262,Z4211,Z7806,Z262⟩,⟨(R u57 Z1244 57),(R Z5010 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),Z5809,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,(R Z6977 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z499,Z4408,Z499,Z499⟩,⟨(R u96 Z1427 96),(R Z5328 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2535 121),Z6362,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7150,Z3530,Z3530⟩⟩,⟨⟨(R Z888 u20 20),Z4644,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),Z5462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6732,Z2669,Z2669⟩,⟨Z3710,Z7326,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4002 u76 76) u100 100),(R Z7675 u111 111),Z35⟩,⟨Z1108,(R Z4874 u76 76),Z1108,Z1108⟩,⟨Z1921,(R Z5698 u100 100),Z1921,Z1921⟩,⟨(R u121 Z2957 121),(R Z6871 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4266 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u58 58),(R (R Z5051 u78 78) u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2136,Z5864,Z2136,Z2136⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4495 u100 100),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1485,Z5364,Z1485,Z1485⟩,⟨(R (R Z2585 u54 54) u58 58),Z6470,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3575,Z7186,Z3575,Z3575⟩⟩,⟨⟨Z932,Z4714,Z932,Z932⟩,⟨Z1744,Z5494,Z1744,Z1744⟩,⟨Z2719,Z6754,Z2719,Z2719⟩,⟨Z3756,Z7375,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u76 76) u120 120),(R Z7720 u111 111),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R Z4928 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5730,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6893,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4303 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1355,(R Z5249 u100 100),Z1355,Z1355⟩,⟨(R Z2213 u44 44),Z6022,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z7062,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4534,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1574 u32 32),Z5388,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2619,Z6602,Z2619,Z2619⟩,⟨Z3613,(R Z7235 u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z4781 u76 76) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1770,(R Z5528 u100 100),Z1770,Z1770⟩,⟨(R Z2767 u125 125),Z6798,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3801,Z7533,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z159,(R Z4086 u78 78),(R Z7766 u111 111),Z159⟩,⟨(R u71 Z1174 71),(R (R Z4963 u78 78) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z5777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3119 u128 128),Z6918,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z456,Z4354,Z456,Z456⟩,⟨Z1390,Z5287,Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),Z6130,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z7118,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),Z4575,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5421,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2651,Z6713,Z2651,Z2651⟩,⟨Z3658,(R Z7267 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4810 u76 76) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1815 u100 100),Z5577,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2850 u63 63),Z6822,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3840,Z7590,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,Z7646,(R u65 Z22 65)⟩,⟨Z1076,(R (R Z4856 u76 76) u120 120),Z1076,Z1076⟩,⟨Z1894,(R Z5675 u100 100),Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z6856,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,Z4220,Z7817,Z270⟩,⟨(R u121 Z1270 121),(R Z5019 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z5826,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,Z6993,Z3337,Z3337⟩⟩,⟨⟨Z515,Z4416,Z515,Z515⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5335,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u121 Z2544 121),(R Z6390 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7156,Z3545,Z3545⟩⟩,⟨⟨Z897,(R Z4684 u120 120),Z897,Z897⟩,⟨Z1706,Z5469,Z1706,Z1706⟩,⟨Z2677,Z6738,Z2677,Z2677⟩,⟨Z3716,Z7334,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u76 76),Z7691,(R u1 Z39 1)⟩,⟨Z1118,(R Z4881 u76 76),Z1118,Z1118⟩,⟨Z1925,(R Z5703 u100 100),Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6877 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4275,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1326,(R Z5205 u120 120),Z1326,Z1326⟩,⟨(R (R Z2160 u44 44) u58 58),Z5958,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3385,Z7037,Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R Z4503 u100 100) u120 120),Z609,Z609⟩,⟨(R Z1497 u125 125),Z5371,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2590,Z6502,Z2590,Z2590⟩,⟨Z3586,Z7208,Z3586,Z3586⟩⟩,⟨⟨(R Z942 u20 20),(R Z4722 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,Z5499,Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6759 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3776,(R Z7385 u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4044 u76 76),Z7735,(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z4937 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5745,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6898 u111 111),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R (R Z5255 u100 100) u120 120),Z1364,Z1364⟩,⟨(R u108 Z2223 108),Z6046,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3437,(R Z7090 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z4541 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),Z5395,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2629,Z6626,Z2629,Z2629⟩,⟨Z3635,(R Z7243 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z1005 84),(R Z4789 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1777,Z5542,Z1777,Z1777⟩,⟨(R u126 Z2803 126),Z6806,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3808,Z7546,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4100 u78 78),Z7774,(R Z166 u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4973 u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2031,(R Z5783 u120 120),Z2031,Z2031⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z6922,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z464,(R Z4360 u120 120),Z464,Z464⟩,⟨Z1394,Z5305,Z1394,Z1394⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6150 u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3498,(R Z7123 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),Z4584,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5428 u120 120),Z1659,Z1659⟩,⟨Z2657,Z6718,Z2657,Z2657⟩,⟨Z3670,(R Z7275 u111 111),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4817 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1821,(R Z5584 u120 120),Z1821,Z1821⟩,⟨(R u127 Z2865 127),Z6829,(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z3859,Z7595,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31641 ok31641)
