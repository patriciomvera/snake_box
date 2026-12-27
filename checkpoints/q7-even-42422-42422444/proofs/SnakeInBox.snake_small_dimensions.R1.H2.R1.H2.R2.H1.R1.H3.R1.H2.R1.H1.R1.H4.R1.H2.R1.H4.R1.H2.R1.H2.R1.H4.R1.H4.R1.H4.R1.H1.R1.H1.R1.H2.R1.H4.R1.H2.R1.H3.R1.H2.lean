import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s28691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517818) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 136347495432236) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 8855473099850629562452) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800375) (lf 891817192172601406) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155211) (lf 139648178307096) (lf 1155211) (lf 1155211)) (node (lf 100617327796375) (lf 981884780365217846) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 855760903269236748) (lf 6510321755) (lf 6510321755)) (lf 3162395)) (node (node (lf 5704458261) (lf 524332) (lf 5704458261) (lf 5704458261)) (node (lf 15369674949) (lf 1026937269984591930) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304034852) (lf 7453178237092054122508) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375445)) (node (node (lf 6375596055) (lf 131955623329876) (lf 6375596055) (lf 6375596055)) (node (lf 100344827939107644646129676) (lf 1117018059967332416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175161519) (lf 7453367393773962166294) (lf 16175161519) (lf 16175161519)) (lf 3441023))) (node (node (node (lf 1335431) (lf 954875280517398604) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 1080980466318344236) (lf 11745452199) (lf 11745452199)) (node (lf 14430134471) (lf 8855464093750886432854) (lf 14430134471) (lf 14430134471)) (node (lf 136905708339384) (lf 8191264204709729747014) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 385055) (lf 963853888912834584) (lf 385055) (lf 385055)) (node (lf 11585104751532957909018) (lf 8855392018564662329398) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 1044939575409836094) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326247)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (node (lf 98531217821735768159698950) (lf 1053965465221333050) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 8560081960708442816524) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 9371900864724097204300) (lf 6375989323) (lf 6375989323)) (node (lf 1144046262452601006) (lf 8191210137324945391642) (lf 1144046262452601006) (lf 1144046262452601006)) (lf 12214951990))) (node (node (node (lf 10000343173) (lf 1008926172627337306) (lf 10000343173) (lf 10000343173)) (node (lf 16107577488) (lf 1026943867054456876) (lf 16107577488) (lf 16107577488)) (node (lf 1761493) (lf 9150612001129799385178) (lf 1761493) (lf 1761493)) (lf 17114587327)) (node (node (lf 1695919) (lf 8633995044390051610648) (lf 1695919) (lf 1695919)) (node (lf 105015575691422) (lf 8486529194683838267446) (lf 105015575691422) (lf 105015575691422)) (node (lf 9371954918371161129118) (lf 7453277314084833198088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391803)) (node (node (lf 101715094462613) (lf 15435874362) (lf 101715094462613) (lf 101715094462613)) (node (lf 1908945) (lf 1144050653250650170) (lf 1908945) (lf 1908945)) (node (lf 15638257893) (lf 8559964871516177481748) (lf 15638257893) (lf 15638257893)) (lf 3457387)) (node (node (lf 1315106069256880132) (lf 131957099724906) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 101553901350691461298487312) (lf 9150593979034708475980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958563) (lf 7674755351953225105444) (lf 958563) (lf 958563)) (lf 15436144742))) (node (node (node (lf 1368199) (lf 1144046256076603504) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 1144046255204073516) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 9150621013826612281444) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 14027202705) (lf 8855419023669752184856) (lf 14027202705) (lf 14027202705)) (node (lf 13624729795) (lf 123151745286202) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 7010429357724455305228) (lf 15772475619) (lf 15772475619)) (lf 3162439)) (node (node (lf 119857371897994) (lf 116561923440716) (lf 119857371897994) (lf 119857371897994)) (node (lf 8634004080183119200394) (lf 1026938369496236096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 7674728321559367811092) (lf 15772246187) (lf 15772246187)) (lf 3449251)) (node (node (lf 1035927981531652230) (lf 116553870164012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 9150548947436481200212) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 1044936280029069354) (lf 1728691) (lf 1728691)) (lf 125353654517804)))) (node (node (node (node (lf 155659) (lf 136348770959418) (lf 155659) (lf 155659)) (node (lf 11068532859376786243596) (lf 981896874993221676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308438262509764628) (lf 9150639019429028773972) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783959) (lf 909835988728627270) (lf 17114783959) (lf 17114783959))) (node (node (lf 42334217707533) (lf 1008889885857513496) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 1080963973643763766) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 855777395541000234) (lf 6510321749) (lf 6510321749)) (lf 3293467)) (node (node (lf 14295441557) (lf 14630469676) (lf 14295441557) (lf 14295441557)) (node (lf 117111747289221) (lf 1144030862041055290) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 7674584201973245181964) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 1144040757645852736) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 8191264178321450680342) (lf 17114734799) (lf 17114734799)) (lf 10201653272))) (node (node (node (lf 1335443) (lf 1053954472319729740) (lf 1335443) (lf 1335443)) (node (lf 1433767) (lf 1008923970718318636) (lf 1433767) (lf 1433767)) (node (lf 16577650887) (lf 8855473100950141190230) (lf 16577650887) (lf 16577650887)) (lf 1007675)) (node (node (lf 1187979) (lf 1080947480969297944) (lf 1187979) (lf 1187979)) (node (lf 35738356244535) (lf 8486466144289054965814) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 7674476113383164837896) (lf 123710025195727) (lf 123710025195727)) (lf 3260715)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (node (lf 127008023044291) (lf 1035953265466703930) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577781959) (lf 7453340366678639755276) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 11476967587) (lf 131956428636256) (lf 11476967587) (lf 11476967587)) (node (lf 1712335) (lf 9150548943038434689100) (lf 1712335) (lf 1712335)) (node (lf 62129722695761) (lf 8191264180520473935898) (lf 62129722695761) (lf 62129722695761)) (lf 1105984))) (node (node (node (lf 11074117765) (lf 1026943869671735392) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 1144037459110920236) (lf 1466531) (lf 1466531)) (node (lf 2040023) (lf 9371999951612480929882) (lf 2040023) (lf 2040023)) (lf 3195139)) (node (node (lf 139277) (lf 8043735262827291246616) (lf 139277) (lf 139277)) (node (lf 1144019320927797406) (lf 9371972910223507357750) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338129) (lf 1044936277747367944) (lf 6510338129) (lf 6510338129)) (lf 3522875)) (node (node (lf 12416393367) (lf 17046683706) (lf 12416393367) (lf 12416393367)) (node (lf 1663051) (lf 1008918473160097856) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 7010456383720266088468) (lf 16175145189) (lf 16175145189)) (lf 3457393)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 9150611993433217990732) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 855785095410728998) (lf 974931) (lf 974931)) (lf 16107266160))) (node (node (node (lf 9739988966106397196292) (lf 10201022488) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65425170161703) (lf 954863182198292534) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 9372063007504822370404) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 1812127763) (lf 9150593950447406153752) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 136347495432250) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7674512144379207122956) (lf 15772442787) (lf 15772442787)) (lf 3293511)) (node (node (lf 761883) (lf 125358016593996) (lf 761883) (lf 761883)) (node (lf 1679437) (lf 1144031961552699456) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 828747003898052630) (lf 7315742821) (lf 7315742821)) (lf 3187075)) (node (node (lf 90067113590792198824411146) (lf 125351036928044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 8855419056655101018196) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 8191264189316566958122) (lf 958549) (lf 958549)) (lf 136348770959404)))) (node (node (node (node (lf 548883) (lf 119856096297024) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 1080976068271767596) (lf 4228259887) (lf 4228259887)) (node (lf 14295802005) (lf 8412697199984778100822) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 1044946176573243466) (lf 16577650871) (lf 16577650871))) (node (node (lf 79174300680324) (lf 1116976278525018136) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 8043699250522946633782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761941) (lf 104465953628222) (lf 761941) (lf 761941)) (lf 3277089)) (node (node (lf 30238650343447) (lf 15704342572) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630279) (lf 1144031961552699450) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 6494019602851450667020) (lf 125909249589412) (lf 125909249589412)) (lf 3490135)) (node (node (lf 999903581552459926) (lf 136353804124246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114362968260748) (lf 1144050653250650176) (lf 114362968260748) (lf 114362968260748)) (node (lf 15772475567) (lf 7010528444612839030810) (lf 15772475567) (lf 15772475567)) (lf 83572212318232))) (node (node (node (lf 1089541) (lf 963886877818667092) (lf 1089541) (lf 1089541)) (node (lf 11215908654132681342992) (lf 1117010363385823276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976631447) (lf 9150666042126304673878) (lf 122609976631447) (lf 122609976631447)) (lf 893021)) (node (node (lf 1695889) (lf 981868287690801176) (lf 1695889) (lf 1695889)) (node (lf 34638576148511) (lf 8265123229802647207990) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862815) (lf 8559955857719852957704) (lf 140202833862815) (lf 140202833862815)) (lf 3178801)) (node (node (lf 7896026205551489900678) (lf 139650191573046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13356277897) (lf 1144039658134208570) (lf 13356277897) (lf 13356277897)) (node (lf 1908841) (lf 7453376395475658784780) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 12013854883) (lf 128658162139236) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 8486484170782192386124) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792527921200) (lf 7010528450110397169700) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 1053967666459263076) (lf 13221798021) (lf 13221798021)) (node (lf 1466533) (lf 1144039658134208556) (lf 1466533) (lf 1466533)) (node (lf 15101239449) (lf 8486529217773582450784) (lf 15101239449) (lf 15101239449)) (lf 3318163)) (node (node (lf 401425) (lf 8412679151501408124952) (lf 401425) (lf 401425)) (node (lf 1597507) (lf 8855491097756464660534) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 8191264170624869285896) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 828746454143238280) (lf 14630469696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 99740291233317385788735498) (lf 1144026463994478656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930564976683) (lf 7453250299084138692628) (lf 59930564976683) (lf 59930564976683)) (lf 3424627)) (node (node (lf 10847144912192639614982) (lf 1008906378532012076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174948557) (lf 9150621000632472748108) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 7674755353052736733222) (lf 811091) (lf 811091)) (lf 17046683659))) (node (node (node (lf 9731907717) (lf 117657945423896) (lf 9731907717) (lf 9731907717)) (node (lf 101717107957927) (lf 1026920777309962294) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 9372063008604333998182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 14161191059) (lf 9150611964845915668504) (lf 14161191059) (lf 14161191059)) (node (lf 14295802051) (lf 1008918473160097850) (lf 14295802051) (lf 14295802051)) (node (lf 57731139264581) (lf 7231799293808627335180) (lf 57731139264581) (lf 57731139264581)) (lf 3375437)) (node (node (lf 253979) (lf 136353133035596) (lf 253979) (lf 253979)) (node (lf 59928551710789) (lf 1117012562409111616) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 6494019608349008805910) (lf 7584194637) (lf 7584194637)) (lf 3416479)) (node (node (lf 95668988559498) (lf 139646432919596) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 8634085149367948017748) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 909828291610361904) (lf 8121147479) (lf 8121147479)) (lf 1008906381418037302)))) (node (node (node (node (lf 1204357) (lf 128652189450304) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 1008922871206674476) (lf 11879702699) (lf 11879702699)) (node (lf 65427317907527) (lf 8412724221582542372950) (lf 65427317907527) (lf 65427317907527)) (node (lf 1693419988264583272) (lf 7453376422963449479230) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253969) (lf 9150404799263056248856) (lf 253969) (lf 253969)) (node (lf 34638576115755) (lf 8043735279319965663286) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 127555697860712) (lf 69825498701915) (lf 69825498701915)) (lf 3211559)) (node (node (lf 84023517438318590189256710) (lf 12214288438) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12027664488512300269574) (lf 1080983764853276730) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 56631493189671) (lf 7674611223571009454092) (lf 56631493189671) (lf 56631493189671)) (lf 3473755)) (node (node (lf 6510092313) (lf 126458467762266) (lf 6510092313) (lf 6510092313)) (node (lf 5436465227) (lf 8486457149184428113996) (lf 5436465227) (lf 5436465227)) (node (lf 17114652847) (lf 855785094605422618) (lf 17114652847) (lf 17114652847)) (lf 1080947482781679640))) (node (node (node (lf 4630585349) (lf 1080980468130512980) (lf 4630585349) (lf 4630585349)) (node (lf 16107577518) (lf 1053962166686400556) (lf 16107577518) (lf 16107577518)) (node (lf 135804653068439) (lf 8634085152666482901082) (lf 135804653068439) (lf 135804653068439)) (lf 1720444884832141374)) (node (node (lf 1302663) (lf 1143997876692058136) (lf 1302663) (lf 1302663)) (node (lf 96114251527134608588390430) (lf 8412724203990356328502) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699579551) (lf 7453178234893030866952) (lf 140202699579551) (lf 140202699579551)) (lf 3309873)) (node (node (lf 13745439023113) (lf 14362001466) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630345) (lf 1117021358502264890) (lf 1630345) (lf 1630345)) (node (lf 66528037642341) (lf 8560226075896518934540) (lf 66528037642341) (lf 66528037642341)) (lf 3309929)) (node (node (lf 8338730055520019054755) (lf 128658296356966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192783) (lf 8412724216084984234060) (lf 62128917192783) (lf 62128917192783)) (node (lf 16174948529) (lf 7453277329477995986980) (lf 16174948529) (lf 16174948529)) (lf 15033491552))) (node (node (node (lf 319495) (lf 1144040758518464614) (lf 319495) (lf 319495)) (node (lf 1515669) (lf 1080992560946429996) (lf 1515669) (lf 1515669)) (node (lf 1843353) (lf 9150621011627589025888) (lf 1843353) (lf 1843353)) (lf 3514795)) (node (node (lf 11879456909) (lf 9150548914451132366872) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 112155286831162) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 6124985642184786214924) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 85232590957989897410068490) (lf 15704342592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 129206375243971) (lf 1053958868151468096) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355992207901063725098) (lf 1044936278552674324) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 3252619)) (node (node (lf 127005875364007) (lf 1116992771199516716) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178579089) (lf 9371999943915899535436) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 7453277332776530870314) (lf 2023635) (lf 2023635)) (lf 9328656428))) (node (node (node (lf 106507) (lf 126454038577176) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 1144014369366425654) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244826) (lf 9372063014101892137072) (lf 122060489244826) (lf 122060489244826)) (lf 3227927)) (node (node (lf 12013756563) (lf 9150638986443679940632) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 1117004865827602490) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162274341) (lf 6125012663782550487052) (lf 59930162274341) (lf 59930162274341)) (lf 3178833)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (node (lf 44535388872717) (lf 1117015860944044096) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 855785094336987158) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 26941055131685) (lf 125351036977196) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 8855464092651374805076) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 7453376415266868084784) (lf 8523800631) (lf 8523800631)) (lf 9328656442))))) (node (node (node (node (node (lf 155653) (lf 126453166161978) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 139646432968748) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 9150621005030519259220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130775) (lf 909831590682116158) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269899) (lf 83567179038744) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 1008906378532094006) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 1044912087619141644) (lf 6241869909) (lf 6241869909)) (lf 3195163)) (node (node (lf 10268876947) (lf 13690830892) (lf 10268876947) (lf 10268876947)) (node (lf 14295801989) (lf 1053958868151468090) (lf 14295801989) (lf 14295801989)) (node (lf 128108474425541) (lf 8559982881516640485388) (lf 128108474425541) (lf 128108474425541)) (lf 3391829)) (node (node (lf 6375858207) (lf 136353669906516) (lf 6375858207) (lf 6375858207)) (node (lf 100344827939109294114897932) (lf 1144039658134208576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114734823) (lf 7674728322658879438870) (lf 17114734823) (lf 17114734823)) (lf 3506559))) (node (node (node (lf 1204363) (lf 981896878281670732) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 1117009263874179116) (lf 12819226795) (lf 12819226795)) (node (lf 14430134423) (lf 9150611998930776129622) (lf 14430134423) (lf 14430134423)) (node (lf 1040507) (lf 8191291228506517274698) (lf 1040507) (lf 1040507))) (node (node (lf 647199) (lf 981868287690752024) (lf 647199) (lf 647199)) (node (lf 11585104751532957843482) (lf 9150539923744552026166) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424395685918) (lf 5460866824533992112136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162411)) (node (node (lf 118209782161559) (lf 119858981978166) (lf 118209782161559) (lf 118209782161559)) (node (lf 15503777987) (lf 1080987063388209210) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 855785093665898508) (lf 128108608413863) (lf 128108608413863)) (lf 3408225)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 8043744298613848326220) (lf 6375989319) (lf 6375989319)) (node (lf 1144046262184165550) (lf 7453367395972985421850) (lf 1144046262184165550) (lf 1144046262184165550)) (lf 475147))) (node (node (node (lf 11074084997) (lf 1026940571136852058) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1053965465221333036) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 9371972930014716657754) (lf 14430150809) (lf 14430150809)) (lf 140204243140798)) (node (node (lf 7600842271574581133446) (lf 8855355973274968883224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 139650796011694) (lf 8634103147273783115830) (lf 139650796011694) (lf 139650796011694)) (node (lf 9371954918370892693662) (lf 855785093397463048) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3440955)) (node (node (lf 10268893333) (lf 15704342586) (lf 10268893333) (lf 10268893333)) (node (lf 1712265) (lf 954875276826345536) (lf 1712265) (lf 1712265)) (node (lf 16175145191) (lf 6125012668180596998164) (lf 16175145191) (lf 16175145191)) (lf 3285391)) (node (node (lf 15369281699) (lf 136355146301546) (lf 15369281699) (lf 15369281699)) (node (lf 12396716473473078771728) (lf 9371954907919625748556) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 958547) (lf 8191264186018032074788) (lf 958547) (lf 958547)) (lf 15435874315))) (node (node (node (lf 1630343) (lf 1144050654123114616) (lf 1630343) (lf 1630343)) (node (lf 34638307680295) (lf 1144050653250650156) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 8855491123045232099428) (lf 52233044189211) (lf 52233044189211)) (lf 3260681)) (node (node (lf 936845489248239752) (lf 9150566928849641881624) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 14161600707) (lf 125351036977210) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 119857170497674) (lf 117661435084876) (lf 119857170497674) (lf 119857170497674)) (node (lf 8634058124478226456714) (lf 1053959967663112256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207851638955) (lf 7453376399873705295892) (lf 129207851638955) (lf 129207851638955)) (lf 3473785)) (node (node (lf 8486322024707295297670) (lf 117653516009516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8855446076609906966672) (lf 8265123246295321624660) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 135255098540210) (lf 7453340383171314171946) (lf 135255098540210) (lf 135255098540210)) (lf 126453166161964)))) (node (node (node (node (lf 286731) (lf 139647305891898) (lf 286731) (lf 286731)) (node (lf 1433647) (lf 1008918473160097836) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 9150666041026793046100) (lf 14295916741) (lf 14295916741)) (node (lf 17114783927) (lf 1044943977549987910) (lf 17114783927) (lf 17114783927))) (node (node (lf 5167751181) (lf 1026904284635430936) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651925158) (lf 1116992771199598646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 101166881923120) (lf 6510321741) (lf 6510321741)) (lf 3178785)) (node (node (lf 14295408773) (lf 15033172012) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311429) (lf 981902372551442490) (lf 125907840311429) (lf 125907840311429)) (node (lf 127558718603460) (lf 8560027917512914272268) (lf 127558718603460) (lf 127558718603460)) (lf 3359063)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (node (lf 114912724033677) (lf 1080992560946430016) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734767) (lf 7453223280784909303834) (lf 17114734767) (lf 17114734767)) (lf 10200743947))) (node (node (node (lf 1597587) (lf 1080976070084001868) (lf 1597587) (lf 1597587)) (node (lf 1564847) (lf 1026938369496236076) (lf 1564847) (lf 1564847)) (node (lf 14430036119) (lf 9371981935014948159574) (lf 14430036119) (lf 14430036119)) (lf 1007725)) (node (node (lf 1187975) (lf 1116976278525132824) (lf 1187975) (lf 1187975)) (node (lf 35738356244527) (lf 8855401025763917086774) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862875) (lf 5682263782215928414216) (lf 140202833862875) (lf 140202833862875)) (lf 3309867)) (node (node (lf 6715326495144419672198) (lf 128655075131446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8486466157489704943750) (lf 1053967664244621370) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 7674701295563557027852) (lf 16577781927) (lf 16577781927)) (lf 3375461)) (node (node (lf 12013838499) (lf 136354475212896) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 9371909871923351961676) (lf 13893198023) (lf 13893198023)) (node (lf 62129722695729) (lf 8560199061995336056858) (lf 62129722695729) (lf 62129722695729)) (lf 524299))) (node (node (node (lf 13221601413) (lf 1035951068926492768) (lf 13221601413) (lf 13221601413)) (node (lf 1466515) (lf 1053967664244621356) (lf 1466515) (lf 1466515)) (node (lf 1761433) (lf 9150666044325327929434) (lf 1761433) (lf 1761433)) (lf 3227907)) (node (node (lf 139273) (lf 9150539907251877609496) (lf 139273) (lf 139273)) (node (lf 1144019320927797406) (lf 8855473083357955145782) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401457348688) (lf 7453340364479616499720) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162431)) (node (node (lf 101715094446217) (lf 13690830912) (lf 101715094446217) (lf 101715094446217)) (node (lf 58829174317131) (lf 1026932871938015296) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465828) (lf 7453178241490100633620) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3482023)) (node (node (lf 56628540203047) (lf 100059450884140) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206735) (lf 9371972922318135263308) (lf 15101206735) (lf 15101206735)) (node (lf 974899) (lf 909828290939273254) (lf 974899) (lf 974899)) (lf 16644104312))) (node (node (node (lf 1188959098322862084) (lf 10201071640) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 65425170161687) (lf 963870381587251254) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 8855491124144743727206) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 10134659219) (lf 9371954879332323426328) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 139646432968762) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 8191020978444014092300) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342663)) (node (node (lf 1812111373) (lf 126457528238156) (lf 1812111373) (lf 1812111373)) (node (lf 44535388921925) (lf 1008926169741606976) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 7453178242589612261398) (lf 7315742797) (lf 7315742797)) (lf 3219847)) (node (node (lf 90068884478223274941366282) (lf 128649974464556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 9150566961834990714964) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 8560199070791429079082) (lf 2023543) (lf 2023543)) (lf 139647305891884)))) (node (node (node (node (lf 548899) (lf 123154631229504) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 1117004865827602476) (lf 3154468903) (lf 3154468903)) (node (lf 117112082825364) (lf 8486484176279750525014) (lf 117112082825364) (lf 117112082825364)) (node (lf 9372063017957162926262) (lf 1044949475108126800) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 918813498284261508) (lf 819738699360550936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416639129) (lf 8486421108292781178934) (lf 12416639129) (lf 12416639129)) (node (lf 761933) (lf 104465953677374) (lf 761933) (lf 761933)) (lf 3195173)) (node (node (lf 47832447000599) (lf 16107044908) (lf 47832447000599) (lf 47832447000599)) (node (lf 47834057990211) (lf 1008926169741606970) (lf 47834057990211) (lf 47834057990211)) (node (lf 127558718357668) (lf 828755799320117260) (lf 127558718357668) (lf 127558718357668)) (lf 3359067)) (node (node (lf 532505) (lf 139652339056726) (lf 532505) (lf 532505)) (node (lf 112713499443340) (lf 8043735291414593568844) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114685647) (lf 7453250302382673575962) (lf 17114685647) (lf 17114685647)) (lf 918817896196046872))) (node (node (node (lf 872488965) (lf 981901276328181844) (lf 872488965) (lf 872488965)) (node (lf 11216124826914795126800) (lf 1144031961552699436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 9372062999808240975958) (lf 118211661586583) (lf 118211661586583)) (lf 1711434936395595868)) (node (node (lf 1302667) (lf 1026904284635594776) (lf 1302667) (lf 1302667)) (node (lf 69823216705591) (lf 8412697182392592056374) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 828744803935240200) (lf 140202699612375) (lf 140202699612375)) (lf 3211569)) (node (node (lf 7896026205551422750854) (lf 524346) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1712327) (lf 1080990361923141690) (lf 1712327) (lf 1712327)) (node (lf 62129454243941) (lf 7674755338759085572108) (lf 62129454243941) (lf 62129454243941)) (lf 3506533)) (node (node (lf 15235080355) (lf 131956697071716) (lf 15235080355) (lf 15235080355)) (node (lf 1695943) (lf 8855419052257054507084) (lf 1695943) (lf 1695943)) (node (lf 13577312604388730732592) (lf 7453250307880231714852) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 14362402902))) (node (node (node (lf 7231862348606289805445) (lf 1080989264223535204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466517) (lf 1053968763756265516) (lf 1466517) (lf 1466517)) (node (lf 2040021) (lf 8855464099248444571744) (lf 2040021) (lf 2040021)) (lf 3350935)) (node (node (lf 663569) (lf 8486466127796380549144) (lf 663569) (lf 663569)) (node (lf 4765294659) (lf 9150666024534118629430) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 5534689831825006821388) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 1269787) (lf 15033172032) (lf 1269787) (lf 1269787)) (node (lf 113813212455107) (lf 981901273039798336) (lf 113813212455107) (lf 113813212455107)) (node (lf 58830516477995) (lf 7453277320681902964756) (lf 58830516477995) (lf 58830516477995)) (lf 3473779)) (node (node (lf 10847144912193109417990) (lf 1026920777309929516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027432081) (lf 9371981929517390020684) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 8191264187117543702566) (lf 679987) (lf 679987)) (lf 17046790270))) (node (node (node (lf 10268778629) (lf 119856968712216) (lf 10268778629) (lf 10268778629)) (node (lf 101717107957911) (lf 1035927976698921014) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 9150666053121420951658) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 10403111059) (lf 9371972893730832941080) (lf 10403111059) (lf 10403111059)) (node (lf 15369543875) (lf 1026932871938015290) (lf 15369543875) (lf 15369543875)) (node (lf 59930162520133) (lf 7453160222693544607756) (lf 59930162520133) (lf 59930162520133)) (lf 3391821)) (node (node (lf 253975) (lf 139651667968076) (lf 253975) (lf 253975)) (node (lf 42336231399437) (lf 1144034160575987776) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 7453250300183650320406) (lf 7584194605) (lf 7584194605)) (lf 3441021)) (node (node (lf 1053937981793255562) (lf 112155286831148) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 1044936280431722544) (lf 8121147447) (lf 8121147447)) (lf 1026920779927552054)))) (node (node (node (node (lf 1335429) (lf 131950724382784) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 1026937269984591916) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 8486511197877514797142) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 7674755366246876266558) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 385041) (lf 83567179153432) (lf 385041) (lf 385041)) (node (lf 34638576050203) (lf 8265096208204882935862) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 909831586185822270) (lf 69825498701911) (lf 69825498701911)) (lf 3227943)) (node (node (lf 84023517546408279848181766) (lf 12214337590) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12027736546106338197510) (lf 1117012562409111610) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 8560054939110678544396) (lf 65427854647335) (lf 65427854647335)) (lf 3490139)) (node (node (lf 10625756967207314849808) (lf 128657491050586) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 5436465223) (lf 8634031101774372962380) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262452797646) (lf 909828290133966874) (lf 1144046262452797646) (lf 1144046262452797646)) (lf 1116976279800709144))) (node (node (node (lf 2483200005) (lf 1117009265149542484) (lf 2483200005) (lf 2483200005)) (node (lf 131953275027600) (lf 1080983764853276716) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804116066455) (lf 9150593986731289870426) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902398014)) (node (node (lf 1433735) (lf 7896125281440327368728) (lf 1433735) (lf 1433735)) (node (lf 96114251522628260181950494) (lf 8855446061760190873654) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918371161194702) (lf 7453223270889304653832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3359031)) (node (node (lf 1677910025) (lf 14630469690) (lf 1677910025) (lf 1677910025)) (node (lf 1712325) (lf 1144042956669141050) (lf 1712325) (lf 1712325)) (node (lf 1621357445551800420) (lf 5682272796012252938260) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359083)) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 8486511192379956658252) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 8560081973902582349860) (lf 132506789224625) (lf 132506789224625)) (lf 15033171979))) (node (node (node (lf 581639) (lf 1080992562758418538) (lf 581639) (lf 581639)) (node (lf 12416491669) (lf 1117021358502264876) (lf 12416491669) (lf 12416491669)) (node (lf 16711950489) (lf 9150639026026098540640) (lf 16711950489) (lf 16711950489)) (lf 3383707)) (node (node (lf 14026940557) (lf 9371909843336049639448) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 116553870213178) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 6272559594774731063308) (lf 15772459235) (lf 15772459235)) (lf 3522881)) (node (node (lf 120407194820755) (lf 16107044928) (lf 120407194820755) (lf 120407194820755)) (node (lf 129207314784459) (lf 1117009263874179136) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288167125515646877738) (lf 7453340371076686266388) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375481)) (node (node (lf 819750800901554310) (lf 1144014369366392876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079633) (lf 9150666036628746534988) (lf 16175079633) (lf 16175079633)) (node (lf 2023603) (lf 8560081977201117233194) (lf 2023603) (lf 2023603)) (lf 116557561364524))) (node (node (node (lf 221195) (lf 128653061865496) (lf 221195) (lf 221195)) (node (lf 135802102669479) (lf 918834384642506806) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489179290) (lf 792708309462679560) (lf 122060489179290) (lf 122060489179290)) (lf 3277079)) (node (node (lf 14161240211) (lf 9150666008041444212760) (lf 14161240211) (lf 14161240211)) (node (lf 14295867589) (lf 1144026463994478650) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304280644) (lf 6272586616372495335436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244369)) (node (node (lf 4228112411) (lf 125358553464916) (lf 4228112411) (lf 4228112411)) (node (lf 59928551661581) (lf 1144037459110920256) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175161575) (lf 909828289865531414) (lf 16175161575) (lf 16175161575)) (lf 3359103)) (node (node (lf 26941055131661) (lf 126450682822700) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 9150611997831264501844) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 7674755358550294872112) (lf 7986798679) (lf 7986798679)) (lf 112159514787898))))) (node (node (node (node (node (lf 286725) (lf 128652189450298) (lf 286725) (lf 286725)) (node (lf 11068532859376786292772) (lf 954875276826345516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308438262509879316) (lf 9371981933915436531796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130743) (lf 999903583229689918) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 918817891967926296) (lf 1400971) (lf 1400971)) (node (lf 135802505322663) (lf 1026920777310011446) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869901) (lf 909818392046288934) (lf 6241869901) (lf 6241869901)) (lf 3244315)) (node (node (lf 14295408787) (lf 14227767340) (lf 14295408787) (lf 14295408787)) (node (lf 15369543813) (lf 1080980466318344250) (lf 15369543813) (lf 15369543813)) (node (lf 128108474425509) (lf 7010501415318493364236) (lf 128108474425509) (lf 128108474425509)) (lf 3424597)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082885) (lf 1080990361923141696) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175128783) (lf 7453376400973216923670) (lf 16175128783) (lf 16175128783)) (lf 3539327))) (node (node (node (lf 1335435) (lf 1008918476045942860) (lf 1335435) (lf 1335435)) (node (lf 1433771) (lf 1144030862041055276) (lf 1433771) (lf 1433771)) (node (lf 14967038151) (lf 9371972927815693402198) (lf 14967038151) (lf 14967038151)) (lf 1007723)) (node (node (lf 647215) (lf 1026904284635545624) (lf 647215) (lf 647215)) (node (lf 11585104749883086422042) (lf 9371900852629469298742) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658223678075989245982) (lf 5682227753418909384712) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195179)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (node (lf 15503843527) (lf 1117015860944044090) (lf 15503843527) (lf 15503843527)) (node (lf 15504007367) (lf 909828289194442764) (lf 15504007367) (lf 15504007367)) (lf 3440993)) (node (node (lf 6644129827) (lf 126458870415456) (lf 6644129827) (lf 6644129827)) (node (lf 14027448523) (lf 8412679180088710447180) (lf 14027448523) (lf 14027448523)) (node (lf 1144042963649282222) (lf 7453376403172240179226) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 1138746))) (node (node (node (lf 13221568645) (lf 1053962168901124186) (lf 13221568645) (lf 13221568645)) (node (lf 3959873587) (lf 1080987063388209196) (lf 3959873587) (lf 3959873587)) (node (lf 1843415) (lf 9150621008329054142554) (lf 1843415) (lf 1843415)) (lf 3162371)) (node (node (lf 1187857) (lf 9150503878454858579992) (lf 1187857) (lf 1187857)) (node (lf 139650796011678) (lf 8855464076158700388406) (lf 139650796011678) (lf 139650796011678)) (node (lf 9371950412022486253726) (lf 891813890416492552) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473723)) (node (node (lf 101715094462601) (lf 16107044922) (lf 101715094462601) (lf 101715094462601)) (node (lf 1908873) (lf 963882476215304256) (lf 1908873) (lf 1908873)) (node (lf 16712016103) (lf 6272586620770541846548) (lf 16712016103) (lf 16712016103)) (lf 3408241)) (node (node (lf 15369281669) (lf 136355548954736) (lf 15369281669) (lf 15369281669)) (node (lf 12396716473473078755344) (lf 8634103159368411021388) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1007735) (lf 7453250308979743342630) (lf 1007735) (lf 1007735)) (lf 15436177510))) (node (node (node (lf 1122313) (lf 10200907800) (lf 1122313) (lf 1122313)) (node (lf 34638307680279) (lf 100059853570102) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398212635) (lf 9150639028225121796196) (lf 51133398212635) (lf 51133398212635)) (lf 3293449)) (node (node (lf 1204243) (lf 9371927857734559154200) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 126450682822714) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 221205) (lf 119860458373196) (lf 221205) (lf 221205)) (node (lf 8634058123378647646346) (lf 1080981565829988416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207784521898) (lf 7674755343157132083220) (lf 129207784521898) (lf 129207784521898)) (lf 3506553)) (node (node (lf 1400875) (lf 119852807700524) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8412697198885266473044) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 7453376411968333201450) (lf 991349) (lf 991349)) (lf 128652189450284)))) (node (node (node (node (lf 548875) (lf 112159514787904) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 1026932871938015276) (lf 3288719403) (lf 3288719403)) (node (lf 14295916693) (lf 9372026969911710318676) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 936859785516154954) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000834017446539126980612) (lf 1053925882802307096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 1144014369366474806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794717) (lf 855780694075883568) (lf 794717) (lf 794717)) (lf 3211553)) (node (node (lf 954846693886673028) (lf 15301640236) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182341) (lf 1080981565829988410) (lf 125908377182341) (lf 125908377182341)) (node (lf 127558718603428) (lf 7453232280287582666764) (lf 127558718603428) (lf 127558718603428)) (lf 3408215)) (node (node (lf 14966579351) (lf 128657222615126) (lf 14966579351) (lf 14966579351)) (node (lf 114362968260804) (lf 1117021358502264896) (lf 114362968260804) (lf 114362968260804)) (node (lf 17114685671) (lf 7453232287984164061210) (lf 17114685671) (lf 17114685671)) (lf 10201686040))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1035945568885194796) (lf 1450033) (lf 1450033)) (node (lf 16577650839) (lf 8855491115348650704982) (lf 16577650839) (lf 16577650839)) (lf 1007709)) (node (node (lf 1302673) (lf 918817891968090136) (lf 1302673) (lf 1302673)) (node (lf 69823350956091) (lf 9150548930943806783542) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 828743704423596040) (lf 123710025195679) (lf 123710025195679)) (lf 3375405)) (node (node (lf 7895918115861830975622) (lf 131953610063926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14027382981) (lf 1080989262411497530) (lf 14027382981) (lf 14027382981)) (node (lf 15503777959) (lf 8191210129628363997196) (lf 15503777959) (lf 15503777959)) (lf 3391845)) (node (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 8265123241897275113548) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 7453232293481722200100) (lf 62129454063665) (lf 62129454063665)) (lf 1138752))) (node (node (node (lf 11074183301) (lf 1053965467436007520) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 1080989262411497516) (lf 12282388643) (lf 12282388643)) (node (lf 16711868569) (lf 9372026973210245202010) (lf 16711868569) (lf 16711868569)) (lf 3252619)) (node (node (lf 3288473609) (lf 8043744270026546003992) (lf 3288473609) (lf 3288473609)) (node (lf 4362592305) (lf 9150620988537844842550) (lf 4362592305) (lf 4362592305)) (node (lf 15101321425) (lf 7453376393276635529224) (lf 15101321425) (lf 15101321425)) (lf 3211583)) (node (node (lf 10268876937) (lf 14227767360) (lf 10268876937) (lf 10268876937)) (node (lf 58829979623499) (lf 1053954470104891456) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 7453223277486374420500) (lf 1925227) (lf 1925227)) (lf 3359091)) (node (node (lf 10846928735012479320070) (lf 100059853537324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16174948559) (lf 8634112166567665778764) (lf 16174948559) (lf 16174948559)) (node (lf 1007715) (lf 7453340380972290916390) (lf 1007715) (lf 1007715)) (lf 16643981323))) (node (node (node (lf 1188963496369373188) (lf 112160387203096) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11437512784544503578646) (lf 981884780365168694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 9150639029324633423974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535)) (node (node (lf 10403094675) (lf 8634103130781108699160) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 954875276826345530) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 8559955859918876213260) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 172045) (lf 128656551526476) (lf 172045) (lf 172045)) (node (lf 59928820162635) (lf 1026940568519524416) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 7453223278585886048278) (lf 7315742765) (lf 7315742765)) (lf 3375485)) (node (node (lf 90068884532267570048622602) (lf 131948912001068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430150867) (lf 9371927890719907987540) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 8560226092389193351210) (lf 8523817079) (lf 8523817079)) (lf 918834388870463542)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 1144026463994478636) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1044957171689521246) (lf 2039929) (lf 2039929))) (node (node (lf 112159850864778) (lf 8412535036313332006936) (lf 112159850864778) (lf 112159850864778)) (node (lf 16711622839) (lf 9150503894947532996662) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 111063023394890) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 47832447049751) (lf 16643981356) (lf 47832447049751) (lf 47832447049751)) (node (lf 56630151012419) (lf 1026940568519524410) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892455) (lf 7010528436916257636364) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 794649) (lf 123159932829786) (lf 794649) (lf 794649)) (node (lf 114362968211596) (lf 8265096220299510841420) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114685615) (lf 7453277323980437848090) (lf 17114685615) (lf 17114685615)) (lf 981868290979348504))) (node (node (node (lf 1409359877) (lf 1008922874092453972) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333678096) (lf 1008926169741606956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653068487) (lf 8412724223781565628506) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 1433739) (lf 1080947480969347096) (lf 1433739) (lf 1433739)) (node (lf 96111964126363120197550110) (lf 8855419040162426601526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612367) (lf 7453160220494521352200) (lf 140202699612367) (lf 140202699612367)) (lf 3244337)) (node (node (lf 1253401) (lf 13690830906) (lf 1253401) (lf 1253401)) (node (lf 15638077639) (lf 1117019159478976570) (lf 15638077639) (lf 15638077639)) (node (lf 66527500755045) (lf 8191264172823892541452) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 12013887651) (lf 136354743648356) (lf 12013887651) (lf 12013887651)) (node (lf 1827023) (lf 9150566957436944203852) (lf 1827023) (lf 1827023)) (node (lf 16175145169) (lf 8560054952304818077732) (lf 16175145169) (lf 16175145169)) (lf 14362435670))) (node (node (node (lf 73735) (lf 1144039659006836836) (lf 73735) (lf 73735)) (node (lf 12013838485) (lf 1080990361923141676) (lf 12013838485) (lf 12013838485)) (node (lf 1745049) (lf 9150612004428334268512) (lf 1745049) (lf 1745049)) (lf 3449251)) (node (node (lf 5436219409) (lf 8634040080386325397528) (lf 5436219409) (lf 5436219409)) (node (lf 5033746499) (lf 9372026953419035902006) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 5682263784414951669772) (lf 7181475939) (lf 7181475939)) (lf 3375425)) (node (node (lf 6107389979) (lf 15301640256) (lf 6107389979) (lf 6107389979)) (node (lf 120410416455883) (lf 1008922871206674496) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992207901063921738) (lf 855785094202769428) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 1053942375476805676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353741) (lf 8855491109851092566092) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395718072385586) (lf 828759099868315690) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 100064886702124))) (node (node (node (lf 684626317392527492) (lf 123155503644696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 105015777091751) (lf 1080963973643714614) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 9372026982006338224234) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 12013723795) (lf 9150620972045170425880) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 1053954470104891450) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971973) (lf 7674521151578461880332) (lf 59930430971973) (lf 59930430971973)) (lf 3457357)) (node (node (lf 516127) (lf 117661971955796) (lf 516127) (lf 516127)) (node (lf 59928551710733) (lf 1026943867054456896) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 8560054944608236683286) (lf 7315693645) (lf 7315693645)) (lf 3473789)) (node (node (lf 128654538793098) (lf 119852807749676) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698602707) (lf 9371954912317672259668) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 7453340386469849055280) (lf 8523800679) (lf 8523800679)) (lf 1080963975456096310)))) (node (node (node (node (lf 1597573) (lf 136348770959424) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 1035944469373550636) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 9150593984532266614870) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716307144808) (lf 8191264200311683235902) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 647185) (lf 918817891968040984) (lf 647185) (lf 647185)) (node (lf 32439015923739) (lf 8412670160794827784246) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 909831586588475454) (lf 52232909938767) (lf 52232909938767)) (lf 3260711)) (node (node (lf 84023517546408279781031942) (lf 112162400469046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12027736550504384708614) (lf 1144034160575987770) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13208400238713586335782) (lf 7010555458514021908492) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3162463)) (node (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 8855392030659290234956) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262452797614) (lf 1044936278955327514) (lf 1144046262452797614) (lf 1144046262452797614)) (lf 1138732))) (node (node (node (lf 4630814725) (lf 1026938372113596502) (lf 4630814725) (lf 4630814725)) (node (lf 131953275027600) (lf 1117012562409111596) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076798001593970114710) (lf 9371954915616207143002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783967)) (node (node (lf 1433759) (lf 8043699234030272217112) (lf 1433759) (lf 1433759)) (node (lf 140200551833775) (lf 9150593966940080570422) (lf 140200551833775) (lf 140200551833775)) (node (lf 8265145767599913156766) (lf 7453232278088559411208) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408183)) (node (node (lf 1677893641) (lf 15033172026) (lf 1677893641) (lf 1677893641)) (node (lf 1908933) (lf 1117024657037197370) (lf 1908933) (lf 1908933)) (node (lf 1621361844068098150) (lf 828744804740546580) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3391851)) (node (node (lf 1315075282931302404) (lf 136354877866086) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12396644407632502292496) (lf 8634085144969901506636) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132506722107568) (lf 855785095276511268) (lf 132506722107568) (lf 132506722107568)) (lf 15033524320))) (node (node (node (lf 1122439) (lf 1117021359777448042) (lf 1122439) (lf 1122439)) (node (lf 1351829) (lf 1144042956669141036) (lf 1351829) (lf 1351829)) (node (lf 2039961) (lf 9150666047623862812768) (lf 2039961) (lf 2039961)) (lf 3178761)) (node (node (lf 11879456905) (lf 8265123213309972791320) (lf 11879456905) (lf 11879456905)) (node (lf 14161584323) (lf 117653516058682) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 86871821664394) (lf 16643981376) (lf 86871821664394) (lf 86871821664394)) (node (lf 129207314768067) (lf 1144030862041055296) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772442827) (lf 8191210134026410508308) (lf 15772442827) (lf 15772442827)) (lf 3408249)) (node (node (lf 1035923583015338118) (lf 4295442476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 8486466160781729382484) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 855785095679164458) (lf 1859795) (lf 1859795)) (lf 119856096297004))) (node (node (node (lf 352267) (lf 131951596797976) (lf 352267) (lf 352267)) (node (lf 105015642841255) (lf 954863182198341686) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 666609718516678668) (lf 120410617757850) (lf 120410617757850)) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 12214255660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15369609413) (lf 981901273039798330) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280612) (lf 828747003226963980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293521)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (node (lf 100344827939109294114947140) (lf 1053967664244621376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734827) (lf 1044936278686892054) (lf 17114734827) (lf 17114734827)) (lf 3383707)) (node (node (lf 59926672416811) (lf 128649974513708) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569875) (lf 9371972926716181774420) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 8560226095687728234544) (lf 7986798647) (lf 7986798647)) (lf 119856096297018))))) (node (node (node (node (node (lf 548869) (lf 131950724382778) (lf 548869) (lf 548869)) (node (lf 11068532857727317475340) (lf 963882476215304236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726246480931749908) (lf 8855491114249139077204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 1044939579503476798) (lf 17114783975) (lf 17114783975))) (node (node (lf 1663115) (lf 981868287690637336) (lf 1663115) (lf 1663115)) (node (lf 135802505322647) (lf 1035927976698970166) (lf 135802505322647) (lf 135802505322647)) (node (lf 761947) (lf 909818392448942118) (lf 761947) (lf 761947)) (lf 3277083)) (node (node (lf 10268876933) (lf 14362001452) (lf 10268876933) (lf 10268876933)) (node (lf 125908377247941) (lf 1117009263874179130) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7453223273088327909388) (lf 125909316706469) (lf 125909316706469)) (lf 3473749)) (node (node (lf 12819095707) (lf 119861129461846) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082829) (lf 1117019159478976576) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175128751) (lf 7674755344256643710998) (lf 16175128751) (lf 16175128751)) (lf 1105931))) (node (node (node (lf 1597579) (lf 1026932874555457612) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 981902372551442476) (lf 12819226791) (lf 12819226791)) (node (lf 14967038103) (lf 8634112172065223917654) (lf 14967038103) (lf 14967038103)) (lf 1007707)) (node (node (lf 81605370723245044590002182) (lf 1053925882802421784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564735) (lf 8412679167994082541622) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 7453115184498247565320) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (node (lf 15503909063) (lf 1144037459110920250) (lf 15503909063) (lf 15503909063)) (node (lf 15504007335) (lf 1044936278015803404) (lf 15504007335) (lf 15504007335)) (lf 3490145)) (node (node (lf 11208532131) (lf 128657893703776) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 8855401037858544992332) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 7674755346455666966554) (lf 1974385) (lf 1974385)) (lf 524295))) (node (node (node (lf 10000375941) (lf 1117012563684425818) (lf 10000375941) (lf 10000375941)) (node (lf 1499315) (lf 1117015860944044076) (lf 1499315) (lf 1499315)) (node (lf 15101255833) (lf 8855491117547673960538) (lf 15101255833) (lf 15101255833)) (lf 3187075)) (node (node (lf 1140957193) (lf 9371864807339775852568) (lf 1140957193) (lf 1140957193)) (node (lf 139650795946142) (lf 9150611981338590085174) (lf 139650795946142) (lf 139650795946142)) (node (lf 1843297) (lf 909828288926007304) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 10268893321) (lf 16643981370) (lf 10268893321) (lf 10268893321)) (node (lf 1044949476048404616) (lf 981896874993221696) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 136905372803301) (lf 828747003763834900) (lf 136905372803301) (lf 136905372803301)) (lf 3441009)) (node (node (lf 125355399856260) (lf 139654083887216) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448525) (lf 8855464088253328293964) (lf 14027448525) (lf 14027448525)) (node (lf 974947) (lf 7453277330577507614758) (lf 974947) (lf 974947)) (lf 15704612970))) (node (node (node (lf 9739988966106397196292) (lf 100065759117336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638307581975) (lf 918834384642457654) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 9150666049822886068324) (lf 52232909905947) (lf 52232909905947)) (lf 3326217)) (node (node (lf 1543675923) (lf 8855446045267516456984) (lf 1543675923) (lf 1543675923)) (node (lf 14161633475) (lf 128649974513722) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7453151215494289850380) (lf 15772442819) (lf 15772442819)) (lf 3260743)) (node (node (lf 221197) (lf 123158993305676) (lf 221197) (lf 221197)) (node (lf 8634058124478159274122) (lf 1117010363385823296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 8191264177221939052564) (lf 7584194667) (lf 7584194667)) (lf 3539321)) (node (node (lf 58827831877675) (lf 123151745237036) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 8486484175180238897236) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 7674755355251759988778) (lf 958565) (lf 958565)) (lf 131950724382764)))) (node (node (node (node (lf 286739) (lf 116557561364544) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 1053954470104891436) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 8265123247394833252438) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 999910180299456586) (lf 16577781943) (lf 16577781943))) (node (node (lf 112709673787525) (lf 1080947480969183256) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076626847213796245654) (lf 7822338321638029361206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 1044931878828441648) (lf 6241820749) (lf 6241820749)) (lf 3244321)) (node (node (lf 1237015) (lf 15435874348) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 1117010363385823290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1044961022799544484) (lf 7674593209172499939340) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424599)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (node (lf 936861435992506508) (lf 1117024657037197376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772475599) (lf 6494019610548032061466) (lf 15772475599) (lf 15772475599)) (lf 83572212203544))) (node (node (node (lf 7158066364012550996100) (lf 1144026464867303500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446957) (lf 1080981565829988396) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 9150639020528540401750) (lf 122609976631495) (lf 122609976631495)) (lf 958573)) (node (node (lf 1433745) (lf 963853888912883736) (lf 1433745) (lf 1433745)) (node (lf 69823350956087) (lf 9371909859828724056118) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862871) (lf 7453151213295266594824) (lf 140202833862871) (lf 140202833862871)) (lf 3457325)) (node (node (lf 7896026202252887867526) (lf 136351656640566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630405) (lf 1117018059967332410) (lf 1630405) (lf 1630405)) (node (lf 9076843046387410583718) (lf 7453367388276404027404) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424613)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (node (lf 1695947) (lf 8412697194487219961932) (lf 1695947) (lf 1695947)) (node (lf 1657386792527921232) (lf 828755800930730020) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 13691347020))) (node (node (node (lf 13221666949) (lf 1080987065200279648) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 1117018059967332396) (lf 12282388627) (lf 12282388627)) (node (lf 1843413) (lf 9372063002007264231514) (lf 1843413) (lf 1843413)) (lf 3293443)) (node (node (lf 5435957257) (lf 8265105198911463276568) (lf 5435957257) (lf 5435957257)) (node (lf 175926223028272) (lf 9371981917422762115126) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101313232) (lf 7674755336560062316552) (lf 15101313232) (lf 15101313232)) (lf 3277119)) (node (node (lf 12416393353) (lf 14362001472) (lf 12416393353) (lf 12416393353)) (node (lf 99739700883462732043010058) (lf 1117004865827602496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930565173291) (lf 7453232284685629177876) (lf 59930565173291) (lf 59930565173291)) (lf 3391859)) (node (node (lf 10847144907794593103878) (lf 918834384642424876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206733) (lf 8855473095452583051340) (lf 15101206733) (lf 15101206733)) (node (lf 1007699) (lf 7453376409769309945894) (lf 1007699) (lf 1007699)) (lf 16644137080))) (node (node (node (lf 1188963496839159814) (lf 116558433779736) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 105015777091763) (lf 1008906378532044854) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961242) (lf 9150666050922397696102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 12013707411) (lf 8855464059666025971736) (lf 12013707411) (lf 12013707411)) (node (lf 11953940561512599404548) (lf 981896874993221690) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 59930430972003) (lf 5682272791614206427148) (lf 59930430972003) (lf 59930430972003)) (lf 3342667)) (node (node (lf 1302559) (lf 131955086458956) (lf 1302559) (lf 1302559)) (node (lf 44535388921869) (lf 1080983764853276736) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7453232285785140805654) (lf 7584194661) (lf 7584194661)) (lf 3391869)) (node (node (lf 90068884532267569981440010) (lf 136347495383084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 8412724220483030745172) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 855785096081817648) (lf 8121147495) (lf 8121147495)) (lf 981884783653765174)))) (node (node (node (node (lf 1138821) (lf 126453166161984) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 981901273039798316) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 9150566962934502342742) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693419988264583272) (lf 7453367415764194721854) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112159649513604) (lf 8855256894083166552088) (lf 112159649513604) (lf 112159649513604)) (node (lf 136351858475160) (lf 9371864823832450269238) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034775) (lf 111063023444042) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 17046683692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 56630687883331) (lf 1053962166686400570) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 7453250294686092181516) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 794689) (lf 125358956118106) (lf 794689) (lf 794689)) (node (lf 1695823) (lf 8412670172889455689804) (lf 1695823) (lf 1695823)) (node (lf 17114652879) (lf 8560081968405024210970) (lf 17114652879) (lf 17114652879)) (lf 1053925885017407512))) (node (node (node (lf 2483101701) (lf 1026937272601968724) (lf 2483101701) (lf 2483101701)) (node (lf 11879694480) (lf 1026940568519524396) (lf 11879694480) (lf 11879694480)) (node (lf 122609976533143) (lf 8486511200076538052698) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884832141406)) (node (node (lf 1695883) (lf 1116976278525181976) (lf 1695883) (lf 1695883)) (node (lf 96114251527134608856825886) (lf 9371927874227233570870) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699579599) (lf 8559964864919107715080) (lf 140202699579599) (lf 140202699579599)) (lf 3260721)) (node (node (lf 1677910037) (lf 14227767354) (lf 1677910037) (lf 1677910037)) (node (lf 1908935) (lf 1144040757645852730) (lf 1908935) (lf 1908935)) (node (lf 66528037642343) (lf 8560199054298754662412) (lf 66528037642343) (lf 66528037642343)) (lf 3178857)) (node (node (lf 15235113123) (lf 139653278580836) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 9371927886321861476428) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 7010555471708161441828) (lf 16175145137) (lf 16175145137)) (lf 14630871130))) (node (node (node (lf 188423) (lf 1053968765970890854) (lf 188423) (lf 188423)) (node (lf 1515685) (lf 1117019159478976556) (lf 1515685) (lf 1515685)) (node (lf 2040033) (lf 9371972933313251541088) (lf 2040033) (lf 2040033)) (lf 3482023)) (node (node (lf 9731940489) (lf 8855401009271242670104) (lf 9731940489) (lf 9731940489)) (node (lf 5570617411) (lf 9372062982216054931510) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 6051198665889813790732) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 50031738740763) (lf 15435874368) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410282221763) (lf 1026937269984591936) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355992207901063921706) (lf 909828289731313684) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3539315)) (node (node (lf 127005875298467) (lf 1080963973643681836) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556881) (lf 9150639015030982262860) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 7010555475006696325162) (lf 2023651) (lf 2023651)) (lf 9328607276))) (node (node (node (lf 1138699) (lf 125354526933016) (lf 1138699) (lf 1138699)) (node (lf 105015777091735) (lf 1116992771199549494) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244874) (lf 9372063010803357253738) (lf 122060489244874) (lf 122060489244874)) (lf 3162391)) (node (node (lf 14161207443) (lf 8855491081263790243864) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 1080976068271767610) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 8559964867118130970636) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 778271) (lf 119860995244116) (lf 778271) (lf 778271)) (node (lf 59928820162629) (lf 1053965465221333056) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 7453277321781414592534) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 128654337392778) (lf 123151745286188) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134467) (lf 8634103163766457532500) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7453367408067613327408) (lf 8523800663) (lf 8523800663)) (lf 1116992772475125814)))) (node (node (node (node (lf 1204359) (lf 139647305891904) (lf 1204359) (lf 1204359)) (node (lf 1450159) (lf 1053958868151468076) (lf 1450159) (lf 1450159)) (node (lf 14967038163) (lf 8486529212276024311894) (lf 14967038163) (lf 14967038163)) (node (lf 16712016057) (lf 7674755370644922777670) (lf 16712016057) (lf 16712016057))) (node (node (lf 253963) (lf 954846689523875864) (lf 253963) (lf 253963)) (node (lf 11585104751532957909034) (lf 8486457137089800208438) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 999903578733396030) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (node (lf 12027736550504854511622) (lf 1026943867054456890) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15638257863) (lf 7453277316283856453644) (lf 15638257863) (lf 15638257863)) (lf 3277151)) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 1080992568866095278) (lf 7453340374375221149722) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 12214255627))) (node (node (node (lf 9463472261) (lf 1117010364661170262) (lf 9463472261) (lf 9463472261)) (node (lf 131953275027600) (lf 1144034160575987756) (lf 131953275027600) (lf 131953275027600)) (node (lf 15101255893) (lf 8855464095949909688410) (lf 15101255893) (lf 15101255893)) (lf 17114783935)) (node (node (lf 1695903) (lf 8412634115505134338072) (lf 1695903) (lf 1695903)) (node (lf 140200551833759) (lf 9371954895824997842998) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194654) (lf 7453250292487068925960) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3359035)) (node (node (lf 84122774184073) (lf 15301640250) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613961) (lf 1144046255204073530) (lf 1613961) (lf 1613961)) (node (lf 132506789404901) (lf 7453160227091591118868) (lf 132506789404901) (lf 132506789404901)) (lf 3441003)) (node (node (lf 10773348923200854310916) (lf 139653412798566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12396716465226540220432) (lf 8855446073854818779212) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974965) (lf 7453340379872779288612) (lf 974965) (lf 974965)) (lf 15301959780))) (node (node (node (lf 1237127) (lf 1144042957541720170) (lf 1237127) (lf 1237127)) (node (lf 101167016476820) (lf 1117024657037197356) (lf 101167016476820) (lf 101167016476820)) (node (lf 1117015867253227672) (lf 9372063005305799114848) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3211529)) (node (node (lf 14026940553) (lf 8412697165899917639704) (lf 14026940553) (lf 14026940553)) (node (lf 15235326147) (lf 119852807749690) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 981871590588432522) (lf 17046683712) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8043708269824413548682) (lf 981902372551442496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772442795) (lf 7453367392674450538516) (lf 15772442795) (lf 15772442795)) (lf 3424633)) (node (node (lf 1035927981061849222) (lf 112155286781996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174948497) (lf 8855401042256591503444) (lf 16174948497) (lf 16174948497)) (node (lf 1859763) (lf 909828291207708714) (lf 1859763) (lf 1859763)) (lf 123154631229484))) (node (node (node (lf 614411) (lf 136349643374616) (lf 614411) (lf 614411)) (node (lf 105015642841239) (lf 963870381587300406) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 666609718919331852) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231)) (node (node (lf 1220629) (lf 475180) (lf 1220629) (lf 1220629)) (node (lf 13758931077) (lf 1008922871206674490) (lf 13758931077) (lf 13758931077)) (node (lf 107598678076771388835266596) (lf 7010456379322219577356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 4228112407) (lf 128657088397396) (lf 4228112407) (lf 4228112407)) (node (lf 100344827939109294114947084) (lf 1080989262411497536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175161551) (lf 7453340372176197894166) (lf 16175161551) (lf 16175161551)) (lf 3408255)) (node (node (lf 24741897609229) (lf 131948912050220) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 8634112170965712289876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 882809992917844030) (lf 7986667575) (lf 7986667575)) (lf 123154631229498))))))
set_option maxRecDepth 524288 in
private def p28691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35cc7928cbe893b12740534f359b9a37d46cf8de3199634a402c820f00f6068c066803303f63cd40f54ed79b1a36546808d9300b2085c03c81fb1dad3c0e0ac8f0303dd3db61fa847c9e073c0c3434f6b80f6016410b82671aee32d46b98cf3019a0a6c0d1803303de3cd679a86a68da33b3434fc7210da11a26344869e9ed3372c1338d7a944f126c51346ef8da61bba734c0431cd13d5e0208f569ecf0f441c646818ed21a02327c0150c9e1a7a7b2c02b061d3d8e04181891eb53d860d381c69d633ac40f74e49810a3922235c46b08ca392a7afc0d5073a029a338c671014d3d760a28eea9eb703847acc3a701853d5e09f80749eab240447f82ad122d3d4e03e8ee49ea31b8432e4067800a019a7a7c2131d393d362498e4a9e9703847a546ed8ed61bb27a5c0850432030a1b1c08706c53d2606c80c29d8f0154053866b0ed2197403580051d3d1b960538ec7023119be053866b0cde1da43ac865d0dca01a400383189e8f0a0c1654367810e0d9a7a2c0610436030a79fc17b00f63cfa7a1c4c707853d061338eac9e7f03a41338ee4811b00cc0464f3d9dce1a9a79dc39900aa0b5418d4f3980aa0c6a326c0cd0746145c3264f37814e19bc79acee700d519d633a80a69e67015409d81189e1f1324787464d80aa1932328c651063d3cc60fe8e4a9e5f19ac0534e9f9d3e073a3a7c7710e9e1752796c2ad12313cae02a803700cd3ca614d82b49e4f3b9c35a4f258276032c1078eac9e470a4c1464f21859a08d278fc4c907853ab602a8ecd0e421a7c0e6800f000a3ab2766c0550cca19f47664f1d855a29b2367c7430d9d16ee2dd82409e371c843554f19843e169278bc05f031a109c0964f1581d63bba375c6d30dd53c4e2db823e8d131c843444f118cda029a727c0a71c9e0ef2787c0a70786393e727866a9d7b069c75e4f0d81d2045a0f4c29b03d13c2e24083eb092e11ba74ac0611d293c2603e81e89df3179477c4f07855a0b3a782c77f0d831dc43604f038e861aa2780c0d9046d3bfe04080d91db1193e390864e9dfb086c0ed46198c323bee319875d0ee21dba30dc5e507d2120c30d46598cb21c2274ac21b1d293be62f686189def1dfc38ac7710e291d7e3b0875e8ce719cc05347118e221ca43c147038ee21c0a731c6a31cc608c276bc1a30d7f3b5c74e465b859e196c35f463b8bee126c31d4e458a6a3912744c24505660a823bdc77d0ef63a2277ac3a901853bce1da84c09de3035c3294e97815a02cc74b4eef80be062c13b812a9d63029c75886a49ddb1da43514eeb81ae01d2774c7590d353b9e3ac86609dc301647704ee580ae029c763811c9dc71df435f4ee1806a019a334c76b0cd13a6e74d82329c9717543198e4b0e993b7e753863a9dbb17947448ea78c66392c3bd472b8baa3a9c3954edb81b63b6602480909daf07ac34c8ec38ed61a9234bc0591da1194e040803f0121194637580a70ca619d2323c6970d3e191c328865d0dd23b0a76ac66f014d1936053866b0cde191c326865d0dca3b0e761806a9da71d643724ed18346073a767c2d508360c82766c0670006045a765c087074a030a762cec5014d3b263ac86789d8f19e43ac866e9d8b19c472f81168d73194435c4ec3800e0c6a760c0811d2d3afe3b486769d33015c01b80cb0276019c0538e990cb93af6113806104ea076a75dc7430d0d3aa675486969d7305e408b4eb78ed21a5a75ac05d00e91a0e3b586828dc31da43704eb3814e1a0c758c76b0cd9058604181609d5f02b411b467b8cf61d0c34e4ead822e019c755c6771d531da432e4ea78efa1d3272dc0871cb53a96328869e9d4700fc03a4ea18efe1cf63b8873c9d3f1a7c05386510ce53a760d181cc9d37029c3588e998ed219aa74bc04701213a560d381da9d270a543104e9180c2089c0d381dc8e9316c432bc6570e913a3e2f686391d1b38d430b4e37876e0e32162c5ed1c6d0b0e16280bd05853a2e0d881b30bc5186e20287090c36196632c87649d1317b47404e7b9cf61afa32ac75f0caa1b6416746d5835600ba32dc65b0da93a1e2fc863a9d0b1b5435dc77d0d753a0e26587030ee21c8a740c6230c7539fe2f2861a9cfb044c13647518ea21752382c7610e091b1e38d87290d8d1c4e3be87129cf71df43ad470b8efa1c2a73cc029005613aa73bc1b7044a07ca73ac5ff02261072739c22303e139c611081f29cdf0c1c1c64e6d86b60e32392c4cb0ebe1d843924e6b835207c2734c05d01ba01d2733c08707560b841b34e658d2e398e3b486b08d971da43654e618dce397e3a1867a9cbb18cc39787610ee506ae0d581ad0bc5396e1d683669cb316f410f8e57876a030a72ac0f107fd394e12a85e28e3b1da438e4e518dc2393e3b486f8897f021c16d8e4e897712fc05f84ba9c9f0e141d2835e8daf18cc167876f0ee21b5a726c1c5038600ba725c77d0ed9392611281f49c8f06bc0f84e458bca186427e8e438eba1cb63b8872c9c8318cc357874b0ee938fe3138485069a11c271ec52d1c4d38ee240846e9c730f2c1ee80c29c6f186431c8e358eb638ce3be877a9c6317942f8861a82bf03ec0af4e2f8bca17cc30d4e2d87e20fcc0174e2b922615b44e045b38ae608bc2d94e298c520914154829e9c4f06bc11081e29c4b1204313849707d611b21bec57109160df230bc5e50c2d) (ReplayFast.packedGroup 6 0x1bd63a586f48e631d2c398464b8efa192a37fc77d0e751b4e36986fe8e431c8439c471f8e861c7a348c7430d2119263b586488dbf1dac36f46938ed61a4a319c7790c651dce3bb86328edf1dbc319476d8eda18ca3abc7750c651d563b986328bab1d5c2ea47538eaa17523a6c7530ba9192e3a685d4802b192c00a46498c920052322c645002939c614d817b042a0ad2735c0591e9d398e07480571d7100fe06b803f1d69391e0308efc9c7b189c785463b8c4618ea713c0851ced385e0428e708d57021473946a5810a39aa1afc08706bd025e04080968d1f018471e41db80c2076a1b0c08706c10d96043836483c701840f141df80c2077a0eec06103b9078603081e083e302140f841f3810a07ca0fac08503e919b60428e4683ef02140fb412b80be04aa098c05f026104ce02f813281270204049409581020252097c05f025d04b602f812c82bf020c0af415d810605720b1c08302c512760a08f14814f0184713407584563bd2033c06700ea37346cf86791bea367c0b88de300f6127466581651ab6029c0a08e028cc3398c0f540a781d6034402f812b031a3874053832d83f236fc12d8e02814f068c107805903d61a9c35287590ed6198433680a71ebe0e8c70d8e19065a3dbc70b449d893a0514701449d807e017c775407580ce01d424e868f0d371aac6ca468f84221a3c6c68d011b2601e40fd81a31dad1a3e686868b00b205ec03d821100be0a6c0d1868f1db207bc095812f0d4e1a940c687590ed6198433686b3019a029c06680590d3634d41d1842b1a613b8612d8d068d67059c653461f8c3e0a5a34dc03300d51276033849d1b2a37c40b28d53028205946a980eb00be1a6a24ec07500ce12746c98dc5197e01ec0bd805902ca35443598edb8282377a768c4e7005d1ace075821100be04bc6ef86b3006e1ad612d8db28d67033421584271bca37a4357c3a31e6d1a1e3a586ae893b01d4033849d0d0e1a3c65c83b91a961a8e0a08d9a8d1f068c02c813500fa084414d816503de1a9c3ac86610d1e050466380cb00dd1a3e02c8135195e033403746879b1a05946a781411b95127602f8687093a32e41dc86b31a9519ae12d8d8a87730b340ba80cd0346016403e8211010204f4770865d0cc21da43ac866b0d461a3c35a80a703d6066c79081f90772362c76d8da6893b017c0b2849d0d6703ac34dce9702551276108807d03460a6c0f786a50ed61b34359866d0d4e1d6434d817b00b2017c65780cd059a029c7688f21056e0e5c28a85a70c6a168c05780bd093a04aa343c07d0422017c65e8d8d019a05ec14d81651a9e03ac095812f015a06346e98f0d0ed61a943434f0d80aa19b405383a30856373a74ec0cd1dc1127600c80918102024203ac06700ea365424e86ab82ce347a24ec49d1be101d603386ab00ea364c345849d1bbd01d6108807d03463a7403a8d0103f63b5e76b81ea80eb01d4781c1671a493b66075867782ce05946734075828a084403e81a3053607bc352876b0d9a1acc33686a70eb21a6c0bd805900be073c28a8ed903f607e468380d1059a3c8402180a7056e169c03a83970c6a19da76cc21100fa0a6c0f78ed78d4a1dac3598c858422321274ece9d093a366a74ec0d700be12747ab8c8782ca355a642c0d1059a08c235fc1fb03f2341a355cd8d1a1a372c24ec03f00be3d72033c067093a367c778867982ce34a224ec49d1b2a371c6ec8d7700f605ec14d82170346099c0f786a70d4a1d643b586790d9a09ac0c98f28893b3bc47b8849d0d1b364c345c1671a2d127624e8d6b02ce33ca33bc0af0b45127613381a300fa0164108849d1a0207ec35f449d84ce068c03e805904220a6c74e426b82f601641338f0c80cf019c6e68df51b3e378c6658d7f1c0603340d1807b041e016409d81651ab612740f5826b0d4d12760fc826487833d7c1ce84c90cd61da434586f9033608bc1e0426b8eb21984037426584b636fa0d2c07b1e05019e76b8dc71b8a32f46c68d6f042201f414d8055019a05ec07480671ed209ac132867702b21184243813b059a05946a781a51ba6127435386a50eb21dac33c868d0d9a3ccc0cd82b7082a131c31a84ba893b01f410881ef034207b612d8dac834b03a403e8c85190e119c24e81ef03da0694798468780fa02040f781a11db236b224ec6a70d4a1d643b586790cda127408c4677853601f410886870e861aa40f781a11b5a059412d8d4e80cf04ec0bd80cd00aa0a6c1088f0d0cee1da432e805500fa3b3439086ab00ce07ba76bced70102016410b8f3504ce35ac6bb8cb51ae601ec0bd80cd0536068c0f786a70d4a1d643b5869b0cda1acc36681cf014e14541cb82cd1e420adc11885a70c6a07e46b685a3009202bc0484f6f807201aa79acf35197236546b5817f1e493cd610b805900f63dcc79a4f6b84b6354a79ac17b1ede376276bcf351dae3dac7b8cd8d1a1b059c6864f6b84ce3dac6b54ed79e6a3b5c79a807b02f63dc46e38dc5197a35bc6868211053601540fd81ed0d4e1d6433c813b1e193dc60bd807b00b2085c7b88cc11bb235dc68f829b034603a4063803303de1a9c35287590ed6192c33c869b0cda005408e81d5014e0c561688315082a14541cb8df99bf20cae031832a9ee3085c02c807b1ee23dce14d81a31d3b07bc35387590d363a727b8c17b1edf)) (q (ReplayFast.packedGroup 6 0x34cc78a8d30802b04d40d1817100f60344107805902ce329c18a8cf304ee062c777813101ca109c2158d351a620e8c76a801505a60cfc6974315841e068c0b380e900f601641a28d37067e0ce4697864f1a610b7e7478e6a83db1acc33b814b04b61afc43240d79b1a07b46e2403580ce3bc406b8dc71b2a37646608317006a37ec18b80cb02e20e2c16f807b01d20c521c5c0db006200e41c58df6862b084c0d1805900d2197475f8eb70dba191408c83150d2d0c5e09e813b1aa612746bb4035819605c401a82df9aee12740b28d52806b03a403d82df006e00d47b58db885bf084c0d1805900d2197475f8eb70dba191408c8697072e0e6c16884150a2a37e206bcef100ce035c6e28d93197e083c03d80cd05be354424e8d7302f203a435a813b00b2067c79580370efa197432f8649072e3afc75b82d10232073c20a83170a2a0cac6f242df82ca364a06bc0d701b6353206bcd4d19763bc403380d7197219ac05680af041a04f41e040d79a9a32ec03380d705be04d47b843c19cee3a7216fc0c503463dbc24e82df1ede3a6479f8dc1093a011c0b880ad015e0164106807d012e0da41e0825b1ada370c3b082610c820b2a6e0ce9904b637027b7c171018a02b402c820d00fa3dbc7b8813d027634fc13b8131085610546b1839b1d0f1b7433a865d0dd63a1a7b8c0c51ebf02b4057820d00de39de798865c9a9b3bc46a68cb91cee3b046a54d4d9ebe04d406b8091008e01246a64f3f81a2068c79f4f6f82ca35927b4c1ab038d3d7e77880671ebe32e473b866b9a9612746b5813b1d3219aa73bc13d1d3239da7afc06701ae024400c804700923bbc6a68f5d827a04ec69f42df82760b7c12d8d6c85bf08340fc803705bd3cfe10681eb1e7b1a9c773806e9d0f01ac00383189a9b3a640b28d4c997707b46c64caf883604720dec22b0b45035e0f68067037a3a1c05780ad01ae036c66780d102e2068c02c820d00fa32ec0d1820d073a334432082cb04c239ac34c8ec3195d3a1e03381ed1d8206f265dc6731e3632be0f581f91975194e0a58eb4837b3cf409a81bd01ae3cfa0dec653195e06f47434f5784ee0b0279fc0ad015e3cfc1604f4f873a19046684f3f84c209dc76d8cb49e7b00fc79cc165195d3cd632082c285bf0b7c0f54f33806a01aa798c1a31d6e3a3c0e64f2f886e0caa76ecea51db93ca620a851506553c96066806e9d33033410681f91d3132ee12d8cba9e4319041634f1f84560b02327c51705a6193c34b4f158a2e0e6c7394f0d8a2e3c2e169831a9dfb0f6c2de4eeb8766030a76fc3d10b7906f60d1820d03f206f40f546959dd21bea0dec1a30d4e1a540de4edd874619ca76dce6b0cf6398a0dec03b03793b5e75f8e629d1f098416041ed80ce3a3c65e8dcb02ca353c24e8d6f1dae07e40f6438b8716024a76bc20d01a204ec0f68e99834200dc0f58f3d00d13a3e686803f029e372a6fac5711c950b7e79e806a85bb0b7c16e85e28d9b01a47558e62865b1a54353406780ce1b341968d951bb237d40d182150536098474c468d80823ad2196c32d1d1e1a32767c7730e4e132a75ccee700d53a3e36681a3041e0cb403382611d1e34040fd8ea383d61a9c7748e6a9d1f068c1078e8f03de07ac14d81fb1a510cb6366806704c20cb46fa8d951bb23a7e10a829b03463a660f78e8f8d4e3ba40e64e898276398a196cef10d9a019c130832d1b26378c65f807b02f61d840b28d731aa23b6c13087611ae603ac02380cd041e01646ef8f171bd23a240e6819f0d693a267528673073a379c351c0db01210ee60e68ea50cca01aa196c6cd041e3bc4033826103460ee46cf81651cd6356c34c8ec3065a07aa1dcc1a3041e098473586991d8607bc0f5829b03f232e46c583b90ec2352c6b586a301d63a5c12a812d04b618441454e779cee362a743ccbb1cef012404846cd9b1a37340bd8dc5042a0a6c6e3806704c20b3415a81650d9a353c76181ef034236b412d8dca878303541e04661841a1982739c0591d3d38ee3118ede8c9b083c326464780b6191a3bec1731d3107a603e81e88ef30e7478f477784223c823bac2171e7d1dc61d08ece8edf188c76e42c58c460b123b5c0dd1d451da60b98f328ec305cc792408d87363ce203cc07901191d663148e888ea3188c747474b8c463a1a035c05500d501b602a806c80d30154034406f80aa01ba2acc6250ab1156e312855a8aaf18942ab45558c4a1552236c62708d913fe2f384fe839b01640e641eb80fa07aa0acc07b02b10c7602d831c8637016c18d431980b60c62190c05b06410c7e02d831e83a301640e841d580b207520e7c059039d074e02c81d2823b015c08e411980ae046208dc0570235045e02b8116869f01fc1a7437d87760df2204c5e90811101e2f48406880b17a420241ef80fa07ba1a8c07f06a118de3118636853f18a414f44718c4e11c2237c62708dd1d0e3138e3a854b18a415242a38c520a8a150c629054118762f2861c880717a420146398c4618e2280c5e70a0113ee2f384fa89fb179c27e474180be3d5a39dc7610ea11c3e3b0870e8e5f1d8439747298ee21dba379c7710de500563ac80148d2b1d6434a46dd8ed23cba322c7690c891b6e36e86da8d931b7436447278e521c9a38dc7290e351c2639487088def1ca437b47398e961d0239ac74b0e69) (ReplayFast.packedGroup 6 0x119c05e80ad05b203ac0c686a71c3638741ce84c90dba1be4354c23b0b4e0f0a353c1a300b204d41358e9f04c204bc21586a7073a0e8c70f46a79c460e6c71042d9834a119c05f81710426068c02c86a903220a6c13581ef0d4e3b9c774813b1b0e0e6c6c284250d2e01ac28a803906560b646c046b5805603bc0788529865612f629285290bc5119e0b882130346016403e8135045a12f4075812b025a098420a86110d6a3a7c70d8c9b193a38741ce84c91c0619cc36e867104e6108c2158ea51e361be438f85e31c3207540f784a109a2146c28b829d08ce1cec1e183bd0e8e15c42d846b5826a3c5a25ec17103460164354826b097a04ec33b44bd8d5205c40c984bc8d5304ec6bf44bd8426068c02c8135053609ac0f783970d523aec3678e71056e099c31a8d870736361421284c508c2056423e80e502ce0fbc086804719e506967ae8ccd196a1ad47ae821303460164665829b03de1a9c77381a5031a3ccc0d180590979069609e8171199609ac1cb829b1eba04d40d284bd866632ea0d2c4cd1e2e109c25e80e508c2069265ac059034633347ae86b51eba05c4665826b199e063409e8cb4999f04f41cb8f5d00be04d465a8f17043e008c7a48ed8999b04f46ab4cb5996a3592665c13d1ab532f627585e29977356c6b38d6302f60e8c1354cb5873a359a33bcd87073a36220e0c067029600540e08cb91e7232e433b86bf843e1ace070868d8b7208fa33bcccf0cee332c1c580d90d6519de0b881a300b204d4135839d073633446668677196a03ac0c68437025919de0d18213053607bc35486cf04ce064c73841c1802a07040a542e5826a1a320e0c2e5026a0702172c2d11a9604dc6b58d9b0d7e05b468042d1826a01743b5867680cf052c09a80151b1a019c65e8055019604f409d8dcb1a9e35bc075849d1e2e37346e982d1073a0e8c6e883331b9d0b8e17282e30bc50b460b8826b034236b477f82d0990f1bac18c426b80fa085414d8eb083830374346414b829609ac0e080cb197d1a6e77f8db28cc33aa40e741c184d6052c00a80c91a2e07046ef426b8296032c13545bb84c239aa135c14b04d632e477880c91a0109ae0a5801504d60874062823684d709ac00a81670b76329c3298d248b77052c062869a84d719840a5809b002a068c33b85bb053607bc3538ec904d632ec79c86bf190d32ee0b28d3e8b7705946ad414b829600546c985bb0d1519e605e8eae8b7716ec6c94645833e3cac75481cc8b7703640b28ec11aa10ac606e8236838301740a7876a8297198400a814b038216ec1588d01006601a432e8213043a3abc79845bb85623c0c109821d0d6a08dc0568f310582197413080691db600cc67943c180be062c06142b1843a3c02132c03300d107060a58265002a19840e08d010426068c79e81eb03fe362c6cd816d0b7507066cf81c10562197479583c08563084c0d18eb71dda39ac15881ee8383367c1098f41038235aa2ddc25b1a95070606c8213034601f402c8eff1b163cac32e865f01223adc36e8693003a012c34b8da30a2a07046d586450b76369a322c39707360e746d28f2f1b51070601b84f703810f0677f8d8a86271824257864285a319dc168825b1e050b460b38d0684cb0054330814b05a20c4c7018313021e08b40b28d5b028221ac132821303463cac32e8eb71dda39ac34b81ef0bfa0a741368e85059d0c4e10981a305363cf40f742d18426068c1688d7f053607bc3538ee71e5601a46b6803307810b4665d82131d5a099c33c821319763ab413380e905a23bfc6df42d184263ab413381a300fa016401b8f2b0cba3afc75b86dd0c8a046434b839705a210541898515065638621e0ceff19e5052e3308015029634341e08cb88ca703743294d0d871602b406e80e1199e34340b8821d042601f402c82c1058e09847318e5f1e9e19c2686ccb50d6a331a3a0c4db0a151ad60c5821d1ead194e0208652829700540a580dd01b21acc65c414b8cc2005435a8d9f19723bc4680814b1ad605b43a08d4a82973bc4680814b02da352a0a5c2671de234046868d8b1cd2052c6cd4d0d8426068c0ff8ea28d6b059c35a4cc1843e3c4a35fc05d028a1daa35ac6610d7e084c0d18ef10d6a34a265dc17b02f235fa35fc69b194d1ad633b829b0e8207bc67986a71d9209aa34dcef10122011c79c46619b1a1984686466b843e08da330c0151b1a03640b28ec11a9d019e6c68d0d002a36340338dca837b063c0de432d834207ac19681be8c9f13842b2457f8afe030a1e0c0dd0717087411b406780ba1dac0a581651a9d005600a80671be101d60c5805f00e9019e00a80671bbd0c5e0e7831580260c6a01ac3b5006906f61158e5681af136c2b24067802a366c0b380151b360054692817101a201f406b820f00b200540338ef1198e06f409a813d0276355c6bd818b01d604ac0968f1704c210ac7078e6b1dba38220dec0d11ebe3b0464340358c8206f200ac035002a1a6a0f6c5050bc5005601a806701ae083c06880151b2634040d181fb03d61a9c773816d1a9612746b581ed197200cc09d806883db364c68081a302da352c0fd807d01a219840c9814b1b2634040fd8864802b0054345816702ca339c24e8cf302763a6477040158d1607b400a86b30062059c09a81a302e201ec068820f068a3ad469b80df0672))) (q (q (ReplayFast.packedGroup 6 0x12440808d509caf15042854e238bfa135c7254d838402344a431c56b10c533d626985e71c9533c66c18cf506d633c26c1c36f06e6360a710c3bb1d9d1d4e3a98e1f8e12100a70ec48f0e8d34ee2bc8d3a9c3712543b74d479a8e059c66f4e19879e0e42707c087010a15d42b587e101ae1f92706c493090e208a136cd4519fe0a6c13642c58bca0acc1624e098f7e14d43e2426d8102020c1368cfe9b6f07fc0fc8d1c9a0b34140fd8db69c07021c04083d50721379e26a84fc9bcb079c6a24d99810e020c255847a9a8b35140b38d45010202140b28cda992f122464b4d438a62143264bc5e50ee61d543848c969a77021c042856d0aee379a67cc3e9080911360438083089933be2ff8e7c90c713540f3834d0ab511361f7847c84db33e41338d3b02da33ba0a0cd4304da1e9401180b3025604cc05a82c11c0605042268245010e020c43186c9054205547b6884690c7020c3c28863108e05546cc4863810e020c1fa8de508fe218c24a874a9c07008c059812b026611343fb4141828233fa6a1c26d0f4a008c059812b026611347014cf98102020c6a1816d19f1380e3fb82a9103937ee2b681e7054a155c362c7390d891d263a487569bf31d5c6fbc73109f535160408085010633ec0b68d449beb0aa43f644a7873e129a6f8c6b30aad37a675386389bcf20a406b88269bcb021c04183f5096611fa6efcddf10b615cc3f24ddf8ace15b43f34dd38a721f226e7c629036d37166e2856f0ad2216a6e2c8510ace214a67fc08101061af66e28cfe84db1e940598023025609b40a481431ba509b601180b3025604cc0a18dcf0f4a1fbc2f98245021e02d4059808105822044154826d1b8a0a8436086bc9ba70554040808319fa05b46a34dd1893211ba6e7c08701063db26e6c6590809327664e87549b9734dc2014dc78bca185c3ae8d498e5a1ca42e684fc99ff35240b68cfe9b8b05940b38ce09b8708840d781dc9b833aac08b4dbf843636aa6dcc6230ada36ce394877f1b3506de2b681e70eda3b8c14f41b5836a06dc2f14dad80fa08343394dab834e07726d4c0e90dc9369e6a783669b4b085c0c18ed49b4715340f94d9b8bea18e26cac2190d49364e2b78d528ef71dec3ad4d8d9c86185a6c5c4d509fd36261b7836b19c536162f28d7f9df638ba6bdc22f0dad35de2d88d738cae1d8a168c2d1063135be77b846e893b0e6c24e831e9adb14b40f14d6b81ce03a466a46498c92197a372c0570dc9359e028802e9ac7138c6adc60f0bc507ae10681a103f207aa6abc18501e604ca3c1c18704460b02120c71b0f061c6439c85550b8e18da049c0d9012508e612080af0471354e26984fc9aa30f9c20247278e4e1e0a6a7c3f508f1353611286a487c7036c1f14d4b8e5e1cfa378c6f1070134fe2eb850c9a6f1c243b94d3586b60322698c7030e5a13ec2e884029a530fbc2094d258a92142a667c5ed06b6333c23b4d0d8602104a683c3ef060e104a2acc56d0eda1bfc2ac4d018c2210f2668c6110519333e24a8636999b1d5c39c855a9997091c12f4cc7860e144265fc0ed02b9048e30881230519329e65384048d871c143614cbb86b611da378c6ff0de132e639184ca996b137c0174ca78e121d9473f4c9d8e0a101264dc5ed1cfd325e3af84050b9239fa64ac4df09ba00ba3b8c3ef08ed1dae0c3815c8cef120c33b474d8b16030a3a3cefb1cfd1cd6175838c8d7f061c01946b38e721d5a357c6330b8a39fa354c4db0a191a9e3af873e8d3738f438b875f1cfd1a2e1d7859e8cef0fa4238465380b21ba47698ea51daa002c0e7451d8a3a1cd43a642bb85360aea2ddc36306ce0b6c1ca44a785aa128618d849d9ea201aa233c05708361dc4730811c856b084416682b488c700e4172c0cd00d50b6610882cd0ce61a7c15a42d780720c6c168cf5100d107060c280f302b9069607c815c829705fc133811681930fd4253847680cf109c099403382ba058407d8476802b00540a5813500ce37140648cbf027a04ec6ef8d511ae603ac78b8de9093a378c10b80cb1b2605c403d8059034a345c01981c11bce0ccc3578de4838303ac78b8de9073a3cda0d2c0eb1e2e37a424e8de3042e032c6c9817100f601640d28de7066637941d186dd0cba01ac01b869a834b011c06c80eb1e2e37a4065839d099219d436983bd06d2024a064cd93026a01743b5868a80cf019c0658067029604d400a81a519720174064876b1a010696033814b002a06940e08cc700ce0314172814a8383031432980c91d82329a0d2c2d11e71019e033814b026a00540e081a5027a04ec6cd8d4b1ad612746cf817508c6369c16b80eb1e2e36a4109805900fa04b42158da5074619cc75282d888c7366c09e8d4b027635ac24e8d9f02ea04d40758f171b52084c02c807d073a132433986dd1d4a1be410f82d9015a1aa216cc0eb0b7604aa0d2c0150296019c0e086bf03490b5e05e86b284ff13a476841a585b20694056838a834b0b640d282130346016403e813508ce19dc075849d025604b47078e0d192e325413f8287082a108c0bb839d099210ac2f186731daa1b743388e0909a23c6c76986f90e3e0c7c28d831903de12843bc83bd05ae0a742318df48cef0874109805900fa05c409d8d870cee362436e86f90ef2169c11c446785b2087479042d9834a084c02c807d02e2) (ReplayFast.packedGroup 6 0x12646085039855e18ea81bc4d718c12ed65da848509022f025dacc3b09162ed281ac60f206713942f15031893e126460e502f891a121c61d4bb7a05e12042458bb6a05f2f0c2428c3c969340bc5a4848516d540be240848b168d18662f286189833127c60c502d891a2de2815c4d90a7e142a814c60d0bc5403e2b4900ea04f124c2468bc0a04712348115025891a124c5a4502389262ee2810c48d09262f0a80fc3ef00a201342094be7855e1b5a5cccbe7090a2e6280ec487091a2f8a32ac6550c2d406e3928ef89b1b15a46c684fe9c3f15dc39447339c3e1cca80cc3e9202f0f9c60b4e4b8906123c5d744f189e2392a80ac57505da372a809c3e91b9540461768d30975b120c24784891759403e2b689f8a01b106c67547218e421ba27facff50e65391624d8636996b134c2f78e448617144c286830b1969402e10f85bc9e333c642de50098c1e0a3a6e5c5e91b95401e1ea84cea00b0ebc1b050038092025a60ac2e718293ffe2b48ffea003022c1034d8b8e5e362a5e2cbc50aee15d45074bc5949615e45e24fff8ada15ac50646f79c82081a1c0c08b0ee61bdc1c04ffd8a9214327fdc491091a124c5ca4ff989262e7a7fbc49316853fd638484089fe7136429f850c9fe30e941b04d379a6e10227f7c62509aa15a47f6ce5d09f93fae30485e28e4f1c9c2654fe986ce0e941ca4c11893630427f3c6c705493f962f887469fb715bc7ed4fe387a6030a7e2c5f9055e18e27d9c407199b1c2439945c3875e08947e2455b999a17042e1855b0e3211c2666c76d199a1c4c7d94fd585d20b6c2854fc583e600b41b344a18bde128474e47818a6e3f547e287809fc314dc7534fdf85fa395a7eec3cf099d3f6e29c8fd98e521d7430e4c2998520d9a7ebc709080d3f562fa86369fa739542f14fd187f2178a60dc49f18353f3e1fc81271a01381624f8e049f9b15a45ba477b8202186a39fc77b1cfd1cee39d873f0ab53f2e38487651df13f2617e85109f8f0f4c17f83949f8b1d7c77c4ccd8c4a33327e1c6230e521d7477c4fc18eba185a7dfc33f02a13ef60cb8b8e9f773c1431c4efb844a16821c1c4930705019e0c6806684d705ec1354eaf8a6a3aba6dbc0cf1df534166db8d049b4b01646d2449d819e1272233c18108cd0aee10a82ba8d6b0ecc35a4d8b8ad2362a76dc17d1db507a610a81e88ef3034c3bc477781a21dda7c5c1891f153bde0c58ef69d3b159c74e4d938a66364a6b6c2291ad93ee62448d5080f3031c03c4fb784461a92707c5791c1d39de3148e769c4f157c713466d844219b27dac36306c20fbc16d84129f6717442384fb1844a030a32cc6591c613ebe0d381da9f5b086c0f0466f8cde000400682d09f57086c7804fa9834e077a353c6dd001a0c62250c6a71cfd074625081d09f4f177c2974fa582763cf2066c0cd0c8d3e8e2f0828e9d573aac0344fa181b60252642c1f919093e7e1d782250ac2167a323c4a10c8d3e761da818f0c8213025f4c1a317d1353e2598d4e9f371c0c2024b298a7214dc5944d8b85da362a7ccca1f0ae6301a638c5fb0be217dc6384f979192120c24788bc9193121c4644bd198060bb45e84f95833e085c0e64f938352071a7c8c3ef08f13e3e0c48cbe9f1b13940174e8d8bda3a3431b4e17835e385a01ec03d09ee0bba7c5c3ad08ea13022cec0f31ddd166e2cd80c10b393e2610d81dc9f0f012c0484f858aea13ea757c5ef09a63abc30b4f8389060fa42014f818c6e38d473f4f7f8caa1872784c17301a21b926d6cf091e3636b27bec2610f053dee1ff85e29ef3106c08c4f778172007c0ae4f758a163dce2ee84129ee30c1c7b24f6f9ae616ba7b6c2670ec13dae24a84ce9ecb13642854f5f83ce38a27aec1a31ce51a5e10986969eaf1dec77c4cf9890633e27a8c56103e53d3e30b864b0eb53d263738ed31cbe3b5400481189e8f13542b484fc9e8313642864f3f89b2144279ec2171e813ce60b98cd29e673afc08b4da98bda18da655c1791b5132966528ca302ce32aa652c16d02ca3292250c013000a1282300c6010c413cc61f3840285af0b4c16b4cb3826e32ca69ec13b027a34f233dc1d50cf60472797c2af0e963c5616786db0f093c4e05d80ab0d193a0e74184029e0713642974efb8cc61b9c18c800700d10ad60ba82b48c8f191c0e74eb99d721bea77bc2271e8d0e261c48ee185b60d7a76ece8b03b53b6e23481589bf705e4074811c98530fdc60ac2e90bc52fa610981d497bf03dc2198132836f11140db46c5875e157417483608b97121c2488be8836f17bc2f885eb185237ec60a84ab0c860a9c2c68b0d185a06dc31885cb07de12445ef45cb8b96171c23c847702a60d2415086c50aa906de2f885cb0b8a17940db8a2e9db31d5c39c85549bf717c42e385cb0bde30a42c68dfb16191c6639c87189bf730b40aa8dfb145d3b4602f812d0046030a758c06103ba00940614eaf8eba1cb427d4ea78bde185a750c3ed1d3f18442f144ff89aa13ea120c567093209042e885c90aaa3a8431b42418932159c1208e9e8803174420084fe9a9b353406b4ea386b60e4a72bc4d91cad0e0e2bc808b0eae1bd41c14e9f890212642364e9d89ae155274cc2f3060a00ba747c0191ec93a1602580968c9f021c042864e9cfb14dc3e246618cc201aa73bc6230c4a202c2be88049cc7)) (q (ReplayFast.packedGroup 6 0x18402f860f2136177c148510b9ee61442884c3011cad441e11281b503e5421e296909e857705ec15d501d8ad2421a7a4c4912039170e2b085c289ff15a427f4ec58c4636c259dc6231675388e3128e2288d7189c2354db780ae3b1216cc17505b1156631285588ed3015c7a442d1827636dc72f87690022000c1684e1f8bce387a69bc5e91a6d35262f38d48a20b12143aa51038962133a880c641099d1d362c4874ca11b14dc84650ff8956133a87ed0fd18e615c45eb50fd8ace15ac5ed50fb89321d2a87cc0af0162168287bc0bd017e168287ac081010e0e4a879c083010e11f2878d0a31fa143be08f828ea1db17642ed80fca1d7137417c850a96872d0c5a3848f16a543a6241848f104540f6241903ca1cf177c2eb828ca1cb14ac2f150e3831e0b1a84dc60f0a5d417e2459082a06340c484d8c3a95af2b5c5c84d3d89be3ff2638c61120bd30ae6388c2a9967091c6b1420583ce08125a1c483090a2d0a656cd3d196632b284cc1f9059d2cee3148625167536c63138629163936be17c83f108252bc66d78b13090a2bc26d7c48109162bba5a6c5790ada2d3265cc729092a32e26c1cd8317e6122c5cf4d838912123c5e04d059baa360c6d74bf59a0a375c68a82011b612f0e84c8bf5091e2f0a867c087219d272e15782ad1395438649a848f126d437e05480b5046d07d610c81f49d3f0fd474f50d58182435286ec21903e1436e0c2812ca1b337bc69182011b79435e028850a871742b41c5466ba14a19aa86ac0b1046d434e0c280f30255434617383fea19f0b6c01750cd892a3d5a865c2e706bd4326147828b031604b2863d0b920c33f448305085815a4212862c28b02920a42861c22703b94146828847ca18308ac2d24cab883632aa56bcb4105522b5a85fc0c1058d42f62f28fd8a177136c2b281a9215542e61238e9ea02f079c1034e3f9c7e405c5f550b78af225ca84ec60f2146178a53bca77213942d685485e2a1671bfc2ab50a192622524154895e9e5b4284796891aa1630a3c857c0f70bc542b605780ad058d0cb601b832c9fa318447e850ab8aca16040f850a98492092c01747478bca41343a350a3849a428a853c42d0846178a852c0af01621692851c24f005d428615782b31265427e11481dca0cb17b48324f818bda3e0284ecae905662a2a84dc49b182d4266244848b1741425e30883f9049e178a84ac4951d1941ce2f0828a94d70ab47dd82a291cb0ab41578a6a919f41cc46e849f119d236e472849711b519be02d866e94fb2b6c1598a7c94ef0abc1568a76825304a46804b0b87ce2c2a849cadf093e2b72077c0ef01e2178a556c5ed155942460d1826a9b370ab46cd508f8be2264a846c5710c3130ae2f78c2a9c3b179470e508b87f60d822ddc21f04750d4e1c885bb06a6396a844c5ed0be62b52843c4d50aa93f6e15782ce96bf0fa41f38b5e8e23179c7ed46378bee1c4431b4aad8bee17e45565085816213127f7cd93170d38fe1f483eb17c10f5e2998fee87930f5c1e480c28e331c6471f50838bca3f92840c5ad1d353e362718f8c9ecf0bec7b35035a06a00ba17ac2f508251c46388841c8e7f17b439f507d8ad241f2387c3eb0e1d296e2bb856914b541ee2bb907a8cab14e41178654a0e3373430e4fef8aee179c394876d1fde1d1437f85b103f241c26f3cde70c3936b61068daca0ff14d44d24d8b8bce18946c54a1f8aee15a450f507d8c2e379e7218de68e1f17fc08984970e1e11ba6b7c5f707d6127c6b78e80a0f7179c6bd507992ce12144ca50778e5e364a83ac4951c75318e63185670ada15a45264a278932289a839c49909362332838c4d50aad12d63128e5d09fd0d5625a835508f51c3e387841ca0df0ebc60a83669fc70f1c7f1506d8e321552775c0631dd53ffe01683fe9b17362c3aa4bc59ffe2f12734c5bd1cd20d1a171c2e3065541ae2f38feea0d308a476e50678162130a832ce7f20c738d431c469b8be21a6a830c3f71c9938de1a48e36a0bf0fdc2f1473586921cd23a4c22f0e9139162fb8e449ceb0fac24b8e74a0bb3a64285505b845e16c282cc77f0c6d31de311862518ed3f861d683609ae7410c6b98fe097c708a40ed4bad89b2143a5cacbad17291bd637a87068e4b1c9473f4b9b973615e42b58a1e97372e6c2b68a04972b2e54245848117252e565ca848517c5356e26c8d5a989318946244dd187d2374282bd0570ad615b45055057977a15e45214f999f32159c2b68a20953f17cc2f78a9ea0ab12242418c3aa0a70e9c1aa838ca0a30eb4261504f89022faa826c5ed0be617bc567504b89ae155a5b1c5e50e8d2d165a2834d16c522f6245848111791abe3b386ae9fd33fa41c94e2189163882824c2db06c12f665ec856b0ada28525ecca5d0af22f6252cca590ada159c5304a0f941e411e2b5856d0ace28427b7cf6f1df1311e8238c470ada28ea823c5670ae628e25eacbd50ada159c52f5045a08a15ac2b68a12a08b296c2bc8bd68e4f126c3938da89e2b3c5431c4d779aee3be2821c5370b5d410624d8e8ca07f08a42d04c498c46189c624503d8c4e404a1bfc3bb01160dfa81dcef1068d31d6174850a97ab31cc2b98a5a94b331d42b98a5c941f1c5c5ea857914b11c5e2b88573141d1c3e387871698c7318c2b9856f1495318e631857714b13abe2bb8eae9823) (ReplayFast.packedGroup 6 0x156404080850f3a0aac409884b0ffe079c71487f109970a4c68242ab832e1eb2074c0e90fb2065c3ef40e98f6a02244268e771a7618042f287570d0e03a4155434ba2ea1e4a155c82510961ffc045901681d3065c4068795200102263da87b70ab204d430085e5016a02cc05484cb22ea08f43e382c102821f9c32787a50f5a1e7403bc1e7010e020403b8085010608bc0448df51bad02260f38dd91b1e35c46888dd7069605e4074808905560aa46db47e7907220ac40d88070fea216c3f3848f0f9309141548dce8f8f02a405a823d22ea1564040808505261c8c41591890fce022c68947238ab20a4c04287ad0c9e1e7411787a503ce3752327d1750f8d132e3fc8827091e218431487910c9e18042f28dd30e521c8c3e48849091e021c041847b08fa12541f284cb1b960eec17688528f931e4432786010bca021c0418d990f9211ec2f682ad20e91ed60438081010638343db847d07ca11ec24a91910ff21ed470c884990921802427c5f11c3920163148625100921264278539109115666a28cff0ab135166a287a509da1e326f2c1e70cb708bc32d478d8f3a37943df45599a8a1e342ac4d458f1a35ea68bc3e910b304042024837a31235123fcc601107214e441b4791a29618023c7c6010afa15ec42c85ed0f2218e23c6c78f19fe1fe40c9878c99f738bc73d8e288ff335143cac7f90f2a45d440c81e70fb11e563fc87950f3a15ec0f3881890072064408880d0f2e1fe23c7cdc51c1a1e3c3c98e770c02179469d87570e721e743d78803108620043cb885090071edc3e388630f491e5e0f38cfa8f2b180440a8535102d1e4e2bd8e048f2318043c8853510020ab440a479190060ab440b478fa2ea38343ca87910f1e064c3ec47918f261e5c3c881930ff11e5e0f38797032620623c9ccfb0f26064c4064cfb810e020404280830116345c67d834d02aa20123cac795032620423e7c3d10f9d3836043808107a20e426e2c841089a21362488493091a20847018834908312342438e0d1c0621023dfc7c722ea1efa425c601109a45d42bd88490a6a212a42cc60110b214d442a464f8c9e371273ec30721e9209e300882b0a72209a707c6270c521ff2704ce09104a12044114e09890a122c4204e059c12180269dcd3b1c1e240a6e9c601102a14e440d48618c02200429c8806906743a4419848510411f2630088610a7221522acd1750c0217943db87c70f921e943ce81e71cfa3f7c3d7834d090a15626bdc7bf1ba6180267fc44d0046005c086485f869a15ac836846c8f9f021c04082fd071d1ed6244808701020e4487a83b705d63a0a356c20503ce42cc35647a18ae635ea301cee31c5118063e78e930f4a18043d087ad016a02cc15482c10c06096c67f4603816a02cc16087ad0f420aa4054823717ea1e72300c5310c021884301918f016602dc26280b505921eb43d087d30f4a1edc3da82a91c09202e40581e710bd464617e90f4908b1ff40f3884497eb02040428bf49f4f176c7d344f799ae13dc671518f810e020c2ec847c9d271814749518d9da60c6a749c5311d25462e3e3879d03ce1e928c4c7e710b6079c4035187816a02cc1605185816a02cc163447f87ea11fa8c1c3d105fa15241ca85131dfe3b7a7b9c3071ee6331a8c0c6250ad6124c39450338c0e40ca8bfc48d09222bfa8bec02b07f6451623e914508ed2d562468b54a2f7121c2488afca2f3121c2468b12987b123461e5177891a121c5b55175810a021c06b4c39891a121c61c51738c4a159c5b15171891a1ca28b7c8e907762312395c72b09f545b6156876e896b15a425a4c018a66300a475cbf90a6a300246dc3df0b79233e46788db11d545ae3078290a2d33f541b0516788fe070421e5165857e04b28b1c2e708e60d9a8b0c0ef005d3e3e23e8f8f08ed34c66988fc0a2bf011c04b50f1a1e200ba8aec6090972190a8adc44f061d45662118edc846308c47955157893236a28aac2b3048a0a7a7cfc5b71f3d454e07680f108f141ce1ea838c99fb05b467e4b89842e074a572c5d920e52a1e5c48ae505662a1a8a8c59b0b3e0ed4321465b9c520aa432d514f8bd212443944cfd82ca33f28a6d14d136a271429989bca29b45344d98537135d453629a85391375452e73e87c8836b06d40f84f27875a3b82118cf270461452616a839f063541261d29048a28f09141505145831205728a1c18d02612ea64628ba902262a528a0c1af0442076a86dc0f321b50b861d582e1065544fe329831b227b00340098e72a27744ec5bd8195117144ee0cb819311d544e6891847d08f2143c16d8fe0a26f0d6c23e5135895611e2899c0eb025d44c611481e0a25f12445b1512d87320efa204c49102021022895c4e3065214ba7e5c3e71f961012894c5e71b8e171c2e28feca24f10841a351258bda188c5b151238bba11e423e82e91fc13f6629b82c48deb0d7423b46c78bca124c7e143e38bca124c7ec4387870e0f8a237c6c708dd0df6247837d0dea3cc2887d10f1935448610780cc9e6f015479b403d86d600f27acc0df00ba063c7ac511f873e0b5418c4caf830232ba77dc5611df544763318068a237122c39451198ac20d8271ec1551c79445e1808d249cbb39747c24e439aa6390c75346498c9201aa88acdcd0c2d444e20d82d0a223123c798510f8eba1c0c798510d80c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e24670481b826a05cc08b47e382fe20e2155c0dd05551a4e0ed8029025d19ee19c8ce4801f0a6c0ac400b82fe015c133800b1daa3b94774800f03a9002e004800b0cf512760b98175070b334c0dfc28319c1068603e852d19ca016c2908ced018a02c405680af0152068465180df108233a466e839b0b5a08340fc881b1d3506860d081bb0a5a33942908ced0a2a0314058803700d6129c32e865f0cca339c776849d0d261ae466e820d03f207ac0df82330a9a13dc2d682db19d20e141b0449d81c233a424e839b0efb14b4672449d81c233a406280ad1d7e1b8401b851500fa1f8c672849d011a1054008877d0142085467085270a56216c669813b0836045c67582611e69216e14181330fd703d4857477d80aa1df436e8cd302e205d466a8ce10506355a3f1c0e119d200dc40685150cba3adc3f1852d19b11f8e0d08213039d0ee606e8ca3006e038467480c5015a02941cc839b073a339c6728ceb086e0b843f5852d04c20ee466c403581ba328c0708ce9018a02bc3f18cd9006a216c0ee4035818a037465180e119d21f8c66c80af006a339443081dc806b0374651813b02e601540708ce9018a02c405682d108363cac20a8ceb0cce3b9c369883919c200d432085a71e86130a430c0c501ba328c0708ce90fc633640d881b3005a02c4210832a90b70e641cd839d19ce3394675842f05c11f8e03e813b02e6084c322877d1e7a09841ce87e290af04d409d812b19a5204620a841b1021215621b8cea90a70e747874851866633a2425ccdf1d7a335a424c34519d9211628a85170b4616dc676484180ba0374061483d82ba335241cc07d042a3b52419c14919bd20be107821319ba3d2c66d482b8752190426684c290533aa4037482799be09e466c482585ba359a018c0611e5601a466b8031034e00e401782dd19c5208e66f881f84f2334a40dc17702e605c46758cd319aa03cc40bc1471e2d204e01b84a6902304cc669480f837a40323f8c3a30fe233aa406c0cf00d514ee29d831a901703542d683c2900f158470b472184f2337a29dc7210a75200e1d691629003048414647ff84ea337a3fec0590cea39cc377801306a11fee03e8f5c8ff30d14651414f829e337a3facce30fe70e1482447f1873e0e6c6738ce9010e3d623f7c4751ccd1fb613082c88cc333a428a820f0cc201dc032822d1d8e0e6c1ce8ce519d6018c07181bd19c23db4669818d0fd91986000800b0cc11fb6191832700ee149428a80630fd609845c48eb70cba01bc0358135006204b407b909c8fd704cc5ef80f509791f9e6e18cda8fcb05dc0ba87e399d61f7e79a8ce08f2b18943ca47dd91161f662bc88be8faf15dc2ba8a148fab15d444247d399fa351a3e3ca87166e0aa456747c595922e0c1548b30885310a454282b315c510a615782ad14e1022654382af0111108621484210bc510d621a89cd13ba0acc50144359396276c15489f0885f10bc21a8e8a8f7f29dc56b47b795060acc570419182c606423d7c43b0bc51e563138629162d0dce6c48d6086d70dac6b2837319d10dae1bc836b19cd1e4e14d81ee8c9f033c75c864e8f2304ec08d478f805a06cc7fe830e8e470ecc843852d005a0caa343cbd118c1193e1b5912c8ab315642324601855a0abc5374559832a064c4a9446590ea065c43542ab843608da151caa516120aa45ae40e996222abc1548b6881130ab453940778f4a1e7403b80e9054645d4044862708ca206440b856d20560bac2ac9013055511963ce860100ee03a4151808909da02d40598087010a020c3df87c50ada079c2c187d3058e0ab46f18d9108ca11a43b742ab902e442440742a38c0203a427687bf011201dc3e787af069a15ac26b85590c4e179476c420587da40a2074c7ad011201dc30082050ab214d415586270bca38142bd876d1dc61e948c580e902aa0a8a2acc46110810aae2b485770fca15ec3f1423d8db63c1a102c077011211842ac86010bca2004702857b10a2205407482050fe6210440082451b9e1f82102c80108c20a4c123884102aa160c40a8801016a02cc163885502460ab46b7883c80ef35ec0449175040a0da403b4205a2ea08144148fdf0c9d0816102882b1fbe1e42102c089055618043ca878f0a6e45d46ef86270bca02d40548531047a1e4c117876d0eae1e94771868703ce081471481bb0f6a1c8c3f647b585fa144a3cac461232220ca3c7c6010a6e1e3c3f14793901a3f7c40b478f9fbe240a327c60110b614dc42b44cb8116347a155ce7d22ea022403bc4610ab204d405a80b30152021c04187c7047a0b040a0864f0f4a081c03b89030faa0d3415481551b3d081e40187d880ef021c04281e700ee20ac3fa834d0552378a044c089089a1eda074ce05055a160c3e94089815202d411b87b51a76022473b8601109a03a41558207010e020c3ee87d71b321fac23d82ad1c350aae408880f101a366440f85ed1c39081e04480e9109a1ed469d8e770c02179405a80b3010e020c394877f0556081c6cc82c708f61254265808b0f1e36a4405478f8102021468a82cd1a21132e3fd916d105d081e3da88230116081a1a5c29319950aae8ba878e840f1ff40448e77109a18042f287570d0e1db47718559010202141a588451c52081c3f781bb099503a607481bb011221343da8d3b1cee18042f2876d1dc6) (ReplayFast.packedGroup 6 0x336c01486aa8363002c1d4882e830b082c1ce84950016167413b8eef19aa04c407a83f9082a10ac2168ce50bc606146738469223e1b9c38f84a50c6a0b2a0c2ceef0056002c13b81310b3a05be1d7855d1b4d052e0c187e504ee33820a4c149036206cc2104149805a204a032c63502e609840548cdd0016019409d80e319be09d467081490da102e6072815d1ad5004610a8cda801305fc773805701a620e466d865d0dc2002400886dd042e084466c8cdd0556328c05c8dc2811b05fc02b80d30276046c0a5865d1dce1b8475f8791022e1054008872319ca0e6c04688390a2a1f9a0a5c0d300d1046e0bf8007000600dc08b8cd70cfe36fc37580b98a2a02343be4035843e3bd2010c07d03f23a6a005c11b19d2034c010839d19d6002c0f08ca280430084651800b801619ea010c11b19d2034c0108cd9006a01ec000800919aa06140c38cd319c204ec755814a806b046c67480d3006a008466c816f18fa31fc05c8ced03c23b1c6758217041e132467081870b72335403786630cce1a44369819b02d21de42d486d68173002c53940358016339401a8339194500d6424802119b2085c0e58ce10b7200d405c48498a2a002c672816f017e02f41978ce300723cdc03e807f00f6336c6738cd505c215840c3915d0b49002e08d8ce9004233640b7839b0016334c0c5818519c2335410b807b01a6212465186470a2e33b419e8ce300723cda537c03919c5212608d8ce90736002c669818519aa01ec0b7802119b20164069818b19c2085c76a86519da60ef2005c11b19d20e6c0108cd900b205bc069800b083633ac0c7818919c233546b5821704ce01ec76a8db71da604ec65183bd868a0cfc6768f0d19c5002e08d8ce901a60e6c0108cd900b205bc0058ce1030e335403d88490ca2212408d8ce9001633840c78ceb09920e6c06982d11946008466c816f017e084c66d833f063e338c3738ed30e3e1bec25183bd078618d41b585a71df5212608d8ce90736034c1688ca300421a4c66c400b823633a41cd80d305a2328c0108cd9042e002c349c5171091046e08d83431945046e08d84f7868233b208dc0cb09ee008466c816f0666339428b913f042e33842dc8035023516e60c5813b19a514ee1098a7689ef02740f0823b99d60e8c3c941e1804233640b7818d031e334c7d28ce0824b3d44673411b82de062c0c3818f19a635ac7bc8cea8173062c0c38a6f19a5008601080b919461c8408d40b9804202f405c813519be09e40f086930a56456205cc0b90042032c02a818d19d6062c670816f015a02f403486651dce1ae409281db2282069c66d8cd7190a20e466e839d047616e467441258e42008205cc021017a02e405980370072335c67181a703ba076c3078281024a209215ac7ff19c101b629181dc806b397c331806e8043334c05680bd0042077403690870a2a14846728035023304ec651403599da04d475a82ab0086011466e8ce309ee0d0c1698ce90b5a0e6c29d4021815a006c01a802119a500f666d8cd719ba07e447f40219946032c09d806d034e06bc66b8cdb006e01a432e86651d7e1ae40108ce1007a321415a402182de061c0108d6b023129de66e814f9b2a336a08dc0ad017a076c00d803480db02f40ee852119da421c67281db04c214540b780ad00da046c0a78ceb07461c84669841b14ed053e0c6818f007a334a08dcced1d6a0cfc0218bad09ee21da036cced017a076c0908cd300da106c675818f029e00f2036c0bd03b60484669826103ba14540b7811b0cfe397c3758663029e328c036800706390ad667682b519b929de08d86cd8cfe1bac3664a73866e33924e6c85119c91e4e1998ce48d9b106c18f468d847e337215ac0ad198100f615a8ca3019633840b780bf017a015401e82611d2a335c01b913103b6450403485150a5614b40ce8cdb0cba3b9c7458ce5042a20e477684a70746339c6759163031215343c98cd4807b328c065816f0d1a335c01b86cd00d2335432e865f03123afc36f8ceb0f22045c20a841b00223394296832f05c20ccc6718ce7007a33a2346cca3019633844e68ce50d1a01bc675865d03123afc537ce8919a90ad665180cb19c205bc05f80bd19ba0844166823104c21b4476686350d3e1ae415a82350b4e19b42d18cdb0a5a0a6c6728cd50d1a0624675423199463384166821101963ebc66b8037046207e466d81af0d1e029c0f98ce50a2a15842538ce6942b450403e8cda8da3032c16686d10571273605e852d1b551a36065816f015a02f420d83a30cde0b441088ce90d1a3372407c26103b500d60a78eb4804306bc66d81a719ae009401080350a5a06844078ce4806b06bc66d81a719ae105401680250042204c672841b19d606f40c780351056038a430c1af19b6069c66b8415005a009401087e3037a33ac20d8ce50a5a204e1d9832a8fc7083466e81a10069026e04d85152261026e04d87e319ba3a544098cd68fc708344e541498422337407083a91e890456130806500b60e6c06788610cba3b9c3708eb7022a052466981d119b209d46e18ce10fc6336a0e8c51703a12186067881b826a01ba08ac1350736328c067851500b6023418f800d000e0044034865d1d7e3adc430814919a6106c40d8ceb022a1b7479a8ce10296085466c89cba282336a430c2611036334c13c827719b2)) (q (ReplayFast.packedGroup 6 0xac07980f501ee335403d800f02ae087c1158225045233746708cdb19b2034414d805903a600f4672843719d605bc6738edb07423aca01ec019001e02bc10f8cdd0452336402c80f319aa08ac670822519b60a6c0d180d102ae01ec00880e519be0514651803d026a01bc32e86630cca0b3477686cb0d021b7434886b9046a0adc0cd81ef02b20e7c120403d801e08a466c817d044a336c7358261001604c4007822919b205f41128cdb0346004400c821f19ba073c28b8ced00b203cc66a822b19c20a6c06880f502ae01ec07b80e5005200f40f481591d7619c41d18ceb038e10e40f641e98032003c057822919b2087c66e8cdf00220514651805901a2055c0798cd500f611840f4865f1e220e7c1cd8ce719d20b9425f8a6e83d31184007821f045603cc1128cd519c2336c14d8019015e08a466c803d02fa337c0d18011039e145c67681451946030401580291d861b7c0f7854d038e0d9c276850919ce338c16a834d00720bba0a2c1451d6905f6007822919b201640798cd5045633841128cdb0536068c10f8cdd01a2055c060807b0022039401586991dd23b0c3418ed503de05641cf854d02f9074e007822919b2089466d81a3043e3374068822b19c203040798cd501ee03d40088515097a33941318689039d05f6230836719cd055e00780af01e6335400f802302fa05ec67581bd19c1003e011801f001607a406180c5001e33841058cd900b203cc66a807b01ee03d4008802b04d6074c2a6829d19ce0a2413483e10bc6157c1658cdb04c2049c0d18e6b0d323ba476186ed1daa07bc0ab828684d3002c007826919c10a2600580f501ee003c67081d3053a339c28a84bd0512339214ec55d04d2178a0e9c26b0046007c00581e9018603140078ce10416336407b80f501e6004401590c10b42145425e85a719ca0a24673869d06c20da41ec8f3519d209841cd83bf0d2a074a144c023003e002c0f480c3018a082c66c80f319aa00441cf8171227d09ae011801f001607a406180c5001e33841058cd900b203cc66a807b01ee03d4008802b005218d431f86410bc633ac0be826b19ce0e8423486710ce619d438f8ea50dde129420a828703e60b7c66d42878a9a13841a8881305aa3392135c55d0d3909a631f8287059507a60f483b319c907a61058cd90b1e07a466d81a3072e01640798cd500f600440728c7d18fe0ed41d78ceb19ce05f423482d50ce23b5433a8e731d763b4c37785190a363b6c88f8351069e0a7420b85511e9907a60078ce103d2337c13b87e483d30e5c1058cd900b203cc66a807b002219d437781cb872e00a41d983b5075e33946758ce708d20b540e5400f8416336402c80f319aa01ec00880e5005205ec2c7859d1d76003c1cb83b3076a0ebc33a8ce519d6339c37784691db60b5414d828906a1003e2ce8ebb0b1e03cc66a817b0416336403d80f701ea0044014800b001e145425e8ce504c6336c0f981e90a9a15846758ce7074611a43fe426382f60044072802b03460a6c3fd869702b20e7c34c846119ce3b0c1b3854d03dd07a60f9855f0ac2178c23e86b6801f008c00f800b0186167475d858f01e633540bd820b19b203dc07a80e5005600a41f0843b03d2339c33d81f31cb6336c230800e83d300ac21d843719ca163c0798cd500f600440bd820b19b2016407a80f70046007c00580c307c219d437786731e3616743678ebb01ca00a463e82d50b7207cc2d28cdb0c6a18f40d1829b057607a42f1826b02b209a413184d10ada11aa2dcc059001615341a884610d6e178c2af85b88d6f18f421c84c48877163c0798cd500f600440bd820b19b2016401580f501ee008c00f800b01860f8433a86ef0b3a3aec072802919d61adc67384691db60a6c66d81f30abe15342f1835105aa339421d88128d6f335433d869d88f20d9a33dc0590a9a15842dcd09119b50f861f08ceb07460e846728ce702df204c0b787ae87c3002c21b8ce5073633a41f0839f19cd0f862dc83d907c23f84362857d0bc610e42614437886e204a2cec58f01e633540bd820b19b2016403d80f701ea0044338859d19d619ec1cd839919ca339c21b84bd05c119ee07a80f701e633540bd807b0022082c66c80590b1e19c4011801f00160e5c2ce8ceb0d6e1a740148ce91eb6337416682350b4e2144672839f19ce16e428a86971ea2336a2dcc59f0b46157431e85e28b3b0e741d189cc8b1f007c011800b018a034c06183a919d10a262a681f319b5082e39082888397368c1a84011841600a40e5801103b5085667480df194604ec0374011842a339400881cb014a03940058261049e167428a85270b1a163c0f08fd101ee0ff466984c519d61b34657459d8396082c216c02903b90ad601580291ada14b42ae824f0b3908560e5842d056a093c00881cb0056085466d852d0abe16767e88812885b072c10582898052076a0d0c289023900460e5820b01ca00a40d083b3076a0ebc6728ceb19ce10b40f182610022334c20d8caf0513398488f40118052072c105842d03c603dc144828319c2441c008442d8342165c28a83af19ce0ed467583b319ca072c10580e50052002c0f98cdb042a33841658ef704c210862338cd28343072c105801f004600a400580c303e6336c10a8ce103ba068442542ab83ba078629390e48397336410b8ce10426) (ReplayFast.packedGroup 6 0x3d6a01ec08700ee339c676839f066a339200fc061003e3362008cca319ba00441cb800b0186007c66c803d19c2026403284cd04c20b34651801101460e5c00584c30982015c20a861107ea33543c88e8b0cfa1a7c7388cdb03e6157c74f827119bd02666518011027608c202bc3970016015c261403d9946007c01e8cd880af3e2c673839f19ca14b421781dc807b002c32080110ffe0b2a00fc7611eda09843ef4011845208ac66c8f6d19c1003e015809919ca00f466a80f901f6003c1cb83a3073e0e6c6758ce719d211d41b3835f0aba178c31e83cf1f15003e01e8cd5001e334c00880e5003e008c005809d19d605140ac8125076a030c02b8ce91ec6037c66e8ca302763c2202bc159024a027467580f5028a055c66c809919ca003c6698057002205cc1688ed50ca2328a0acc159028a055c66c800f19a60044072822b044a338466d817f04ce3d4a0acc0d102b1051604e8ceb028a034407a8159843e33720a2c00f19a605cc0be8ce104560514130817d03d233820a2c17d19c20264672841502ae336404e8ceb003e008c0058159024a0ed44158641037a0514422869301c505f604c8ce5001e334c0ab8cd900ae00441338159024a3b547738ee9028a145c676816f82de1fe20a2c00f19a6004402b8ed51dd23b4c0ab8cd901320514672415982b201f41128cda82b3055c66c800f19a6015c0088ed51dd208947358cda82af08a401e8cd501f603e401482aa81eb007c011800b018a034c06183a719d1027601480f519b2055c113880f01ea33640ab8227001e334c0c0809919ca106c01e8cd501f603e400880e5005232bc33f86eb013a3b9403e807f001a336c67383210a2a385c0f18563050a178a04ec0290139055e07a8cd90052055c0ac80d119ba086c04ec09d0a2a07720accce101323394072800f19a6055c6578ec901ea33640c0841b00ae0044772883919b60884092415781ea3364130802917c503d607a8cdd001e334c0c0809919ca106c00880e50016087c2c781251dca09840ab4125805201f403f812519b503d6068800f19a6060404c8ce50836004401480590a2e33b407a807d00fe336c67382251ea103d60078cd30022060466f809919ca106c07286e51dca04d4130861e80b3194c89e8320807b00f402c8cd9001e334c0bc807b0132339400880e5003e008c005821f0b1e03d4061884101c2328c674813b073632ac6db8ceb04c205f207ac00f19a605e403d809919ca015c0088397075e0ed433a8ce719d61bac16a841b063100f666e800f19a6016466c80f504ce3384130803d03d103d666e803d00b2336404c8ce5001e334c07a8ce102b21fc43b08ca282b3337407a8ce101a2016466c800f19a605e403d809919ca015c00880e5003e008c00586751dca1bac20a841b19d606f441583bd01c503d601e80d100b233640078cd302f201ec04c8ce500ae004400f80230052002c0ac8f110ce61dd407a86ed0d3e105420d8cdb19d6072c0f980c30a9a158467382d506a211848428635059a0ae20acc09919ca003c669801f0046002c1cb839b018633a406f8f6d194500f6068805919b2003c66981790132339400880e50056002c060822b044a338466d8267053600f407a815907460e7c1cd846119d6339c67483670b2a1334779415784ce0b046704145862a075204ec09919ca003c66980e5003e008c00580c501a6030c67483a7074a33ac2338ce680b300a404e805901a23e2466e405982a602740a2802902ae0884113821b19b6338466e805901e9055e04e842c828b0264672800f19a6007c011802900160e5c1d1839b19d633a41148f5b03c6030c12780df01fa328c1fe83f900ca421204ec029013a089c088c7ff03b503d60078cd300f6015c14d82d8813b338404c8ce5001e334c00f8023001608a42c7809d072e0e6c0618ce9042a038406f865d19ba328c75f8e8902760984118409d801e0264114858f0a4e1454669817900f6339402b801101ca00ac00c801f004600a400586730cea19c434f86eb1cbe05146578dfb19d610541da831b05aa339c04e8635098a0ff484e81da813b0aec4038cda81330ce465180f50a2a0274130800f19a600440cd8cd904ce33840ab809902f2044466a878319b6068c41481ce83a719740374157801e334c04e819b19b2099c670815701ea145413080110016074c16041e980160b020e9c21d0446337466d80d10ff5066e29680f482af0e5c04e8261001e334c1998ce907320e746738ceb02ae33640bec2670fbd04662128cea81eb0274130800f19a6002c07a8cd904ce3c7c67040f58052077a04ec3b30232397c33183391946027466c80f519ba0cbc2318ce282af003c014839d19d635b415a824f0fde458c07e40f58052086c0ab409d8672328c08c8e5f0cc619f4752801102fa066c66e809d01e9066e008816f82de01aa0bec2e502df00140e64119801e334c0158119030205e46758cd501f203ec21285288233003c66980e5022e0ce408c40f5801e334c02b801101ca00ac0b7821b043a086466c8ce119b605fc03e80f51daa034c428416f801e334c00880e5003e008c00580c310820314651813b02e6045c6db8e5f000244720abc52d03b90516014880e823b04ec75640f59d923ba408e8f2917d1016613081de807b1a1477481a304ce0732007c01101ca))) (q (q (ReplayFast.packedGroup 6 0x83c00680cd1945001e022805f01720e7c0038ce681730014674801f0006336410780d100b201b628b84f6800f0014674800b1d960014674801f000633640068ca309ee089428b8cdb0d2e1a8475b86eb0cba0c7400382e4808b0014674801f00063364107800d1946034466980450a2a191c1d18010808b334c0028ce9003e000c66c800d194613dc28b87c322421934008c01119d50016188801f00063364107800d1946034400581490736011466d8085044a030c02f8cd300da1e1c02a86dd1daa3cdc743865d1dd200140378113039901b60bf80b919c10116001801f062205240228ce1045601b405c8cd30782020c0b88cd4817308ac005817919aa020c7bb80c280db000c66c81a300fa0e6c0068ca3003e083c0688055001e002c36e8ed51d0e1974774841500de073409a811300d901160018cd9034601f41cd800d1946007c10780d100aa003c00580450dba3b54743865d1dd2105403781cd026a099c036c12d19a501161cd800d1946007c0018cd9041e0344007800b02fe334c02281cd0d423adc32e82e500de001c09a812d082a321a022c2610fc9000e114800319d2018427b800b00ee3bd2010c04519bd000e030801f001a328c005806d19da01dc06180b90766339401083b5075e078c6758ce704c20514411841b0342447c00180de817333b405c832519c902e628a800d1946007c2d683b5075e33ac67381d51e7501b6290806d19ca007c00581dd00423ac2036c52300d9007e00f8cdc808b052c0c08cd2803f007c6608cec803f0034651800f001601dc00f85150176336405c8dbf008a335c01b811519ca01ac1d783b50cba339c67586e1223e337c20d881f1021045610d800d024a328a05dc01f00ee002c28b8ce5043e3baa00fc01f0f82007c05d811500be334c0068ca302761e2208ac60f00c601842988fa700be0a3c672800d194604547898ce88177007c0a780bb00160b242c1823e829f0034651806119b2017c0658cd30a62003c0058ce1221a05fc42b8f3c81bf1bac333880c81a73a2c0ee4045801a032c651401f80ee0034651800b003e087c67480c301a60ecc1d78ce519ce3cec3748ea5008a129c01b8cd71b7e336434b814e808b002c03b801f19d2003465183af19ce0ecc6728f3b0dd6199c3748ea51da601fc1da8ceb072e034c10f8597008a3364295880d001a328c0078003007200dc6718cd71d2a069c412826105021082022c00d1946002c6d281d10fda3382006c00b00ba0d146768077037e00340228cdd043e16ec2c280c2808b01141a18ce8808b00340df8515067233941a28ced00ee0174005839b0b5a072c11480c3075e055c67386fb05aa4632006c1bf033633642958527068a33b406e8cdd01be33a42d6833919ca0e6c28a800b001a334c0b7880b0df61bf476986b9063e1ddc20a885b19c100360cd8cd9068a33b406e8cdd01be33a42d6833919ca0e6c06281bf0a2a016c02e800f02e6072440586fb0dfa1be476986b90636056418f8777001a0b546718ce10dba339c0228861219d07260df819b19b2149c06f8ce901ba337406280b10a2a0ce4672834519da002c63f84c7099233ac0e4820d0422336c67091410c823e7413e8e9f098507260b9839b00b6072437086dd001a0c6a0e4c1730b5a0e6c35886f90e6e08d411983bf0a7a06642bc905f0ed20c7a0cdc33919ca0d1467680df19d20e6c06e8cdd018a06fc28a820f03d2066a0dfc33919ca0d1467681bf19b2145c0e480c501ba037c66e8ce90336083c1cd81e982de3ce489f41c9867233941a28ced037e336428b807700ba002c0e481cb19ba007c10f817d19d2030c673839b076a0b54675831b03ab39443bc41cb99b20ce41a28ced00ee017400581cb01860ea40a48ce883970d14676833919ca145c112822b19b6338434b8e650eed072619c8ce5068a33b40df8cd90a2e01dc02e800b0b4e16ec66e85ad19d20ea4061822b19c20b344ab41bf868a33b403b805d001608a48988dc31b56127466d8cd7037e030c1d48ce90392169c2d6868c83930ea467483b519d6034c03e833919ca016c429820d21aa33720dfc07d0672339402d834519da031406e80df19ba33a410681f9073642020cdc20f0736145c40586fb1da63ba418b417d875e087c420416f801e132440b8cea82b30e6c785415787360ed467583450992202c676414999ca3364107805b01a60e5c007800b075e0ed46738ceb00fe0b540bb913f0ce61b7476a85171d4a19747698ced06322044130816e80430ebc67383b519d60b5403f819d00b6034c1cb800f001631f463f81c9034e06bc66b8cdb041a07e40bb80210ce63b546d685ad1e363b4c0f583190636154c4088419082e106c28e8cd3053206fa0a2c18103060e12092c3b3024901b60a4806c824b02340058eb082230ec4197842519c60cac17083370072009c6738ced017233742d6864e8173002c0468f44806303e424e826119ba0344007800b0ffe044466f827904f609c4669803101723702088cce119b6020c66a829b0f4903e609d8822811b02347d6406780ce33aa046c0e119d2337c130827904ea334c0468ce081eb09d4160409d806e0266062806a80cb0edc06886610a3e33b202bc4db0a2100f610d8110806b004411d401f81c200d2008cca30022007c7898cdc802300f40058011043e) (ReplayFast.packedGroup 6 0x177489b414f831a130a0a5c2ad0c7505261f385f12229051621391428267177c127824d20b904ae26985fb0ba904961f7835b1f1e104a009c4db003e015c75181a90092004a091c521226101b61d6806c823b33c46c0411b803600a408641198c521ca208ac5490d510446303864281f33c7c32140f5874a0d7a01cc1e7007103863aa85cd09f5037e1238cb3206903461fe83fb1c9903364728a7e819715e42ba8a36817740c462f40b9805a02ae11281f0815313a400f40a7805200640e340a58c522d8a051c57b1ccd02862c0857e813f0bb47c2409d8612104a04dc2470526041c12f4099848e0a4c091408d8b9217142488c9c80ff0c9c781406f872a0e44036c2db06cd0196248806480d708bc1674069932a019e2f88445130d01960808c9c800f001c6908d0b03f2346a031c3cf07290186609849b186d017e2ec85e10519016605e81dc800b018400240458af20e0201ec5790116124c37b40398ace412a01bc6a9227100d60f3915480630f9c176848f080500860c784c2803f0d6c2b24013812202bc06d8e6d03e50046248848d17e5003e82a904f17e500361c686a30725002e2ef85d7051500262b984d70d59001e0038ddb03fe36ea003c20103f636d2001c0cb222500060048261001633640008cd3000e000c0068e9519ae1f8c4e5400d801209840058cd90002334c0068ca30276001c0528003018a3374071820d0022336c67280a70136145467382d70ac21fd2004c00119a60034651813b000e000c062800f001233741088ce100de1dac32e8ed719a900260058cd9000e00046698003001233840098cdb0fc6335c0d3803c80270024670800b19b206bc355400980060384674800b19b20004669800d194604ec00380a50142031408d80690cba0024799400b99be002c003820f04723372005c00119a60034651813b000603140098cd71e56199c36980070426336c10b8ce1015606c467480a50162002c2d38e270ef20f0c67584c71e6a19047ce84c304de3a7a009c007041e14ea008c007042233841068cdb041e33643ff868e800f001c00680110006038c000803519a500460098007014600046698003018a003465180e119d20e74008813b19d6336479a8f3d19c1004e00380a30002334c00180c5001a328c1308013023a3362009c003001a328c0088ce901c219b40184011802233940068ca3073a33ac296811080230004669800d07360e8c0088ce8800f004c66c8007000602bc00580f519bd004e0008cd3001a328c09d80070002334c00180af0016007c00981811e4233aa009c0130005007e0008cd3000603140068ca300fa01ec04f8cdb19aa3df47564013818a003465180550dba074a003c00119a6000c062800d194633840bf813b000e3cf466c4007800e00346518013006e335c0d38003015e076a009c00119a633840bf800d1946015400180c5003e1b7432e8012803f001c0008cd319c2007c66c82670f3d007e50a8007800e3382009c00d194602640014007800e01ec66a800f00160572003c2610002334c0bf8003018a003465180551daa3b240008cd3001a328c007800b1d1220f2002c1a71049000600180c5001a328c02a800f0016001420a80010dc2001c009885701f2337c66c8277085633846728175042e1a9a003c003000e0384674800507360e7442a8ce48027007c66c80011d6e004c1308e6b19b61c74001800701c233a40028415018a00346518d9519ae067c3228f950772028467090ad0c8218d467584c90945007e3908013800e0014001800d1946007c66c808d0c1a004a00fc00500ca00043708003000e03846748005082a03140068ca3001e0e6c88f831f19ce145428b8ced1f3e336c109866f02ee019a009c0010dc2000c0038005082a02bc0068ca3011a3a5428a8cd71dba391c219819d19ca0ee418f40018006001c002800d1946000466c808d0c1a108c7458e47104e000632e8003000e03846748005082a03140068ca30856109c6728ceb073605dc0378001026a085c66f818519c1001e002806519ba001c66c820f000a105400f865d0dc23adc010806d039e004c18e4021801a038c001401f801a328c00180c5001e002c00f881b0255007e0068ca319ba001c66c8005082a000c06280ab0152003c308801f19d610c404e806b00de335c01c804503562094671401f841e0e8c0bb8001800603140068ca300aa0164036800119d1001e007800b10661c8409540019d0e00044064005801e002c02f4003800a33940038003076200846754003800a3394003800319a605fc670817919aa020c0318181037a33aa001c07f000a3394031800319b2003c0058133025a098409a801f0cba3adc7358cdb010a3ec200fc00d19463c9400f407f800e0014672807f19a6060408c407f800a01962158ce4800f02e466d8085000e00146728063003e000c66c820f001a328c06880550016019476a807f19ce0eac7d840b9800e007c0018cd9041e003465180d100aa01f476a8065801a328c0328ce91dce02e46718005065e339205cc039101901960028792808b003c0058135025609cc66f4007800a33940038ceb073a2142003c00519ca1094428800d1946028c0028ce5003e000c66c839919ce01941704005801e002c00280a3008a001c20a805f906604b2002c00319b20014674806d003e)) (q (ReplayFast.packedGroup 6 0xab483243998732037a2d4d0590b521ca230fc0eb051d087610e90c88b5316a439345f589363e022eac5b91345174e31289b08b73065c4aa438387760e0a172c2b321f612640aa82e50efd129e1f484a68b5f0acc7198ee30e9612548a385ad82a63e4211ec22f047911c60f384708b47079c39d459182aa0fac2c84471869a0fac0aa8fe708e1168624686188b3b055434d45918e32218a2c7c1550e1d160630385530bc515fe084834a8ac703f404e802e82cf08bc0b3455b8bc641bc205838c896f12dc06144b18962190a1fdc0d901290e5e1fd839687430fec1d0439987f60e62057c3fb015d082e1fd820a82670fec09940d187f603422a9c3fb1f1915461fd90b481bf0fec06f40a187f6028229ec3fb104914ee1fd909c8a5f0fec64a452b87f61d32294c3fb219d08ce1fd823282e30fec0b8452587f642a21e4c3fb0791148e1fd90a28a3f0fec7f1430b87f60c2a28ec3fb1d31146e1fd8e588a330fec72640c387f6030a28bc3fb1c7100be1fd802e89ef0fec71644f5895632ea279c4ab226a422c23d44f18e02091432544ef85da06fa212c42509de13d411044cd9b9617245b144c9891e0bb40f685c70b921ccc7c241cf839e3f02260c1bb097f03fc66544b589121862126c155049a1b0c8a344a782de13cc7c144a58be61862251c2451c4512760148ffe88fb16540f84473812e3a14024805688df0d6c35f847a88d70fec1cc86f5005d11a625585dd0aba11da13fc3fb04fd119e075812c88c71fac096443b8b8a173c88a44378b9e3e6a20ec3e703a5106e3138618882f0fa403243fb8f520fec222841a87f710741fd87b908ae105c3c487b30f9606c43d844338bc2104a217c2a9213238a2216c627220910ae269817483db15d40f644298cb21244798442589e2372a210c57509a6397220ec44f07f61ee220dc1970f7110662698df6882f0fec22c87b887f7065c3d443e187d610721ecc5670b5d0f5e243811887870fbc17d84128783177c2ed85e120d214ba112c565044a06d21dfc3071ee90ef617e850a8747137c0d3850c86df0afc8ae407986de01e2001ce151c160e8c00143b99a964072001ce0b1c2635f40018cc882db05b469343b58a16071a1d8c473075a432a0b3cd2102ce365a1d5c5e70bd22fea133c5f104cd0ea629c895a872f38b420940af98e243c202ec33f008602bc1a283a9072e069c021805d1f52077408f81c7016a325428543a9868a02bc1d48fa9034e430c19f8043038e0a4c873850a87530cfc0218396874f058407e43a5848e3c8a1d0c5e307330ff41fd802e86f32b4c5c782a916790b9e1738cb2823b33c408e8cf306f2361a057c0431d6a02bc6d5833f072f395c7b04387938a2454117895c82ef136c2c88176870b103c72a4381890a135c42f4231891e08c21bfc6230c522d021bbc3af22310dd660c8c5686e317bc6c6436d9c5e0da671a8fc486af0174020916086a312447fc4339811633da19ac3ef07fa04320fdcded1a7207ec6fe432d87aa16f41c880d906410c9624782ed1fea027a190c3911f0e0e3218fc31f179215e4527431f8aee15d4509431d94b6293c2b68c64863715dc2ba890282eb0fac0aa817486330ebc77043178c1612ac32143158bea1264740431182aa0b02184c5e70ade0462177c5e709690b9636087150542174c3a142df87d218a464e42d98ade1d5216bc2fd0e810b462a08f4084e3126413842cd875e0d7a165c2a904010b262ef85dd024e03f2113c48715bd0806248815507d211bc8a3405f80be089c10042c18552451a15dc4b31a9e1824321826f05110ae62488b54856f25a42b7896e856b0d0c1ca42ab87aa16f214ec93f0ad2250a137c61107ea12cc6a7864304de0af415f8477075e070417486c50aba057468080290a4a13ac8c1859e85373f345bb4287850e23bc2b488f68533190c144c18701f10a1e2b7856711d90a1645f856f118509ee7de8c5c84e71b1423b4271855a1cfa137c3f50966353c30486431fd606960c381a484d710a43e2421786e20ddc1bd8d32802b15e42ba856b002a0dd41b68d191a5632a46878d09042e0cb2134c5db0bc2441a133c5f30bda2aba132d031189d098e2b9905a839f15d40e7424d8906345a120c35722f905f6043817c847f031c132423b8c1a44aa11ac3a5070d083e30a820e8467091c83042318bde4232111c5e91fc908862f48752843f189c2ad421d849e42c210dc5751b1508662f286ae842b12341bf42138c4a0f5a107c5ed185508362418dd0811f023c7e3420b809a1b52104c4751cb508062ec8fa283f30f3c0f7c2fd071906fe2698535037d07b624582ed1a6107ae26980310a66333404f41d5855207520f4c54911b5078e2f785350aee18620dfc1bf1e610746781822903a107561228cee83a717a464e41d1876a16820e7c48f202101962f48064839b040488a41cb8bca3f0a0e4c5730ea906fe66684fa837b127c7c041b18922040432c8d50835f15242de41a987de407c7b441a382aa31320d0c5690aee27f2019c03308f5067604584931c8208220cdc60b05164594147418f87b6117a0c2c57922e1060617e8d2482ff0d6c7c783fd021a013c0238ea282ef159411285a281a70a34147822701a505d61a687190aa905ce0aa914682e3091c863416f8c5209143a7415989660fd465d4157803e) (ReplayFast.packedGroup 6 0x14c41e683310a191ab6149824f0a311a7e85b8916879b008435782f300ee1a7c35641d189b2183c03b8531064e3c0c0eb83cd0a3a1a6c0e88fce879b0f3428746af80421364298850a8d5b0084353c4d91a851a8601084d90a620cec285469f8a32047c149810302a119c6010869f0a6219c477e83db201608dc85284db0d5201dc0b885310d52402c11b80d9099e421412e8257217611d43e9469f804214c43388efd07b6402c11b80770266395c3078ff309b20c140e183a1088a421426744ad895a133a105c53121d601dc28585dd0bae082a34ec6250e5246042b689028d37136c84b469996c617242f78dcb18091a5e86a8f188ce3008433886970ab11a4e03b85310d251a5e03b853105261a540e281c30d1a142c344851c8d2b0a4c298850d01361a32349c51d0a5e142a348c0770a62144c69e851c8d1f137c0ee800a8d1b01dc298867d023e14ba338c61500423fcc34691090ce2117a346c0211cae0bcc7f9807705261464344c103023e3efa198c33100ba3c0a342c2fd0e820f443da8fdf038a0e54341d0a501211a06170838e8cfb177c33e467f80ee14c4297853d0a1519f62eb86728cf7146426e81708617144c17b830a8ceb137c3254673851e19cc14644c3a0a6130a339c3a3218519c626c807702e119be096828c8ccb39e407744b18c160afc258465187ce40522eacdcb17b9158e2bb856914a50ea62ba911a80431754328802110ee11142278989036225ea010c3a90042175432886650b0a15f429a89b910f218942b48535088a113c2b1806512f91996332893f0c7e2552332c535128218fc4ab465188b217562ea80210ca1198e43b89a303322552328c5350ca241fa32fc02d003a071a32cc5350ca3065c4ab463989361c922fac493172d16162c289b686eb0dd461a45879f220eb427145858a6a26fa2b1c5351315138e1f78f8e847713dc2f141298ad2244203ac0ad20cd0086010845500420ea403a81290b06091c03b810b020a154c307823a881f0afc15e814e825301d412380210c1e0ea42c181290477109c11d83ed0bc508ee22784ba825301dc123802100ea1384271844f09ca0ea42c184410b0a158a03ac2470042183c03b8075021604142a98120814709641474075875208ec1e8853100ee00841238583014604a42bd8bc507be0cec20983ed0bba3b141ed83b7054e17941998343213601d413a8cad119e103c767876f1359103e45e90788537103c2f1423b8752160c0518531071616f2094c60f07de3e443b884270826061c27082fb217e3ed2090c40d0bc5028e3078021048e08ec2138129075214c40908f6705f60e5401f80a3068d0486010823b08820ea4094844f0b0614c42de860f0042091c21383a90af62f14624865f045a39fc3b386db02422d8a11dc0210882091c11d8f9121b6149c8b5423b80420ea42c184410252113c2708c490042138c32f83a90bca16141b38f671cfe1d743b386db053608b4090823a85370ea429885bc82530ea42c182470042183c1ed83d10af6110414d8129084f0fbc2f141298cbe31245e281290cbe2d8c8328af1055a2d2214dc021067601dc2ee84e509c60a063258412827f179431c877f0f0a1ca436d82cf129e17d414d4129976e04a2090d02115e23c1c5a44071852601c41a540218752008422585830cbe14c409082a7027e116473f875d0e060a043919065132626144d684891f723cc407f82eb06960f3602e834685030ea401085830b0e196209fc3a90042112c09082a70b06197c1ed83d120ca15ec14041218526091c3078077074a0a2c09081d9029e1c8c1e6805d027e0d2a1e6c11f048e01dc2988347000a050c1a5414f879a0f7c061407180ba0542010c3a90b0a194430a845f048e0084038841f03c1008603886510752109c0a785830041053e123814e887b0af4061414f8c1e160c0a78290884f14c41d483271f4e160c2c3842721c645aa038c6510c2a01c422f4281978604a20c8c0a707fd04a659d8bc516c501c61d485850a620c9c03883a90c1e04a4293807703ae160c328857b015e3a7c8378191087a2cec2f28bc505021d7464d8e7f130a191c440443d85fe0e3c01f834685032e5411dcbc50e51064603883a90c1e0c9c09485270b06194485c84230322334415390652275064603881d900ee0ea41ef80c30c1e0c9c09485272172108c74f8fcf04ea0642094c5e1050210f2038c3a90ca20c9c7e7858300ee14c42bd823b2136161c2ee85530252030c1ef8071068e0bfc1b08bc508ee3d24892913a8ca3198c24a83a90af6160c2228b3b1f02264c3288917130a22042bb80648cc70ea4330c3db099d197e2f6908e8cbb326c718899280cf17943b68b630e2617242f88067168a11b232cc293048e183c145828f03160b1a325c10b0c95158e2ee84bb098606340c4856322450a7614e91248ca70aac06c83528417082c209465191e606c45fe4647820202321d4c647088a0ea2327c9a9032e256a323c6470a720ea4327844f1301193e32385390c9e263c0d8887c8c9f11641d440ed81da058a212c49108490ea632385391352191c0cb83a88c9b18a470f442587ce1092323c5d5088a191a0cec5790339192e082802e80cb0f9c03246479312175432388770362113c4bd464788b21752127c24f21dd19160eb909a8b53126c2f285a88c7f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fe0028615027e0a5c22c80050c2a04fc23882968d4f001438790a088e308b437e85ed0e1e1bec225912519361d9c36d82cf034211c20fac6fd0e1e419209fc13f0b0614c47248efd0dfa1c3c00282c3167637bc6ee81f503fa1ac20fac5ed16c504fe2c1813f03ea257c22c8193110107d61168005027e1be41618b3b03ea17943878ddd0d4e1abc38083c08d5f17b45b185770d611a9e35381e70d5d1c3e0028f2c8df32cec2f286f9129224cc15787019e5e1b5c24a9007178904fe2c186fd027e156237ec95f053b065c4d6413f967608b42f6829d0df60acc225813e8df72cec35386af0ada2d8a37cc00512311bde002891c8deb287c50d856d17ed18362488493151d01fe306807e8ddf124c5a546eb891a12445f746e9800a124424686ad089e2ae2365c491091a25e2358c12912191abe00288fc8d5b001448f46a7800a24aa2d1c2450b450aae2c582ab07aa08dc80390ff0ca51a562f885f31551082e082820a8003022c0004691890a122c61b468f937224a44878941037a255a346c5e51cfe1a743ae467f855e1e8233ec3f30a3119ce24984871765069625581a48cbb06dc84441a383462cfa0d2c1a50c8518ee2498487152111c64fc8b7d16ea2d84571863b1e0a00d21e0c9f916fa079c571438593f22df401a8ae28003040400040219fe6070c815805100ee136430680210bc60fe429e43318662173c2014331899a3cc4483856d13190ca6122847085ef079c6e585d11be106f60f38cfa804301dc29883c106521492002c021037a001437483010c1601dc12381c3038a13dc2f184dd050109ce314862513d507462ee84ab04e501c617b850a80cf0afc4004005837a182c01080770a62091c198867f00e20cc40de84b1048e19f430580210a62019c0e880050a0e118c3464005866206f4010807100ce074433e81c5048e182c298850b0cba17741c281bd0cfa0cc40108071000a019c3ca868f0dba070c2f28257029e19cc5b182a7036e17c42f787a1145919ce84f800a8cbb0f3c031803f0cb90e16123860b226a436c34641d18386091c30580770a620a4c0e885070a7a42bc33941d1838a0e12033c331000a008429887b503a206f433e80710bca1b2c17586910f2a053c3aa875f00ce38c44ba469189560cec26743318a6200840de860b0d4e1abc1988071096201dc2cc8517000a08e42cb80c31fbe071404b80e28cff136c35487410bc6070c17982fd0a7a034484f80f705221aac06b81e98b260d7a038c021037a182c12386150cfa01c40f4867f0bc607140e185310d2603dc346c2570ce519fe0e2850708be0e16149868c83d319f430a802100e21a5422f418d81de0432038c021048e06f46ad80770c2a19f435380d1038a070c3058e570d260bcc1c280f708be01dc03886ac829f124435840f381ee0a32033c4910999001633e81bd0c16008430a80770b06091c03381c3038a427c33f802b0d5a03cc03b85830c161624171858b0a62190c3778005031a3b440a786eb03d107ce12382570515019e0de80770042160c33e86150d2a019c079c40f0c82133c22f406780ee00842988513037a14343da86c50d22160c26f909f05d61a5412385890b1615f433e860b0c2a190c148849503e63a140c680f31da2053c0f488412246117c0338b4303263e5a033c79500ce25d45cd908280cf1e5403384cd002a240c2b681931181019e3708066800b182c283853100ee04cc2f1858b0b06190c37780f7031a04b400290c48ddf36ac14846eb90820d1a374c5310dcb0c0428946dd879a14dc715467d80ee008437286dd0cf6049c298817104ae19f2350c5ef079b0f3435046e58dba008422286950ab11b5630586d522a11b865a689030ad627f236fc6290c4a2b9a36ec1bd0c16008403b853109b20c9c84b8f0303ae14740b88bac8dab08a414841d183a214dc82389c08da30bf41ca41d183a231ac2b58bce8d1316f477f83948b5312342d4467185d6443a32ec34705c20b8c1c780b101210f362b3857314a50f2e47b856d111d07462b38571179906f61e6844f037a0f2c338868903261a3a0dec02109b2183c12383cd0ce201dc2988f41038607141d0869303a219744c28975037a25da32ec67100420f342988f41038a070c34981d11fbe183c123807709b20e8428582eb0d361c243b2865c8d373e0c4c3911112c9074634d81d0879711641e641d18c1e14c419381d11e060f2c81f46cf92fa14dc4c046b18926258234cc25b072d0f3601083cd06021b0c0e281c300ee0e5c01083cd06020974361468f8daa256a33ac4dd0ce90efe28583bf0317175c2ef85dd01a603ac09680bd03161a3a1e6c69904ae0f32344c8790a6e21f21e6c0210d3207140e183cd0d2601dc26d81710a621d0430a868908bd0f3633883cd0d321b3c35f8671079a1b4431280210d620a9c7aa856d0dba083c5b146dd848e01dc3088291024e19ea346c5310d191b5629b89568da31b444e0468d8d1a142a340c51f0d020d1a358d0650d611b4629b89b886570d1c058832a8d9f0f3434c86cd834e427a34cc3cd0ce21afc01086cb05d614c43548b3b0f6a283c89286988d970084361c5310a251afe35b85370d732694244897c8d6f26a424489808d6326fc29b89c68d4331ac2b68a54879b00848848615004219c435081d108be008435784d90c1e) (ReplayFast.packedGroup 6 0x1d743608769053e064c39d429f95c60f041c28245053e0a945c182a702a605545b6913509561dae2ec86428ed3198c3b0c5f30c4a00842b48e2f1b1a1d74175873d094a1d942ac814f0ec241ca3b2c44f0ab11d861a4901c8ea70594160474f891a42f2332c6df0c3112e6332810c896f12e425b474d9afa117c0c7874ba286133a3a1c56d22e119d66638e7d0ce91cfe6ef8a0f198e19d633a8f728e77222c7af88a4813b178404e4733834e1cca0d2c5db03491b962a486e480ff150403f473787aa0e52038c4dd00e10eae2f283aa85eb0fc417a46498c4a37c2070c5e701c116fe02a8648808b124c022408d8b7e0232119c5dd046504ae2f3812a8e67006c3c7421b891e086a10ac5790429161e2718361017e32fc2c3472780421e545ca90bc834b17840d291348e4b0b74027830e8477181c11d471f84d615dc21a471d91c21204473423b8aa608ea38cc48d17e11c5e2438b1c8e27121c61e46fd890e186236ec491090e2a62367c5e105ea027214cc3ef09560a6489a46c3890e279235bc7630cae098a04ec2490c960274292468d845e3c1a21bc48d09262ef210cc6290c4a09cc641808b15e9082e5998535165900861058437043214dc01080050e3a24a221bc00500421a3410c8537086e24a2346c625125510de002821900421a3429b84370d6e113c7ef891f123a123c222871e8d6f00140108925032a219a105c20b0d1b008410c8539000a249a323c5e50c8e44ba010c6b70d1a08640108539091a268a35bc44f004208643468539092225ea346c0210be6086429c91731361008601091090d190e8e30383a080431a3401083a28d3b2f8c03f468d843214dc4dc8625086e00844d285f3091a2d8a21bc56713723f7c34e40218dba113c10c8537004210dc38e89b90d9e189432ed14f0cb910de01084370be61a342e7862510f625fc0808ca68d1b00846c28437829e3f7c24886ce84330084344843704321a3422a87188d1b179436e87170c4a008421b89a9091a35fa32ec75d1c5d10de22c82198e260864105c3010d86070c0e2807709ee082a10cc00500421adc32e87130dba1c9410c86cf0922040489784371cfd086639286b70e261b747ef802106ea001432e8e7f04321a343ae86c9180e11143818e630df91c96010887c8d6f1c4c36e8021000a1adc55d8aa115a2225c3128101192d1b7601086dd1fbe283a35bc5f300421adc39286cf10fa38bc0808b63086f10dc3ae47258be6008435b87131fbe1c94717868d16c61d7460385cf0e062162392c5f300421a3447b4713804221f4389844f032a26a2391c48715691c865bf853517091c4e00280210e4219744c084910e251c86010864e8e3b11641d146fd955630b45b28a2f1ebe2c321d1c0050a621bf41d1871c8e3f17943aa875f1c622d8c2f989208e3b008437e8fdf141e1adc2f2871d0eaa18944d3819712b11c76002875f1c6238bc49043a380fe076e11483a303b51bf635b80050e3214e44d886fd124d1c6635b80210d1217cc389c7170c4a1c4c5b1471780422702389c02118c51c3e17584288d7f1244249848717251ade0108ffb0d7e1adc7ef85390dd51c06249848712c90dd624883748dfb17cc8b946fb892625a234ec5670e2d1a26002892c8cd70bb421445f5892217d429c837589262e721b1c005154214e454e433185f60e52155c5350111085e608837483eb19ac832408981121f1a010c021089e156422a802183ea1bec22282ab0a623bf42c483db00421a2480590ff06c608dc06c8795029e001424c85e51cfe0cc45b1875d042e1a744b64331800a126473f875d0e062d8c1988b9a8df71564010853105561a247fd80050896126437b86fd16c51bde314862512851a261e887b505fa1a22242ce4b172e12145f246e99602123c579469586062d8a347c4910be90c0e2e485f30bde2a7c34a8a92855700840fa830305562f140a7868e855714c4155468f8d1e18a40028b630b9217cc2f78a9f0dee1a5680a8ac08607008432c8197060512662f7869480c3018424c8c1a8dc3177c124824b0da31474692468f927e14d44a0466b800a09ac29a808883eb14c401081f507b619ac2de41f58a621a3c0fa80210d5a408437d46ad87a2110417d8f67072a0b8481d465992aa14d44ab41f58d1e14c40fa911706021774289820b8416104a0fac021060619644aa800506da1ba40fa468f804214c435687010da23fec37d8021000a4494370836d0d1d1b4636886830f691c0601083d11ff61bec7fd91250dfb1b84357c19720ad1a3e2f2868f1e5a24ac6dc88fc8d5b2cec0028021209a161435686ae8d07012434146fb800a413473f875d167617945ec8728860741fc4d142f186060bc429246f9952e2d441548afa8d5f2d8c0fa84708d4f12442498ba0897b12447fb43238922123454d402180421a9c191844f027d0c8e03b853107a20bec7b383951de20d1c1918e6707de34a4085852509791a9e01085830d5e1a9c83246ad85720db435646af89222612356c4910d5904fe249848d12cd008609f8fdf0b061abc5ec800500422cec358c26716c51abe09f80050b060084133902b05d63f7c8848623000a179473f912520ca1d7437088e50e061ca47988b9a83eb0db489281f513a615a44ea41f58ada15dc561413f8b0614c409f8efd03e911c60d0900f16f9)) (q (ReplayFast.packedGroup 6 0x18a419d07b1721204615180cd08521efa38bc6a7102212f20b3c8fb116e059c4484227890e089c5b9871705522ada113c833055e0acc11348339e3a2a02126cb3d15a623ec605824d1895205e478819317011ff6582810111511b1e36388328f53205c47d426584ca297c2b78a4e86e70dcc3d48cb08833177c12f42ef8eae106417747fb8aee15bc5224145a2a63f847c74131a1a604bc0a28131005603dc23c80bf1fba0d7a3d9c7b30ffa1fea0b2cd5d02ca36823dcc4d110190c363dc856f11150a9618682a480db1fcc03684ce906720cc15982af15b120ce53382ad14f51dde59781e7149d139e57c8b4f152a284c7af8bd685df0bbc636440198121ddc58343598eae34dc6e58731080102e627380b906b103a65938b7b05522afa066c0e9019a0acc4728adc905f33e46a880cb174520ae41585750aee28121b1c363154520ae50d8579172d20a624882a2904f12442438bea8e33124438c4825965e2e046348d9b18c1208e2528ac88ca323ac60542a3854629f415682af14d113e66048bd70ca230ba1bdc6230c52320457d808b13e10b962bb87d70aea277c4e78a0b05ca2822055c0ab0ac9080e101837b09f2283240fc0570a5208920b5c0bb097636846ae816b1a59206e6498b628fb315dc3ec4819832a064c5bc42ab84d60aac3df481795a6044c6184285850a15c42ba88ee90230abc306480f83262d3a406c5e71fd91fbe01587ee90173d1c6c98c6c900f23e446c88e3115623c446285911121200680c81d286bb0d7427147ff8c4e18a458d47fd8ae615bc445819514811ece3d987b88ff7223c0ca8a448ff3189c3148b148feb189c3148b188fe331cc8358c668fbf1f7c30c417597d62c1c5cf817517c11fbe1ae91448403302c5698c4b04022cf23f6c49111911fae80e90370aa90d661ac85648fcf318c3f2d0f504fd1f8e8288478882f23d4601841718890c965ed8c6718de0c9460547c197b61f0463382ed18151f7e375907d096904ee664813b1af91f2e3148b308f8f1f1c2b985710ade28323e3c7c7149a15e45e347c78aea15dc50847c58f72223a3e1c8fb032a31723e0cc0b207a312a132c5730aee319a05dd0310176099424b8c328f7315cc2bb88ee8f6715cc2bb819518a51ec63bc89c286e704f409d8d4086d70dac1b98d5e8f5f242c3a78914831713640c547a9826e32da3c1c87f0f0624ba3cfd02f112228f44ec89ef148e163c51847938bd20672052c57301491e46027818c8f1f126430c478991ee15cc44647878056007408643b987723d1a34cc1c3038a1a623c1c11313211df65f0811315451de64b8834d133d1dde0f38a228eeb14cc192c4d306491a468398e5b200d036e06d8f7289031a445d884811775036e1838daf1fd2012404880b101b60d9c737476f890e2fb23b4c49314091d86249848714111d36249848715dd1d0e2498487168d1cd625884ab00660ebc1b084f30056057238cc48716a513fe396873d09fe1cd480e46df8922121c5f246af896216641e490fe8cfb113424388428ccb055461f4471890e2652219c60b0c8505be2f8861881b305bc49580d908b210ca21bc487156110ce219816f01b21154191443382de008431290bd0ada23f2181c3030c3106f6219825e82df036422c81bd02de0364238843705ea12d6248871888e305bc2f9802108e2185c3ae87670d821b6c33e84a5032e2c8452182a90ec238a217ace7d05e911c6238816f01b220640de89fd004217cc5bb86df05ea2d6425a857323062e2a17ac10905e911c60b7802108e219f435784a488e305bc2f9802113fa2d3433241bd82de17cc06c80210bca11c430b875d0ece1b0436d81bd0e86292c3a68b2b055238a408c876183fa0b3a3a6c49108a22fda3a1c16f037a11c406c874d0e861144248897e8e9b17cc01086170eb638cc3ae86c10aee2f1463189eb07aa0b047e2815514ba43fc51c474382de008433e84a4837b11c40b789b10be6008430b875d0d821d0c0de854f091a2c823a1c577032e290a0dec5f30042185c3b386db0eba1b040de8d488cfb18a44a1447182de11c42f980d9004211545ac84910cc9129e30b84438eba1d7c39680e0847f1c0c253416f847e00840b780d90886111c33e873b832e242a33ec5f30c2e1d7436086250cf91a762a0869c8cfb15b47af917f094905be0b7845901b105be33e85f3047e008430b875d0d821cec2f986170eba189430c856d0e86065c2b68a2913ce0f9c0b74743832e286239dd17f0a9f05a4160416f8be617940b743a389b20e8a0b7ccfb0a9e05ba369c307038607141cb467d88aa0362333c44d1c11194e2438c34847f036422c823e85eb0c1c33a82f50cfa104a11fc5f3004208fa292c6250e850c2e329851a80e301c428c830a885f15b42b58884878b121c60743c18a921ed206cc0d910f6064c06c8958837b2444217894281b303644338193123603660de819301b2159c01085f30c2e1d743128385089e17cc11fc617047e1d72102c4d9040906f60de886a870b453c4a640d981b20a7e0c9895a847f18942f289530e86240206cc615052e0a7c2d380210be6185c3ae85e50a92156426383db089e3bf42228e13201619e486f90d50e9a08dc42080c501b23324693813b047e199c369918107890a9617c8524837b21a40de8864853f17cc01087610c2e) (ReplayFast.packedGroup 6 0x16ce2d9862716e2065c61d45b3a04e1ca42d9870d116e2a2c5b38b711cea2de2345c5e70cc516ce81387290e1a1d142d9889113b228f45188e75148d16ce34585b28d771e84339c1930ce509361bc824c8d17064c8b7467f90b63152100c379040110c62eb801d003616542c981f106be15921fcc3f908623bbc321418782c2061c0c486428ce722ac15488988ccb064c448464b8af215cc5ed463f8ec242f22fcca0f2179175616e8f7a81f317842ed822505b606941af8f27017e03e210bc00508321d7430b8ea70b8a17c42ea40318c2e1d74381872d20fa354c6138bcd00622ffa107c18f068d078e5e28ffb0fbe171c2f885ef101a307a005d1850015018610786190c763a34030821703c617e231dc7d710a50d761ae864a8c5b09042758e9e8c1b09fc2e585e3005a39522e5c27f005e305423e85648b931adc30e45bba2521fe430c85f10bde307a260c44d109512162a784c11c8612122a7d1290ff242f2260cb990906123c5d844a18b921d6c71987630cae12442dd423f847e18721ecc3d91c6e128225fc7c70e061c54260854f0ae62fe461f8665097d153e50d8a371f060554175867706920032260c7150e0615bc2bb854f144228ec25fc6771f060d24175800c883300142f2872d0e52173431486250ba613f458181bb097e10ea046c0050bca106475386170b8e17142f88755183e2f7439784fd0982023220cc0050bca1d743b187290cae18a42e284c908322b8c596826313d113262f2875d0e5218a400285cb15c22b6457184c915b507b62e2862903da2cb22e5c5e50eba1ca43148005048e172c21d80ff04be06ec6a48197163d172e0cb8afe89eb1c6427a85cb0cfe17d6248876e8b931244606863f160916ee13189e1143a366c512454f8ade15dc0aa8a3a847f08fc38c84f50d6e172a27ac491090e285a167c61d0bca1f1c35f823f8ebe1d5431386290fea2b7c35b89e483930c5c25884ab057a1a2c019413d8bea04f20dbc0d90bca06dc27a846f0a9e18c4414848110ce39fc3ae87670ebe1b0436d823f059e2b140e489d2859f33ec15482c1059e07f40aa8a36847f15bc2bb8a21147608fc4eb454f81b213d423785bb22f61b7438c8e2f0eba1b042a745bb90ce2d8a27ac7c709ea1a520dbc62b0c5a116409e81b70be9110e3e38ffb0e51106630b835b1b8e110c0dd82eb1cda3a8c351801b008e1064055420b81b2082c0ac841b9e920f7420d44818b7615bc2bb89ec8837219c20d8b628417036424c820b085b179473f875d085a3d24394841b905221840cb841a885b1b0406c85e509021ca441488610b7610b40a9c2c102a638a22ddc9e90ae62cb2240d17f0572153c191420b8c52082c64c83dd06820cf4736441b98a615cc52041d583aa198a1e2d023078a40921eec6270c522b7c0cb8b1284172ca410543638cc61f1c2f283dd1cfe0d8c3ae91770836217c39443dd8bde12042e4436386c60f163b086730e9a183431d41d5893239fc3ad86bb0eba1fec0ea917707ba2d8c3138ade83ab12640ea8b630c4e18a44518199162507562f29179091a0f5c1e288dd03aa2ac2216c9d30ae62b121eec4990bca18a43888a8916de2e143908b65048a0fac2698f4e86c72d8c31386290326228a0e7c4990c2e1d7c1b185e5039e2bb4415842d15f9073e0e78aef0ef622721b1c6bf093218a442b413d8dbe1f1c1b188a515c629c459689e916021ba4717822f1b0a1d7431385cf0e062c5420290ff027a0d0c1ee85bb18f50d8e314868f06c51b7e06c846f0dbe22945388b01162a17cc3bd46df90c61b7c314836303260c321b1cb630be60d8c44a81011539183615486548beb1f1c27a85f50c5217142e78e7f0eba1c0c3b585390c1a22123b5cb050ffa1012306c88f0a72073c0e6889c8beb1c4444944f5897a17d4306861d0eba1b042a790e088df12ac27a846f0ed506de44581b7112e18a42e78e7f160a1ff46e648979116224e0db8b629117036429c87110c3a189c31485c50b9e110c17588851116223e0c9889e911714e41e78e6d039a228a442c89b039a2b6a3fdc30d105206643fd41ed95ee2c8c582820b03d9219e2f785f3158217262e285ef0be61c4456543638c2a17142e4836290c7218c5ab81011165218e4148b5716da22cc046877a90c3065c3fd47c5891a2222186c30d0f89217e313819516d50d8e85e8b6303a617cc1b14829905215cc2bb8b7e905327fc2b789f8883722d4459889311620c3429c85f308351ede0c986c79156224444c88f9118a09140f384931912373a300c0d903961b1c7578829044e0bac09240e981d218043db485b833223c242cc5750aee282a0a9c1e502a6055a42bc31b16c521562bc89f890a72f2c2bc8a5090a3032c5d7482f8aea15dc4f9461ba09a185c30d875d224a1c0c417882a909709fc2134833903222da412c3d1066117e610b8a270aea282a01ac0d9151600d42fc8fba8cff188c2b9822f0e523c1c8bd4213971a084c500423d847a319c63c85e70cfd08f63df837f047a31a44198a62847b19fc2f38825165e293c5c0823d0f0919fe3df826506fe36cc3118b8718de2b3433f8a5690930bb47d9809e8c37310c30d8bfc908b32d424041658176059227cc35109f1210e0278346806b03645c68a8b140200d457448419812288c5838aa31ebe2d6a41ecef1067e))) (q (q (ReplayFast.packedGroup 6 0x5244c7899d1c4a26a210dc53105ad052624c8f490c2e1d7438a83dd0c3215cc4858909120e38f447f4009938626f448a8947070e0022098cffb0c2e1d74360871507ba186409883670af229140cb89fe82633fec2b9857113e6273c4ef8a07140a1d4c0a440f580ae0cf43544001826203d414b825f037600040ad846b014e197c2be80d90cfe1a2c10d83c308bd086e06c821b07de45142c4836088d7097c348815b889e1dd2000c29704be04c407a815b000245342a580a7025e117c69481a9067e0cec197863d00050006053812f000211bc2354001814e04bc801844f075645342a581b71afa32641a880010cca1ea20adc29704be04c40ad86918702117a329c35b1a99056e14b825f026203d406891351aae056c235c0d90e4243fc1a18cac82b70a5c12f813101ea034489a84ab038a070c235815b0c97165428b90fe8263020c04081308b2314c43a080208b1f192c509857114bd13a65238c1d164a30ec62d8591178111b6246865287d7267c4c8892f0b1e251a1d3c7ff183a30ec1f583a68863409c4229022874f2af462c8b2518aa17f41228cf486cf2efc5d98e25174d04ee2b98571120503d614b825f01ea117c14b824d027615f41c080a702c60e9c1b38f66874f400c3e94381838607140f4c301072d04ee12681e9027603644198193070109366d7865e83d306ec369868b03aa40bc132831082770a5c80181e9014e45342a587c7025e058c09d804304fe3e4c3fa413b847204ec43a872f02ce21c40b7c48d02dd07a60f48d4c81eb0a5c12f80f5005a00ac32f84dd1b5e0934368813c849b03d414b825f0056058c05c900302630a5c3e940f5852e097c07a844f027a04c41268201840214ca126c0d9100e400c3a14201867a1a42098c29704be14648c1854907b6400c09880fb0fa504f606c85fb17aa17a408041318b7a1d2c33c83a681eb0a5c12f844f01ea136c27481c700a201242be824d00c604f207ac44f052e097c3be80f5038e029c028804907fe178c031843081eb0a5c12f844f0afa14646a68349052e1ee43a0853101ea04c41a287c307ca32b426787ed0e5e125423688cb040222dc2f4866488db126430b875d0e2a11b443940f5879e03d23e1c131068203f488181608f730bf40f4477d838615f43bbc1b704991d5e12f85e303761ee2398cc55032e2e02357cd990d5e163439a470985120406413876b0ee61c24080876b104e19943e145ff901e2312088c5970c0e0442110c5ff07ce13541104289879e43fa088c4ab09e60a24088472f8c4e18a445146879806302426b86868e0b1df44654687981630242b386488cb70c743aa87f10e5e202c5978c61149e319411780088bf72c1c5518b5b1446302c200865a801f1ffc007880080cf182c033453386ce0cb20a0c24902821b3a1b3c58906cd05060ef814085bf1ffc008875505be1dca188c7ff0eae18cc39886c90621109641f841d10750de62ea8510869b0eac13287570e620d345c08b871b262e3a1a6c3ab04ca1d5c39883790c661b241a685330d0e31bc6188ad31aa617ec12284248d0f364c0cb8c588a672b1c0a9868686f32cd45978d9316790d361a68b0682e70eac13287570eaa18cc32b87050d921ddc0b98b6716f23ee45ad417382e60d341bc8c311f7231721bcc19718b214cc1318a46869b2a8c0a987de85bf1c1438d8173069a0b7c60b8fb918750d365f08beb1c7a2fca0b9cb07161e3ee4592412b8ffe31bc6188b3d1816319c569817307ce04aa188c17306223fbc5c0431186220d320b9cb3d06f22b4c0b98c4a8623364c5978ac7062231023e1cb8f032623ea20bc3ab04ca1ffc41387c3102e105c83b8754820304043eb479f9cb6133a339cb8d09e3064c47c44af895e401a126c3ab0ffe209c12688170cca2a2c5c38ae916b62d7c08087d70bfa134c27846658ce6199235dc2fb089e19fc3e185e70d7604943908193042740b410946bb8ffe40bc3cf86bb1065040645b810116b51f067c783611fc202fc65f847885df179c17744f98b9a1fda10dd04506a21dac3b684f91dc6139c10d88408eef308c5fd8fb918a90d3659a8c4506222b3210fcbc5179231945978c410ca205541a6821e8d0f2e046328b2f158e1f2452746518eee31921acc7ff07563fec3e383590ca231546208497184519465e48b2f18ce31543148e2086b30c7c1d587570e6219441ac8d930d0d194618f87c086b30eac3ab87310a020d646008650903b1594404c5950d491ff62c38c1509c51fee81382130e9b064c3a647e9900e2ed40c982128f2f217440487e9105a1e5c42346038c061db2112c225037a164c77047f78c4e18a42e787f915de212457e479b8f36064c40e47f583d21592000c001116d09b61fa86c51f1d05060a09187101209b43fb412b848a1b2409547df954630245118f5f160d1f5e5b38d5116b50e0646288f511b2238c47488f907d6125c1c04775831e43fa3a1c193000116ce5008a8b169e2d9c574874316e20ca45c6400194022d3c0008b5a84f70c7c34585b304f51dbe5008b4f16e22ba40aa808b1a051dae31486251671084e5c78b8104262e1a089ca0115162e345a78b6716e2022c089834d19e51d360cb88e88e4322ac47d8891113222dc6f288f88e1b02d4374c0b70b3d19fe33f8b808dbf284c52b8a230eea293a332c7a10cc9) (ReplayFast.packedGroup 6 0x5546c741ed839a03620b7c9a302de26220e6c58d0001069626a84d7135d02ae055893e827b24dc434813d0399050606c90fd06a2260c71f85e901b2270c4de892f0946251a09ec3e9161504ae176842081f326044c784ef137502e6314897b135e26cc1188968815724dc4a08939015613bc49a40ab8aea0ada04ec997127e26242ce89a28003000407c812b015602e42f0813d048243cc04e872e827b036439885e70ed60c74817899f074e1dcc38d89471c7a264205cc0ab01b204ac00081a50172380c12986cf200e257424a82ca817300040d280ab0172116409e40b9800203e405580d912ba45342a5824903ee04ac0a0810922660ce427840ab825603e400082490bbe15f405c80ab229a021c1ad809d075607b47a4841b0ffe0994100895c83db0004124812b0bbe02ac1ad80b9010e027407c857d08b21dda095c001025607b410582250b121cbc06c824b0bc245147da810903090896301820b825607b406c90270ed603e45e2914d0e62179c177876d1dc6139c176884108aa1fea0f6c12b01f200042f0824b0afa082c8a2808703da08940f541ed83da1f1c8a6854b093208947fd82f4844b09241ae82f11a5107b60f68296841704ac2be80f90f8e453410a902708d60e9a095c001034a0ca400081a501f209242ef85db0bc215f423e82390a964534105824d12ba245412882250a1e04aa128c25522be001a126c44f01f200042be81a50b9908962098225049a01448ad420b81f200042be87c7229a069414b845107560d9c35f895d0ffe08060958749122903e600080f904a2080206dcd0701b508062ef8fc881f3000412880f900020804105436381b218f42d9420b8e5e03642ef8511054a11343cb4201849609242ef85db0bc2015c182881e81f303e4128800081f3000407c81a5065103e62ef80f900ad05ce01087951e92185c3ae87030c32311c67c8f9880c70084314862508762c0a000c06304021d0c000400f8aee15e45d24001878608040078063000203fc105801103d605cc314894684170f0c100806306fa000407f820b06c50f0e100800f00c600041e1857d23060364822801101fe061408381030ed610942978ffd03861b421e1c0ff04360364348836389323fec09d827b9cfe2d8c3ae86290b9e1c0c2028936827704ec489857912dd08060318001021215620eac10b020a14bc88b41b781b206163a6883282630c0402b400f80c6003c3a1800f00c60004084857d01b20d32007c06306fa000407f8185001e45341d581310416099416f413187563d243e384f90f1e0b7a007c18500c6000407f81b7020604c40ea80d917aa003a0ead175017214641f54131830a018c00080ff0262163c007c00f130504c60318185000206dc081810701b2126426d91750c1a07540e1881d0d260d2409841d58cca34fa0dbc18500c6117a0c2c063000204240c281b703aa1aea0dbd14d06c609ea0c2c001030a097433a418580020c041e2832880c70804031844f08b21dd2031c459089e0f0c8a6854b04020004255915322660434023804f00c606dc0c2420188b208022e6c7c7229a0d9a100c3c30002113c3c387770b9a15f410045cd8786113c30187768a1f08bc6f9446f800e1e721e1c459078510b64c18971070e1e4c48a43c380020f0c12e867507d610b42559153021a0f3c17e8047072910b61e0813c87d70bf402b43c380020f0c1948d99095607448a9844f099e1e1c1a0833b0a32143a1e2c25d00ad0f0e000825d01e90df612c8000869b21fc81783eb13550ce63c18915128e079c6ba4311890e12444bb41858f0625c419c89148293015c35482fd0a620bac24c86170eba17947fd81850e950006000842d04be0f140a484550e860eac0dd854b229a0df4105826500220c4464c834c86fb45342a5837d03d7260c4e28971137a26d40f5899086fb3fec3e3849905eb326430c421589320f741e141498292460c1e28149042a15f406c904501b211ba10ac455000105261e2842d04be000410a82f5029206ec004895d0ca617320a4c0d90ca6052210ac42d078a097c000845504363fec2f280d9093235341a4837d05d61d0429886170eba1bcc10a8185023218ae0cb893c86fb12647fd862b02761d2c29b896b12fa26941be898a8e97185c30c875d0c52173c3818403126d18ae4c08429131d0616315813b1352244c0c2896e801300244e2446f8e960364008876b08de25723a5ca01032e291a221c9b51322251c4b8898307ce18a480a442d8002110c21646d18a5e1b423a1c57d0e5f036437b89c312ba2454008856d08dd110e22c821b0afa0362216c00108b21cbc0f6c21b03da453424c854b047211542168629191e2514499822f11fd07b610d914d0932185c3ae85e50f8e11547fd8443023207b449a893f126e25040f589388e5f000422c867f0da7036410d469185fa004a10ac94b12b6254c10a89008cff095c07a4665867a015a31ec0d90b99180e2be832981b224544cf8487065117364cf89ab1322125c1654329933e270c4c8892f128e0ca44b842cb933e260c49782cb128d11be4e18983125e251c0f385e90c05086e10d895c88d7065c4ae43c588b200021e1c7c7078a18621b3c4990d7e185c30c875d0c4e173431487f90e5a2bf404f8aee8437065c4d5414981b2136c40e83490436126430b875d0e2a)) (q (ReplayFast.packedGroup 6 0x106c00f845f07de06d42ee83f307e21fd4235858b081604ac0ad860b048e16241718bc5005a038c07e880682b70d0c15885bc81fb182c1a38373081e03f2095cbc50a62038c813811d843e13a4165819716ce2e1c5a78b8d08562dc2071c795178a04fc85e402d8f2a371485e8796803f0054000841b0c16091c016844f079e066c16e833d003e15f487f8532803f000400a85dd096206d48a6801f03921e54631815f01bb0c4405c401f847245340da801f0aca164c1c48264805b000430580150bba106c123812b0b1616240ad82e3089e063c0168efd046e03741a38e8f0ba900b60958001002a182c2ee84b108c6162c12385890836056c0af844f031e432c2be8531067a0d1408e83ff005a009c00e80e2823b0004258801502b6057c3058589219617742be858b08c6091c01480230032038e0ee80c3012e0a4415380e3045a0472095c0010962005420d844f02561cd46cc864a84cb001c0ba413d8002182c745909e820336ac025c2572191005600082470c160054080813c802b012c000876508be0054123860b0bc6066c2708d63048b0f3c1c690ff0f3d066e1e780010c16091c1c6883d05c20d1c0cd854a827b1d9422f8001048e182c2f181d1002a06d409e84e10b0606c63058187036207ce00282008363061c1678200827b0004123876508be182c2f1801503a204ac2be8e79027a043a08ec3671efe3294435811d129504f63b280010c16091c22f80150bc60744095818f220104ae35f914d059e1ffc095404b8002182c123804b02033a2c06d404b8eca0cec175845f002a0eac00082470c16178c268813d09c2165c2c1804b05fe318c37b8175020200144a389831386124417b410185d643fc0804175920a241c43281b11229012e000860b048e0b740e8915b06c2012c1228021059d04f63b2813d05fe117c19d833d05d6000400a82470c16178c0ba832d033715f487f906e82eb13448a6810108d20722080c3ab0622040440b82650ffe37e2080c3110c3a04043ae84bf0e5a1c0c27d836a827b1d9419e80010c16091c16e845f002a178c0e8915b1d1e006c08784eb054e1afc2be914d059e04f2087c60b052203f678b864281b7078484f40158002091c30585e309be356c84f80151a1a117a036c7971a7642f200ac001048e182c2f184db1ab6005439a91830391005600082470c16178c26e8d5b06560054283841300da063c4098e6880db000412380150c16178c03682bd0a0e104c0dd84b109b61e5426e8d5b04ae066c00480230a2e036c3cf838c81b70c4401085f880db182c0f94015865600042588161048e182c2f184dd09b613440da851305d60cfc03680db0a663a14227818f0d7e3bf418290df0a5e133c07e84950c82043c00a80050ce638fc822817508061c1c39c87b10aa9005635f8795053242f400a861d0eb61c2c4b189650be20f8206dc51305d61e540da82390402008430e875d0e06036c3da8e850d36001c48240db804208e428980db0e7e3a1400383e312050cae00084b102c2091c30585e309ba136c0da85310a061414885854906821e7c0fc80f98d7e283c3ca80b9a17a0802055c7c7015603e43148711017106d67248001036a0cac1f7845f096212ac2b08032865700040da841d08fa006c014802d07fe102c216858d089e15f423583931de20244351832a8727170c1c9446ba29a086c3e3843b827e0892216c58d084315f42a5441d9012106e2ee84018a220cf428641b58c1616540da413d84720e1c64781cc823b04f408e43e992e2022c48a41a5938618940d243dd80220ece4e1862507650f162da80e30a550f0e4e186250859073648a8983138a07344ae437d8b1e25c44c189c5133e26ac1be85e90c4e38821d9c9c3136a260c4c8856908390e9e0818107005d06964e181a5136a15a4406437d933e264424b89aa86d725ec7c1899686cf260c48a89710f6226d404582ed1a5d0ce63b98fd70d0d091611c87b1122a25c41c384ca835706ac65e422181b2360c3b58947125e25c44da89911306270c12282ed044108ae1d587ff125e251c4b88983133e26d411589bc85eb1cf439485e90b82302420085568533251c48a87b11386079c6f5425598c609544d740938092024a07cc9b301f225ba055d0e1015509562f780210c3108ae26983e90bfa091412a412b875604ac4da41cd8bd21e82095c9bd12e204ac4c1400180020aec0e685830532073400082f5045612bc397422b85ea0a6406c904504550bd62be81cc85972ba40cb8b2484ab0bb4395422b8ed626f449789471386260c4cf87b1122a17f426b85e907d2168a0f6c60907ea12cc321822b0b3e0ecc1d79166839b073412a81ed039b073410d41ed839a07b43274251832e26a20f6c1cd000207b42b9844104a214dc225894112fa21e415bc6290c8d0946365857304a10a66220800083db1cec48041cd888a000209ec13906d5040609e85f112710006000858303da04040e6872e84ab163406c4251a17a18a43158932849b15cc2b7890c844b0f7485e410183da000422c81008223177406885108203163406c8bd50bf617a43848111020107b60f685830001082e4a3899f0f0605546b441ed841607340f68455044908c622684d9054a109a112c8190e41082e0008607039a39240f68299030e080611c89151386251c1c3899f03ce) (ReplayFast.packedGroup 6 0x1bc05c840f224d02e61b780b881db007c036807100020054305824704b20a3c093810d009e03762a48512818710bc43d40a38afa01c2047c08108dd01c6036825d000201b400a824700e2023c8a68c63003e1e1c08d81f709d63a7c076879501b9023e038801503da01b4038801f002a111408d81f701fe03b404787b50a6208047a482250d4205ca047c0ed023607dc50780c280e300040368015048e01c42208445011e3a7c0bf826c811f45340714071802a00043058441012101be3058ae507f20a42036c07100de0054036865f0002182c123857d0356108c12b828e80db01bc00a8071003e023c15d8001002a03e47a480771cee45d43e7806c811f0054000826f00de0054038857d0002007c07c879500ee380c426806c80df005400082bb00e216242c5860b048e023c1e8857d185201bc1c68f01067a16f2047c01f011e005415d80710afa111410d8bc50e4d023e00a8001057601c41238d3d1ffa152405185130676147486f81ae80e301c40dd801f00020054123808f229a03f422281011d3e05640d6862c82031ecc20b8f490a9d03f6038808f014e06ec00f8001002a091c07e8e9f0966043c15f86c502ba11fa07ec7c7229a12142228416811f01c4000808f002903e6123867b014605c2047c60b048e095c145828f057a049c853867b09b61ba2038c071229a005415d801f011e038e7a487b3044a086a047c445002901c600a80010576332c12380e31f92177405184df232201c4297808f02ce0cdc15e8277096e3402071c01f0802136c0008015088a0aec5078e490c16061c061c7270401028e30582c9024e058415f8290804f141c209401f8882005600f858b002a009c08d80a30b060772051c0a3004f007c2c180150002182c00f858b004e07742068e8a817316dc1e240278002091c3058015020a0964864401f802a0974013845f0172007c0618015004e00042588cbf01c612c40ec811b0f0e182c6cc9135066a149c290852d06ae0f2442140e3802a00042588cbf003e091c3058027018603e40718c630172385c02f40f98f0e13840bf8fd28147117c00080a30029017e1d58201004208fa00fc02708be000412380c300be19b42c68015004e007a071c4d90f22144202fc0010186005401382470b1a117c305811b00be007e3c387351caa356c00f405f83e21aac02f40c3802a009c08d909f0173000400a802708be028e30582470962119c051405f80be0a42048c4db0f22015a02fc0bd08cd009e0008239002a042c082860b048e104420685e3089e009c27090331ab608ec88381c70102021c03b805f071e0d04237405f889a02e2013c44f0002091c3058015081a178c208823902160414061854b229a3da407187e70fca024402f8025004e13aa048c0010c16441c11c803f000e09cc3d7405f8002005420680c3048e04140858239089e152c8a6860b1ed2038c20885e30fca182c02f812d0daa0af428f8681068e024405882e281c71f1c8af860b01c6441c10c87fd000e18fc3f440e38f8e182c2f1827f0982199c70790bd0f35030e00082470c16005420685e30216041426d870d0a5d017e30580bd057e4542025c023004e0ffa016c5491df9006e32f8190802b0054016804b08be0fbc2c183f302c600040da858d03e606d400a802d0096117c1f7858300be16347ef83f302c6006c0dd80e30401017e00a804b08be0fbc016858d00be02e4000405f802a012c22f83ef005a006c1c0858d00ee34ec33382250f2d012e00d801500be197c053804b089e0a241ff405f805a3f7c025c02d0b0606d42c680010e6a113c305818703e603e2016c015005a117c1f983ef003606ec2ee80010096017c3ca80c301fa1ab48a6868b01c6084c817865a81c7318c112846d1bce30e2061c1630376400c5e2812b0862030c002811c8187038c398876f032e13a202fc001002a006c016845f07e6182c12385950201012e1c0911722ea1c32016c02d003600043058247014e017c18b8e910095017e00d802d002a029c32f844f07fd00b600a801b0002182c2ee84b108c6070c12b85dd048e087402f81dc803700542ee81b50002182c1238ccb0836006c2c6802d08be0fbc20581870f2a030c2cc858318c602e40ad90f50ab60edc199851f21360afc13c8643092a07cc345837310ea3b3c81791770f8a172438e40b98172001410d40c38002182c00a802d08be0fbc2ee801b0b1a106c12385310a860d042ad80b98436318c21d402d836a00542ee80010036163420d8ccb0c16091c25885990b2e118c016844f0b06007c05c83171b3212ac12083fd04ea030c01982450372023c29440b98b1a160c00f883d0c16061c0f9879518c60dcc3f680b8805b006c00081b5002a163420d844f0a860cf41a0801f048a0b9c1c6401f8e6a06c200dc0150002106c2ee81b50c16091c00f845f07e20fbc20583f3005a43d407e86ad229a08e40ad815f1fd2156c1e383d30d46006c0b382bf0879059e84f810e82bf117c356860b030e204c2b28595068e147c11a82bf000e190c78b8373061a059c3e2822482b700fc15a40fd87de1774000860b048e10841a0855a805b005400f845f08160fbc1f88001083617740da860b048e1fd45e2879508d6162c095858905c6056c1a383b7005a01dc002840f204e087c32185e7197213a2016c001002a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c403b840f068d00460dd803100220692018c3ab037600c41e8838d0692012c02f83b9096a44a202fc5d30dd642f2025c04b1d4e1d7402f85770251017e4d1890d0a4a26c2025c563135d00c65e281e30b8a00c42e940258cbe014419e830f1dbe3bfc3e9401f8afa001a00dc4ab0afa401c39a40038002182c00a8007002e0d2c123829300ce32fc00d810901fe162417180090b16050c0a6828f01a6077475883e507be15f40128003068e14c41ee804b003e1ae425a86eb1d4e13fc3ae404b8c6241c437a40038002005400380090c16091c00b858905c60d2c07f81090526019c65f801b029a050c147858b03ba3ac41ef857d004a0e941d5833d1dbe3eac32083910692000c00289c3063a00443b586b30fd500963998bc51ff60d1c29883b3003f018c85e401b8b1212ac2be900709e5005e00a80070012005c000860b048e197c053857d035611541ff40178002091c00a82930c160d2c07e806c80130054003858b001236ac000860b048e0a4c14781430a92023a004c007002a162c05c800101c60d2a003c0150896009400082470c16001c037805f002a3d8400b805100920a4c033801b003e076435780091ff6012c00284428097000430580150526017c00d8025000e163400f81bb0095009602f806f0cda000400381d7004a182c00a801b003e08e435782471ab613640e283a30b1a0f9403b8ddf100a01c407f80a923223fea038c8051bbe01dc04081c5076a20dc17582fd06763fec6e588210fb620d41dd81fa80df001c2c6806f18c60004305801500be006c00f83ab048e0a4c033824f02ba0a2c35781bb0d961bdc3b686410dfe012c23d8005069226d480e89c280df000412380150526019c305824f02ba001c145805f0036356c06880870c8211ea012c0070a4201c40008247002a0a4c033805f014e0574298860b000e006c00f86af03760a2c2c6864108f60d24012804b98c60eac025876b05ea1fc43a283870b61012e63184190eba185c2e385c50be220346108a2b0e922d82012c4b507721baa00fc109035208c4694401b80be097402f801f000e000400a824703c2115400d801f000e0004123801500be01743058293004a1154025811f02a1009600f8521000d007e00f825d00bd007e00080150526182c127805f000e091c012801f0096197c1ff806f002e3da2037c001048e001c00a82930c16093c00f805f004a012c32f83ff2066163463187950376160429e80491fd20c441e1802101f21d5c0b7404b89b201bc285402580be001c0008247003e023401280170096356c0e3408d800e000412380150526182c127801f0b1a1e54298805f00e2197c63183ff08b240cc2c08f490a7a01243ab8fe902de087a038c541000d017e0038001002a0d2c04d81030472017c04681d70cda036c038839881b7001c290808c815310940e986190be220c2046c001002a0a4c1a582470119017e00080150526182c1238067000e0d2c05481d70212036c081809b0c1a0b44631866d197e017a06dc04b01b503e622c80148153000412380150526001c1a5808d82864022004c51f0729001e003844b0029001e00486cd0002005400480fd0526091c033834b197e042407f80f9229a152c6e1860b029a050c1d280d3057a430c1f2802508b2001c1aa80a90a3e0b8c1a382eb011a004435c84b506e21baa046cc630756453410b876b05de194419c4007847203fc8a6854b0f8e457c7fd80070202023426482191d4e074c50e41018dbe0c9207ec34b0212182c84f849d1d1503e600480f90386427a07cc001002a00241a5809b02061004076c1b30a5e02d40ee40e38c16091c149806d82860a3a004c0010c16091c00a8293051e050c0008015069606ec00f806d08b2038c631914d00121b2c37b912904a9038e00080150526182c123828b00ce093c0ae834b003e01b40718459057a1a940ab87c71ff602340f540e3802a00041a5806d0cbe45342a5801f0526091c305828b057a06ec033824f07fe3da400b80430092014418884590d021f1c2dd835880db0054036808e814714bc1d0408f80020d2c0e184ed0c160a4c12780a3011e1472036c00100da091c30580150526093c1a581c3038a019c0ae8505074202043e9406d8002091c30580150526093c1a5801f00de070c0e2806d014614141a085e308b20ffc60a81ef141e1c9c1be40a3869607140e184ed076a14bc047c78d0f4901be28385d480db45d42e5401f88aa00560368583002a01b4000806f003e023c305824709b208140c68791038a1442037c001003e01bc051806c80df007c000806f00da00541238d5b07ea16343ca80e3046601dc6ef8837088a3d247ef8797040e17943a4879c81c714847a040a3811e0052037c06d0b060054036806f003e0004047c60b0576061c2c68e4918c6017a038c077011d01be036807f002901b603686cd000201bc03680150c1601c42c581dd02363a2c6658275083e10ca038c06f00da028c038914d000201bc0368015027a332c1fa82750626038a038c06d00e2162c05ccd3d03b901c6037806d002a01c4051c11b213d01c66e180010c1604f466585dd07ea0fdc11482751f921fd48a8406f80da005400082471d420fb40d980da80db01b412e806d003e046c3c380a3000201c400a860b048e03b425c84eb002e010402780472172) (ReplayFast.packedGroup 6 0x26c08183a701da002a012c5ed0c2a000c59d814f004a1862015c61500062cec2f28ef90eba1d6c719802b0e5212841c2402b9c56001c1e68d9b0ace250a014c3011e7e0c0402b86150dca000c2cd4025800e064c06140178c2a005c00483eb01b1005e8ba80d88013002400b8003004a00a40a7843f027d00a600d9124804b18ec06c85e5122e257c4b989311292124c2f982a90c5218643d085850af6271a00ec5310d52008200bc01d002e03640a786a90a62072c08a813a803b000c00b86a701b21aa429889490c5224c434f84a4802f04c406c4009802e00940298025003a005c004824b0486000c015902708a200a2015c0030f7e0c7c556837f0052114401585e70e6100ae3198e3b05961b2424a90310b5a0a82014c7bf058604bc14b804e804b000c00b802506a2007400482490bbe00ac37087bf05860dfc11c83870052323436b8473006900ae001837f0c5e41142c7851121560bac1a48971008a2452012c0090bbe0a94288401d802e000c4e4400f9df21d743818631105602347e585d1001e281c20382ed1455005e00b80190036000c012814f0c46000c13385e5003a37a2012c985136e25cc3358992803f053c0e5401b863624342bc89688033115400b80090496000c06c801900da006c2bd8060803703640018017003201b42bd80090492177c06c8003002e006403690ab052e0b0c125812f03be012c1708e01003637fc16980251b7a37240cf8d55007635e40738ef1012a32b466180c50f1616fa00dce85004900660048253052e0bc40de40178012092c12480d90a3a015a004c01b002e014c00180090032025c00b801b06a20dfc00f82c30f7e00a47fe84db08b21cba014c239070e163c64686d71a3a28040458b4e803f007c075800300523a3c044402980060b0c07587bf0032025c078802b005200c40fb9005028a1b1c3db8112802f006c00180d9002e01c42bd87c700cd01c600d8071011e11647fd408f8006006c00480170032025c161804b06f61d1c832863a802f00240388103002e0362038c01b00e20022046c6171f961d74007872d1456027c5034071803e0064014800301b200c47478071012e0092018c0910d521504309401f852e097a00dc009020a00c2004c009003e006c168805281130b0c14b87bf102e37fc6bc8ba905da1c1200dc01f003600240a780d9000603fc16880890c4615ec3e386b081131a9c31d82670bca39fc3ae87030e5218a42e78405161101c600180d900ae15ec036c2970f8e01b40a7912480db0b0c13386a7003a206a00fc01b22be00240018109025e007c03680711392251c18f837f05860a5c3df8d231af232445d4808b092627642d7876c80e715ec06c40718012006c00f810b0aa6138c1f780d906ba1fbc0f08377037101b62a086a9175a0be42c3401f8012006c084812f02c6007c036406f890e2682036c10900060a5c10580d922be15ec133829705863b143e3823900da43643b08b6280db099c762822716c5007e004801b003e150469f401b8012000c01882d100a6006c033c14f04ce2d8c031c62300bd007613580cd0546204411182ed0c4618a457d401b81b215ec3e340158a72271a004c0150006184c004801b003a014c00182670586184c392915f01fe012c12c8dff1b7a348c0a7820304f50186161915f025e046c14b80250f7e013e3c18d78804b0a5c161804b1b7a348c0ba90d903fe43746ee401d8006184c004801501ea166c69e80a3003a013c08887c08037042c213827f0ff9005612f8025002a006c029c3510885006e001825f004a005400d829704ce012c22c8ffb00a60fec7d085bd0a621d4431d8b6300bf18a44a4405384be009400182970586005402584591ff60dec34a8003002a18ec0fa800304be009400a804b0ea218ea025c26b0e3e10d404482a30556012c30082ed0df1012e135871f011203341518717037d006e00d83510479006e3e3914d0a960eac16182670c2e1d7400d8ca10e521d44353401b8e2e02aa00ac25f004a00543978003058611cc02b82eb10220dec08a8ffb0292073200bc67f04bd002602980090096006c07f80030c26017c0308017020e117a004c04b003603fc0018613003e0024030c4bb0586036482287bf0176327c16f404b8096006c001861300a6017c03081070652005e13f801680c303fc0018613021a1e1c020804f1caa178c2688813041e14c40308817104e38fc4c188490bfd018635f81cf0c35017e0018ec5229a1f1c18883030455014e00d810b0006184c194827f0241012e00d80030c26007c0048141005a0f6c2a48696803f042c297829b0a21006e0b180031d8a184c12f82970586005425d801f00c6012c02f8025172a088400d827f00e6014c1fd8fa10b7a14c403087bf02c9018e00a80030c2600c40048362803f005412f80030c26007c02580250442157c00b405f85863a1402f87bf02d5017e762809d05ca04fc3a3404ba29a085409f823c803f005400f403184be009622a8296803f097c14b80030c261b4c22a80088037178c8688564802f178c1ff849d182a42aa00ac25f08b20a5a008c3cb0ace1e22004c4db06f1000e00a844b0005001e480856d12b1000e00385830002005400380170012000c053860b048e0a4c2c58dab051e006c145806702ba06a42c482e30286051c00f80250022)) (q (ReplayFast.packedGroup 6 0xe6486822f136500be0178fbf0a1500ce1238605007200cc12380588053177426e8028805f0d140a840298c22148c014802e80e703cc2f1406f8cf24354262406d8c2e1d8c32b83d880cf38ac2b985671221019643f899100ca260a030c5e70751017e31180888073091c01c805984be029c8648e911b560a3405e812c806700cc082840d1d16432201cc11b006700cc861861f219100ce146828b00b2119a012c6290c4a229a011c5dd0bc2087200cc3ef0fc50056123802301664614337400f82aa0832000c00f0c2a13b406c80010066006429c80150d12256c012899d090e01b42bb8038804b13b400a85390d1202744a240198c2a000400c805f0136009202fc6150002006401985e71d8a017c03085f30c2e1d7436080670ade01bc3944067967e068c160406180321854000893080bf1854000895e804b185400080330c2e1d8c32b875d0d82003c06c8019004a028c4af402595aa2a3413189da8033018400c8ef90eba188c30a8001006613b403382c522f2120402f802480c3006477c87670db61d742f68615000200cc2f384ed00c20b1424081cb09ea089c3618f57087e424c24386551631018600c8ef90eba17b4019806100e6023c391865511f9006677c875b1c66036430a8001001e00641f783f50ea2204406682eb1c8a39b41e780e88147054c4a4408f8c2a000401982ad014501ce2f38a81151229942b783d680c300cc03040678066023c0304033806601cc29a8615000213b432c858506da24a2019c0d90af602ac30a8001209a185c3ae803301521c4c0338916815302ac30a8001209a185c3ad8e33006602b47e28033015602b4054819713a102b631186150002413430b875b1c661d748bb8e1f13ee27ec4fa8435062902ae30a8001209a185c3ae8033089e3b1405585f51c3e245a055c6150002113c82686170eb638cc01984ed01563f1436e81cb0e3e418a055c61500023b1482686170eba1c6470f890080cf3b1470f405f80e2387a019c0d9001e15ec1e8805f001e0364736835b05d61854000808d209a185c3ad8e330eba1b0419080ad015600cc0a98fc5130a1244033857713e100ce00780d90c2a000404682b900ce003c06c861500020d6c27685770066280a055c61500020364007835b09da0c8c05480670066276a054c615000215dc498809712490236227808c813b054c364809c81473b1453a8a7914da15bc2f686fc80671c7c8668032813717cc4984097891a072a048c0d51c9d023e2468436811b0d6c1f7844105f61dc489b8189098501c6246847080c33be43ae86231c3e072c2b789d680bf0f541ad8e6d00630cf4196401f87de006684a8cba801f185427680010032003c18d8973123a04fc036894a803315d400c800f001206ec2ba813f2251006e1ae8d28801f003c00d808f0041006e0078615000625cc00481bb00361f1c8948615000617b422784bd00ae0dd438b86548037003c00481bb01b21854001801b003e32d42bd8bd2803f00240dd8ef903961d74396850104ba0bac00f84871a522592007c575001e006629c853501b201c4249808c801f113c30a8003029e0242004c00b00be25a4005805f0df6003c002800b00be1854001800900c2072c61285f101361862007c61500c2017c005800f0d1e19f400c400f8016185402f80030136002c02f806100121854001800f044600c403b801912f500c630a80030136025a007cc250c463614553400980121854001857900c2017c00589f90c7617b4002800b032600c42bf834b01fe003a04fc34903ca1592030c05f0016018400480a3013e10fc81140a380be002c3478009013f001430a8003013d002630a80030586002c02f826b00121f8486f8bf4813f072c4db40978396208a030c445012e017c005819700c102763c28fc48137188c3e540978016017c30a8003170617b431186ef012e001442a8618812f002c02f8615102a002202fc09b00be15fc04b894b032621b204dc09b1ff61854001809700be001404e81cb12e5027604d882f032e216204dc09700be026c30a8003000a007c5d086a715f618a411186471756111c463409b812e017c30a8003001618ec2bb882f000a277c1568750812f025c09f857500be001400bc6150006005a04bc44f012d02462ba8090812f017c30a8003029e15d400280918396019c1768b090c520f8a044c62913e1017e06c805f0112023e29c853512de15ec4b5408980be022448e85f30c2e1d743608615000225cc0e581690eb224d2044c00b0035017e2ba805f0a7214d406c849300160224046c61500020234048806d011d025622a8880812301b44e3408f8af61612046c6890af624a2044c0d900e319642bd895a80bf124c2ba861503960004498805f094901b631182af0039019e2f284a70b8e17146fc4061977215e4520405789221da2029c4270ab5013e18383be809717dc2d4403b818205da00ac015136d00e64868539122500962f281cb004a1ca2018c7dd0fb21f52015c44d07de14ea014c12701a500963138a3e803b17942f68de8802f072c02f90bc80170b4430a8003002e00740058400803b03d4014801d004a03740158030806b21ec432887910fa00e443440318c2a000c52c8030804b03d4014801d05fa009430a80030d3e00c630a8003130a252415b88808017137c26e82930696) (ReplayFast.packedGroup 6 0x1a60288ef9135900ae2bb8001000a44a424684870d9632d432f802b0c2e17ac0d48068805712342bb875d0e5a13f426886cb00e2269480f802a813b065c4d1409b859a1592028c00308ae01440014091920608bc4a540898112220c0cb88888097188c025904080b30bac888403b8aea1cb424782ed01c100d604e801100b200d443b887f0006000444080050122072a01ac559013e027443f800b013621c404e887f0be21564016801b1cfe1d7439e88690c52000c43288810ae64494427848310da21cc7ef803b0069027e227886e813b115c2ac409b888a156204bc579224902462bb886480670a54019405188ba156200dc95b04a202444ad892d08ae0a7c43e801b133a000c4e3891308a226040288f2f093e111c4c740958246076a049c4e50c89013e7b8804e803711444c089450036116c4e2401b8bd2256c00d89c70c4602444968615000203644d9809d001625bc0dd891300a20672048c01b138e0a7c43e845b138a256c0218944811b3be43b186570ea21e0401290430b42060c1ce82110121021e042803c808b1adc30b403d807a027c022406d85e6395a02ac30709ee0a02028c38701b201442bb813b006e136c02a8531077901561c3805103fa08bc49685f30c2e1d743608e2912890146117892d070e0154117838700da25bc028848f224901b629880d900020b5c01b4055809a014600189c6809b17cc1b48616804f08bc4af40258a6e35da00dc4570005005617d812480231154229887f08aa005402688a90c52110446b8051002223bc00080050c3a1d3c3ae8287050a1c5417d81251c7a2382008c455002a01344548051091a18a422088d70be21e6418080550c2e18643ae87151c7a238400581c30036004200ac455002a001402a800110ed005601284550dca445c036844108a6000c00a825b004d009622a8025089e198a036c02500a2110422a80d90c3a01943ad88d1112a22cc71990390afa23ca012c06d00a21154012861d0eba021c2b4874e810f22342468e1e80db0144036845308aa000c0cb88b880db014430e844108aa18d40368f67011a0d2404388a1115e09c446640878eb638cc3ae87151c4a228c0a588b080db014430e844108aa188c3ad8e330eba018445d88ad02962272032c4db222d013622a844f10ea114c00180950bda013403286170eb638cc04380931c8a0c042208455117623547ef806d11a5024e043830100ca01343a08541208218d4227844108aa22ec469808d119e1e02043c065010e15bc04b408780ca110422a904111a1019631a804d0bda1154010853900aa22fc04688df013639fa02ac3010b2101362f6844108aa122c1dd804d00aa14e431c88d080ab122c2b881ca809b15c41dd8d730916110422a83010b22406c02a849b11aa01344694051889e115443a404d8a821d02016c54901260134028802d08ae0f6c87f904508b2113c63b808701920192043cfd5010d01362a4804c810f01440498fe11fe2133a026c051012600b4026850b03a213742ee902b200a11dc25483db1e310136028800b0a12024c010825d04ae400c0b6804c8047095c011406fa1ae1432016c66108ae000c222806f0059014602880a907aa014487f9103200e380c049830a80a3115c1e0900707aa380c049808707221cdc1a982db100608241d685070a120144256851b1e3242b429d80d90f7e097435e408787aa024c77f80870b7902be2b681ca8127136c0c08092815b124c2bc8754812700b42a4809309b615942db8d950d51021e1ea85090a7e1a0c1ca408585d6164202ac5671edd009e2ee8026802b070c0e28301222e175c0c58015072d013612b85091ab1010e156804c8053010c03f80af005245d405b80b5008601fc22480ac808702bc0218415034e02c428a83270d3a098402a80b301060214040808700ee349c6648de11c22382c6ce80c722920e7c3738ed31cbe37ec6be82831c0e02e60bd8838816702c426c80af034e05c434e40b1815e3ea46d580b5005102be0058449122a1ed4005844912e202bc3728983091e17a47fe86a9138613444b8856b0c92079c4a340af8a2611243da800b0d52270c16889bd0c4a24544b882eb0602260c2f480af138a01141a480c9070626aa057c971091e0bac4e184d707d243f44e189710ef21bc42aa4043867e010c28940ad80061692021c33f0896017403f804308923ad43a08003214900ee1ad803a81570a542a286208143188c5f340759fbe45a201cc257001500de01c8954805f021c7ea802f06ca0d7c05880bf014100be05685bd00ea00dc33c8fd50156070465f802e81571d0486a8360805f141c049817d04ae00bc656846480eb1b14286403780ea1434043803701a211e203acfd50bba136c7f08478806f11d41d88037012602b4055808720161b1428582db00a2154412e8519046e43b421c8074812702b41d786c50a163b840498475099d024e05686c50b7a1434049825d04ae1f4a056c0ad1fe21fcc63a40ad86761d02055c57d200a0b6c174850b0153151c001401d8c460072053c0210bda186201dc0d700761a92051c49b09120f9c72286370efe1c0c09b8d5081371d6c7199156811f3cb48504089921606644804059892221ba02ac05500b63312011c5d90045013600287508053016402681c3005205c202cc24704be070c0e28029015d))) (q (q (ReplayFast.packedGroup 6 0x449436581d503d1009648585ed008a254a011c01512a6242c02889ad01b2007c012801a803f00044d184db00ca0604365809712cd005630a8015005a007c14b844f0046006c11c8051004a245c0138931130a15cc645865c804b014464d87670db60db447e808f00d5008e00a801f0016070c227802d0036014448d895f129a326c3ae87030046255c7ef869d1cae252c02c894e80473f64499401f802a00b400d80510bca01b43ae875b0e7a38cc03180170f5a257c480844f0ae625343948025091e00244a5807103f23f7c4ac83491d3a255a00bc06d0ece1b6c016801b00a2005c0148051121e26fc3468940802f01b43ad8e330ec6195c00280171b36098c47f401780da1d8c32b800504c6245a00ac00112aa00360c980348007115436540018002005400b40018046065c01184c70002007c02884ed1052280c018800d0395000601184c7002e23fc01184c700a20004036875d0e2a1c0c00b80050bca123408c81970342280c018800307a2253400780090ea239b415382eb081210a44418099129d00c6000801713ee01b402f89f300c21d72011c033002b113c0188051000201b43ae803b002a008c0318e1e80470144248814f126e0f3c4c2800500450056000803100760144002801500ae12441e78a2513c2008e1568022802b014402f803b00da1d7c3ae84ed0bca005439485750ad200fc512863b14ba34d41e78a330e1e39b201fc03f008627aa01fc04313c227b44ef844507b601044f1403b80a201b43af875d000a17944a68491007e27745018309007604644ff89f3034211141ed894f008319c4736403f80a201b43ae80050aee072c3268aea806301447628009000201b43ae84870062253401f85ed1c3e1dec22c8882807f01444af40318012121c0288ec5000201b43ae87150ebe13b470f801500de00fc4f8863b14c228940aa8677069200c4839403f801217b402189e10ef600e622c8034806700042768017127a27dc028804300b900960288461090601ba011cf6b1ead00662f28623055e1e84487807f0032443c48240198bca188c15787a1120d00562f382d8801b1b2c001c4530006113c00a800100320144220800305f639f47ef86750c26070c0e2805509ee0e5c00682e91ca5005622a844f002a000c220834c8033013455c81971509005600a844f08aa06dc001c01908aa110400180250065000e00183cf08aa01ec00cc00305f639f400c869905f60d042894019800611542208341009d000e01f8003104a0bec2278d290882014474b8cbf0031000e2298003004600e401f88250a8601448528ec0807f00e4011833100a243e4760403980460bec01c400380460bec0018039882617642ee85e100a5000e01182fb0882000c1a3840d1cce3d9c01c8081008e1ad402880df0b35000e22a8041007e3ad4412800321f1008e22982fb071a008c17d8413089e11542ae825d1f9201ea011c40d08aa0cc417d90f5088201d40248397034e008a03ac5dd1f921154227807a80e3002c0688cce80d3006c02289168013002422b8951032e2652012c60501550026004899e803b15243424009801200748c1802500da1d7402889a10c46265c034801700ea387a034c9f50326065c4438459146900960008025009a2aca012c077003b01c402889a1003624242b9806f03960004034801d004a265a038c07100eb113c18840098e0201d400481bb00a226842f2862300de029c0e58001132e24244b284db010d01e6175803c80eb04ec03a807900ef01dc06c407980da1d7403a85a70bca01dc00d8909133600b42928994804b24242b9800b037601444d085e50c46067401289651fbe266203bc00b0376136c02889a10bca188c692818105d6242401e89648043153401080ae80eb2144065857714110136130800112aa0984000803700a226da01bc26101b2000403a804d032e01dc11680370a6215ec77e8c5080ef3f6c36c875f1c5d01d6157826100ea1d4429882af0a2a17cc30a8f15045a3bf48a6407580020272039c5370ea100762d5801c80730bec1c74029807200a2037c06d0eba00142f28729039636c2036c0050c39017662b8017149100ae015808c805313642a0850b0a820cbc7ef82f3005201dc18285230c1e136404983a106320b4434980732136076419d805d00a20e2c16381af21ed01767db80d68053150426c850d0a8200a419d8f64805313642a0807d213601740368e0b012600a41a3406d80fa150403686a880b701f426c800b0a82024c84d8e0b00da142c014c54100ba332419d8e13005238441d780748053033c1cd85410052016c28a914905aa1b8c3738ed30dda19a472f806f026609a413e80831bc2381c05c8d9c80df0c042a084d90c1e356c037851d0baa02042308d27069e022c03c406f84c2039407b80fb01de35f46ce8d5902f204e408b406d8a8213640498fdf0c1e45d43a0806f00da04cc28e83a100e63edc04d407d8a821364197850a804f271c013891680f7061404480170cc501a6028892312760acc4d04011802204d42278184805700ac3d1807b00fa1eac03485ed14d501a63d5819703261eec3c5845b0f9900ae02887d0803f14e400d4017800215dc00f80050376005c365857f0ab1007e276802b000200142bb9129091a014400480690eba1cb47a386cb000a01c44d6801f134d) (ReplayFast.packedGroup 4 0x42f2897b130a002c2a481bb120a0074010896112fe136c03c8740800b014400180010b4e0024009897b130a002c2f6804b1fbe070c4ba813b0d3a00142d040138006131c36580510002004c4db824d2249004e00180090b4e131c365800f1fbe04ea007d0bd010a1332004c003098e1b2c0288009137e243c2f680a48013169c00185ef0a6e16842b9813b120a17bc29b86170eba1c5412685730b4e014400182fd00ce245c009800f0011000e0008051002e000c4aa89b7006e249a001c01700a2002c0e18003089e00b400d801512be24c44c285f300d214dc2c889bf05d61a742148992802b00b400d844f002a240447e82af00e6243c7ef80951cae015c1758018802b17b4311802d0036113c2b980150b223be402283850eb900562b98623001606ec06c84db0bca0bac17e814f007a179448e894b01220282001c00b0376005c06c84db00a200542f28953135a242c00189250c460abc3d0801b0a920604285807912cd005e036875f002a0a4c00280510002179400b89550f4e257c4a9805b0c4617b4016890112ae006c05685730055005e0288001002e26dc021893e802f005c028806d0ebe00142f289ad1216188c01280ad003600744b3401580a2000400a89a3135a1ef400581c50386242c0118005004a006c00f89a70ada)) (q (ReplayFast.packedGroup 2 0xe0028003032600e2000c45300020042002c0010435000e4ae80018002000c22a81950069000600184c70d9601440008005127e252489288ff0ae615e400d801d1269001600180010b72000c0288063000a006c00481970006131c365805100c6003c0058549003a001c01790ba8013000c26386cb00a2) (ReplayFast.packedGroup 1 0x2001c006400180a2001400380030002253c01a80090146254a000c001129900264af80050539000e2248002800f1174001400588ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28691 : (runProg 6 (evenMask 217) (s28691,get4 s28691 0) p28691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h20 h28 h64 h84 h90 h94 h100 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s28691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4400 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R (R Z5245 u86 86) u96 96),Z1088,Z1088⟩,⟨Z2145,Z5780,Z2145,Z2145⟩,⟨(R u121 Z3045 121),(R Z7734 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4767 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1381,(R Z5435 u96 96),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z6067,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3441⟩,⟨⟨(R u14 Z453 14),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u100 Z1752 100),(R Z5545 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2586,Z6926,Z2586,Z2586⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R (R Z5154 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1949,(R Z5641 u96 96),Z1949,Z1949⟩,⟨(R u119 Z2855 119),Z7266,(R u119 Z2855 119),(R u119 Z2855 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4516,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1167 71),(R Z5274 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2217 108),Z5804,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7820,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4817 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1470 u30 30),Z5470,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2423,Z6595,Z2423,Z2423⟩,Z3506⟩,⟨⟨Z525,(R (R Z5093 u20 20) u84 84),Z525,Z525⟩,⟨Z1791,(R Z5568 u93 93),Z1791,Z1791⟩,⟨(R u119 Z2646 119),Z6990,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3756⟩,⟨⟨(R u1 Z817 1),(R (R Z5171 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),Z5716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2875 119),Z7367,(R u119 Z2875 119),(R u119 Z2875 119)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4624,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5292 u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5826,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u119 Z3257 119)⟩,⟨⟨(R u71 Z332 71),Z4855,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5494,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2451,Z6833,Z2451,Z2451⟩,Z3591⟩,⟨⟨Z575,(R (R (R Z5110 u20 20) u84 84) u93 93),Z575,Z575⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5586 u93 93),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 Z2695 100),Z7051,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3806⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5187 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2054,Z5736,Z2054,Z2054⟩,⟨(R u57 Z2935 57),Z7552,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4728,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R Z5311 u86 86),Z1341,Z1341⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,Z3353⟩,⟨⟨(R u71 Z370 71),Z4880,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1698 65),(R (R Z5514 u93 93) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z6892,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5138 u20 20) u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1920,(R Z5619 u96 96),Z1920,Z1920⟩,⟨(R u119 Z2761 119),Z7147,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3861⟩,⟨⟨(R Z968 u84 84),(R (R Z5225 u86 86) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2076,Z5759,Z2076,Z2076⟩,⟨(R u121 Z2963 121),(R Z7650 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4232 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4416 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1102 u30 30),(R Z5260 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2162 u44 44),Z5784,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3056 121),(R Z7748 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z263,(R Z4777 u86 86),Z263,Z263⟩,⟨Z1387,(R Z5440 u96 96),Z1387,Z1387⟩,⟨(R u62 Z2360 62),Z6457,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3447⟩,⟨⟨(R u90 Z482 90),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1756,(R Z5550 u93 93),Z1756,Z1756⟩,⟨Z2602,Z6954,Z2602,Z2602⟩,Z3713⟩,⟨⟨(R u71 Z746 71),(R (R Z5159 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,(R Z5646 u96 96),Z1957,Z1957⟩,⟨(R u119 Z2859 119),Z7280,(R u119 Z2859 119),(R u119 Z2859 119)⟩,(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5278 u86 86),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u108 Z2223 108),Z5808,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z318 71),(R Z4823 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1554,Z5476,Z1554,Z1554⟩,⟨Z2429,Z6726,Z2429,Z2429⟩,Z3522⟩,⟨⟨Z538,(R (R Z5097 u20 20) u84 84),Z538,Z538⟩,⟨Z1805,(R Z5572 u93 93),Z1805,Z1805⟩,⟨(R u119 Z2656 119),Z7003,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3763⟩,⟨⟨(R u65 Z843 65),(R (R Z5175 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5723,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z2890,Z7385,Z2890,Z2890⟩,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5297 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5834,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3319⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4860,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1604 u96 96),Z5498,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u16 Z2463 16),(R Z6846 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3596⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1871,(R Z5601 u96 96),Z1871,Z1871⟩,⟨(R u100 Z2704 100),Z7059,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3829⟩,⟨⟨Z917,(R (R Z5192 u20 20) u84 84),Z917,Z917⟩,⟨Z2058,Z5741,Z2058,Z2058⟩,⟨(R u57 Z2940 57),(R Z7588 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4754 u20 20) u84 84) u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1359,(R Z5421 u93 93),Z1359,Z1359⟩,⟨Z2310,Z5862,Z2310,Z2310⟩,Z3373⟩,⟨⟨(R u1 Z398 1),Z4887,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R (R Z5519 u93 93) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6896,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z5142 u20 20) u84 84),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1924,(R Z5624 u96 96),Z1924,Z1924⟩,⟨(R u62 Z2777 62),(R Z7178 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩,⟨⟨Z1044,(R (R Z5229 u86 86) u93 93),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z5765,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7675,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4440 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R Z5265 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2177 108),Z5790,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3060 121),(R Z7757 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4782 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6533 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3472⟩,⟨⟨Z499,(R (R (R Z5069 u20 20) u84 84) u86 86),Z499,Z499⟩,⟨Z1765,(R Z5558 u93 93),Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),Z6971,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3722⟩,⟨⟨(R Z754 u80 80),(R (R Z5163 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5652 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u119 Z2864 119),Z7334,(R u119 Z2864 119),(R u119 Z2864 119)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨Z35,Z4556,Z35,Z35⟩,⟨(R Z1203 u20 20),(R Z5283 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2228,Z5814,Z2228,Z2228⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z322 71),(R Z4830 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1565,Z5481,Z1565,Z1565⟩,⟨Z2437,Z6746,Z2437,Z2437⟩,Z3545⟩,⟨⟨Z544,(R (R Z5101 u20 20) u84 84),Z544,Z544⟩,⟨(R u100 Z1848 100),(R Z5576 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2666,Z7016,Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u65 Z851 65),(R (R Z5179 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z5727,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u55 55) u64 64),Z7503,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5302 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2281 108),Z5838,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3326⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4870,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1659,Z5503,Z1659,Z1659⟩,⟨Z2507,Z6871,Z2507,Z2507⟩,Z3611⟩,⟨⟨(R Z593 u80 80),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1897,(R Z5607 u96 96),Z1897,Z1897⟩,⟨Z2729,Z7112,Z2729,Z2729⟩,Z3837⟩,⟨⟨(R Z941 u20 20),(R Z5215 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z2068 100),Z5745,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2945 57),Z7618,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4759 u20 20) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1369,(R Z5425 u93 93),Z1369,Z1369⟩,⟨Z2320,Z5868,Z2320,Z2320⟩,Z3386⟩,⟨⟨(R u65 Z422 65),Z4892,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1740 100),(R Z5535 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2563,Z6909,Z2563,Z2563⟩,Z3671⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5146 u20 20) u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1930,(R Z5630 u96 96),Z1930,Z1930⟩,⟨(R u62 Z2786 62),Z7227,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3875⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R (R Z5234 u86 86) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z5770,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z7691 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4456 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),(R Z5270 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2206,Z5796,Z2206,Z2206⟩,⟨(R (R Z3093 u28 28) u64 64),Z7776,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4811,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1458,Z5465,Z1458,Z1458⟩,⟨Z2404,(R Z6563 u28 28),Z2404,Z2404⟩,Z3500⟩,⟨⟨Z515,(R (R (R Z5088 u20 20) u84 84) u93 93),Z515,Z515⟩,⟨(R Z1787 u36 36),(R Z5563 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2629,Z6977,Z2629,Z2629⟩,Z3738⟩,⟨⟨(R u16 Z777 16),(R (R Z5167 u20 20) u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u7 Z1981 7),Z5712,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2869 119),(R Z7353 u28 28),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4580,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5288 u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2234,Z5819,Z2234,Z2234⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4837 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1578,Z5488,Z1578,Z1578⟩,⟨Z2446,Z6773,Z2446,Z2446⟩,Z3550⟩,⟨⟨Z548,(R (R (R Z5106 u20 20) u84 84) u93 93),Z548,Z548⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5582 u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2677,Z7029,Z2677,Z2677⟩,Z3799⟩,⟨⟨Z859,(R (R Z5183 u20 20) u84 84),Z859,Z859⟩,⟨Z2038,Z5732,Z2038,Z2038⟩,⟨(R u119 Z2914 119),Z7516,(R u119 Z2914 119),(R u119 Z2914 119)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5307 u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5845,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3337⟩,⟨⟨(R u71 Z363 71),Z4874,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),(R (R Z5510 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6888,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨Z625,(R (R (R Z5123 u20 20) u84 84) u96 96),Z625,Z625⟩,⟨Z1903,(R Z5613 u96 96),Z1903,Z1903⟩,⟨(R Z2743 u55 55),(R Z7135 u28 28),(R Z2743 u55 55),(R Z2743 u55 55)⟩,Z3854⟩,⟨⟨Z961,(R Z5220 u86 86),Z961,Z961⟩,⟨Z2072,Z5749,Z2072,Z2072⟩,⟨(R u121 Z2956 121),Z7637,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4204 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4763 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R Z5430 u93 93),Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u125 125),Z5872,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R u65 Z430 65),Z4899,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,(R Z5540 u93 93),Z1746,Z1746⟩,⟨Z2579,Z6919,Z2579,Z2579⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R (R Z5150 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1937,(R Z5636 u96 96),Z1937,Z1937⟩,⟨(R u62 Z2792 62),(R Z7248 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩,⟨⟨Z1077,(R (R Z5241 u86 86) u96 96),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5776,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z7712,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4372 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4404 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z5246 u86 86) u96 96),Z1095,Z1095⟩,⟨(R Z2157 u44 44),Z5781,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3047 121),(R Z7735 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4771 u86 86) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1384,(R Z5436 u96 96),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z6095,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3443⟩,⟨⟨(R u90 Z469 90),(R (R (R Z5062 u20 20) u84 84) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u100 Z1753 100),(R Z5547 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2589,Z6930,Z2589,Z2589⟩,Z3708⟩,⟨⟨(R u7 Z725 7),(R (R Z5155 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1950,(R Z5642 u96 96),Z1950,Z1950⟩,⟨(R u119 Z2856 119),Z7267,(R u119 Z2856 119),(R u119 Z2856 119)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z5275 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2219 108),Z5805,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7834,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4818 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1471 u30 30),Z5471,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2426,Z6713,Z2426,Z2426⟩,Z3517⟩,⟨⟨Z529,(R (R Z5094 u20 20) u84 84),Z529,Z529⟩,⟨(R u100 Z1794 100),(R Z5569 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2649,(R Z6992 u28 28),Z2649,Z2649⟩,Z3759⟩,⟨⟨(R u1 Z823 1),(R (R Z5172 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z5717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2876 119),Z7371,(R u119 Z2876 119),(R u119 Z2876 119)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4628,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,(R Z5294 u86 86),Z1235,Z1235⟩,⟨(R u108 Z2272 108),Z5827,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z333 71),Z4856,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5495,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2452,(R Z6839 u28 28),Z2452,Z2452⟩,Z3593⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5598 u96 96),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 Z2698 100),Z7055,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3823⟩,⟨⟨(R u90 Z899 90),(R (R Z5188 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2055 u36 36),Z5737,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2936 57),Z7554,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4732,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1352,(R Z5312 u86 86),Z1352,Z1352⟩,⟨Z2299,Z5857,Z2299,Z2299⟩,Z3355⟩,⟨⟨(R Z386 u80 80),Z4881,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z5515 u93 93) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5139 u20 20) u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1921,(R Z5621 u96 96),Z1921,Z1921⟩,⟨Z2764,Z7152,Z2764,Z2764⟩,Z3862⟩,⟨⟨Z969,(R (R Z5226 u86 86) u93 93),Z969,Z969⟩,⟨Z2080,Z5761,Z2080,Z2080⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7654,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4236 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4420 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1129,(R Z5261 u86 86),Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z5786,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3057 121),(R Z7752 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4778 u86 86),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1389,(R Z5441 u96 96),Z1389,Z1389⟩,⟨(R u62 Z2362 62),(R Z6495 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3469⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1757,(R Z5551 u93 93),Z1757,Z1757⟩,⟨(R (R Z2607 u118 118) u122 122),Z6957,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3716⟩,⟨⟨(R u71 Z748 71),(R (R Z5160 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1963,(R Z5647 u96 96),Z1963,Z1963⟩,⟨(R u119 Z2860 119),Z7314,(R u119 Z2860 119),(R u119 Z2860 119)⟩,(R (R Z3979 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4544,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5279 u86 86),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u108 Z2224 108),Z5810,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z319 71),(R Z4824 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1555,Z5478,Z1555,Z1555⟩,⟨Z2430,Z6732,Z2430,Z2430⟩,Z3524⟩,⟨⟨Z540,(R (R Z5098 u20 20) u84 84),Z540,Z540⟩,⟨Z1817,(R Z5573 u93 93),Z1817,Z1817⟩,⟨(R u119 Z2657 119),Z7004,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3775⟩,⟨⟨(R u65 Z845 65),(R (R Z5176 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),Z5724,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2891,Z7386,Z2891,Z2891⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5299 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5835,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3321⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4866,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1605 u93 93),Z5500,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6850,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3606⟩,⟨⟨Z586,(R (R (R Z5116 u20 20) u84 84) u96 96),Z586,Z586⟩,⟨Z1874,(R Z5602 u96 96),Z1874,Z1874⟩,⟨(R Z2714 u84 84),Z7062,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3830⟩,⟨⟨Z935,(R (R Z5208 u86 86) u93 93),Z935,Z935⟩,⟨(R u100 Z2061 100),Z5742,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2941 57),(R Z7591 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4755 u20 20) u84 84) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1360,(R Z5422 u93 93),Z1360,Z1360⟩,⟨Z2313,Z5863,Z2313,Z2313⟩,Z3382⟩,⟨⟨(R u65 Z415 65),Z4888,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,(R (R Z5520 u93 93) u96 96),Z1712,Z1712⟩,⟨Z2556,Z6898,Z2556,Z2556⟩,Z3651⟩,⟨⟨(R u14 Z657 14),(R (R Z5143 u20 20) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1925,(R Z5625 u96 96),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z7182,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3868⟩,⟨⟨Z1046,(R (R Z5231 u86 86) u93 93),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z5766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7676,Z3018,Z3018⟩,(R Z4252 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4444 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R Z5266 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5791,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3069,(R Z7761 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R Z295 u78 78),(R Z4800 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1423 90),Z5459,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6535 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3489⟩,⟨⟨Z503,(R (R (R Z5070 u20 20) u84 84) u86 86),Z503,Z503⟩,⟨Z1776,(R Z5559 u93 93),Z1776,Z1776⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6972 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3733⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z5164 u20 20) u84 84),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5709,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u119 Z2865 119),Z7337,(R u119 Z2865 119),(R u119 Z2865 119)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1205 u20 20),(R Z5284 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2230,Z5816,Z2230,Z2230⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4832 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1566,Z5482,Z1566,Z1566⟩,⟨Z2439,(R Z6754 u28 28),Z2439,Z2439⟩,Z3546⟩,⟨⟨Z545,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),Z545,Z545⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5578 u93 93),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2667,Z7022,Z2667,Z2667⟩,Z3782⟩,⟨⟨(R u65 Z853 65),(R (R Z5180 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5729,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R Z2904 u64 64),Z7506,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,Z4684,Z87,Z87⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5303 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5840,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3328⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4871,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u1 Z1663 1),Z5506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6884,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨Z599,(R (R (R Z5120 u20 20) u84 84) u96 96),Z599,Z599⟩,⟨Z1898,(R Z5609 u96 96),Z1898,Z1898⟩,⟨Z2738,Z7122,Z2738,Z2738⟩,Z3839⟩,⟨⟨(R Z942 u20 20),(R Z5216 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z2069 100),Z5746,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2947 57),Z7620,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4760 u20 20) u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1370,(R Z5426 u93 93),Z1370,Z1370⟩,⟨Z2332,Z5869,Z2332,Z2332⟩,Z3388⟩,⟨⟨(R u65 Z424 65),Z4893,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1741 100),(R Z5536 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2566,Z6911,Z2566,Z2566⟩,Z3672⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5147 u20 20) u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1931,(R Z5631 u96 96),Z1931,Z1931⟩,⟨(R u62 Z2787 62),Z7232,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3876⟩,⟨⟨(R Z1072 u86 86),(R (R Z5236 u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),Z5772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7695 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4460 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R Z5271 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z5797,Z2207,Z2207⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7782,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4813 u93 93) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1461,Z5466,Z1461,Z1461⟩,⟨Z2407,Z6577,Z2407,Z2407⟩,Z3501⟩,⟨⟨Z518,(R (R (R Z5089 u20 20) u84 84) u96 96),Z518,Z518⟩,⟨(R Z1788 u36 36),(R Z5564 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2633,Z6980,Z2633,Z2633⟩,Z3739⟩,⟨⟨(R u16 Z783 16),(R (R Z5168 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u7 Z1984 7),Z5713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2872 119),(R Z7356 u28 28),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4584,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5289 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2235,Z5821,Z2235,Z2235⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4850,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1579,Z5491,Z1579,Z1579⟩,⟨Z2448,Z6800,Z2448,Z2448⟩,Z3572⟩,⟨⟨(R u16 Z551 16),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5583 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7037,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3801⟩,⟨⟨Z864,(R (R Z5184 u20 20) u84 84),Z864,Z864⟩,⟨Z2044,Z5733,Z2044,Z2044⟩,⟨Z2923,Z7520,Z2923,Z2923⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1328 90),(R Z5308 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2287 108),Z5848,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3341⟩,⟨⟨(R u71 Z364 71),Z4875,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1692 65),(R (R Z5511 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6889,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩,⟨⟨Z638,(R (R (R Z5124 u20 20) u84 84) u96 96),Z638,Z638⟩,⟨Z1905,(R Z5615 u96 96),Z1905,Z1905⟩,⟨Z2744,Z7139,Z2744,Z2744⟩,Z3858⟩,⟨⟨(R Z964 u84 84),(R Z5221 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z2073 100),Z5750,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2957 121),Z7641,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4764 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1376,(R Z5432 u96 96),Z1376,Z1376⟩,⟨(R (R Z2345 u110 110) u125 125),Z5987,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3427⟩,⟨⟨(R u65 Z431 65),Z4901,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1749 100),(R Z5541 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2581,Z6920,Z2581,Z2581⟩,Z3691⟩,⟨⟨(R u7 Z719 7),(R (R Z5151 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1943,(R Z5637 u96 96),Z1943,Z1943⟩,⟨(R u119 Z2852 119),(R Z7251 u28 28),(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z3880⟩,⟨⟨Z1079,(R (R Z5242 u86 86) u96 96),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z5777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7718,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4380 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4408 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u30 30),(R Z5258 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2159 u44 44),Z5782,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3048 121),(R Z7738 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4773 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1385,(R Z5437 u96 96),Z1385,Z1385⟩,⟨(R u62 Z2356 62),Z6425,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3445⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u100 Z1754 100),(R Z5548 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2590,Z6950,Z2590,Z2590⟩,Z3710⟩,⟨⟨(R u71 Z742 71),(R (R Z5156 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1951,(R Z5644 u96 96),Z1951,Z1951⟩,⟨(R u119 Z2857 119),Z7272,(R u119 Z2857 119),(R u119 Z2857 119)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5276 u86 86),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u108 Z2220 108),Z5806,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z316 7),(R Z4820 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1472 u30 30),Z5472,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2427,Z6715,Z2427,Z2427⟩,Z3519⟩,⟨⟨Z531,(R (R Z5095 u20 20) u84 84),Z531,Z531⟩,⟨(R u100 Z1797 100),(R Z5570 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u119 Z2651 119),(R Z6995 u28 28),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3760⟩,⟨⟨(R u1 Z830 1),(R (R Z5173 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2007 71),Z5719,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2877 119),Z7377,(R u119 Z2877 119),(R u119 Z2877 119)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4636,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1248 57),(R Z5295 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5830,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3317⟩,⟨⟨Z334,Z4857,Z334,Z334⟩,⟨(R (R Z1602 u93 93) u96 96),Z5496,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2453,(R Z6841 u28 28),Z2453,Z2453⟩,Z3594⟩,⟨⟨Z580,(R (R (R Z5112 u20 20) u84 84) u93 93),Z580,Z580⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5599 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2700 100),Z7056,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3827⟩,⟨⟨(R u90 Z910 90),(R (R Z5190 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2056 u36 36),Z5739,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2938 57),Z7572,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4751 u20 20) u84 84) u86 86),Z141,Z141⟩,⟨Z1353,(R (R Z5418 u93 93) u96 96),Z1353,Z1353⟩,⟨Z2304,Z5858,Z2304,Z2304⟩,Z3357⟩,⟨⟨Z387,Z4882,Z387,Z387⟩,⟨(R u65 Z1701 65),(R (R Z5516 u93 93) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5140 u20 20) u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1922,(R Z5622 u96 96),Z1922,Z1922⟩,⟨(R (R Z2770 u118 118) u125 125),Z7158,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3863⟩,⟨⟨Z1023,(R (R Z5227 u86 86) u93 93),Z1023,Z1023⟩,⟨Z2083,Z5762,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7667,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4240 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4428 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R Z5262 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2166 108),Z5787,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3058 121),(R Z7754 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z270,(R Z4780 u86 86),Z270,Z270⟩,⟨Z1390,(R Z5442 u96 96),Z1390,Z1390⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6497,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3470⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5067 u20 20) u84 84) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1758,(R Z5556 u93 93),Z1758,Z1758⟩,⟨(R (R Z2608 u118 118) u122 122),Z6965,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3718⟩,⟨⟨(R u71 Z749 71),(R (R Z5161 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5648 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u119 Z2862 119),Z7326,(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5280 u86 86),Z1182,Z1182⟩,⟨(R u108 Z2225 108),Z5811,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z320 71),(R Z4827 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1557,Z5479,Z1557,Z1557⟩,⟨Z2431,(R Z6738 u28 28),Z2431,Z2431⟩,Z3527⟩,⟨⟨Z541,(R (R Z5099 u20 20) u84 84),Z541,Z541⟩,⟨(R u100 Z1845 100),(R Z5574 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u119 Z2658 119),Z7006,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3776⟩,⟨⟨(R u65 Z847 65),(R (R Z5177 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z5725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z7495,Z2897,Z2897⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),(R Z5300 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2278 108),Z5836,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3322⟩,⟨⟨(R u7 Z340 7),Z4868,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u16 Z1614 16),Z5501,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u108 Z2485 108),Z6863,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3608⟩,⟨⟨(R u108 Z587 108),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1879,(R Z5604 u96 96),Z1879,Z1879⟩,⟨Z2719,Z7089,Z2719,Z2719⟩,Z3833⟩,⟨⟨(R Z938 u20 20),(R (R Z5209 u86 86) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z2062 100),Z5743,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2942 57),Z7599,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4757 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1364 u28 28),(R Z5423 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,Z5864,Z2316,Z2316⟩,Z3384⟩,⟨⟨(R u65 Z418 65),Z4890,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,(R Z5532 u93 93),Z1729,Z1729⟩,⟨Z2560,Z6899,Z2560,Z2560⟩,Z3663⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5144 u20 20) u84 84),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1927,(R Z5626 u96 96),Z1927,Z1927⟩,⟨(R u62 Z2781 62),Z7209,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩,⟨⟨Z1047,(R (R Z5232 u86 86) u93 93),Z1047,Z1047⟩,⟨(R u121 Z2112 121),Z5767,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),Z7680,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4448 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z5267 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z5793,Z2189,Z2189⟩,⟨Z3071,(R Z7766 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4807,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u90 Z1424 90),Z5462,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,(R Z6545 u28 28),Z2401,Z2401⟩,Z3491⟩,⟨⟨Z512,(R (R (R Z5071 u20 20) u84 84) u86 86),Z512,Z512⟩,⟨Z1777,(R Z5560 u93 93),Z1777,Z1777⟩,⟨Z2613,Z6973,Z2613,Z2613⟩,Z3735⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5165 u20 20) u84 84),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5710,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u119 Z2866 119),Z7347,(R u119 Z2866 119),(R u119 Z2866 119)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1207 u20 20),(R Z5285 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2232,Z5817,Z2232,Z2232⟩,Z3211⟩,⟨⟨(R u71 Z325 71),(R Z4835 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1574,Z5485,Z1574,Z1574⟩,⟨Z2441,Z6758,Z2441,Z2441⟩,Z3547⟩,⟨⟨Z546,(R (R (R Z5104 u20 20) u84 84) u93 93),Z546,Z546⟩,⟨(R u100 Z1850 100),(R Z5579 u93 93),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2668,Z7024,Z2668,Z2668⟩,Z3789⟩,⟨⟨(R u65 Z854 65),(R (R Z5181 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5730,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2910 119),Z7510,(R u119 Z2910 119),(R u119 Z2910 119)⟩,(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4692,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z1322 90),(R Z5304 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5841,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3333⟩,⟨⟨(R u7 Z344 7),Z4872,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1672 1),Z5507,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6885,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1899,(R Z5610 u96 96),Z1899,Z1899⟩,⟨(R Z2740 u55 55),(R Z7128 u28 28),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3840⟩,⟨⟨Z943,(R Z5218 u86 86),Z943,Z943⟩,⟨Z2070,Z5747,Z2070,Z2070⟩,⟨(R u57 Z2948 57),(R Z7633 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4761 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1372,(R Z5428 u93 93),Z1372,Z1372⟩,⟨Z2336,Z5870,Z2336,Z2336⟩,Z3390⟩,⟨⟨(R u65 Z427 65),Z4896,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,(R Z5538 u93 93),Z1743,Z1743⟩,⟨Z2572,Z6912,Z2572,Z2572⟩,Z3675⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5148 u20 20) u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1934,(R Z5632 u96 96),Z1934,Z1934⟩,⟨(R u62 Z2789 62),Z7236,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R (R Z5239 u86 86) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2121 121),Z5773,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),Z7699,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4464 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),(R Z5272 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),Z5800,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7784,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4815 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1464,Z5467,Z1464,Z1464⟩,⟨Z2412,Z6579,Z2412,Z2412⟩,Z3503⟩,⟨⟨Z519,(R (R Z5091 u20 20) u84 84),Z519,Z519⟩,⟨(R Z1789 u36 36),(R Z5565 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2635 u55 55),Z6983,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3750⟩,⟨⟨Z811,(R (R Z5169 u20 20) u84 84),Z811,Z811⟩,⟨(R u7 Z1986 7),Z5714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2873 119),(R Z7360 u28 28),(R u119 Z2873 119),(R u119 Z2873 119)⟩,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4600,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5290 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2241,Z5822,Z2241,Z2241⟩,(R u119 Z3254 119)⟩,⟨⟨(R u71 Z330 71),Z4851,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1597,Z5492,Z1597,Z1597⟩,⟨Z2449,Z6812,Z2449,Z2449⟩,Z3574⟩,⟨⟨(R u16 Z557 16),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5584 u93 93),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7043 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3803⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5185 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2052 u36 36),Z5734,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7522 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5309 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5850,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3351⟩,⟨⟨(R u71 Z366 71),Z4876,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1694 65),(R (R Z5512 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5125 u20 20) u84 84) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1914,(R Z5616 u96 96),Z1914,Z1914⟩,⟨(R u119 Z2757 119),Z7142,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3859⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5222 u86 86) u93 93) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z2074 100),Z5756,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2961 121),(R Z7643 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4765 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1378,(R Z5433 u96 96),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z6029,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3428⟩,⟨⟨Z436,(R (R (R Z5058 u20 20) u84 84) u86 86),Z436,Z436⟩,⟨(R u100 Z1750 100),(R Z5543 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2582,(R Z6922 u28 28),Z2582,Z2582⟩,Z3694⟩,⟨⟨(R u7 Z720 7),(R (R Z5152 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1945,(R Z5639 u96 96),Z1945,Z1945⟩,⟨(R u119 Z2853 119),(R Z7255 u28 28),(R u119 Z2853 119),(R u119 Z2853 119)⟩,Z3881⟩,⟨⟨Z1080,(R (R Z5243 u86 86) u96 96),Z1080,Z1080⟩,⟨(R u121 Z2128 121),Z5778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7725,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4412 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1101 u30 30),(R Z5259 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2161,Z5783,Z2161,Z2161⟩,⟨(R u121 Z3055 121),(R Z7739 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4776 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1386,(R Z5438 u96 96),Z1386,Z1386⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6427,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3446⟩,⟨⟨(R u90 Z480 90),(R (R (R Z5064 u20 20) u84 84) u86 86),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1755,(R Z5549 u93 93),Z1755,Z1755⟩,⟨Z2596,Z6953,Z2596,Z2596⟩,Z3712⟩,⟨⟨(R u71 Z745 71),(R (R Z5157 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1954,(R Z5645 u96 96),Z1954,Z1954⟩,⟨(R u119 Z2858 119),Z7278,(R u119 Z2858 119),(R u119 Z2858 119)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4532,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z5277 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2222 108),Z5807,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z317 7),(R Z4822 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨Z2428,Z6725,Z2428,Z2428⟩,Z3521⟩,⟨⟨Z535,(R (R Z5096 u20 20) u84 84),Z535,Z535⟩,⟨(R u100 Z1799 100),(R Z5571 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u119 Z2652 119),(R Z6999 u28 28),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3762⟩,⟨⟨(R u65 Z840 65),(R (R Z5174 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),Z5722,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7383,Z2878,Z2878⟩,(R (R (R Z4137 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5296 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2275 108),Z5832,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3318⟩,⟨⟨(R u7 Z335 7),Z4858,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5497,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2454,(R Z6842 u28 28),Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u100 Z1867 100),(R Z5600 u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2703,(R Z7058 u28 28),Z2703,Z2703⟩,Z3828⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5191 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u100 Z2057 100),Z5740,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2939 57),Z7582,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4753 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1358,(R Z5420 u93 93),Z1358,Z1358⟩,⟨Z2308,Z5860,Z2308,Z2308⟩,Z3359⟩,⟨⟨(R u1 Z389 1),Z4886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1703 65),(R (R Z5517 u93 93) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6895,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5141 u20 20) u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1923,(R Z5623 u96 96),Z1923,Z1923⟩,⟨(R u62 Z2774 62),Z7160,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3864⟩,⟨⟨Z1032,(R (R Z5228 u86 86) u93 93),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z5763,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7673,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4432 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R Z5264 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z5789,Z2171,Z2171⟩,⟨(R u121 Z3059 121),(R Z7756 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z286,(R Z4781 u86 86),Z286,Z286⟩,⟨Z1391,Z5454,Z1391,Z1391⟩,⟨(R u62 Z2365 62),Z6527,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3471⟩,⟨⟨Z493,(R (R (R Z5068 u20 20) u84 84) u86 86),Z493,Z493⟩,⟨Z1763,(R Z5557 u93 93),Z1763,Z1763⟩,⟨(R Z2610 u122 122),Z6966,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3719⟩,⟨⟨(R u71 Z751 71),(R (R Z5162 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1973 u118 118),(R Z5650 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2863 119),Z7332,(R u119 Z2863 119),(R u119 Z2863 119)⟩,(R Z3984 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4552,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,(R Z5282 u86 86),Z1197,Z1197⟩,⟨Z2226,Z5812,Z2226,Z2226⟩,(R u62 Z3188 62)⟩,⟨⟨(R u71 Z321 71),(R Z4829 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1560,Z5480,Z1560,Z1560⟩,⟨Z2433,Z6742,Z2433,Z2433⟩,Z3531⟩,⟨⟨Z543,(R (R Z5100 u20 20) u84 84),Z543,Z543⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5575 u93 93),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2663,Z7010,Z2663,Z2663⟩,Z3778⟩,⟨⟨(R u65 Z849 65),(R (R Z5178 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5726,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z7502 u28 28),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4664,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R Z5301 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5837,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3325⟩,⟨⟨(R u7 Z341 7),Z4869,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5502,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6869,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3610⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1893,(R Z5606 u96 96),Z1893,Z1893⟩,⟨Z2726,Z7101,Z2726,Z2726⟩,Z3835⟩,⟨⟨(R Z940 u20 20),(R Z5211 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2067 100),Z5744,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2943 57),Z7612,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4758 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1368,(R Z5424 u93 93),Z1368,Z1368⟩,⟨Z2318,Z5866,Z2318,Z2318⟩,Z3385⟩,⟨⟨(R u65 Z421 65),Z4891,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1735 u36 36),(R Z5534 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2561,Z6901,Z2561,Z2561⟩,Z3670⟩,⟨⟨Z705,(R (R Z5145 u20 20) u84 84),Z705,Z705⟩,⟨Z1928,(R Z5629 u96 96),Z1928,Z1928⟩,⟨(R u62 Z2783 62),Z7221,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3874⟩,⟨⟨Z1049,(R (R Z5233 u86 86) u93 93),Z1049,Z1049⟩,⟨(R u121 Z2115 121),Z5768,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7688 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4452 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1146 7),(R Z5269 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z5794,Z2200,Z2200⟩,⟨(R (R Z3092 u44 44) u64 64),Z7770,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4810,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5463,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2402,(R Z6547 u28 28),Z2402,Z2402⟩,Z3498⟩,⟨⟨Z514,(R (R (R Z5072 u20 20) u84 84) u86 86),Z514,Z514⟩,⟨Z1779,(R Z5562 u93 93),Z1779,Z1779⟩,⟨Z2623,Z6976,Z2623,Z2623⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5166 u20 20) u84 84),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨(R u119 Z2868 119),Z7351,(R u119 Z2868 119),(R u119 Z2868 119)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5286 u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2233,Z5818,Z2233,Z2233⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4836 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1577,Z5487,Z1577,Z1577⟩,⟨Z2444,Z6762,Z2444,Z2444⟩,Z3548⟩,⟨⟨(R u16 Z547 16),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5580 u93 93),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2671,Z7025,Z2671,Z2671⟩,Z3793⟩,⟨⟨(R u65 Z856 65),(R (R Z5182 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z5731,Z2030,Z2030⟩,⟨(R u119 Z2911 119),Z7513,(R u119 Z2911 119),(R u119 Z2911 119)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5305 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5842,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3335⟩,⟨⟨(R u71 Z361 71),Z4873,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1674 1),Z5508,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z6887,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨Z615,(R (R (R Z5122 u20 20) u84 84) u96 96),Z615,Z615⟩,⟨Z1902,(R Z5611 u96 96),Z1902,Z1902⟩,⟨(R Z2741 u55 55),(R Z7131 u28 28),(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3841⟩,⟨⟨Z958,(R Z5219 u86 86),Z958,Z958⟩,⟨Z2071,Z5748,Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7634,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4200 u86 86) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z4762 u20 20) u84 84),Z194,Z194⟩,⟨Z1373,(R Z5429 u93 93),Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u125 125),Z5871,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3422⟩,⟨⟨(R u65 Z428 65),Z4898,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,(R Z5539 u93 93),Z1744,Z1744⟩,⟨Z2576,Z6915,Z2576,Z2576⟩,Z3677⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5149 u20 20) u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1936,(R Z5634 u96 96),Z1936,Z1936⟩,⟨(R u62 Z2790 62),Z7242,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R (R Z5240 u86 86) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),Z5775,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),Z7706,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4468 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5273 u86 86),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u108 Z2216 108),Z5802,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u108 Z3117 108),Z7818,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4816 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1469 u30 30),Z5468,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,Z6589,Z2413,Z2413⟩,Z3505⟩,⟨⟨Z522,(R (R Z5092 u20 20) u84 84),Z522,Z522⟩,⟨(R Z1790 u36 36),(R Z5566 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u119 Z2645 119),Z6986,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3754⟩,⟨⟨(R u1 Z814 1),(R (R Z5170 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2874 119),Z7364,(R u119 Z2874 119),(R u119 Z2874 119)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5291 u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2269 108),Z5825,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u71 Z331 71),Z4853,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1598,Z5493,Z1598,Z1598⟩,⟨Z2450,Z6823,Z2450,Z2450⟩,Z3589⟩,⟨⟨Z574,(R (R (R Z5109 u20 20) u84 84) u93 93),Z574,Z574⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5585 u93 93),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2693,Z7047,Z2693,Z2693⟩,Z3805⟩,⟨⟨(R Z887 u20 20),(R (R Z5186 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2053 u36 36),Z5735,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2933 57),Z7533,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4720,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5310 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2291 108),Z5852,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3352⟩,⟨⟨(R u71 Z367 71),Z4877,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1695 65),(R (R Z5513 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5126 u20 20) u84 84) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1919,(R Z5617 u96 96),Z1919,Z1919⟩,⟨(R u119 Z2758 119),Z7146,(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3860⟩,⟨⟨(R Z967 u84 84),(R (R Z5224 u86 86) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z2075 100),Z5758,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2962 121),(R Z7646 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4766 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1379,(R Z5434 u96 96),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z6031,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩,⟨⟨Z440,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),Z440,Z440⟩,⟨(R u100 Z1751 100),(R Z5544 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2585,Z6923,Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u7 Z722 7),(R (R Z5153 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1948,(R Z5640 u96 96),Z1948,Z1948⟩,⟨(R u119 Z2854 119),Z7259,(R u119 Z2854 119),(R u119 Z2854 119)⟩,Z3882⟩,⟨⟨Z1082,(R (R Z5244 u86 86) u96 96),Z1082,Z1082⟩,⟨Z2131,Z5779,Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R Z7733 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4396 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28691 ok28691)
