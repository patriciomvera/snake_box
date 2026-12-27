import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s28690 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060679782) (lf 155653) (lf 155653)) (node (lf 4228112407) (lf 1008922871475208276) (lf 4228112407) (lf 4228112407)) (node (lf 1777801) (lf 7969903243938975268876) (lf 1777801) (lf 1777801)) (lf 2007253)) (node (node (lf 1155211) (lf 774704906270769180) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 1130491476527284232) (lf 32438613270563) (lf 32438613270563)) (node (lf 12396644407632502292496) (lf 7453232293481722200100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293463)) (node (node (lf 10134659219) (lf 94566456524844) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1130517866014703642) (lf 3959857203) (lf 3959857203)) (lf 123709622509781) (lf 3490135)) (node (node (lf 18143619751945) (lf 100062269751350) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819316910) (lf 1130534361507938372) (lf 12819316910) (lf 12819316910)) (lf 6913024035) (lf 954857688062918700))) (node (node (node (lf 1204363) (lf 774702704831594520) (lf 1204363) (lf 1204363)) (node (lf 1008894837687255184) (lf 117655798054998) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053955576194228418) (lf 8781559987581718446100) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 2056379)) (node (node (lf 7526974222789667537028) (lf 85769423994908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 1130491476795719692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107586627) (lf 8191210143922015158310) (lf 6107586627) (lf 6107586627)) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 7896161325630509187124) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1130507971080994852) (lf 99517816152213) (lf 99517816152213)) (lf 15101304989) (lf 3285391)) (node (node (lf 119307817394325) (lf 918836585410691130) (lf 119307817394325) (lf 119307817394325)) (node (lf 13624729795) (lf 7231754255613330292744) (lf 13624729795) (lf 13624729795)) (lf 1126030764498763978) (lf 98965375615028))) (node (node (node (lf 4630683653) (lf 819738701776470040) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 7517028442) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121510062301325) (lf 8191210135125922136086) (lf 121510062301325) (lf 121510062301325)) (lf 3227907)) (node (node (lf 1695889) (lf 8633913990591875072044) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 1130500273425743892) (lf 96768634470540) (lf 96768634470540)) (node (lf 9002984002601856041108) (lf 8191264189316566958122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359035)) (node (node (lf 117110136283269) (lf 98964100382772) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 1130534359494672422) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025162959) (lf 3416479)) (node (node (lf 85232590957988797898440714) (lf 102262635266106) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 117111747289221) (lf 7453223270889304653832) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574827) (lf 100064887291958))) (node (node (node (lf 1237127) (lf 963853889852588056) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8053981284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 7969903251635556663322) (lf 7449862223) (lf 7449862223)) (lf 3195149)) (node (node (lf 5436088337) (lf 8634040091381441675308) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1103492969447112726) (lf 12819243183) (lf 12819243183)) (node (lf 8191327264458147414166) (lf 7674755366246876266558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342663)) (node (node (lf 819738705199775878) (lf 918834385582129206) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414162721943142426) (lf 1130517867491098672) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025179297) (lf 83572212580376)) (node (node (lf 121506572230805) (lf 112157702963276) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564253893) (lf 7231799293808627335180) (lf 14564253893) (lf 14564253893)) (lf 7584211025) (lf 1008923973335646294)))) (node (node (node (node (lf 286731) (lf 128652189565034) (lf 286731) (lf 286731)) (node (lf 2214830105) (lf 116555749556308) (lf 2214830105) (lf 2214830105)) (node (lf 50032947060803) (lf 7453160227091591118868) (lf 50032947060803) (lf 50032947060803)) (lf 8121147495)) (node (node (lf 1155085) (lf 7527091322972686172188) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1130500272620437512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078755344) (lf 7674701308757696561188) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3277083)) (node (node (lf 10403111059) (lf 1053936878321745964) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 1130494776672829472) (lf 3959840787) (lf 3959840787)) (lf 123709622509721) (lf 3162463)) (node (node (lf 5972893717) (lf 100063075139638) (lf 5972893717) (lf 5972893717)) (node (lf 516129) (lf 1130525565549002822) (lf 516129) (lf 516129)) (lf 6778560549) (lf 1053936880133685292))) (node (node (node (lf 1597587) (lf 774702706307989528) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 117655798153302) (lf 1335331) (lf 1335331)) (node (lf 1053955576127045770) (lf 7010483406417541988374) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2105565)) (node (node (lf 139271) (lf 85770363600924) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 1130500272888872972) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 7674755353052736733222) (lf 14430134467) (lf 14430134467)) (lf 3309863)) (node (node (lf 99516339626131) (lf 8265105214304626065460) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566636692) (lf 1130525563267301412) (lf 134152566636692) (lf 134152566636692)) (lf 1008927826794610844) (lf 3391859)) (node (node (lf 972865490711134344) (lf 918836587021303866) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235375299) (lf 5903624711100845686792) (lf 15235375299) (lf 15235375299)) (lf 925803) (lf 918834388870463542))) (node (node (node (lf 10000375941) (lf 837753099614896152) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 8053981274) (lf 12148056227) (lf 12148056227)) (node (lf 990904631520952460) (lf 7674755344256643710998) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293443)) (node (node (lf 1695879) (lf 8633995055385167888428) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1130514567077117972) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 7453376415266868084784) (lf 52232775721031) (lf 52232775721031)) (lf 3277119)) (node (node (lf 7822230220957683957892) (lf 1053941277307781172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 450585) (lf 1130512369530224682) (lf 450585) (lf 450585)) (lf 123160269340878) (lf 3441023)) (node (node (lf 837755303000948874) (lf 102263037935674) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 56630151012419) (lf 7453340364479616499720) (lf 56630151012419) (lf 56630151012419)) (lf 61030076833871) (lf 102263641915450))) (node (node (node (lf 9739988966106397196292) (lf 8634085116382599184408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 128651317035110) (lf 11879637157) (lf 11879637157)) (node (lf 16040730831) (lf 8191102054232423186464) (lf 16040730831) (lf 16040730831)) (lf 3211535)) (node (node (lf 11879456909) (lf 1053936877918961708) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1130525562327777302) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 7969930293024530235454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260747)) (node (node (lf 963870385950048390) (lf 918834387595395126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126002723126591642) (lf 1130511271360757822) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123709890961569) (lf 83572212662296)) (node (node (lf 121506572181645) (lf 1053954470105088076) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027382921) (lf 7453178237092054122508) (lf 14027382921) (lf 14027382921)) (lf 1666396739890462770) (lf 117656804851798)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060728944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 117654455795798) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 7453232284685629177876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800663)) (node (node (lf 81000833945388945089052676) (lf 8265060165114212745244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 1130514566271811592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 7674755351953225105444) (lf 123709085556881) (lf 123709085556881)) (lf 3440925)) (node (node (lf 46732801122323) (lf 94566456623148) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 1130512368859136032) (lf 12148170899) (lf 12148170899)) (lf 15101272217) (lf 3408225)) (node (node (lf 5972893705) (lf 100064014680118) (lf 5972893705) (lf 5972893705)) (node (lf 4765294659) (lf 1130525565817438282) (lf 4765294659) (lf 4765294659)) (lf 13208400242012120989734) (lf 819754097288069172))) (node (node (node (lf 872488965) (lf 810731502521712664) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 123152819290202) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7453223278585886048278) (lf 44535388921869) (lf 44535388921869)) (lf 1720444884563640414)) (node (node (lf 253963) (lf 6863008545114027376684) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 1130517865075179532) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 8191327237512327004198) (lf 46734814781461) (lf 46734814781461)) (lf 3244331)) (node (node (lf 99516339658901) (lf 98962758123572) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691307031) (lf 1130507971215212582) (lf 3691307031) (lf 3691307031)) (lf 69825498701915) (lf 3252619)) (node (node (lf 32437673631771) (lf 1008908577555562554) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042021443) (lf 7453160220494521352200) (lf 55531042021443) (lf 55531042021443)) (lf 925797) (lf 1008906381149601846))) (node (node (node (lf 13221666949) (lf 918817894384107544) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 123153758847072) (lf 12148056197) (lf 12148056197)) (node (lf 5436465223) (lf 7010510430214329516058) (lf 5436465223) (lf 5436465223)) (lf 3383707)) (node (node (lf 1140957193) (lf 8265096202707324796972) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1130488178931875862) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 8781560002974881234992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457347)) (node (node (lf 84022336846697872777953286) (lf 7896044233139708969014) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606745) (lf 1130522265135022122) (lf 8120606745) (lf 8120606745)) (lf 53332689952801) (lf 702645114081869848)) (node (node (lf 18143888236557) (lf 102263038017594) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 7453367386077380771848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 110621361578709332567638062) (lf 102263910498362))) (node (node (node (lf 1188963496839159814) (lf 83570400739352) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1368201) (lf 128650914431082) (lf 1368201) (lf 1368201)) (node (lf 14966972615) (lf 8781505950983259668512) (lf 14966972615) (lf 14966972615)) (lf 3326223)) (node (node (lf 11879587985) (lf 1008900881242652716) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1130494776270176282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603545) (lf 8781560015069509140550) (lf 48934106603545) (lf 48934106603545)) (lf 3244369)) (node (node (lf 1677910037) (lf 8265096208204882935862) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 1130517868430622782) (lf 8523341879) (lf 8523341879)) (lf 141302345375905) (lf 83572212875288)) (node (node (lf 990878240020267148) (lf 1053954471044661324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712325) (lf 7453250294686092181516) (lf 1712325) (lf 1712325)) (lf 2023635) (lf 9060728922)))) (node (node (node (node (lf 1597573) (lf 6715389545532692463640) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 1008923970986836054) (lf 123705863938201) (lf 123705863938201)) (node (lf 113813212455107) (lf 8781505944386189901844) (lf 113813212455107) (lf 113813212455107)) (lf 16577650871)) (node (node (lf 112710479093893) (lf 1008892085149630492) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 1130534357481406472) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 7305766428382346068006) (lf 5839167571) (lf 5839167571)) (lf 3277089)) (node (node (lf 46732801187861) (lf 819754095744565300) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1130525562998865952) (lf 1482805) (lf 1482805)) (lf 1558297154224275482) (lf 3391845)) (node (node (lf 88520954929289) (lf 100063612108854) (lf 88520954929289) (lf 88520954929289)) (node (lf 13356277955) (lf 1130534362313244752) (lf 13356277955) (lf 13356277955)) (lf 7181262891) (lf 1008905281637974068))) (node (node (node (lf 1409392645) (lf 7822239225953552613400) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 7517012058) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 7453277321781414592534) (lf 114912724082885) (lf 114912724082885)) (lf 3162371)) (node (node (lf 81605370723245044590002182) (lf 819749698637578284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 1130488178797658132) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 7453367404769078444074) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178801)) (node (node (lf 117110136316053) (lf 1008905280094470196) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322647) (lf 1130514568285077542) (lf 135802505322647) (lf 135802505322647)) (lf 69825364451407) (lf 3449251)) (node (node (lf 50031738740763) (lf 102262098313274) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 7010483398720960593928) (lf 117111747289283) (lf 117111747289283)) (lf 827437) (lf 1053942377691824182))) (node (node (node (lf 188423) (lf 954846691403137048) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 8053899364) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 7453277323980437848090) (lf 6375989323) (lf 6375989323)) (lf 3260681)) (node (node (lf 2214731785) (lf 954857687056285740) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1130496975025029142) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 7453376422963449479230) (lf 122609976631495) (lf 122609976631495)) (lf 3211591)) (node (node (lf 84023517546408279781031942) (lf 8633913996089433210934) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 1130511270421233712) (lf 32439015923739) (lf 32439015923739)) (lf 1585320401054597152) (lf 819738704393715736)) (node (node (lf 1279039888305635340) (lf 963882476483821644) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14430036163) (lf 7969903241739952013320) (lf 14430036163) (lf 14430036163)) (lf 16040935598) (lf 963886877550231636))) (node (node (node (lf 106507) (lf 83570937692184) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 1130480481410842632) (lf 1450121) (lf 1450121)) (node (lf 1712209) (lf 7969903254934091546656) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 1543675923) (lf 94564845912108) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 1130511268944838682) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526963769429) (lf 3424597)) (node (node (lf 48930482233367) (lf 954863185017077814) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705567) (lf 1130512371275055172) (lf 69823216705567) (lf 69823216705567)) (lf 9445746397715736690848) (lf 85771236081692)) (node (node (lf 4228128799) (lf 8265105231896812109908) (lf 4228128799) (lf 4228128799)) (node (lf 1613961) (lf 7969849200743446724620) (lf 1613961) (lf 1613961)) (lf 1859795) (lf 9060679780))))) (node (node (node (node (node (lf 286725) (lf 9060728934) (lf 286725) (lf 286725)) (node (lf 6375596055) (lf 1008922872280514644) (lf 6375596055) (lf 6375596055)) (node (lf 972891882010476680) (lf 8191264172823892541452) (lf 972891882010476680) (lf 972891882010476680)) (lf 2007221)) (node (node (lf 1269899) (lf 810733701544968220) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 1130493675550572552) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716465226540220432) (lf 7453250307880231714852) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162395)) (node (node (lf 10403094675) (lf 1053936877919060012) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 1130522264061280282) (lf 3557187619) (lf 3557187619)) (lf 14564384981) (lf 3391835)) (node (node (lf 2214797333) (lf 100062403969078) (lf 2214797333) (lf 2214797333)) (node (lf 12819284142) (lf 1130514570432561222) (lf 12819284142) (lf 12819284142)) (lf 15772442819) (lf 963864887317676076))) (node (node (node (lf 1335435) (lf 8264916047727113371672) (lf 1335435) (lf 1335435)) (node (lf 123156108116120) (lf 117656200708182) (lf 123156108116120) (lf 123156108116120)) (node (lf 927853687049044106) (lf 8191327227616722354196) (lf 927853687049044106) (lf 927853687049044106)) (lf 2105595)) (node (node (lf 7527046280383705464964) (lf 85770363519004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 1130493675819008012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430150867) (lf 8781505954281794551846) (lf 14430150867) (lf 14430150867)) (lf 3211559)) (node (node (lf 86321931657363) (lf 8265096207105371308084) (lf 86321931657363) (lf 86321931657363)) (node (lf 134152566751396) (lf 1130512369127571492) (lf 134152566751396) (lf 134152566751396)) (lf 14832804045) (lf 3309935)) (node (node (lf 119307817394313) (lf 8633995063081749282874) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161600707) (lf 7453115184498247565320) (lf 14161600707) (lf 14161600707)) (lf 1126030764498763946) (lf 98965107228724))) (node (node (node (lf 4630814725) (lf 819738702581776408) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8456552538) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 990906280989769924) (lf 8781505945485701529622) (lf 990906280989769924) (lf 990906280989769924)) (lf 3252619)) (node (node (lf 1433739) (lf 837764096207568940) (lf 1433739) (lf 1433739)) (node (lf 95119165653132) (lf 1130507970007253012) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002017000365523092) (lf 8781559999676346351658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391803)) (node (node (lf 6641530511650192507012) (lf 98964503035956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220062870) (lf 1130500274902138922) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123160269340878) (lf 3359103)) (node (node (lf 85232590957989897410068490) (lf 102263037919290) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954875284410613892) (lf 7453232278088559411208) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826572574823) (lf 102263641817146))) (node (node (node (lf 1368199) (lf 963853890657894424) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 8456700004) (lf 12282290339) (lf 12282290339)) (node (lf 14027448523) (lf 8191264180520473935898) (lf 14027448523) (lf 14027448523)) (lf 3244301)) (node (node (lf 5436219409) (lf 963864886311043116) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1130514567211335702) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571222) (lf 7969903271426765963326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162443)) (node (node (lf 963853893275631750) (lf 918834386387435574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 1130522265537675312) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 141302345490641) (lf 1008889888475185176)) (node (node (lf 88521223348365) (lf 112158239834188) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630405) (lf 7453160222693544607756) (lf 1630405) (lf 1630405)) (lf 7584210993) (lf 1008923970718318603)))) (node (node (node (node (lf 286739) (lf 128652189614186) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 116556286427220) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 7453178241490100633620) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479)) (node (node (lf 24740152582149) (lf 819740902544556060) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884478223274941366282) (lf 1130507969201946632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 7969849213937586257956) (lf 15101206735) (lf 15101206735)) (lf 3293467)) (node (node (lf 12013723795) (lf 1053936878858616876) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1130496975696117792) (lf 12282405043) (lf 12282405043)) (lf 14564384921) (lf 3211615)) (node (node (lf 2214797321) (lf 100063612010550) (lf 2214797321) (lf 2214797321)) (node (lf 4228259873) (lf 1130534361642156102) (lf 4228259873) (lf 4228259873)) (lf 1603336999258325028) (lf 94567329103916))) (node (node (node (lf 1597603) (lf 774702706844860440) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 117656200806486) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 7453205264187376533526) (lf 1679437) (lf 1679437)) (lf 2007261)) (node (node (lf 253969) (lf 810742497637990444) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 1130507969470382092) (lf 3288703019) (lf 3288703019)) (node (lf 14430134419) (lf 7969903258232626429990) (lf 14430134419) (lf 14430134419)) (lf 3326247)) (node (node (lf 117108525670547) (lf 963869283015376948) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1130534359360454692) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3424627)) (node (node (lf 972865490711117960) (lf 954865384040333370) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8338874188302428700867) (lf 7453151213295266594824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 876645) (lf 954863185621057590))) (node (node (node (lf 11074117765) (lf 837753101628162072) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 8456634458) (lf 99517413499043) (lf 99517413499043)) (node (lf 990906280989720716) (lf 8781559988681230073878) (lf 990906280989720716) (lf 990906280989720716)) (lf 3318163)) (node (node (lf 1695919) (lf 918828889500385324) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 1130517865612050452) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 7674755358550294872112) (lf 48934106488855) (lf 48934106488855)) (lf 3309887)) (node (node (lf 7822230220957885309060) (lf 98964100481076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 991287) (lf 1103492970789290026) (lf 991287) (lf 991287)) (lf 14967029966) (lf 3506559)) (node (node (lf 102264984453258) (lf 1053944574903140410) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630687883331) (lf 7969849198544423469064) (lf 56630687883331) (lf 56630687883331)) (lf 69826438324303) (lf 1053944574500093959))) (node (node (node (lf 9739988966106397196292) (lf 1008889887468552216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 8053981286) (lf 11208532105) (lf 11208532105)) (node (lf 13893198023) (lf 7453250305681208459296) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 14026940557) (lf 94565516918828) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1130534358420930582) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 8781587032269226901566) (lf 1777753) (lf 1777753)) (lf 3293515)) (node (node (lf 1253401) (lf 918834387998048310) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1130512370872401982) (lf 1564735) (lf 1564735)) (lf 123709890896033) (lf 83572212760600)) (node (node (lf 720662262378037388) (lf 112157703045196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777863) (lf 7453205258689818394636) (lf 1777863) (lf 1777863)) (lf 2056437) (lf 128652189450330)))) (node (node (node (node (lf 1106053) (lf 9060728952) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 117654590013526) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 7453250299084138692628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523800631)) (node (node (lf 81000834017446539126980612) (lf 918820092736274460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 1130517864806744072) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206673) (lf 7969903257133114802212) (lf 15101206673) (lf 15101206673)) (lf 3178785)) (node (node (lf 29139004497941) (lf 94566456688684) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 1130514567882424352) (lf 12550856883) (lf 12550856883)) (lf 1008925627905638552) (lf 3440993)) (node (node (lf 88520954929301) (lf 1053942375879884854) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033730115) (lf 1130534361910591562) (lf 5033730115) (lf 5033730115)) (lf 1925227) (lf 819754097556504628))) (node (node (node (lf 1409359877) (lf 810731503327019032) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 123153758814298) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7453232285785140805654) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563640382)) (node (node (lf 253959) (lf 819749696892747820) (lf 253959) (lf 253959)) (node (lf 3288703013) (lf 1130525561656688652) (lf 3288703013) (lf 3288703013)) (node (lf 48933972254741) (lf 7453277332776530870314) (lf 48933972254741) (lf 48933972254741)) (lf 3260715)) (node (node (lf 117108525703317) (lf 98963563429940) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 1130511269750145062) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701911) (lf 3375481)) (node (node (lf 50029725442067) (lf 102261293006906) (lf 50029725442067) (lf 50029725442067)) (node (lf 11953940561512599404548) (lf 7969669054559328321544) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 925773) (lf 1008906381418037302))) (node (node (node (lf 13221798021) (lf 7896161310237346398232) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 1053965465624068192) (lf 99517413499013) (lf 99517413499013)) (node (lf 6376005711) (lf 7453232287984164061210) (lf 6376005711) (lf 6376005711)) (lf 3178761)) (node (node (lf 2214731789) (lf 954857685714108460) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1130491477466808342) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 7453367415764194721854) (lf 122610110881991) (lf 122610110881991)) (lf 3178821)) (node (node (lf 84023517438318590189256710) (lf 837769592289312822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991257) (lf 1130525563669954602) (lf 991257) (lf 991257)) (lf 53332287299617) (lf 774702707851493400)) (node (node (lf 15944730714125) (lf 102263038083130) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511622) (lf 7674728314962298044424) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 110621361578709332299202606) (lf 102263642112058))) (node (node (node (lf 1122437) (lf 1053925883205468184) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 128651317084266) (lf 11879620745) (lf 11879620745)) (node (lf 16040714439) (lf 7453367399271520305184) (lf 16040714439) (lf 16040714439)) (lf 3178773)) (node (node (lf 14027071633) (lf 1008900882047959084) (lf 14027071633) (lf 14027071633)) (node (lf 3288702993) (lf 1130496975293464602) (lf 3288702993) (lf 3288702993)) (node (lf 66526963769431) (lf 8191327255104513048646) (lf 66526963769431) (lf 66526963769431)) (lf 3342673)) (node (node (lf 48929945346069) (lf 954863183272247350) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341871) (lf 1130522266477199422) (lf 8523341871) (lf 8523341871)) (lf 9445746397716005191888) (lf 954848891969896476)) (node (node (lf 990879889489035404) (lf 112158240014412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14027366537) (lf 7453277316283856453644) (lf 14027366537) (lf 14027366537)) (lf 2023603) (lf 9329164378)))) (node (node (node (node (lf 1204359) (lf 6862963498122637312024) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 1008923971792142422) (lf 123705863938193) (lf 123705863938193)) (node (lf 129206509478091) (lf 7453376399873705295892) (lf 129206509478091) (lf 129206509478091)) (lf 16577642678)) (node (node (lf 112711552835717) (lf 85769423978524) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 1130484879725854732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 7453340380972290916390) (lf 6107603027) (lf 6107603027)) (lf 3178789)) (node (node (lf 46732801122309) (lf 8633913994989921583156) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187605) (lf 1130534359092019232) (lf 3557187605) (lf 3557187605)) (lf 1558295504352788506) (lf 3424615)) (node (node (lf 119307817394327) (lf 100064014762038) (lf 119307817394327) (lf 119307817394327)) (node (lf 13624713411) (lf 1130525566756962392) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 98965107015732))) (node (node (node (lf 2483134469) (lf 7896026202248525037592) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 8053882970) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 7305766419586253045782) (lf 114912724082829) (lf 114912724082829)) (lf 3187075)) (node (node (lf 1187979) (lf 7527109346167288709164) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 1130491477332590612) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 7453376411968333201450) (lf 121510599237781) (lf 121510599237781)) (lf 3211569)) (node (node (lf 99516339626117) (lf 98962892423220) (lf 99516339626117) (lf 99516339626117)) (node (lf 855784546461073558) (lf 1130517866820010022) (lf 855784546461073558) (lf 855784546461073558)) (lf 105784551419033653416149022) (lf 3506553)) (node (node (lf 85231410240267290920763402) (lf 102263037837370) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295867589) (lf 7453205256490795139080) (lf 14295867589) (lf 14295867589)) (lf 630829) (lf 100064618741814))) (node (node (node (lf 319495) (lf 954846691940007960) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 128650377511012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 7453340374375221149722) (lf 7449731147) (lf 7449731147)) (lf 3293449)) (node (node (lf 3288473609) (lf 954857687458938924) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1130500273559961622) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631447) (lf 7674737351848366751806) (lf 122609976631447) (lf 122609976631447)) (lf 3227975)) (node (node (lf 100615582834835) (lf 837769594302578742) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629418) (lf 1130512369932877872) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025212113) (lf 837753102903230488)) (node (node (lf 88521223397525) (lf 963882477154910284) (lf 88521223397525) (lf 88521223397525)) (node (lf 14430101703) (lf 8191264170624869285896) (lf 14430101703) (lf 14430101703)) (lf 131407344681134) (lf 1008922873824018516))) (node (node (node (lf 221195) (lf 83571340410904) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 1130484879457419272) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750412365) (lf 8191264183819008819232) (lf 53331750412365) (lf 53331750412365)) (lf 3211543)) (node (node (lf 1812111379) (lf 1053936877919043628) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1130512368456482842) (lf 11879702701) (lf 11879702701)) (lf 53332287332377) (lf 3490133)) (node (node (lf 1677910025) (lf 963870381855916086) (lf 1677910025) (lf 1677910025)) (node (lf 96114251522628260181950494) (lf 1130514570298343492) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9445746396616225063072) (lf 85770967695388)) (node (node (lf 2080595991) (lf 963886875201421396) (lf 2080595991) (lf 2080595991)) (node (lf 1777873) (lf 8191210129628363997196) (lf 1777873) (lf 1777873)) (lf 1859763) (lf 8053882891))))) (node (node (node (node (node (lf 548869) (lf 8456552459) (lf 548869) (lf 548869)) (node (lf 6375858207) (lf 1008922872817385556) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8781559983183671934988) (lf 1663051) (lf 1663051)) (lf 2023543)) (node (node (lf 1400971) (lf 810733702350274588) (lf 1400971) (lf 1400971)) (node (lf 58827831894059) (lf 1130494775062216712) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901350691461298487312) (lf 7453277329477995986980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195163)) (node (node (lf 12013707411) (lf 94565517017132) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1130525562596212762) (lf 3959873587) (lf 3959873587)) (lf 119311441764505) (lf 3440987)) (node (node (lf 1677893641) (lf 100064014581814) (lf 1677893641) (lf 1677893641)) (node (lf 105015844192430) (lf 1130517868967493702) (lf 105015844192430) (lf 105015844192430)) (lf 15772442787) (lf 94564040146951))) (node (node (node (lf 1597579) (lf 774702705502683160) (lf 1597579) (lf 1597579)) (node (lf 123156108116112) (lf 117656200724566) (lf 123156108116112) (lf 123156108116112)) (node (lf 1053955576194228362) (lf 7010456384819777716246) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 2056413)) (node (node (lf 7527046286980976582794) (lf 1053928083168247836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 1130494775330652172) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 7453367402570055188518) (lf 14295916739) (lf 14295916739)) (lf 3227943)) (node (node (lf 99516071190675) (lf 954862083760619572) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566751380) (lf 1130514568150859812) (lf 134152566751380) (lf 134152566751380)) (lf 14832803997) (lf 3482023)) (node (node (lf 720660063086346376) (lf 918836586081779770) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235342531) (lf 7674476113383164837896) (lf 15235342531) (lf 15235342531)) (lf 1126030764498567338) (lf 837769590141796359))) (node (node (node (lf 9463472261) (lf 819738703118647320) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 128650377511002) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 936861435992506508) (lf 7453367393773962166294) (lf 936861435992506508) (lf 936861435992506508)) (lf 3260675)) (node (node (lf 1695883) (lf 837764097147093036) (lf 1695883) (lf 1695883)) (node (lf 96768634421388) (lf 1130512368053829652) (lf 96768634421388) (lf 96768634421388)) (node (lf 9003002018649834291348) (lf 7453340386469849055280) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3506491)) (node (node (lf 7822122132367603810436) (lf 98963563528244) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 1130507971483648042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15034212566) (lf 3383707)) (node (node (lf 85772310036618) (lf 1053944574500454458) (lf 85772310036618) (lf 85772310036618)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (lf 69826572574767) (lf 102263910252602))) (node (node (node (lf 1630343) (lf 963853891194765336) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 128650377511014) (lf 12282355879) (lf 12282355879)) (node (lf 14027448519) (lf 7453223284083444187168) (lf 14027448519) (lf 14027448519)) (lf 3293453)) (node (node (lf 9731940489) (lf 963864886713696300) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1130517865746268182) (lf 11745452199) (lf 11745452199)) (node (lf 9076770979996205891734) (lf 8191264200311683235902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195211)) (node (node (lf 7896026202252887867526) (lf 8633995060882726027318) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078618) (lf 1130525564072607792) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123710025113761) (lf 1008889888743620632)) (node (node (lf 121506840682645) (lf 112158642487372) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277897) (lf 7674521151578461880332) (lf 13356277897) (lf 13356277897)) (lf 62129856716849) (lf 117656804687958)))) (node (node (node (node (lf 548883) (lf 9060679792) (lf 548883) (lf 548883)) (node (lf 6509830173) (lf 116556286525524) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 7453205263087864905748) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447)) (node (node (lf 42334217805837) (lf 7527109337371195686940) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 1130512367248523272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206733) (lf 8781505953182282924068) (lf 15101206733) (lf 15101206733)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 1053936879261270060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1130500274231050272) (lf 12550840499) (lf 12550840499)) (lf 15101272277) (lf 3277151)) (node (node (lf 48930482233353) (lf 100064014663734) (lf 48930482233353) (lf 48930482233353)) (node (lf 401441) (lf 1130517869235929162) (lf 401441) (lf 401441)) (lf 56631493189671) (lf 94567060717612))) (node (node (node (lf 7158066364012550996100) (lf 774702707247513624) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 123152013983834) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 7969714098252183502870) (lf 44535388921925) (lf 44535388921925)) (lf 140754267570396)) (node (node (lf 385041) (lf 8633886968994110799916) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 1130512367516958732) (lf 24741897609229) (lf 24741897609229)) (node (lf 963886882651390098) (lf 8191264187117543702566) (lf 963886882651390098) (lf 963886882651390098)) (lf 3162411)) (node (node (lf 117110136283283) (lf 963869283149594676) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 1130496976098770982) (lf 4228309031) (lf 4228309031)) (lf 53332690034775) (lf 3473779)) (node (node (lf 1269787) (lf 963872580879171642) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 5903633718300100444168) (lf 1613893) (lf 1613893)) (lf 876621) (lf 954863185889493046))) (node (node (node (lf 13221601413) (lf 837753102030815256) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 123152819322976) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 7453205266386399789082) (lf 1695823) (lf 1695823)) (lf 3350935)) (node (node (lf 927837190414745734) (lf 918828890037256236) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228259887) (lf 1130525562193559572) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 7969903263730184568880) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 1237015) (lf 7527109351664846848054) (lf 1237015) (lf 1237015)) (node (lf 434201) (lf 1130514568553513002) (lf 434201) (lf 434201)) (lf 1843297) (lf 3539327)) (node (node (lf 1286173) (lf 1053944575842664506) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 8191210127429340741640) (lf 56630687948871) (lf 56630687948871)) (lf 69826438291535) (lf 1053944576446644282))) (node (node (node (lf 1188959098322862084) (lf 83570400722968) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368229) (lf 8456634470) (lf 1368229) (lf 1368229)) (node (lf 14966972619) (lf 7453277327278972731424) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 10805715081) (lf 94566053789740) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 1130491477735243802) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 8781623061066245931070) (lf 53332287348821) (lf 53332287348821)) (lf 3178833)) (node (node (lf 18143619768341) (lf 7896161326730020814902) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341815) (lf 1103492972131467326) (lf 4228341815) (lf 4228341815)) (lf 123709622460577) (lf 83571944390680)) (node (node (lf 990879889489084564) (lf 112158239916108) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14564253833) (lf 7453223273088327909388) (lf 14564253833) (lf 14564253833)) (lf 2056439) (lf 9329049690)))) (node (node (node (node (lf 1204357) (lf 6346382606463792283672) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 117655261102166) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385855918090) (lf 7453277320681902964756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986798679)) (node (node (lf 81000834017453136398098442) (lf 918820093944234012) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 1130522262853320712) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322190992) (lf 7453250308979743342630) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211553)) (node (node (lf 46731190542357) (lf 819754094939258932) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 1130517866417356832) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 3490145)) (node (node (lf 84122774184073) (lf 1053942376416755766) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 1130522267685158992) (lf 5033746499) (lf 5033746499)) (lf 7449960523) (lf 918833289090400308))) (node (node (node (lf 2483101701) (lf 810731503863889944) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 6845923418) (lf 12013838499) (lf 12013838499)) (node (lf 5436448837) (lf 7969741119849947774998) (lf 5436448837) (lf 5436448837)) (lf 1720444884563509310)) (node (node (lf 385055) (lf 8633895976193365557292) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 1130534357749841932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 7453340383171314171946) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3309867)) (node (node (lf 99516071190661) (lf 1008905279289163828) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841239) (lf 1130512369261789222) (lf 105015642841239) (lf 105015642841239)) (lf 52232909938767) (lf 3408249)) (node (node (lf 50031738724379) (lf 102261427224634) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758931139) (lf 8191029983444245594120) (lf 13758931139) (lf 13758931139)) (lf 925741) (lf 100064618643510))) (node (node (node (lf 1105927) (lf 8265096191712208519192) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 123153356292192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449747535) (lf 7010528444612839030810) (lf 7449747535) (lf 7449747535)) (lf 3211529)) (node (node (lf 3288473613) (lf 8634031084182186917932) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 1130493676490096662) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 7969876249829001691198) (lf 122610110881943) (lf 122610110881943)) (lf 3227973)) (node (node (lf 84023517546404981246148614) (lf 837769592960401462) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1130534359763107882) (lf 1531963) (lf 1531963)) (lf 1585320401457315920) (lf 810731504870522904)) (node (node (lf 18143888187405) (lf 954875277900152908) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 7453376393276635529224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110621361574202983892762670) (lf 102263910547514))) (node (node (node (lf 10268844169) (lf 1053925883742339096) (lf 10268844169) (lf 10268844169)) (node (lf 1450149) (lf 128651317149802) (lf 1450149) (lf 1450149)) (node (lf 16040845519) (lf 7453376406470775062560) (lf 16040845519) (lf 16040845519)) (lf 3195157)) (node (node (lf 14027202705) (lf 1008900882584829996) (lf 14027202705) (lf 14027202705)) (node (lf 7583703085) (lf 1130500273828397082) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348761) (lf 7969930299621600002122) (lf 53332287348761) (lf 53332287348761)) (lf 3375445)) (node (node (lf 18143619768329) (lf 954863183406465078) (lf 18143619768329) (lf 18143619768329)) (node (lf 8523341855) (lf 1130525565012131902) (lf 8523341855) (lf 8523341855)) (lf 8302034753247350751392) (lf 963856091224653852)) (node (node (lf 2214846491) (lf 112158642667596) (lf 2214846491) (lf 2214846491)) (node (lf 1777861) (lf 7674638245168773726220) (lf 1777861) (lf 1777861)) (lf 2056403) (lf 123154362990688)))) (node (node (node (node (lf 1335431) (lf 7822194189957278826520) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 1008923972329013334) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206375243971) (lf 7674755343157132083220) (lf 129206375243971) (lf 129206375243971)) (lf 206716307161176)) (node (node (lf 112711552966797) (lf 85769960849436) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 1130485979237498892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933443) (lf 7674701309857208188966) (lf 5704933443) (lf 5704933443)) (lf 3195173)) (node (node (lf 83417800140907063963435012) (lf 918833286741590068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 1130494776941264932) (lf 3557072917) (lf 3557072917)) (lf 15101305045) (lf 3162479)) (node (node (lf 119307280507017) (lf 100064014827574) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161584323) (lf 1130534362850115672) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 98965375451188))) (node (node (node (lf 4630618117) (lf 819738701105381400) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 8456536154) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 7453340372176197894166) (lf 112713566560397) (lf 112713566560397)) (lf 3195139)) (node (node (lf 1187975) (lf 837764094731173932) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 1130494775867523092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 7674755355251759988778) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309873)) (node (node (lf 117108525670533) (lf 1053941275965554740) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161190) (lf 1130522264866586662) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 105785658228184424664121374) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 1008908579568877626) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931077) (lf 7969714090555602108424) (lf 13758931077) (lf 13758931077)) (lf 1957999) (lf 100064618807350))) (node (node (node (lf 581639) (lf 954846692342661144) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 128650914381924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 8781505947684724785178) (lf 6375989319) (lf 6375989319)) (lf 3326217)) (node (node (lf 5435957257) (lf 963864884297777196) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1130507970141470742) (lf 11879702699) (lf 11879702699)) (node (lf 122609976533143) (lf 7969885257028256448574) (lf 122609976533143) (lf 122609976533143)) (lf 3260743)) (node (node (lf 118209782161559) (lf 837769594705231926) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814629402) (lf 1103492971191943216) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123710025179345) (lf 954846692946640920)) (node (node (lf 88521223397517) (lf 963882478899740748) (lf 88521223397517) (lf 88521223397517)) (node (lf 963883583311200390) (lf 8781559980984648679432) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040706222) (lf 116557293060180))) (node (node (node (lf 352267) (lf 774704904525938716) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1130485978969063432) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 8781559994178788212768) (lf 62127843434573) (lf 62127843434573)) (lf 3227927)) (node (node (lf 1812127763) (lf 94565517000748) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1103492969715548186) (lf 11879686289) (lf 11879686289)) (lf 66526426865689) (lf 3408215)) (node (node (lf 48929945346057) (lf 963870383869182006) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015844192430) (lf 1130517868833275972) (lf 105015844192430) (lf 105015844192430)) (lf 6913040483) (lf 819749699509993516)) (node (node (lf 4228112411) (lf 963886876006727764) (lf 4228112411) (lf 4228112411)) (node (lf 14564335753) (lf 7453376395475658784780) (lf 14564335753) (lf 14564335753)) (lf 1728691) (lf 9329115236))))) (node (node (node (node (node (lf 548871) (lf 128650377510919) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 1053958868151599188) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 5903633724897170210836) (lf 50033081294923) (lf 50033081294923)) (lf 8523817079)) (node (node (lf 1663115) (lf 6863008536317934354460) (lf 1663115) (lf 1663115)) (node (lf 58827831861283) (lf 1130496974085505032) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396716473473078771728) (lf 7453340379872779288612) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3244315)) (node (node (lf 14161191059) (lf 94566456541228) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 1130534358689366042) (lf 3959840803) (lf 3959840803)) (lf 15101272279) (lf 3490139)) (node (node (lf 48929945329673) (lf 1053942375477182518) (lf 48929945329673) (lf 48929945329673)) (node (lf 516145) (lf 1130522267014070342) (lf 516145) (lf 516145)) (lf 128658095751330) (lf 94567328940076))) (node (node (node (lf 1335443) (lf 8633850929201975492632) (lf 1335443) (lf 1335443)) (node (lf 123156108083344) (lf 1053959968065929302) (lf 123156108083344) (lf 123156108083344)) (node (lf 1053954476615417994) (lf 7453178242589612261398) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2105589)) (node (node (lf 139275) (lf 85769960947740) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 1130496974353940492) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 7453376409769309945894) (lf 14295916691) (lf 14295916691)) (lf 3260711)) (node (node (lf 117108257235091) (lf 954862084565925940) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 1130517866685792292) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14832738461) (lf 3359091)) (node (node (lf 972861642219094152) (lf 918836586618650682) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 5534689829625983565832) (lf 14161633475) (lf 14161633475)) (lf 1126029114627145898) (lf 837769595577647158))) (node (node (node (lf 10000343173) (lf 819738703521300504) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 128651317035098) (lf 11611185315) (lf 11611185315)) (node (lf 990906280989769868) (lf 7674728322658879438870) (lf 990906280989769868) (lf 990906280989769868)) (lf 3285391)) (node (node (lf 1433735) (lf 918828888695078956) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1103492969312894996) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 7453367408067613327408) (lf 1761367) (lf 1761367)) (lf 3522875)) (node (node (lf 7822230218758660702340) (lf 1053941276905127988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 450613) (lf 1130511270018580522) (lf 450613) (lf 450613)) (lf 15034212558) (lf 3408255)) (node (node (lf 102265051635850) (lf 102262098411578) (lf 102265051635850) (lf 102265051635850)) (node (lf 47834057990211) (lf 7453277314084833198088) (lf 47834057990211) (lf 47834057990211)) (lf 69826438324327) (lf 1008908580441292858))) (node (node (node (lf 1122313) (lf 1008889886126374936) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 128650914381926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 7453232291282698944544) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 10805715085) (lf 94564711612460) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1130522263792844822) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061472918) (lf 8781560010671462629438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244363)) (node (node (lf 963870386017198214) (lf 918834387058524214) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1126004372998013082) (lf 1130534360165761072) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 141302345490593) (lf 83571944226840)) (node (node (lf 121506840682637) (lf 1008918474770874444) (lf 121506840682637) (lf 121506840682637)) (node (lf 1712327) (lf 7010456379322219577356) (lf 1712327) (lf 1712327)) (lf 679987) (lf 117654589980683)))) (node (node (node (node (lf 548899) (lf 9329115248) (lf 548899) (lf 548899)) (node (lf 53328528744465) (lf 116556689178708) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829979607107) (lf 7453223277486374420500) (lf 58829979607107) (lf 58829979607107)) (lf 8523800679)) (node (node (lf 80999653353768227677749252) (lf 837755298638151708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 1103492968507588616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027432081) (lf 7453367401470543560740) (lf 14027432081) (lf 14027432081)) (lf 3391773)) (node (node (lf 1220629) (lf 94566053969964) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1130507970812559392) (lf 12148170915) (lf 12148170915)) (lf 14564368537) (lf 3318163)) (node (node (lf 5972959257) (lf 1053942375477198902) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 1130522267282505802) (lf 1597507) (lf 1597507)) (lf 61029808136231) (lf 94567329153068))) (node (node (node (lf 1089541) (lf 7822230218754297856024) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 123152148201562) (lf 2886000675) (lf 2886000675)) (node (lf 5436448843) (lf 8191075027137100775446) (lf 5436448843) (lf 5436448843)) (lf 69826438225983)) (node (node (lf 647185) (lf 810742498443296812) (lf 647185) (lf 647185)) (node (lf 3020251149) (lf 1130514566540247052) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 8781559997477323096102) (lf 1744981) (lf 1744981)) (lf 3195179)) (node (node (lf 86321931657349) (lf 963869283820683316) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309015) (lf 1130500274633703462) (lf 4228309015) (lf 4228309015)) (lf 53332690034767) (lf 3506547)) (node (node (lf 17044376608787) (lf 963872583295090746) (lf 17044376608787) (lf 17044376608787)) (node (lf 46734412128323) (lf 7010438362724686807048) (lf 46734412128323) (lf 46734412128323)) (lf 876589) (lf 100064886997046))) (node (node (node (lf 11074183301) (lf 918817893578801176) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 123153356193888) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 7453223280784909303834) (lf 5436465227) (lf 5436465227)) (lf 3449251)) (node (node (lf 1187857) (lf 7896161321232462676012) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1130534358286712852) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 8191264192615101841456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567)) (node (node (lf 47832447000599) (lf 7822257256844736544822) (lf 47832447000599) (lf 47832447000599)) (node (lf 991285) (lf 1130517867088445482) (lf 991285) (lf 991285)) (lf 53332690018385) (lf 9060679691)) (node (node (lf 18143888236565) (lf 102262635364410) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512300269574) (lf 8781505937789120135176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 110620845065368920025317422) (lf 1053944576715079738))) (node (node (node (lf 1188963496369373188) (lf 83570937593880) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450151) (lf 8456700006) (lf 1450151) (lf 1450151)) (node (lf 16040714443) (lf 7453340377673756033056) (lf 16040714443) (lf 16040714443)) (lf 3293455)) (node (node (lf 11879456905) (lf 94566456442924) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1130493676758532122) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 8781650082664010203198) (lf 66526426882133) (lf 66526426882133)) (lf 3211601)) (node (node (lf 13745439023113) (lf 954863182601158710) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 1130514569895690302) (lf 8523341883) (lf 8523341883)) (lf 141302345441441) (lf 83572212826136)) (node (node (lf 990879889489084556) (lf 112158642585676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630345) (lf 7453232280287582666764) (lf 1630345) (lf 1630345)) (lf 2023651) (lf 9329115226)))) (node (node (node (node (lf 1335429) (lf 702645111464624152) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 117656200626262) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385788735498) (lf 7453340371076686266388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986798647)) (node (node (lf 112711552868493) (lf 85770363420700) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 1130525561388253192) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 7453277330577507614758) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 46732801155093) (lf 8633895980591412068404) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1130522264463933472) (lf 12282388627) (lf 12282388627)) (lf 1558297154224275530) (lf 3514795)) (node (node (lf 119307280507029) (lf 1053942376819408950) (lf 119307280507029) (lf 119307280507029)) (node (lf 97322144410151951708749891) (lf 1130525566220091472) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 7449960491) (lf 963869285364187188))) (node (node (node (lf 4630585349) (lf 6863008534118911098904) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 128649974808666) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 7453250300183650320406) (lf 44535388872717) (lf 44535388872717)) (lf 2105568)) (node (node (lf 647199) (lf 819749697698054188) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 1130485979774369812) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 8781505956480817807402) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326251)) (node (node (lf 117108257235077) (lf 8634085131775761973300) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 1103492970520854566) (lf 105015642742935) (lf 105015642742935)) (lf 69825364451415) (lf 3424633)) (node (node (lf 32437673615379) (lf 1053944574500356154) (lf 32437673615379) (lf 32437673615379)) (node (lf 14295802051) (lf 7453178234893030866952) (lf 14295802051) (lf 14295802051)) (lf 827469) (lf 100064887078966))) (node (node (node (lf 73735) (lf 954846690597830680) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 123153758945376) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 7453250302382673575962) (lf 5302214727) (lf 5302214727)) (lf 3227913)) (node (node (lf 5435957261) (lf 954857686519414828) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1130494776001740822) (lf 4228243495) (lf 4228243495)) (node (lf 119311441649815) (lf 8781532989073698357310) (lf 119311441649815) (lf 119311441649815)) (lf 3162439)) (node (node (lf 84023517546408279848181766) (lf 837769593094619190) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1130507971886301232) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457315872) (lf 819738704125280280)) (node (node (lf 1279039888305635348) (lf 954875279242330188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13893165251) (lf 7674755336560062316552) (lf 13893165251) (lf 13893165251)) (lf 16040935630) (lf 112159514984524))) (node (node (node (lf 1253513) (lf 1053925884144992280) (lf 1253513) (lf 1253513)) (node (lf 1351817) (lf 8456700016) (lf 1351817) (lf 1351817)) (node (lf 8781650092566125297862) (lf 7674755349754201849888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227925)) (node (node (lf 1204243) (lf 1008900882987483180) (lf 1204243) (lf 1204243)) (node (lf 7583703057) (lf 1130507970409906202) (lf 7583703057) (lf 7583703057)) (lf 66526426882073) (lf 3391829)) (node (node (lf 2214797335) (lf 954863184614424630) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 1130534361105285182) (lf 69823216705591) (lf 69823216705591)) (lf 9445746397716005126304) (lf 85770967646236)) (node (node (lf 2214846487) (lf 112158642733132) (lf 2214846487) (lf 2214846487)) (node (lf 14564237449) (lf 7453340366678639755276) (lf 14564237449) (lf 14564237449)) (lf 2056371) (lf 8053882887)))) (node (node (node (node (lf 1597575) (lf 7895981166252251250712) (lf 1597575) (lf 1597575)) (node (lf 88521156264080) (lf 117655261184086) (lf 88521156264080) (lf 88521156264080)) (node (lf 129206509461699) (lf 7969903248337021779988) (lf 129206509461699) (lf 129206509461699)) (lf 2056427)) (node (node (lf 6346382602072256233604) (lf 1053928081826037788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 1130488178260787212) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107619411) (lf 7969849215037097885734) (lf 6107619411) (lf 6107619411)) (lf 3227941)) (node (node (lf 83418980732527781374738436) (lf 918833287546896436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 1130500274499485732) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101305037) (lf 3244399)) (node (node (lf 88520954912905) (lf 918836584605384762) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 1130534363252768862) (lf 15235326147) (lf 15235326147)) (lf 129207851638955) (lf 98965107179572))) (node (node (node (lf 2483200005) (lf 8264961083723387158552) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 128649974825050) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 7969849206241004863510) (lf 114912724033677) (lf 114912724033677)) (lf 3219847)) (node (node (lf 1433745) (lf 837764095402262572) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 1130496974890811412) (lf 96768634470564) (lf 96768634470564)) (node (lf 9003002018649834406036) (lf 7969903260431649685546) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391797)) (node (node (lf 117110136348821) (lf 98963563511860) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161174) (lf 1130525563401519142) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 105785658223678075989245982) (lf 3219847)) (node (node (lf 85232590957989897477251082) (lf 102262098395194) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295801989) (lf 8191075019440519381000) (lf 14295801989) (lf 14295801989)) (lf 62129856929895) (lf 100064887242806))) (node (node (node (lf 1122439) (lf 8265105198911463276568) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 128651317035108) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731143) (lf 7674755346455666966554) (lf 7449731143) (lf 7449731143)) (lf 3178765)) (node (node (lf 3288604689) (lf 963864884968865836) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1130512368188047382) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571270) (lf 8781541996272953114686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293511)) (node (node (lf 118209782145171) (lf 7896125297933001785398) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 1130514568956166192) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 141302345490649) (lf 963853892201398296)) (node (node (lf 86322065875085) (lf 112157031874636) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382981) (lf 7453151215494289850380) (lf 14027382981) (lf 14027382981)) (lf 131407344681134) (lf 116557293224020))) (node (node (node (lf 614411) (lf 774704905331245084) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 1130488177992351752) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192781) (lf 8191327234213792120864) (lf 62128917192781) (lf 62128917192781)) (lf 3277079)) (node (node (lf 5570224147) (lf 94566053871660) (lf 5570224147) (lf 5570224147)) (node (lf 97318457409680) (lf 1130514567479771162) (lf 97318457409680) (lf 97318457409680)) (lf 66526963769369) (lf 3424599)) (node (node (lf 5972893719) (lf 963870384271835190) (lf 5972893719) (lf 5972893719)) (node (lf 12819316918) (lf 1130522266879852612) (lf 12819316918) (lf 12819316918)) (lf 6913024067) (lf 918828891312324652)) (node (node (lf 6375596059) (lf 963886876543598676) (lf 6375596059) (lf 6375596059)) (node (lf 1712265) (lf 7674755338759085572108) (lf 1712265) (lf 1712265)) (lf 9224480056518695862450) (lf 9060728932))))))
set_option maxRecDepth 524288 in
private def p28690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x354c00382bb16ce09dc54c80571aaa2c6c15c8b55059233f4310838105d62d0405986a10c7635ba6bac1dd1a8935be06d80570ca6087c0f18acf1adb00cc0c280689ad7015c0b5819300d200cc5674d559aa6001c15d8d549ad31cf43504d5d8e7e1a126a9c0071ae602c6310861f05820b1404282e7016133f63108cfc9a3b0b14058c2330545001e05a8b55016235a46b98b6705522ad407380b516aa35a46b98b6701620aa455a8081054e2cac025809f03c62b3c0ee8b071a3a07340034d1d831206145ce84011531001e05880b516aa35a46b98b6705522ad404082a71656012c04f81e3159e028c164807d01f635bc0038aeb00b207ec6b681510cf619f431f86430d0a19ac0de80b91a0e35245c98b9f089e3472003cd6f0bee17ac05880b516aa35a46b98b6705522ad404082a71656012c04f81e3064a028c164807d0c4a001c6838b930a2a2e7c6808b990886354c2638d5d09ba2e2a6aec44f072a01741e786d70c76194c03883f91531354e3108d5d0a95341e215861f1a4a10f421d8b8b17022e6402e8451072207045cf846d0a8e152c2a684c71a0d1ba639e86d68383114402e81ff0172199c335863b0c861bb436d84810a5a0f3a003cb6705522ad40f18acf01f60b2404082a71656012c03e861f000e2e4c692843b17162e6402e845103822e7c0ff81bd01721a14323c73f0cd1070630f846d085200ac12a400796ce0aa455a81e3159e03ec21582c9010201f430f8d6b1732113c0038d53173e35d437486470d12070414182f5148935d603e8621082a1044141839510922e2c10c8d22800f06f434286890c7e191c33486e90172001c2084d6b8856340421f8b9f170235240ff8d6a9adf35bc6b9c6211ae30b841c04d6f96ce038c06d8b9907fe2a626b6c62106560cc41c282eb168135ae1c981bd08221a2439086e89ad32c6c1c68d6705c22d9a6b3c6210701359617583809a8b188447bc083038d23b62fb85ed00c2018c1a08d4491bb04040b048818c86195c038478f8cfe1c84353478582a201a4143c679050b1cf432941738e7e19d2058c0b1016a2d5403e86210c3e05cc3c288e9117a0a1c142837f07020cac06582eb05c22d045b3825b0d4a190c3358d630f1e23b446e478f8f0a131c2a58b9f1a9202e417b88ea8f1b0fa426f417382e618841bf838101960b845b38d63071a2c6c3c688e502ba20b41a989128f1b1884462878f1aa22c1c0da88810f1a187c263854b173e14b428a88f717260864214802902c5358e310838105d63586327837e816b188430f80850169095e21d842482e705cc12b862106fe0e041958337058e0b9c5a08b5500b608bc12d807d0d4618fc35785ab051505ce058862115d605cc5cf838101960b9c2a58b55098e358446fc0f701fa237a68ecd01173123860438d1c82e72bac05886210a6e238428a8b070106072c0b980f716aa358602c862106fe0e0419582c705d605645a08681045e096c6afc64b0d51238629b852b04ae187c2fa85ed1726349427485ab11c1357606583809ab70e046acc2eb0681355e35480b90c9619ba6aac38d16cd35463108d5082e7188430f80b585ce0a7a058c62101620e02059c22f04b502c605a80b30162188406180cb05d60b9c6a98b4116aa2e7c117854b0a8e131c1bf832b04b61a8c353863f0c8e1abc33f82891aaa2c1c0e580f70212040c5758acf03ee055458d81730ac22e726aac1fb03722bac476c15d10420d4c4764d538c42080c0ff8aeb160e354608481ca9a9f02e435c8d4d8e7a199a6a5c049013d352630f845d08b2351e5c58d251725351631080c7070933f605f838091f3181c3198cfd0c39237e3288b068e3716a448746518c42164604181ca84af350c2c882570c9d164647f890106d6181c31987430ca21ccc6a28b9d0c4a17d42f58591104a13f40c888d315320fe425e464f8bee17b41a045919a8623fc480836b0c0e18cc3a186510e6635145ce8621117e239c3c386250bea17ac0ae815b11be072c2778b0711a606d425f813310f9095e6a188ff12020dac30386330e8619443998d450e92193c38d8257066e351c1e2859111f1351e5758b9d0bea17b42728b8b0996237a6a2c9010c0e13ac30e4d438c420dfa6a0c6211a7f0bbc1c04d3d8c020eec29184bc9a770d742f385189a7305741a041d7836a075a69bc6070c691afe3a086be9a6b04c4698c6031a6134ce389864f0e6e1872698c30b064934be1a788aa9a5b1be425b4d2b8c2618d2694c601094614142928133097d1cae39585e88d231a4437cc7390df1136626e84d90219349e19081050285139e1d084e69a4b021c23583a108510da631083689a4711c42a1c4dd0a853486390867e9a3f0c341914237818a03240164235846a08dc2ff4d1d88da10a268dc0ed0332087a68cc4750199345e28f84469a2b119c2a14d139a02340a384c73d0e1134460c98d0f82020512686c51f0895342e05e82249a13187c31089cc9a0f0f3c2408d058dae15ae39e86ec89cf021c235842289c3139c2f884e08ac715c42b5862c8ab7158c2ad862c9a072a4428a8a968873021c1cd84389a03159467fc4670a8d10e621c846308451c66293862c89271d0438c448b8916124c0664cfd8e6633ee3a28742940733ec50184ef143533ee27984f913f933e625284a7005933de11c82e504cd) (q (ReplayFast.packedGroup 6 0x1b5c1e844d99b4602a40588cfd000e029c167861f09b22d646cf8d130552240c48385c11209344e6a88aa5155a29e4327845f16fd2d6606f80db01aa2a8453c8d0116b1136626c80e301aa2ac2054ccfd1b46029c00380a91b7e36146e28d131b061362689cd1304af118c12b4d13859e187c6e48dc701be036c5408a7f1522344c2cd8a3e9b93116c22f8b829b8f3544310861f0c962cd457d8b830c9e166c35289c5147e190c0dc8dc08c97371c32786a916fe192c54886df1b75371e310861f15e22ce42cd8395138a28fc1e881b90c9b1b8405c864d0ce12dfe35086a90c76192c32986df16fd371667e8dbf010235446d18007014e0b3c5968b49150e117c06d8dbd01d637140658257169a0e541e886d70dbe18ec32586530d5201b4001825c9b8b368c5798d8500c218841c280cd0656119c12f8b530d4a07fc6e1c6431b8319ac05c4dbf8102188430f82e7053e0ae413d4dbd9b060b3c3108d8515e62d245a78a8708be179452089c70372362605c86670cd618ec32186530db62dfe6c4806c8153020467e8da3000e029c07280770152367c1ff8b7f06a136d605c894587a219ac39886da90e30ae414f435180ee21c42fb85eb04ee0c8c535835112892dfe6a88061059e188430f85f50bda17945c28b4f08be0b9c2008b7f0546137c01381629b3f0ffc26c4a658d521c3c36f44d980fa354416784d91b3e193c35086a50c76190c35c866b14ca17945c28b01172e117c0ff80b894cb188430f8a65138e0a0c17c4d9f80fa0b3c310861f16762bc459f84550bca07fc53289c701720a0c33786bd05f1354602d805d1669136603e82cf0c42187c26c84550bca299452089c705060be435c863b0cce1a8405c864f03722bc226ccb3b170a193c22f8d9e815303940408cfd000e029c16780a9015e037c07184d91aa20ffc59d8b850c9e367e354864b0dbe0f441e98395098e2e34236854a9aa301845bf84671a0203341738b0a96ff01843108b4f16762e141738385019a0cac236825f171a1aa41ca864b0dbe0f4226cc0e30152020416786210c3e2d645bf84d907fe2d3c59d82e704ba2e5611482a296b3038c5ac8b7f87fe2e5a5acc0e301520b3c26c864f07fe2cea327c22f04b9136607180af01521aa432586df09b20ffc5c244d987a20f4c1c884c909b20fcc1fe8b7e89b32df41fb8b94814f33f40038b2f00b60b646d4864f010235446b18db5168608bc05383ff16c20384586819909b22d946cf825d0d52192c36f83ef16b60f441e9839109922d641fb8b629b3f163c1f78b5a89b3368c03082d900b617dc6cf86df0c961aa46d5825d0656163c0b0816716b6040426c4d9f9b52016c6cf847108da2d6c5af858f1b770e541e84db988ce36a402d825716be152c3c684c71b4b2d6c2c7839507a9029e5978db5168608bc6d18af5019e029c16c805b1512036406e8b0d16c2340413d8b650096369431f86a304ba163c6d8c3e716b536960408da90d5e1b946d2825716be166c28a828b082a0a9421580a284af020430f82569b5b078c10f4d618c4235826c0c395099a0f526a8c64f010233f459780071b6236d45a18d67019635446c08dac9aa308bc16c805b0c3e368c57a8d5104ba163c5ad8d2516be166c3c68b651b6f145452385c3148935466d18af51b520b6402d86a50d52190c325866b0dbe02e46a881ff161a2d946808d9f16c136d60408da9165e0b6402d86210c3e0b9c14f82b9070a0a8c195822904f6096c354864b07f20fbc36f8b5916b60e446d9c58f07a136c6310861f00f601f457a8b430ca20b9c6d7c027054536b656d8da905b2016c05c866b0c861a941988dab80b6188430f825b016608a45a182e7054536060408d511b0236866ba8b0c8c9f1884327837e9aa307d40fb8af51aa22b6a3c6c4dd0a95193e67e80071b422d8459780b1016a2d0c11782d900b60cac12d86a50c8619ac55480791b5217dc2f6864f0172034c586878d068136a630f845b08be369e5af8d2516b51e3655480791a022d9423080b901a22a240cc80f31a02368c03086250bea17b468d822703e215b4080878d02c53696230846308ca2d7c5ad859b072a145420b464f8c9e368c57a81ff03ea2d946808b0c9b432cbc05880b5168608bc16c805b0656096c35286430cd62aa403c80d708aa02e43278da315ea07fc6d08b649b47020c6a84da180f21154354864b0dbe1a8c31f86e51b3e11b42388b5f16b6166c21883950825367e22a805b0a96131c26e8b5b0b1e0f4a6cecd251711366e034800102a136663308d978e7e1aea6c6cd8d01713656398867c9b270e345884d918cfa363e398866a9b1b19b46c5cd2102a11af632586bc9b1300141e84d878b362b8a6c2c07b00fa2bca6c1c0e301b62a4a6c0caf503f62b6a6a5c08103c6352a6bfc73d0cf135f605c8d4d9a9a194a46fc7210d11001e46f80070c4235cc15f8d7b85ce0e026bcc4df02c535de22680cc9adf0b2c02d8621017219ac321837f0d4a0cac12d4d5b81663556195837e850b0a143504d53839a087a67ec6211ac9237e67e816b1aa6355458d8d75160e350c19582771532015c00382bb16ce0ae45aa82c91ab618ec33c86a101662d0419b8aeb11be35ae0fd81509ab733f46a18d53000e0aec5b382771532036c6aa8b1b0c4217dc2f686531ad6356a67ecd430656) (ReplayFast.packedGroup 6 0xd7e0138650860f0dbc6f7836b054a187c310880b0612368c57986eb04520a820eec1dd06d637bc1b08307060a1bac6d1835e8dd70a9430f862115e60214150829f002e00ac1198239017e032c16382dd05d210a45778af115ea2c1c57f82b100b6096c03f845b153e1aa4051870f085619bc375841307262be421f8b0101c6179405c837914e537be6f7836d06de37d26fcc03700d937d61b5861f132e37d457782a715ea17dc2f68df784de0cf26fac36b0bee17b419e82691be70e1c57a4df1865a2bc26f7c36d1b460dac1afc36f061317dc2f6861f067e265a0eec35d06be0c24182830104fe37bc6f582a515ee2a2c6d18add1be22aac07284d9039207745618b0f02da368c56e80e509b2077458781f703922b0c02c81510cf219fc39e87210ce61a9c6f680b3007e2cc41358b209be30ab41548b2104e62d5a6f7c6211bd62bdc0418da315ba37c458781cb1aea040c5558ac301a205bc6f74df19b462b7406c81751bdf077c02b80690ca6195439e873f0d4219d40598b311bda2aac15682a9164209a45ab4ded810618840e48ac3023a07340e341c9810618840e441df81061884018803315562b0c0e4c10303be07226f4cde9070137ae6b38de985de0b840534abb81ce352a54dc17502de2aec6ba8a9a9bcf11a42ed47438e8a1d0c69b4de595e6166c57f4d039a0629fa6f1c4690199378616482cb1659377e001806c9b17039426c41d59b16075454d81cf153d07560ea81d11571362e55d8aed03a62a8231fc63f15a207d456945cd9b16016c33686a70172173413046478172191c3574ddd8e7a1ab26edc61f169a34945a44d6f845e35ba6ecc08505ce188430f82a3045235ba6ebc61f084a10ec215803101213756117858f04c1374e02d80b304be163c5a44dd18e621a926e7cad9157e2a1c6dbc16f02a1366606d80d514f11a5e34b8d978e62195a058c05b0161363e2cd8b389b07187c22d845f1672349459a4d6380b202e46c881589ab7131c266854b167d355607180b88d831d143604d4f8ada089a5acc331131d10ee30f80871a4a1094556843b17092286117805b1b1d1b8e24682268c7f07dc0fd8aec8b931abc6cb82f8814f029c6b140b1806601a2053c6211af6029a054cb390b1e2e0a053c0a91b46001c05382cf19fa187c6c288a10dc6289c2e48b391a4a354459a845f0c7e02c42df85c70c8524366cc809291df1cfc33046438c42292c4e8828303720a066a782f8816333f4053863f000e02c4140463f81c6035431dcb3b04ae2a92140c00719fa187c6928b3508be354405382cf05020be435c863b1ba22912140c61f1a4a354431082a7163a09dc5428a4513960a046e7863b14e2194c1a980708163187c2f285c31676095c0588aa5055224322e4c00719fa368c05486e3144e22846c280a716b2001c2c7822f00b6029c16786211706190c31f80070b1e029c31085c90b7e171c6ad825701622ab447788c501aa35526adc0a70c422e1452589d101c635560dc8d6e8c87001c2c780a7059e188415382a916462ab413b8257170a360c22a85e50c86171c14189d08c87016c310861f148a272c0dc80b90cd6190c3528d5a944f187c5788aff0b1e349457d46e39142368c05480a719fa001c31286230c3e166c3718af10b1e2bec6898b051aaa0f9c5228a730a6e14c45138a5309ae15ca6aac5e507ce2c02371c0071142166c22d8da31b0a02a405382cf19fa36dc6aa8b3f1a26354459a83950556178c6e982f90d7218ec3718dd1082d374e06f80e31612340459d4dd18cce1ab4145828d045a06e458e80b904ee036c5424db7800e22846d18d85014e0aac6db4dcf8cce1ab405c81b9052137365c28d13172d372e5568d13156536de117805b0b360b3c6c7c6210c7f0a2c357863f0d46356a6aac61f1b6d22866d18d850152001c05382cf19fa188430f8b2d15e6016c2c78b491a4a344c6c78b4d16a6116c0ff8515017219a4335863f0c861b9435288a11aaa096a6e3c5c30b7e291a450c61f0b1e2d246928b4d08b6003c20b85bf0b8e292a38fc04b013d02a66d18007014e0b3c67e861f01523494689871f11422cb45a98af3169a118403f8d8f00b6344c5a9862103fe02e4335864306fe1a94195825e9b1f038c06d8b4f07d22a1a450c3ef11411c7e0548d131b46001c05382cf19fa1c7c5ac859b1b8a2bc46c78b3e9b8b01f402d822f0c9e0a2c3518dbf8e7e1aba6c7c00719fa029c0548b590b36187c28a8a3e96b301f4689861f1a4a368c57f8b39172207fc11784611ade038c06d8b8d07d22a4238fc2f50e3d201e6c786a48e3f344c6d182cf16b2116c2cd85cf0e3e190c3528807167e367e02d864e900f187c4038a450c9e14545784b5985520a9c152807d1a26187c6928da3059e2abc57f8b39164a2e4402d864f009611840ff86a30d4a18fc32186850cd61c7c05c85cf01c60a0c5ac8b8c9a2711c43c64b598102187c6928da315fe0b3c0758465013e1e340e68b9108c207fc05c81bb01be03ec5898d4b1591241e2e08a42920b199c39e865e9143188430f808505ce0a7c6df80b089b30204022809e86a3188430f89c90b82271205ac6211482271c0da88a0815333f46a88007014e0b3c05480b1016a13645538b2d1692035422f8903150e0ffc5a785e506a1240e0188b7f00da0974329800f0c76))) (q (q (ReplayFast.packedGroup 6 0x33275ec6211d770e045b74eb981d60b1275bc621010a187c17482a3005611bc21445df88e6177a756c0570c3e18845a68b8d010a08e417480dd1d593ad616385da9d6711a4758c61f1d5f0ba42ed41c180f603740e04ead85462ce411982d71d572c94729c0b9006a394a754cd9700d93a9e5cf84cd15d53a962fa85ed078a13a45a28ad916a62d54266862f142d3a8e5598257172d26be31089ae9d432ad412b8b989cd32dd45b88aab0a2a39a274fcb53154e2d3c28a825716993a7656e8ae31ce639e2719c62f1c653a6e1ab8e758b3639cc73a4e9995d214545714e9795d6116c5714e959d2a0b4c16a8e4916ed3a567028b451c9238c2320c7310c813a4e6ed845b16a93a367188e8c9a8f187c6a34e918c3e2dac5ba8d250a2a2dba747cddb0a2a2d4a746cb4505aa2dda684cd850c423a344dd81c301fa3422746ce1706ae2b645a9862f099a14fa745c42b08493a2658581cf157d3a1e0b7806a9d0b10ac2404e8382de054a740c05702ea054a73fc057005e01b273ec1dd1bca2c1a73dcaaf156a145473cc59b082d225e3178515112d38c61698e309cef199c39e865300ae37e273ac28d0b76104a739c2d306ae003400781c3081e0a42738c389161926be266862f135d362602b8d889cdf34945c84e6d85560a2a6e4cdc91716115c5c94e6b8cce02e2734c25716dd399e02b80709ccb01c4387865a9cc738d41668b449cc30e2c5af4e5f86ae26c272ecd2516d5396e72d82d905b62cc272dcb4105ae2dda6cecd9d172139661c58b0a9caf14547164e558172394e333873d0ca601b2728c07b16662a9401b81d10121392e2cd8e4a9c9f166c4db4e4d87d6138a6abcd5704b9392e14585bb0829392630f85da9c8f05ec3c24e298c3e116c22f8e289c4f389c05c4e458b362d12394c7410e5217a2721c17b1bfd35360478d4d0d5139061178357054a0a22716c6211c5a0db41b889ba9c7f015c01a80689afb35f40384e3d898e15342a24e3b82ea036416587849c732d5415a8b2a9c6f015c03547e38c4a17b4311861f0bea01f403c807f16162a9c5a68ddb1a4a095c26684e90aee2d3c2a887e29c6b0b4c1648b569c67166c5c841c9806200cc55281c9157938c616d8b549c5f1544243478580ae366c38786a904b6002c00187849b37015c32d86811b3535262308d48900f201c12f4e2d8c4238ae4c2836f12a538a65898d251621389e33687210d91389622c80b89c472d5c1998ada9c430b841c24e1f81fa07ec03e8357066606ec6ff8d950d0d387638786b49c2f385c58342b584660ad270dc6db079d386603084d502c5385e1ab8b548dab1cc436a4e1585ba2cb2370c6cd0dc1384e040861f0c420adc14f4e1185c6176a707c9050171383622886f69c1719a405c4e09817212042b586669c0f2d0c1ab8b569c0b021411c42b58c3e188404282b5054126560bc89949c07015c068808f00d638066cb86629bff03f40a84dfd830e05f455b4dfb8c3e188416282c305ba0a8a11cc61f0c4208e2361c7410d852a6e39086b2838f020c31081c70c4a194408181f30112368c54d8ab703022b4a6fbc6db07a137d62fb85ed067937ce1458ded811e37a635a8d4d8e1e19926a1c08101d20aec38f423984720b941514d0995d218bc5754b1781722a566a6806a82f305e4569818d14f905e60be8179150126565738b1702ea2a5248dc6db116b0e541e7474d8e8e1c0e3a087028e6f1ce439b46f78cde02e22f5caf71b462b72184c7010e2e1d2a134c7410ded07760ee82691bd60c243a685eb0f132c3c1c68b568bd71e243a68da315ba01645ab861f0c42072c0e38d75004e00a408181cd15562b0c03c80d50072023c330873f0cd21aec2f582a301960b1c174842905f22ddc5b785e508b62dc405c8d0104062dd22f5c5eb0bee17b430f82c1067e0c9445a834711591d366d185f70bda0cfc375c61f0c421bac3a68d088f13187c042808105821e22184c26906111b1e02d861f0c4202cc12d8b9515e509a60ee8deb04d217dc2f686c715ee37dc375c36d0c3e0dbc4cb46c79b4617dc2f6833f04d2187c363836f06da265a363c5f70bda0cfc56e86c704ea187c2f585f70646245c1a789948d9f126c25b46c7866209bc59842698bd617dc2f6861f0c42342446082fb1ace1bac6d1833f12b20dc456e8331068e2cc448d8269064507763108de90d8e077436786ea8e9b0dc44ac46eb95ee34242fb85ed0c3e18841b88df712b11b3e68485eb0bee17b430f86211b460cfc4ac837115ba0d1c198891b166209b419146c783ba37ac18482a506c2368c68485f70bda187c310833f12b20dc45ab8d4316890c266f583079be62bda13fc6110a6618d20eecdeb060e2bdc32883070dd62bdc6d18add00b20a941b08b4504fe37b459880b30d521c3c340830903ba1b1c367874d01ee040c561817102a2055410186110c6937b61528361168a09bc5ab8d4385522aac1c68d75161d1bae18386eb1bda0cac6a18da306622b726f7cb6f08b62dda1b0c0830c3e18841b04ded9b460cac6a18add00b2020c152861f0c422cc46f78b2104d608c41348a8b05422d5c0ef817b168a036c1548069155619540e4873f158619d407c83471bd937be328832b1a86020c152861f0c42009c1508b45054e09bc5ab46eb860e2bdc1958d42860f0db418343618542) (ReplayFast.packedGroup 6 0x188459d8b71045e163c1c2832b04c139563108dd387022daa451cee70c3e1f4c05a81ff00f618841ab88a31b8718bc77b4b779dea2732452c39b01d2112a451c8a301a2037475048a3968208bc169861f010e352402b80b90cce19a4335866d0e7a1cfc39887210ca61bb435786db0d920a244518b671cee0aa41cd8ab5087a109a451c61f1a4a2e2c0438d491da207045cc889f88c603d475f84288383015c043861f0a6e14c41e78481071e10ac21340b58c42229405a8e051aca2d1205acee7114a29a46a481ff00f6070405a82c705ce0b747488b3116ae163c06d8d88816b070477388a514d21f4c31089bd016a0e0472d40b58c3e021c31082a30056109c215842908c60a7c1528d251a9207fc03d80570172199c39e865f0dda22a4778843d013a228c298889f016a121459d858f1709227e30f85c10b860d440da889e94d3001c5bb41c1914a187c3e98d251dce35240ff807b00ae2d545968b4505b207044de8dc314d107067738b55165a0b6474787d3010e187c0658425085210ac1c781c11db929a635282d90c420e141958dd2914b1f4c0438ee71a9207fc03d80570c3e229406582c708520e6c5348e0505be2d1c5a1803701b63952534c7d3010e187c45280cb085200ac163862114d20b741508e9f1e03036c06e8ef99dbe095c5b04e9f854a3b9c30f87d3010e10a41cd84251a9207fc03d80570c4202e4333873d0ca639dc31788a308f2095c77b807b00ae02e4333873d0cbe187c0438425085606d404a8dd7154a2aa42c78e429147189430f86210896027477c861f114539de02b8df9170129a63e980870c3e22940658429071e109421582c71dce3a3c5aa81c114d2034474f48a58fa63b9c6a481ff00f6015c4de88a51c0a38c405c8f01087239dc5a34f019c0a2d3c6a4807b03fe015c71880b90cce1cf43768b550c5e187c1378b430bca29cc77fc5ad0905341e68385d4937b021c30f8621019e036c06880dd1d3e0a8c00e80cd08c62d847098ab0914b3b9c1b58e5b0c3e1f4c69280871a9207fc03d80570c4202e4333873d0cbe26f43178a69053e0a8c0158427114a3be60da8ef7939a272477ac5bf13a122a60188092914b10ac15280570172199c39e865f0c3e0254778809d114722a445285bf11453bc65528aad1d97163c6c44a698c5e3b9c6a4807b03fe0dac72d8057017219bc38787230c3e3a3c596858f14d2341e2d485d2937b021c03d861f0c422d5414f82a3054a00ac1198427165610ac683803501262ad23e9c5151dce35240ff807b0fa626f45a68ef116de0bac1708ecb1ded3bc628a87d31de20b7c77e4ef19dce14545c9862f137a2d341ab8b39065a0dac2fb85ed0c420cf44ae4ed1865a0dea4decee71a9201ec0ff87d3058e015c28a82dd16be036c061823917260b9c5b7862f137a390c1f380a89c8702e4337870f0e46178c2e947d3937a3b9c28a8b931a9207fc03d80571c862d3416a8ef50fa62dbc76580b90cd219ac39f87310d5e1a9467e8ef09d97036c76847d3969a18841ab862f0faa1f4c06680f51d953bd677385151726390c5a682d5137a35240ff807b00ae119477c80b901b62d7c6b98b6f06ae18bc77a4ef99dce14545c98e43169a0b544de86210cd61cc43528efb16de0e141958ef919fa2ce277dcb9306ae18bc77d8efd870e2d7a77dc4651deb09bc5c986211df5390e7738515172635240ff807b1d56036c0688b5f1c262aba4decee70a2a35240ff807b00ae2e3406e89bd058e02e433687210d92390c5a68ef516de0bac1708ef7967235bc5af4ef58a2a2e345c9862106ae18bc77a82df1ded3bd628a8ef517253bee05489c89c87352403d81ff171a037402b82c7017219bc387872317260b9c16e8b6f16be18bc2f285d10b5e0a024dec515171a03747738b931a9207fc03d80571c863aac5a682d5017219a4335873f0e621abc3528ef100c626f467e8b6e937b2e345c9862106ae18bc3ea80cd137a03c477bcb5f0bca27424decb8d0c4a188c3108577162615444de4ef185aa188459c8ef116de0e141958ef89de32ce411782d500f60d5c769ced305113aae02b861f0c42021411c82a3167208cc16c8eaa9c8714545c680dd1dce2e4c6a481ff00f6015c3108477078a3bc45a682d5017219ac33687310e4219f435286c91dee3a441c2832b1df22ce419b8e431d313be602b80b29def14545c98b8d06ae18bc77a862113a217941378b5e9deb0d5c0ff82d50c5e0dec28a8ef3865a2ce2778c0c9018a3b9c28a8b931a9207fc03d80570c3e188411c82a31672009c114823305b22c9405c80350cce19ac39e87310ca61a94034825b02d60cac0b083851d320ccc5b74eef80da3bb66cb86b09dd711bc7244ee988d23b52773c61f1dc6032c2eb4dbb889e015c6dd4ee580ae0f42771c61f0bb1394e02b861f0c4208e41518b3f04660b5c7298b289dc3015c22e8dc31bed3b7e06d80d1155137de02b8df69dbb14540ff807b00ae3a7c6ed80d100623b6e22e8e549db302e4333873d0dda120a76bc22f1aad3b5630f85d69da716bc1484ed19ae62d7a767c38116893b362348e489d73187c31080850546007475c4ecb96be03cc764c38b16253ae630f8621010a0a7c15180cd04663ae2763c45301ba015c243852d07a53b161e7806b1d87131c0b581629d83015c6ef4ebf803e)) (q (ReplayFast.packedGroup 6 0x272414f82a3054a0074114843916ee10245c14b778c4a188c238854b0a8e033426980f5154703c42bd44098cd21cfc31e86670e7a197c03d805716462ab401a8408887301ec02b80b90cd21cfc31e86670e7a197c5518035164a2ce4552839508712c9602b8b76954719a439f863d0cce1cf432f807b00ae2c945518395006210e621c808e9ca30b6c03d81fd00ae02e433587310db62d345968e851692344c2388e5115b13a1602b83950b1e0f546dd84c7169e119c2a54e55816a36241b585f70bda2d545c98085047239546e4840d1cd3344c1a286ea9cab2d54042823916820dac72d81fd00f6015c05c86670cd61cf439886530db621c45c58d1308e22bac728c54b01fa0ccc2638d6290e30e5404280570c3e18841e7806d098e00c401a854b156a2cac06588709c2719ac39886a50cce1cf43298b55010a08e45a0836b1cb6015c30f86211c720b741158e3f0546096c0b5801d004e0cac199816115d5362630f84751b12384617685da9b1311d42a581fd1af6370c6c48deb1a26134c7588b2d16a22b640be8df786661e126f5cdd317062d242278eb31709374e22b8451169a3acc5c64dc3859a0b5c5974d8988ea07f403d80570c3e02e433587310db636246d98eaf169136ce23a854b098e07f403d8d131d622cb43218ad89b1311d42a584c700ae22d45a68eb31d5935ee23a8d078c3e3842321c0fd05670ccc6b140b59dce02d415986430f921f4c5ba4b778b1e355a3e4cb7700f607f41ab87c896ef034406e8ea28f932e7c16a861f1a4a2e2422f808700ae02e4333873d0cbe1f245b28d8913a22e5c12b84630c762aca4e8c61f0c4217944e885c713951f2630f8d25173e2e2422f82d500ae02e4333873d0ca619ac39886db0d4a09bc5cf82d51712117c02b8621167e08bc2c782610f920f441e9832b066600142638ae900d626f60b581668c873b9c05a8b9f0c3e0acc6928b8908be021c03d8b5304722cfc16c858f137a190c5ba81fd16ed26f605a8b530566036c4de82dd16c92dde30f8d251b122e22159cee7016a2e7c5c882b301b603445b28ab31ae62dd44e48b530b360d5c13780dd172e0f9c599cb3f173e187c3108b8914e7163c4e249c985ba384a159c0b517220acc6f58b748fa735cc05346438c4235ea159cee7016a2e7c22d807b00ae07f416d80b90cd21cfc34286af0dca0acc7028e9b16a5123e148800b03750ace77380b5173e116c03d81fd00ae0b6c05c86690e7e1abc59f82b316a6166c1ab822f05210ace05a8ee7173e116c03d81fd00ae0b6c05c848f16ca178c04282db0c3e188414082a5054208cc1598b28891f0214334873f0c7a199c39e865f016a01ec02b861f0c420b74709829f05462acc152822900621026454808f081210e60d98010816b3b9c3e980b50872123c32180d101ba33f47344643816a3b9c3e98439091e29a416a80871a9207fc03d80570c3e02e4333866b0cde1cf4398870f0cbe1bb436d8723139233f45ab8e9103822dc43218e688c770aa431d41c18382179452985d093933b9c6a480b50fa610e424789c914d1294e04380570c3e228c2df8a529147021c02b861f1145272616f889f00f607fc16a862113920b7c30f8d251caa015c05c86670e7a1bb433587310db6021c30f85e114a7121c241852d08560f3c1c7842693930e045b8448f83fe01ec1ab848f05be3c04043861f091e032c214838f05be0b4c13e8d251a92015c31080b90d92199c335866f0c5e1cf4398870f0dda1b6c39189c914a6095c16088c514e6174c77282f516b529ce310861f16ed123e24780dd010e018c06780cd08c6036c1378b60891f0b4c031861f010e352402b80b90cce19ac39e87310dda1b6c13786c90c5e27245298463084a123c0664a53870e2d824e4c61f0c42273469280871a92015c4e885bf0bca2d6c451cee507a60e3c2968e85084d1b261c38b668c870aa4231863b9d1622a22eac03500d910e605a87d31dce10e42ea863b01b6034406e8e6905c23be231dcee70fa602d421c85d514d2021c30f80cb08520e6c1c782c71a4a35240ff807b00ae02e4333866b0e7a1cc432986db0c760b846e98ee10b1e37e4599463b9dce29a402b8e911b662cc22eac0870c3e032c214838f058e34946a481ff00f6015c31083570baa02e406880dd08763a8431789c90b1e18ea2eac2c703fe187c3108dc30cda1c84364866b0e621b6c6a4805716822e2c7688537079d10e63e988a30872036c06880dd1cd235cc77c4439816a3b9c4518a6905aa187c3e98d25010e35240ff807b00ae02e4333866b0e7a1cc432f86ed0d4a341c6e98a530baa3a7c12b843908c61094214842b003e0e3c0668df701e6163c7288b088bab352403d81ff14d20b5402b80b90cde1c3c391866b0e621b6c333873d0dda190c2c78ec70b521752321ca6905aa01ec02b861f165e17943218a7294a71a9436d80870c3e14c40e08e9f08c61094214801f071e03346fb84910b8e170c5294dd396d62cd46b78b5a9a0f3b9c6a4807b03fe02d44518a6905aa015c05c866b0e621a9436d86670e7a1bb430f87d31a4a227c77a8dd300f607fc16a80570172341c7784dd38c3e349431081c11ba53bd674f8b849a0f341c72a4ef18c423b761c08b309a0f19bc387872305aa163c6834ebf86560e1244fc0870c3e227a74fc2d500ae) (ReplayFast.packedGroup 6 0x18842338b63171a2d84558839513922d3c1ab859b139a101c39f86d907a21f362e189ca880f1a1435786e51ca9090e30f862114e62cea0d9c0b50c3e090c1698357080e1014692846d0a8e06cc3e68dd709223a6c6fbc61f08aa38446a34dd7810e187c05a846d08520e6c6928b7900f62cd4117803700ae01b4329873d0d5a3b4a6c1c5af05111f360d980b5080e11b4121861f08be11443e68e1116fb021c30f846d08520e6c2a38425091a0b4c02b8b3b16fa00dc03686530e7a1a8474247cd810e187c05a846d0a8e10942468b98836702d4203846d0a8e15342a584c7010e187c214839b071e10942158d2504860b4c0fe807b00ae02e4333866b0e7a1cc432f86ed0db619f46c18b79006e06cc2ea849116b6120421d82a901251246043861f08520e6c00f842505be227c06680e91a1906ce20380870c3e02d42368429073634942a3842508560e3c2a584c704860b4c03d81fd00ae02e4333873d0dda19ac39886db1b062de401b86690e7e18f432f854d045e00440d984811bad101e121835703fa02d403d80571c7a11342a584c71cc2101c5c180651a26134c5718b8f01fa05f40a9867d0e621a1c0dd84911d462e4c22a8b8d1a022c4c0e8838b155e2d7c04082df16ed124657182d31bee2ce2203c0b5048638f4730844d0a8e0d5c16981fd00f6187c310845b089e101c20689a30f9a1f3c7348ea31d422e6433f84910e42272c06686b305be0a3417a8b669cd3187c310844d06d617dc2f68e691a0e37247498b411a260ccc1a289589cd30dac2fb85ed1cd23a6e5c28b5b1a020e2c5884e61878a115c2288dc9171a34047668b1305c6398271ec24305a607f405a807b00ae02e4334866b0e7e1cc434286af0dca19f471e8e9b1caa2e0c689847115c6152c07e84c709a6054c0be8b8e9d3738f412182d300f607f402b80b90cd61cc433e80b51d223a8474d8ea38c3e3842750ce910a96131c02b8b8b1d26134c07e815302fa2e7274fc2df1c913a6e05a8e910a96131c12182d300f607f402b80b90cd61cc433e861f0baa190c2eb8e929d2f37345724e939716344c575464383fa01ec3214e9188e211d45c54e3d84860b4c03d81fd00ae02e433587310db619a439f8357016a38f4748854b098e0f3c357807b001e165c1484e9184860b4c03d81fd00ae02e4334873f0d0a1abc3728e3d1caa3a44333873d0dda194c1ab80b508ce2e34760829104de2d7c2f28efe9d2338f41e2824305a601ec0fe8057017219a439f86e50d5e1a1472a8b391ceb02a476b4e5586ae0b4c0fe807b1ce938f605a861f1caa38f45c984751c21395612182d300f607f402b80b90cd61cc43528e5516723a1619680b29cff15342434e3d84860b4c03d81fd00ae02e433587310db619a439f86af0d0a199c39e86ed0ca60d5c05a861f0c4239cc71e890d079e10ac2058431098e39fc3e7828d0a960a94060847501462ad272ac24305a601ec0fe8057017219ac39886db0cd21cfc35786850cce1cf43768357016a39cc71e8057121a0f3c20584c70522152c1178475168138f602b8e8516c7119c23a8b98921b015c1e78e3d0901090e0fe80b500f6187c3108243080a021c692846d084a10a4215802b07362d8c7218eb705460a8416e82a51caa351c5ad8b7908aa00dc21d890d1d21395622f845117023a8473b80371c02024a721c0870c3e11b42a38425080a376c228848d169d2d8e236854b098e021c30f842907360e3c00f802b1a4a0dac02b862116c608e475b82a31cb60b7405c86670cd61cf439886530db639dc6c18e9b1669360e02b83ce96c711b4043861f08520e3c20280571bb626f436d87310cd602e41638eeb1c61090e0fe80b51b123954121845f1b92115422d8e9300ca344c5c6808504723a5c6808d8306662c4c71d8b5f05ba2dda121ce5505b607f405a807b00ae02e4333866b0e7a1cc437686db0cfa090c7028b4d16c62d24689847115b2152c07e84c709a6054c0be8b5096c7381402b8395137a119c1378b4f168617942438e3d079d26f602b8e848487395416d81fd016a394420489bd016a07f416d807b00ae02e433587310cfa090c2eac057166a344c2388ad70a9603f426384d302a605f459e4243810a0b6c02b80b90cd61cc433e86670e7a1ae41b585f70bda187c3108243018e032c2a584c71d36344c269834502ae175415082a505f21bac2df85c11c85175633587310d4a199c39e865300ae08a4119825b0666175456a415780ae388c5b18adb02fa055a74dc0850cd61cc435286670e7a1ae432982db00ae187c3108b5b1d220a941508027045208cc12d8b2306560ccc71f8adf02d60582748c2db05f20e2c2f28b111a022e12121c0850c4a188c30f8621053e0a8c152801d045208cc162824308e2152c2a380cd1d72134c073857a8487199c39e86b90d360b6c5ad8b23006a090c2d882f8937b021416d807b03fa015c05c866b0e621a9436d86670e7a194c30f8621078a10e459c80a904ba097c114800f00060cac19982a307aa01a457180c7098e26f221cc07b00ae02e433587310db60e5421c8b1d01963a162a584c7079d2c7604286670e7a194c02b861f0c420a8c11985d5163910e61ca808500ae02e433587310db6187c310858f07aa131c2a580cb054608a46ab4409810a01ec02b80b9016a187c31082dd056a)))) (q (q (ReplayFast.packedGroup 6 0x2e3422d8d6f1bb22d3a378cd730c9705e42de84210366187c5b589d11a4a37ba0bcc1b314d2350405a81b30812152c2a382cf1a0e10842a684c700f6019c30f8b3116d62dc45ab86f10c7e34946898eb11a0237840bc81f516de2b745a285c5081a03f41178e810cf219fc39e87210d261acc10a81b505210b3e20481b30c963a8c53484551ace33f45ab82cf0b89359e32582df1ae606cc204864b1d4629a422a8b739d2a17123e9c50709c9192e0d9864b14d211543e989d095471bb424349d19cb617124e5cb6b1a26134c56e8b7301fa07ec0be880b817236440a9464b8812187c75a81b30842187c6a08b6b0b8a34942278b6e8b8b108405a84090a9606cc03d805716d6344c2698add16e607ec0be8d7c884302d4204854b098e151c0d9807b00ae1714210864b1d4629a467e845f16ae1bc431f82cf03ea063405c86670cd61cf439886530db601ac00283ce8c9710842e28409036602d403d80570c9629a422f87cd13521b6c398866b017207d4053863e8c971024210880b0c96115c05a85470366187c72480c305de2dc45b789bd891a1092405c61f1d691bc65b8855d16e5192e21080b50812152c263807b00ae192c05c86670cd61cf439886530db60f3c338c00500d9192e0d980b503ea3924177863f96e2340458744218b8a02d420485470a9a152c26381b300f6015c22884211c0a3a8c5348cfd168a2d5c16a85e5090e1bc437987310d9a1b6c33883d3017206e44e8442188a2171405a84090a8e15342a584c7036601ec02b8ed514d226a431f81b901721514210463f9ace272a2e2c3c5016a10242a3854b036601ec02b85ed0c4217d4325849105be17142178e9f14d237244de82d50c7e02e45518b6f10162e3231fc1ad0c4207d431f8b0f066e0e12551c395098e015c33587311c3526f670285470a9617b431085f5169e2d14405c55d070a0cdc27247cf8a0e15ea2e2c64b016a10242a38491036636f40d98057081202d42a584c70a8e153432582df1c9229a4228847900f61894311861f0c420e541e786d70db61cf439886ed0cd6121c24084310816171405c81b90f9e3a6c2838aa28b8b381430f82d50b8a2a9c40580e91d35192e20481b3016a01ec02b8d0714d2117c32589bd0f9a1b6c398866b017207d42178d73161d10be680842e8f9b117c1e2854b098e015c3e6838f072a375c05483d29baf187c682c087085126f616382d505b2396c5968b3b010a03d4476c8ed01991f3622f89bc8c9706cc2048d0714d2192c2c78d731661192e02b8409016a152c26385470a9a06cc6838a690c96108422f807b0f9a272e22f835107a63414243442188be0f1430f86670cd61cf439886ed0db612041e783d308560e3c21080a88c9706cc2048d0714d2117c05a85470a9a152c263807b00ae0e541e786d70db61cf439886ed0cd6121c240840b0c961f360dc80b9058e0b64778464b8c3e18844e685c3138d10260d980b508e211d42048b6b014e02d42388409036635cc5b54409836602d423a846708122dc40538409016a119c0d9842f9ae62dc2204c1b3016a11d4534846d089a01ec02b861f0c42102416a87cd0c9633f45b78b570b3617944e581b90172199c39e86ed085e120a2a2c66b0e621b6c333873d0dda015c1ca8dbb079e163c2638b2f0a8a179473f47cd836602d423687cd1b7b35cc5b747cd9b7a06cc05a847514d2102430f86210b3627343e689c49b7b02d423680cb0366188475d844d00f606cc05a847514d2102416a8057037202e433587310db6199c39e86ed072a0f3c26385450a9a1784243464b836602d423a8a6908120b542368471089a01ec0d6805700ce36f46eb80a90c95375e05a8475036629a4065861f0c42166c4e2858f1db936f60d980b508ea29a420482d508da1134065807b00ae18840dc80b90cd61cc436d86a51de208bc2c78dbb04c23afc5b74409836610247028cfd1689102605a847508ce10240d98a6908da11c422680cb018a06b430f862113460a7c15284390372271c6b3c58f13a22cba4e3c62106a2271a21cc9a900f6015c21c8b5f0bca0a024d4c2cf05b22cba4d1c05700ce2d0c596858f1b79102606581b30c4210247028ece881306cc05a847514d211b423380cb08123af44d089a3139235cc5a249a3836635cc55549a18c4a022421884470c3e18844d189a90b8e2682204c1b3016a1134065807b037206d46eb86ef081227246b38b44881306cc05a847514d211b42268aa708122a926ebc1b3016a11d4534846d089a2d3459c840985b21022377c031072a10c404886630cc21cc439f86db0dde24320d9c0b50bee17b430f862106d606cc06780d901b6034406e8e611caa0d5c74980811bae39a474d843b1d5a34045898b111612344c683834515a62c6c75bc3330b362562756ce6906d614ac2fb85ed0c3e18845c68dcd1d2e2cec1a283331a0e25642cd8b989cd3119c2388b849baf02d40d980d901a20374749808101b6398472a8357019e019c30f83c51bae151c74d8e6904ae109458a843d0ac2100a74dc06305be03326ebc0b508da375a749cab11a022a82734c61f0c42341c1218d0116262c6c584859b14e5090e5c68b990b36090a730cb0d1a022d8272ace3d1a022c2c4e48aa09c7b2ac44e48b4e9c232d544e48ab49baf06cc06e80d101b602bc05a80570c3e) (q (ReplayFast.packedGroup 6 0x1ec02b80b90cd61cc435280cb018a02d430f86210812163c4da8a4306ae0ddc3178b53172a0982204c1fd00f6015c05c80b50c3e18845cf8b991c26118c77d835702f316644db401f83361022002c179003e2cc400280b500f6015c486854b0a8e341c263854d1cb629a44e5861f0366163c36b8a43147e1cf42e08aa2921b02d403d847108ea11b45b58a6916de163c1ca8dbb1a121b6439f86e4803f007c0bcc44d08a211542278d071a8d007e0fe800508f202d403d80570c4a188c30f801f0a96151c2638d071cb602e4334866b0e7e1cc434286af0dca1b6c33e81b302f23a842ea80651a4a344c26986431d3a15ec72880f10ce3021416e80cc82f3152c2638d0700f607f402b80b90cd61cc436d81b30cd21cfc37286670e7a1bb432985470a9a187c5c58481085605e45c183e1810e10920bcc0b500f605e42188e79155a27245a441b380ae124200fc1fd000a02d403d805708e211d42368e5b0172199c334866b0e7a1cfc39886ed0dca1b6c00f8b3516722d041ca89d11219007e03d81fd00ae02e4334873f0dca1abc333873d0ca611d4238846d019202d400f8b83036605e4208401f80f607f402b80b90cd61cc436d86690e7e1a14333873d0ca602d4310801f06ae070c4da80f7001a000407e858f079e01ac7618aea803f01ec0fe805701723b2c7094005816a01ec02b861f003e00145bc83e116ea2dac0ff8d2516de341c72d8a69017219a439f86e50ce234225bcc61f08a6113c6ce43e1800a007c05a8d071cb60f843784b7381e203321f0c07b03fa015c1f080b8968f0cb413043e18cd21cfc34286670e7a194c0fe80b500f6015c5b983e106ae153e0e1800100d90f8630f8d250cda1c8438686690e7e1b940fe80b500f6384c5bc862f0a7a153c1f082dd1d56104423f8a4a87c3376c5a8841107c210b45a3464b8c96291a20bc0570172199c39e865300da000c6ab4005803e02d403d80570c3e0314065844d082e2dd45b581ff1a4a11cc5b78e5b14d202e433386690e7a1cfc32f86af0dca3424002800f1ac2392c5a24d618c3e18844e4829f15560a9421880929a1339e42088b450862272455546718c3e34945b7839307c62da220bc44d003e02d403d805703fa105c72d80b90ce228ba5bccb9116a610444e48431156519c630f8d250cd21cfc37280b516e6342433881fd089a032c06280b500f62de2684c6690e7e1b9434281fd089a030406280b500f6351c709841106ae10ac2168431037e2e0455a81cd009a02825bcce53172239e45a9453f8c5e14fa5b9c6670e7a194c0bc4a2f816a1bc630f8b89171619c63178a471486192e2df8a4a882f07f422680cb018a01ec30f862108de11cc5c18b3505ae02e433386690e7a1cfc32f86850d5e1b940d98411000a39cc5a489c9053e2ab4152809283670b5c06080c500f610ac216843116f22ab44e4804d16923904051417980ae19c200fc0b500f6015c30f845102f2341c72d801f16ea2cc453481ff0b1e02e45218a3f0cce19ac2e0873d0e621bb436d84870a66124200fc1791a0e396c22880b500f606b402b85f70bda187c0fe80b90cd219ac336873f0e621c8434286db0e1a1244263841701e2192c0438429003e00a406682dd03663422325c66b0e621b6c334873f0dca0f1422880b500f6192c77286f10152163c20889d19cf210c44cacb2d13922a92378c451016a192c334873f0dca01ec5cf8b93099210445ce842d07ea2e02325c39507962e445c985c58c5e290a20bc05708a2341c33587310db61244334873f0dca1a14333873d0dda194c0fe80b50c3e192c20b8087084a10a4215838f0906371c772441788f2188c312857708a20f1405a807b0b8a3b94054858f082e2cfc58485bf1c5d192e23c86230c4a15dc05a8621173e2c6c70985511cbd171605a807b00ae00140068395079601ac0de8b13041628ba248c3c5079e0f4c1c783951bae02a45c9417988a202d403d80570c3e05e45ba8b3103fe0cdc5348e5b0b1e02e45218a3f0cce19ac2e0873d0e621bb436d84870a660f4a217caab13922d120bcc451078a11e403d805703fa0cdc72d84770172199c334866b0e7a1cfc39886530d0a1b6c24884c70b8a05e4217816b032601ac00280331dca2b3c2c78abc82f3032405a81788b8b01ec0fe8057017219b4390870d0cd21cfc34280cb018a02d40d6861f0c4234247538e53054613341148b2515ad124633587310db619a439f86850cce1cf4376865303fa03040628451016a01ec02b861f079e0f4c1c78005001a109c03581c3037a10ac0b58357039a1204709854d0416163c1108b08885f0324210c5f70bda102619e8166866f032c77142cf819205e62fb85ed02f206ce19e816882f307f406580c500f6187c310802701ee040415181c3037a0d5c74440b5816a06cc0bc80d901b6037431f8d731cc105e631081791aca0b3c0bc8e05084210240d9861f16d62d5c6928ea31cc637bc2e242cf82f20b3c21080b50812151c2a581b3035a019c312862105be10bc2488385066e192c2ae80f5132a06a474d80810eb607bc0da87508c9718943118b8509a615ea248c40902f20b7c72480b50a8e12440d98def16e505e61678421016a14ac0bc864b0de227446808d671a2635826b7c0fd1d01359e6c98b5a93a301ec30f8b3b16c22e1474b8d2503f6) (ReplayFast.packedGroup 6 0x292a29ecb231715055e0028ee7000e02d403d80570c3e2d5c5ad8b670de207f469282db010a08e45af80b9165e19ac398867d0bb2055c5b2862f0c9614f20abc54b09ba131c26981568a7b07f403d805705b602e4337870f0e4619b4390870d0cd21cfc37280b50a7e18bc263853d0ba611fc4e584108bb300140428239165e0b6c0fe80b500f6015c30f8621019611c41518b65045218bc3258d56870b1e3456e433781961762003c005016a187c1c2833719fa001c5918545165e163c3f6c907147d0cde0028385016a290470286f1066e07f4243cb2314d10cde1c28a411c0a3a3405a80050de20cdc03d80570c3e02e433386690e7a1cfc37686e5090e29a45a285e50fe61fb42418e8b16dd121e1c28a411c0a3a3403d8057017219a439f86850cce1cf43768653016a00143788337090e0d5c2a7448796aa179452584870c5e15342a38b52948300141c28337016a01ec02b8e5b148202e40fe8a6916462d5a520ce5b0cce19ac39e87310ca61b6c35281b3098e152c4d48b231d4e01845204b238bca1512520c4c700ae2d04753806d00e2000c0b5825b0656059a4d4cb57165e2d9c5b285978c5e163c5214385866e3b52035c07b00ae001471a80b90cd61cc436d86690e7e1a14333873d0ca609f405a86211c0e1f0c0e180f7001a000407e83cf00d63b0c56d4337800a02d430f83851c0a0cdc67e86f10b2e07f42ea8a69168a11b42f2887196de166c5224597816a00141c28e05066e33f43788e8d00f6015c30f80b90cce19a4335873d0e7e1cc432986850db621c42a7835714d217942cb8a448a9f02d403d80570a9d1bc630f86211c0e1bc45b348718c3e2d145a18b550bca292c522862f0b8e2d4c6dd846d169910e65b284cd15b50e1600280b5066e21c421c81fd14d215142f2838516ad151630f8a4b148a171c520438580ae2cbc1c2858f16fd10e60028337014e001419b8871087209f403d805701720f1459189a9167e2cc45a0846d06ae151405489c6964709f40028871016a26a45988aa3168126a603d8057017219a439f86850cce1cf432980b5035a105c036858f000229a470b81c293472d5c5518b6690e3396c4d480068873001430f80cb018a18840d68479066e268c14f82a304660b14152802b078a01ec02b80b90cce19ac39e87310ca61bb436d8b2316a211dc21c887117252d4630f8427085610f424185e51ced268e1e289a316a92c8e5978ecb16cd0e160658621070a0cac0628dab165d274673489d1145e291c5918aa3100d2c8e5b8846516d52a8e31083570c5e26ea523c9d1173211945c54a2f969e11945a449d188d211cc5c249bd88ea11a45cb49ad8a961f4c2a34897898e015c5a484dd09a62b645a880fd02fa054a403c61f0c422e245a98b9f1a4a0d5c7278b908f9302d403d8b9f16a61f245c887f3872a39e23f8c621137626c429989ac8fd70d5c378c9b713761a6e2e389b48ce3381430f86210c5e26ec52383570b2a376a002c26f000917560fe81ff16e912460018068800b35cc0024113900e02e200bc2d10165001605a861f002e00142268d071bde124472e4005800a005c5b880b500f6015c0898b750c7e119c0fa8d070a96396c24884c701722dac3358d130e622b7433e8d6e8227001400b8b7101ea2cc405a807b00ae187c0ff81131a0e396c53480b90cd21cfc35786e509222dac0328d2516de157406682dd168a08bc725455d8c3e021472287ea892329a4598861f0811044e002801716e22cc403d805708c611942348b6f16d6396c53483950b1e36d200bc005016a17dc2f68017089a044c68384910ce2063622685470c3e37240c68b84892311342a3861f078a117c6e48b99031b021c4de41138c3e044c6a48b9f08be116c73786f082271134683401783fa001403d8057002e044c6838e5b017219ac39886db0cfa12443e685d5002e001408981fd00f6015c05a8d071cb602e433587310db619f424887cd0cce1cf434986530a8e15342a584c70a5617dc2f686431d2e34042ae818d0ce3344c1a28e2c831b2c445c3818d042a38fc0e681d11646350c55644918a96131c02b84911d41044e05a862108ce2d8c7348b3b0b1e26d41b78a42802f001405a8621002e341c0898b3f16762d0431780f513761fc43f980cd06ae3852089c1fd00f6015c00280171a0e396c05c866d0e421c34334873f0dca02d430f862102260f14692869b0ce20d5c4db8e33137519c630f8d25078a01940fe807b0ce2225c6ed82dd1d5519c65cb8b5301ea19c244bc06503fa02d4317853f0fe614f444b80cd05ba2d3c2a684c7016a01ec4e584110856125244bc1ad0c4a03d407480f11c7a2c540f781d1112d272e032838f07b91a6e0fe807b00ae02e4334873f0dca1abc34280b50c422e647098d4701ea0d5c1178e7308221f140df8289085602340e682a5014a2ad2089ce5b016a187c37881130813163c51f8a430b822902089c6690e7e1abc05a807b0c3e18847098357045e360c4db401783fa001405a807b00ae187c31080c501960cdc72d80b90cce1cf432f86530d3610245178465172e2e6431789bb06ae2d3c71e82b505460a7c0188b27002e009c11482a51c7e0904047816b0632044c0e68143159510260fe807b00ae02e433687210e1a02d42048b3f16762d04486c53f09920fec59e440983fa))) (q (q (ReplayFast.packedGroup 6 0x187c3108aff169a01ae6d781ca801b08041028ae91b462c12003c05700fe19346dd4005800a033c06d80dd000e003476f8b610102029c177846911d900366b98007800a037406d80d9016a001c035800d1cc2268c5b2400d84de01ac05a800501b6034406e8007001a192c5558a6904ae2dbc2cd8179000e02d400280db01a203741f3800c82f32cc4534861f16d6163c51f406b800a036c035800701ba036473080b501a2003476f8081168608e44d48db080d70014068842f04de192a006c61f0c422d845b88b990fd638f2003c00708d2341c00280db016a2d5c716800708d2341c00280dd01b601ac5ab83570c4202d40678edf01021f0c06682ed1be9001e00280dd01a2036c05a8b6116e238f41ab826f16e217dc2f6862116760cf41968952800b001400380a71a82001e0068005016a187c310838502f235241ef8415000e0d5c4db89bb0b96153a003c00d02f23524003861f1bde29a45ba8d2508be06320bcc5d902f20bb4766464b816a18ee6fa8e2c8bb30e14006844d000e02d42fb85ed0c3e18845b88ea306ae2cec2ec8b851a4a2e3422c8e971b9a0ccc1a289528bb300342268ea3000e115c22e8b8d16fa2e5a1c2c00d000e001430f83851a920f7c20a855d08be116c2e98d01031a38a4692838b16dd174e30f8d9c8abb29a42a7cb9f0a7b340421dc38b163510560068d49000e187c5cc8b9708be116c0c68d2517190f7e6d48b66870b00341c28b4507be376c20284591b122d4a1efc45d1ba6390c5a94385889a3ac2035cb6116860ba475c400d800a00340538d41001b01ac0038005016a01ec02b861f070a0f7c7028e63017219a439f86850d5e1b9429e85d30c7610ec5b88a6916d634945b7855d0b3639e420a800d001e10ac0de828b039a0a941548aab01d6029221dc9d11cc60e1403d861f0c420d5c4db87c5038606fc2ec800b01f603f40e68289054a0aa4153843b0a9e3a74551859b100e344c5c1463b8ba614f4003838500f6015c035800507be381473180b90cd21cfc37286670e7a197c05a861f0c962dc453487f316de021c12b84630c762aaa325c5d30a7a001c1c2807b00ae01ac00283df1c0a398c05c866b0e621b6c334873f0dca1abc34280b50c3e18841ab89b713761f140e181bf001a002c07d81cd05120a9415482a70bb2192c2a78aa30b8e1f241ea84c70a95153e5678ab51656013c2a7464b8c4202d41ab87c5137601ec060846708c61f2473d862f013e2b3c0278b2a8bb318844dd861f136e1a6c5cc45d380d60f7c7028387168914f6003838500f6015c035800507be381473180b90cd21cfc35786850c3e0bb429e85d31bce2dc22e9c2ed000e02d403d862106ae1f140e181bf001603ec0e68289054a0aa41538ecd15962ac45938ea3009e030404f453d85da381430f8de7169d10266c78b4087bf1024003838500f6015c0bc8e5b0172199c39e86530a7a0f7c5b8453d8812001c29e8b3507ce2cea29ec007070a05e472d807b00ae02e4333873d0ca61762204c007070a01ec02b81791cb602e433587310d4a19a439f86af0d0a199c39e865300d602d4204853d0ba60d5c5988a690b1e193a2e9c0b500f6187c31089b713761f140e181bf136a002c07d81cd0b8e0a245678e77054a0aa40288ab50a9f03ac04f453d82f2396c003838500d602d403d80570c3e188429e8b31168a29a4042858f147e355c52182290b82151615082a5050114f605a800702f210241c2807b00ae396c05c866d0e421c3433587310db614f45a08b2d0a8a1f344868b3e8a8b032c58e453d800e05e41c28e5b016a187c29e858f0fda151229ec0b5000e102403d80570172199c39e865307e239da204c61f167610245cc43df96d60f7c6fc8b68870b07f40fa863f0ba905e67748007016a17dc2f68b71067a38b2035c00500d6029c6a0806b800e00145b08db1000a2d5c0fe807b00ae05e45b382db017219ac39886db000e02d41c28e0500d50e165b38b611352119c3e64179800e00145b08469016a187c310838502ae3ac45a18e0702f10e160028b5703fa001c5b08eb300d701ac5a14007870a001a243c3570666254a1c2c44f08a211546a3861f089a175a0abc61f1b4d001e0028ee7014e3b9c00380b500f6015c31081570ba60e147028e8d0ce207f405c866b0e6219f424385e50a7e26e44038357112e152a243cee7070a3814746807b00ae02d400381570ce207f405c86690e7e1a14333873d0ca606b42a743858ba6055c7738007016a14f424381fd03f60e142ea44879dce055c05a848702ae02d4310864b0bca292c1b789b88c973b9c72d807b00ae02e4333873d0ca62d042ecc06d000617622e9c1571dce001c05a85d31c0a3a3433881fd0c9519c630f8a6916d62d142f28d2510e1192e03d8057017219a439f86850cce1cf43298e051dce001c05a81ad0c9611c440386710a9d192e3108b8b169217941ab89b88ba7055c7738007016a14f423885d50c3e02d40038ee702ae14f46928e5b0196031403d80570c42174c5348b6f0bca2914140859b054a0a7c5a245d3816a001c773853d08e2032c062861f0c42174c15182290bb22d0429f8b3e8bb301ec02b80b90cd61cc435280b504b60cac71645d380f6015c05c86690e7e1a14333873d0ca63b9c00380b5035a201c29f854f9c2e153a29fc5e50c5e) (ReplayFast.packedGroup 6 0x2ca0aac6210106072c0818da3157e2b640aa8b2c836738d47318b42831b192c02b8abf0b962b620aac16f0161001e00281dd00ae187c3108239000e2bdc2f58a690106072c0ef802902062b0c0b7815500fa0b542cd8b6f08521134231846d0c962dd41018b1682ab001c03582dd1689001e11c86250c3e06340038e0505be153c15987ed08f2021c2128429114a3a6a003c18d000a187c310800702aa021c692842915f600a40e54155800e08e472d818d000a077402b85f70bda18840d980831b4635140e5854f068a073407b810305ba193c2a584c70ca21a6c2cd8b3917062b8c56484d3066600cc0b78b8f02aa19e439e8673023e12cc1f18b7a8d37368c5a68ad904020f52328c54b15d62b3c5c58201006605bc26987eb173a19e439e8673023e12cc1f18b808c9f0b7431080830396040c07b8da3000a077402b800d04ae0f546ed85d316722b8c564822f0c5e0ccc0b781510cfe1c84353899b0b7e09821eac6210106072c08180f71b4600140ee805700fe116c2cd8b2d157e2b640b7833302a219fc390866d017203640688b0b1aea2a9a12bc005001a188404181cb020603dc6d1805716aa2e7c3f5807d1a9219fc390866d0d3602e20d9c0050c3e188457d87ed00ca021416e829f05fa0332003c239031a001402b861f000e152c26381b3080a021c2128429085600a41c7839b0ca22be45838a27006e117c1ea86d70e7a1b4c1d980050b5607720d9c18d000e152c2638547078a08e472d85ed0bea06cc6d187d283670f146e4800500ae2c1c5788aff0fda163c1ca82b507aa2bbc36f822b0e1e1aa412e40078472396c0c6800500ae187c0068007080a021c2148029071e19445838b05144e117c31783d1100a1b6c398866b017203443258257153d001e2f68239078a396c0c6800503ba17dc2fa8dc9000e06cc6d1854f068a13a416e85c500fa1fcc2cd80a917222b8c317864e8fe7188404181cb01ee368c002800d15d63a9c5a083331ac61a6e06c80d10f8506ce0028b01160e2bc458287ed01ea18bc2c7808505ba200c066400784720f146e48005001a396c0c681dd00ae17dc2f6862101ba001c0418da30396153c1a280f702060b742e2869b00fa02e433587310db619f40d987eb099a361a003c0dd078a37240028b0715e22bfc2c780068a9f1894310854e8fdb001473e418d84de0632159c00503ba2c04583889f1bc90636002818d0f9a003406580c50472077430f86211cb60acc52387ed1b46072c01380f702060a8c517859b0fe6349444f8b848fe702d4325846517051fb6580846515f51f3606580c5000a077430f862108ce2d8c2368b01171a072c2cd802705462d3a159c5ed04720f140c680cb000a17d4159889f17322c0459d8b970b1e368c3178ae509d2193e2668a248567001400682391cb6032c06281dd0bee17b430f86210566368c0e58345004e03dc08182a3016a036406885c50f86166c5898d75155d17165a986f10b890ace22680cb018a00140ee861f0c422c1c5788aff1bca01fc4e482a3153e08a40688b24831b032c06480c50472001431082b3031a00343f68e051c62193c3e647ed800a0acc0c6800d0472396c3f6418d81960324062800503ba3a445bb846d031a166c5c147ed81ba113406580c500ae187c31087cd1b46072c01380f702060a8c05a84051a4a376c59a8adf158a01f4199816f1b1902d6226800503ba015c05a807d017219ac398867d0fd6166c59c8ae30b9a2b223f5c05715d62b3c2e68b40816b113406580c500ae019c05a8b2d15b201fc19980b91b22373a3e6c0dd089a032c062800503ba015c30f862115f62c1c6928de515fe0ad44e4829f00fe2bbc54f82a5017200d4218890501251f265718ac905b701f4019816f162d0ace11c82db04de025631080cb0c3e03140e580270546040c07b8da3000a07742fb85ed068a025423682b30f1b08045758ae30813166c56c42b39c620374226800503ba015c15986f100fa02e433587310cfa102402b858f15d62b3c2e6c3331b6d0ace06e844d0196031402b800717262ce405a8ae3159208bc03e85cc812b368c2fb85ed068a0f1431080cb0c3e03140e58027054638c408180f7005235140e680dd08f2113400281dd00ae17d4006847709d2109c215869b05663a9403e80b90cce1cf432f86ed090612042a685510fe20a0c04a878d0b7e1f0e58d8d7515691e36521853314251a6e002800d1c62015c5cf8b53167e2ba4566807d0b1e08bc2e6c33302de17344c842b39c62037400281dd00ae1a6c378807d0172199c335873d0e621bb436d848114a614b457582b316811bc65aa858f16591a6e71880dd00ae171403e869a8b8b2d545968ad90c5e0ccc4c842db84de001458382db01ba11340ee8af10b1e1e346f2846d160a1bc42e2478d800a015c4e48903153d1bc60028b0715e2163c1e282db01ba11e42268057001a11dc582862f100a1a6e05c86670cd61cf439886ed0db6228a327cda30396009c3274671899a3a0a327c5f70bda0cfc133464d85ae2cb22a7c0831a8a072c00d81030a9e0332325c00501b2034406e8b15156235d458045d9899a3a0c56545cb80663a1a2a7c0e901e207ca20ac3cf0dd2194a1c2c4691a0d01ae002861f0c422bdc5a2808300d508e61718ee2831b001430f862115f601ac5a440b5800a)) (q (ReplayFast.packedGroup 6 0x256003800916ae00142f58af70c42020c0e58103158605bc15980b10ca61cf433c8667059601fc07b80570172054c2268459098e152c5ba4009800e001402b861f016a021c692800900c638140d98095022602ac05b81f9001a11b42a585471bae109432584c7071e10ac6d18af515f62c1c5768565079e2c0436b856b0381044e30f8d25010e101400280570bda18842fa81131a8e055c57d8ddb01b6368c0e5807d005210a4213844d08c611b421580b9170a174c27486670bca14fc317873d14561bb429684848227187c692808700ae17b431085f502aa044c6a281cb056600a407b81030852109c226846308da10ac2748181031a071c05c807d00f22b645a98aa71aea1f8a0e3c0570cce19ac39e87310dda19f40e08ae50bb22e5a0e0c5e50905063602b8b5515d60b6c5674181839a00140ee8b6515b610e45608b4316ce18bc4d7803302de01f41418e0311ca02745544113800a015c57a8ad11b0a2c1c06d845f0172199c335866f0e7a1cc438786ed0db61c8c0898dd7071e0f3c26384cd0a962c120aac00500ae368c57a8d85160e036c22f80b90cce19ac337873d0e621c3c32986ed0db61c8c0898dd700520e3c1cd8af9006e3b12089c005160e117c57a80db08c611b45808b05038214fa04ac46f1d45002630f80b51a4a001402b8009015602dc006846d0a96375c32584c7071e0e6c6d18af915f600dc20a806c8013001c6e1861f016a34940438405000a1884004815715f62cd406d8da30396040c3274009800e02d4089861f1a4a021c2fb85ed0c4217d40048da303960d140148429012a118c2368ae516762e645cb84e9066618bc266897e8013370c0898405000a015c5838af515e2289c22f80db082e2dfc004825c8227187c23785d6816b00140ee8ee7016a38143f68da30f1a3b9c05a8e050fda188404181cb0206001c1598da3000a07741408e3102aa015c0898d4715c62b245a6803302de01f40c080b9089a37dc6a48b8d172234041c58e288303015c54a41139dce02d470287ed0c42020c0e58103000e0acc6d1800503ba0a04718805700fe044c05c845908b6113c5cf853d1731044e00281dd1c0a0d4402b86670e7a194c089859b0b962afa089c6670e7a194c02b85cb159d02d60aa8ee7000e001431286211cb6044c0418da31a8a072c08180b5040207e40068adb15d62b7c5718ad308e2152c2a38d011aea134c10c8ae5088e2a7457385e5086237f442840b5800e3b9c0aa8e5b0226188404181cb02060acc6d1869b1dce396c00381550226020c6d182b30c42072c01380f7020602d42fb85ed068a06040c683df08b2116c227855d173106361b0807f0c42020c0e5810301ee0acc6d180570172199c335873d0e62194c33e87eb031a071c0e48ad71d0e2af20e3c07f00ae02e433587310d4a199c39e86b90cbe0a9400281dd05f216fc7168d5704be102c001822b0666024c56a82b91539063602b8adb1582173459741818c42020c0e5810301ee35140e68da307aa194412b4113800a2c1c3f68af515fe2bec578807f08b6044c100800d1a262b42089c0db010a00140ee80570c3e188405c86670cd61cf439886530d721a940c08ad10666044c12d85bf045215120c0c0db010a001430f8621031a009c08082a105462ae415280bf01620be40b58181030e17945768b031a9e2c020c6c065010a001402b818d1c7e01a4577802f006e08cc016839915f10636032805702d605841958ddf04b505567738007000a07740aa8e050fda368c15982810f1a1fb431080830396040c6d18e31078a372402b82df031a1f245a6418d8c42020c0e580f71b4638c41e2800503ba015c2f685f500fe0d4405c866b0e6219f40c6854b0a8e131c2728561038e054a0c6ce3100ae01fc05c86670e7a194c00281dd1b46188404181cb020635140e684670f9a0634377859b07161f0a16fc7ed0c42020c0e5810301ee368c1e28dc9000a077402b82df00fe02e433587310cfa0d441bc859b1d4e3a0c567437980ae2afc3388b5286a3102457542df80ae2d345718ac9172201f40b784cd10150a065af8b430b362d9a0aac3c51dce001c0028e5b06f2368c0aa800d0c9602543e64155800e3b9c72d83790c42020c0e5810301ee009c2f68da305660f142fa80b5135a3b9c72d800706f2020c6d182b30c42072c01380f7020602d41e28dc900ae0d4405c866b0e6219f416f8ee7000e396c1bc8da306a2188404181cb01ee17dc2f6834505660f146e481550b8a0d84152828086a317d42f683c509d201fc5c98ae3172202a426687e68503015c3f982810b1e0d441b681128b8b2d7c7118adb087201fc6b1415586f2020c6d182b30c42072c01380f7020602d41e28dc900ae05542e2825700fa39d205ac61f0c42032c15180b486f30f146e48005160e2bd457f8af10b1e1f4c0fc800d15da340458089c70bca0de453647d38b1e01fc0028af501b6015c19681128c9f2b7c3278ac48dbf2bcc2cc81dc8d372ce45718ac90c9f0ccc0b787848c9700142f685f5040207e40068ad30a96151c2a7c56109c90ace06c80db1b423b7a0aac39508ae01fc6e186210106072c08180f71b46015c05c86670cd219ac39e873f0e62194c31e867d0d4a055415982df95ae2af46ad8e828567188404181cb020603dc6d18057045e00440198ab70666) (ReplayFast.packedGroup 6 0x3d423380cc82f3002431080070c3e021416e82a300d602560028a8515322a346818597152d002631080070c3e021416e82a31392001431285f70bda17d41c28447012a11d42398009160a2bec57b8aff14fe2bc45808a9f00d610c41a28ad109d20ccc266895e8013001c04a847308ea18944e48385088e188430f808505ba0a8c13e80050bda17d40048a8b16de2dc42178b7516d601ac218851515ba13a426689d8812b187c16e85da801301ec00483850c3e001c04282dd0c420a7c15282a313920ad413e8d511af637ac045806b012a2ce45718b83171a2abc5c882d7066603f426680d71ac502566bd85ed0bee0d146a8807b13920e14310861f010a0b741518229053e0a9415a809501fa395c5cb8b8916522acc05ac395007610c406b80930022190433140958c4a111c3108e9915ca2a74218899f13ca0ddc4b0408b800a0034548406b804e00742fb85ed0bea0cf40b08169033a137a006c005150a2a4c5418a7905ae00ec21880d71c1e024a003c61f0c42001c0048e7d03fa07ec2ea8b6f16622d145348add1a26166c5b581790b1e06e44e2400980122bdc6bd800c801335ec2ea40079b0a001c0048e7d016a01ac045800507de2a2a045c5f70bda0d1404a861f0c420d5c0458b3915c62e4c02d822f01fa0ccc4ae89590c5e171c5c8826108e2152c35484c70e1e1a040ac408b8bee17b41a28095078a0d5c0d980ef01160cb40ef408b86ae187c31087a50f4e254c4ac840d0a2a0d442cd840f01fa2d045cf8e91045e152c263864302b219fc33e87210e621914359868700220a240dd802f01160a940e6809f156901ae05a80090bee17b400383450c3e01ac5b78b3116d629a456e858f0b362d62035c5ed001202d473e85f7000e0d14310835700d62ce45718b9301520ccc4ab406b816a002473e85f70bda001c1a2806b0392119c0e341c98bda17d44d641c786ae06cc31081c9038e254a0e4c1c903bf0cbc56b41c98c3e18841998adf15d60d4453941c78c4a187c3108959081625340e0c3f9088506ce002861f0c422a1453e8eb7153101ae1ab85f70bda0d14716851500d62e7a05ac0091cfa17dc2f68007068a02540028a87168a2d345968ad916aa0ccc22d80b5078a0704238854b098e190c1f48005150e017c3128b4f01ae2a9c0408b7703660f9422141b3808a020407781b283832d4c747862f130902d65aa861f16921bc42ca898e8013002436f8afe80130b8c003861f0012177c2fb85ed068a17d46bd84e9016a07045b78b3116d62dd456e84cd0a2a0cc44bd41c18bea17b46bd84e9070a18841ab8e2d1d32070459c8b8317220ccc2668950838317d42f684e90c4a187c3108e990a2a2cfc5c4833312b2254420584cb129a2e6c1fb8442816b17dc2f68345000a18845428a7d1516340c2434009870a0b8c2fb85ed068a0014312861f150e2d145a68b2d15b2017c0778333001211cc06680810f721ebc223840b0f51002656c85ed0bea35ec5a484e916a6133428a897a800f02d40038e7d04f200220d9c2fb014506361ff847680d7166c5994009800a187c3108a8515162a4454c83570b3626dc6818d1314e62a32003cd07000e03c400285ed0bea11d4239800900d629fa004c47308ea001c07880050bda17d40c6800900d62a5a0c6c0f1000a17b42fa8a9100d701ac26f81818332007e28382268013113400380f1016a02546c2851500121cfc36c870b003e066403584c70a76055e2a6822680d706640308420803f14542398d5108ea11341c28061000a18942fb85ed0c4618845458a8d06ae0e544dd806b136214ec2b984c7003d01ae29983ce801314542398475089a03c41c286250c461b94004819900d62dc45b58395082210b45b483f70ae6089a035c4750d5e1a1428a861f0c420d5c03585af136d00263578005150a2a2c11783570b320a42003c385012a00245808aed01c2001c68340099a0e0e1405a80951b0a113423a8473000e06040ab8009163203844de4157971a0384589400986ae055c6a886230c4a15dc2f686210bea145400489bb13621fc439f853309be1b640ce8849041e22d4588418196e2038458740098d5e1a141ab80091da5055e0028a8101c22a4a0aacb530227145431d40b5800a09e45434095812a0b4c1688b30812b19345a2400788e6354423a844d070a361405c8007012a02d46f88af6816b11d400280b504f22a2a05ac32b1c5a3bcc28a832d167d025622684731aa202e433587310d4a031417180950d8e2bc204ac44d08e6354405c866b0e621a9423a85f70bda0cf40598b311672395c59f406b85120026005822f03862ce428a8b3e800f19b4390870d0cd21cfc342844d168a2d345798b4f16a62c2c28a85510a76131c1674005800e001405386211a7e0012003cd73000b001402b861f0c42001c0048af716ae17ac0418da303960acc013802901ee040c04a8b6f1a4a10a42138b6b01961134237846308da10ac03582a31d1a29a45ba807d0406071c05c4095800a00242f58af70c42020c0e58103158605bc00382b303be077403f8095166238145a281b30b3629a405a811304062dd423a8ea28227015c58b40b5889a3a8a04ac07f000a00242f58af70c42020c0e58103158605bc6a281cd000e0acc0ef80b10caa1cfc3308095040607dc5ba8b0f0c7e35d455584310121))))) (q (q (q (ReplayFast.packedGroup 6 0x6645718ef31bfd02a60768e7f044d023600680070d9217dc2f6833d0b2a1baa004c00906de25aa035c0071dfa001c0aa401d800e0724003800d003a0e1c3118dc303fa01ec002862515122cbc58683df16ce044c5b2806b011a151c2a585070af602d41f485ed0bea2d6c272858f1b72299405440b5810a187c310822904560a8415c8b1e8153016c5a3408d80b6119c2388b6116b602341ca858f128901ae02d81fd00f62aa406980b90cd61cc436d806b0196152c263864315b6344c6d2406b810a187c3108d1d053d0076003800d1b8607f403d82f1003a06cc05a805f00d6020407280cd089a119c2388d511cb20d5c05481c70cd21cfc35780df045e101c5a040df8522166c21d406b800e003400e806b000e370c06f40a984862e1200ecdc30bee17b430f862105022cbc5a18e0707be2d9c3e589cd0c5e0dc420386eb16ca1cfc1a286a31a2637545ad400d800e3bf4003861f001a02141748621053e0a8c11982c50152039c00e80cd08ea05561c381788153001c0e48007001a187c04282e90c420a7c1518233058a0074002815508ea033407280a882ab055400286250c4618845448b0d16ca039428a80cd08d215dc5b0855113620dbc51941c99d922d7a006c007001a3bf20c6c0e308a602e2006c007001a06341c38d0102f106361c380071ce1037e02d81fd00f6187c31082c1031a0d5c1178e7101be0e2c55082a901aa2304144840d0c8d07061f984488367001c0bc815582aa18ea0bcc11316c9055628a838b1631037e31088bd07160aa455040a981522a22006c007001a0e1c597406b87162c22006c00702f2016c006806b02aa037c0d981c0838f113c6aa41c1808a020407686250382028a0d9c22f06ae016c6e1807b054a0a243588731065a067635280b281bf11d42a584c71b8607f403d8b43169e038c06f415588ea152c26385470a9a14ac02d8dc30c4a187c31082c1088e05541ab819d16c22ac415488c1117a102c45d419d80b607f403d844f033a2aa407180b90c8619ac54e87311236372a0cec44f00b607f403d80d7086238220aac4750a96131c6e181fd00f62d0c5538b4f01aa037e22780b91b6619ac5a48731123501ae02d8dc303fa01ac0aa8357045e044c5cb844f01da01ec5b280e3017219a439f86850d5e0a2415284d91576073456680fb037501ae31286210582111c0358357033a037c5b08b970552145445e419d82262aca06fc621086222ec4cf82a90a2a2d92035c5f70bda18845538b53169e1454218899f13ca0ddc19e8960801b001c0bc8dc30c4a188c006806b08ea151c3e7854a80d7039402d81fd00f606341ab822f01be19a439f86850d5e0a2415284d900d607340df81bb01fa3a6206fc08d16c22c545cb80df1c49023622780b901c60384586406b808a0394040805f0c4a17b42fa84d9014607b42218101032a0fdc1f28d78801b188c00386250bee17b422381ef00d611d42a3854b0af613541a2800c80d70b0431286230c4215dc0c6835700d61454447899f136222f4046820d1541063672c8b4282f3370c0fe807b000a2a145498a871512016c071844f06ae08bc05c86690e7e1a143578289054a0aa41538a791506020402580b51576039c53d809f01f607340dd40b5800a02a61c58a808117016c70f400d8c4a188422381ef01160d5c00480a906662cec584800d154902a63108ad315ca003454e408b969e2c2c5968aa715b210c40e88333111101ae3108ab316322e5c006c1d108622232004c61f0c4225644a9840b1299001e002800d14fe0fbc00380850c42187c16e82a3003a00140068a7f01de03340048b0715e22bfc57b89c90c4a17dc2f68afb0b1e01ac1a28ad1066606344c884470c5e119c582406b8bda00240068b0715e22bfc57b8621000e187c04282dd054600744e486250bee05e40d9833d088e0cb40ce400d800a003454583ef000e09f4006842f056a2c8401d8b3100b600246f78a6916de01ec72d86210c3e021416e82a304522dac1ca858f00d62b7407e81fb002218f439f86690db202e46c080d701a618fc5ba406b966200245348b6b0b1e17b40028a8b000e09f42178b6f0c42187c04282dd0546009c00e89c90c4a17dc035833d036605842238b71032a066421881f103aa224a006c07b00121884003861f010a0b74151801d053e0a944e482b503fa022c04a83ef000a0034548409581ea1194066400d800a2a6422d8a8500b60032045c1fd00f6002431080070c3e021416e82a3003a272431285f70bda022c1a280950366111c05a8b3915c62e4c0548333131e16b44b140b58c4a2724223808505ba187c310829f054a0a8c6a8822904fa02d40ce81df0c4a111c1998ae5153a2b7c21889a10b1e0ddc4f7419d939209f430f818d038e26540ce8b3a831b187c0c68982838f187c2c78b85155a067621889650b8e25aa0c6c98f0816258a05ac07b15d62e647088e39171603f405a40958c42001c30f808505ba0a8c00e82b513920a7c152800900f607f404a80ef031a033204acdc91aa20014548800d03660252045c5ed001237246a88621000e187c04282dd0546009c00e829f054a272415a827d0c4a17dc0bc81b3088e022c07780cd067a05840b48195033a06642a081f103aa071c1968995167a2cec5848553112210c477941c78c42222c1b788868367) (q (ReplayFast.packedGroup 6 0x8bc06d82a9053e0a2a119c07d05be0b340fe835705da08bc119829085e32eac0e98ba285db01f45f78c11055203ec0e9828d02f206ea16fc06103262372034c06905bb316464b82b999660ad603d835705ae08bc15c406980d20432107c5830059077e31b862c80d30b34133808d00d2083c0b581df00b60b6c5db80db056a399435442db845e01f4166835705730a44358873105710b3e06d828980ae2204358420f83be070c030828911ba083a144c2cd00fa08bc1ab82910d621cc432b805b01f606cc0e78bbb01b635b2107c38b181901a603e82cd04ce0234034822f051205ac0c9820f0e621ac41488357176e302c159828505690ae635282b580b63a12159c0db01610a26117807d059a01840b08027002a03dc085810105122bf45db8c0b01b600cc14f828b064a0a941538255189d0a7e02d8eee8513039c6a981b280d3039c03e82cd04ce02345e18c5300ae036c0fe8357051205ac0c98c11006603ec03486530e7a1a0c35681bb039a05f2144c06102c20404608803301ee0d5c0fe80db00ae01f414081cd03763aa4343428181ce087a133c08d070e31641338c9684fb01840cc816084cf32cc16b822f01be01840cc8d1b02c2073407b81b284c303dc08081b304af095c0e881cf17bd095e5f581d31819090e03e835705221ad4387866503660004047423980760902119c6b10e62083e352805b059a3a12101c28b0d6a1c3c3328d53011d08060e68d1a83f30aa41538bec836701f40fe8357036606ea0efc38b18cd07762a88cac83ab01f434c86950e421cfc3598685091d071e6f6828c811b02340e38c9b198a316c65a8c3d0392072e1c68c6e839308bc07e81fb00f60b2c02d81c917ee0aa414586b10e621a9419880b2839308bc165805b066202cc35387210d4a19fc39881510d6205c41458c17054a2aea0e3c38718b2325c6598c3900f607f41ab80fd05ae08bc14886b10d6a1cc4387867d0d1605b40dd816b0412073463680ed043d07061c58c6a82b3035402d822b056200ec12d86a90d421c3c39e866f0c92199434086b901720044049815905f20f1c23e8cbb07d232f20c0cca907d2329a0b7c2cd02de309c19981c1045e01f402d80e501661a9439886b105160a940bb8171030231320e0c33304020b340e081c3871631320e0c22f00fa016c07280b30d521a9438787310d021ac40a8828b01f20a940c0cd4b181505be117807d059a0d5c14886b10e621a9402d82cd016a02ca0b6c1fd00b60ccc6ff41558aca3452046c08d02aa316a038c0db00e10236046816d192e32545e18c53186602d40b7417d80fa0204148828d045a0a9438f8c8082df03f40fe80db00ae0d5c03e82cd02de070c0dd81cd030232b40e0817518ce039c0be41c183fa036c02b8357059a37fc33c873d0ca6015c03e8d9b0e1e1ad4248829082fb05ac0be81c1195506060ce8d6302b214e4340818106f5067629b85351c4e0dea0b7c05700fa1a1c34487310e4219f43598dff051a05d40b782a518ce2aec608416d811a02d416b805b02da2edc62c8c57184e036c03e822f040238ec0598785189a1a940b7873118161ac455d82a5051505b616b805b00f605b41ab822f05221ac4398819c82db05b465941c18ac208820dcc06507b905b616b81fd186e05b45e241b3852205e654d8688811b02340aa80b502f206361c38c9683031c3c365417983fa0b5c1c38bc718722fcc0bd80d10f0905b606d8e4682ab326c6628bc9187a0b2c06d817b022707ec1988784821b0e1c65940df870e0e2463640d3816a0d9c71540b5865a0cbc619408d98a6316c5db8c59184e0b5c19980db02f608043c2400d8e7a1a0a004c08d00123bf45b74009801a06b42fb85ed1b460cfc0ee80830c42072c013801b001202d47028b450b3629a41768266816b003406f8d7500122aac6a281db158600e40d685eb00b202345ab80051516188404181cb004e073403f8b31066202d45a2836104ee37ea05ac2cb01aa02cc1548d4c801300346d1808d01be35d40d685f70bda0cfc0ee810d016a034c1978008821b0e1c56d40df811a1e2404683871ce1034e31281c1088d02d603f8d4503b607346ba8da3000a2a2453e8d9914f229ec1668059040200e405a808f0cc21cfc33481c701722a4c22c8d01152d02d600282a505520d8454340a981f205b40a84009801238b2046c00d04f20232004c40b001102360d681dd0106001430f8621152208e454c859b150e0b741af82a2801b0034002808d04e22a2a046c00d04e20234002838715110236137800c80d7056c086401d8c8e0a42006c00d000e0c1a006c007000a01ec0068a8b16de2cc45ab805b059601ac103801d14d237bc046863f01c6179405a81c70cce19ac39e87310dda19f4054816b03322b741988dfe816b29a459881fb15ba344c5b58b230b1e06e44e3408d800a2a2c5ab8b310bee17b45ba8515067a0ffc046401d803a2d5c59885f70bda2dd428a833d1dd202365ba85d5000a2a2c07682cb00b601ec5b8818d0cd219ac39f87310d0a19f40468add01fa0cc40de8151039a05ac10f408d81da017c31286230332059c11381810ae501ae00680070f11007623a8ed4801b01ec003800503fa370c006801d00d634040468a9116722d7c5c98b8d00b6115407185e50172199c335873d0e621bb433e80a902d6) (ReplayFast.packedGroup 6 0x72e1648abb016205bc1528bc302d6064c06d8c3303f6366c1e28e1d1a420a2c32c80031c6d054671b8287078902360468bc301b601a423681511822078c0b782db03950546640804b01b6039c07d8033030a38dc32986550cba37740b9841108b60b6c0e6811f02a230cc0cd8cab0966329423b82a5014610ac21f8ca908fa32bc241c5e508aa120a23ec2ef070511de16482cd05190b6e3298ddd01ce0b2416d445b850207340a88c3308b605820a8c033030a036c71b865502e603ec08e86531afe07ec1a3815088db036c1648035054e08b41a1828b18221ac40b78d9702d638da046c069016230442338c33011a038c1ff8ca888cf09f422dc10b07170da41bf434385920a9c01f80de831b158c11240df845a0c741458241085e1ac2034c069031a037c62c83431965090e15782428687331411782d306ae0cac22d410d83a6119a06fc0df021a32d215cc0d5059600ec11582b104b61a8c4778201011d037e0c682cb01be01a4195822f05722fa4154834305150ae611782cb06860ae21c3cdd1002d0ae6148828b06ae0aa45fb40df831a037c66282b918b105d60ba83c481bf037c1c341c38566304c0b7c1e30501037e0c680df00d20cac0b781c3179231bc00b8d5f0cb6062c03841c3845e0b2c19580170d4636fc14883570385072e0b58e6682df08bc165832b03962f2400b86a31abe36fc32d828b054a2aec0b78c1683970cac11782cb002e1a8c6af8dbf0cb60a441458357054a2edc55d8c0b02df061415940df82de072c06f8cc4839705bc0c680690656072c635838b1969072e0e581c318b5119e07d81b2839708bc16580170d4636fc1488357039505be0c68069065605bc6628c5919660b4c1ab822f08b70a441a1c6b11ba2096a19dc33b0be60d0a0b7c16f070f0e1c65a41c981c60ffc65e405d94ca01720e3cc1319060ca418e840107f232fc1b08cb9031212cc417416f831a01a4195816f03320e1c02280e5045e0b2c00b86a31b7e0a2c15280a308561aac20881c705ea089c2a6848d091233820b7c18d02de30f40e48c5a88b3365c036418d831a326a038c05700e10676102819c84870b4c12141b385a606ca0fbc2d70c8501e603c8e02815307dc054409580ca0252209c07911510f461688dc480db015c036406f80ae01ba0ddc07b0375096e02d825a812701e4049428f80fa0a3a145c07d051506f603d81bc80bb01741e8408f80f2023a03fc07f08250f3e02e83ce87a701741e941bf80f606fa12ec05b04b9097e02d825e82a701640a9415180b20542048c07901210a4603e8290851b01f4146444f8e721caa21dc7390dfd10e63a0868e885f1cc434f44298e6219da213c73d1cd50f1e39e83c6884b1cf438e44238e2e1c52210c7170e0d105e38b8700882b1c5c37d43978e4a0e5a1efc74507bd104636686f2881f1c8434c43d58e7e0f52206c73f0d39102639785e8880f1cb42f443df8e4e17a21cbc6d1072d0046324801087bb191400843d58c7a00421e3c6390021005e02d8016878b03f402c8d6a870b013c693437b810e108a051c08101450c9e301832686f3187c2d142a3810a0a8a14dc08505350a76042829c8543021415043658c420d921b3c601097d0d8e30f85a682c301840b0416780c2059a0b4c06102d1028604080a0813f020404f40a5810202920b2c06102c9058e030816286c31804262435f8c0213021a8c60109790d1630084c2867b187c2d243338c3e1682192c60306490ca630183288647180c19143078c420d9a176c62106c5071604181c485bb180c68f41a380c633da0c0c005152102c60f1819f050102360348c53011a068c655816b01ca03f40fd8c9500fa060415284d9039a02c43988687059a06ea058c0fd03f6016433e80b102a601042658ca507ca329a05cc67f0e4219b405c418181ca02040fd8059192e0b2403e8181039a0b74145800301621cc433580b885bb1ac439880b100820fe4652418181ca0204164807d03020b6e0be82cd86aa0dfa0c0c0590d5e1cfc33480b9830202e2046c0e50102325c64a808d054e0702133c563044d08ce1778de28303017c22680cd05de32bc22a845f0301023602f81fb00b2023411681c184ee32020c3c2ef195d02c60b880fd03f6016433b867d023a0d1c6ff408d859201f414586af0e7e089c33486bb01720be422680cd05de32bc23085e5195a15946544069811a01a464d80b103963312058ccb5045e316c03d8cc505960b7c60b80b117ee0354154803903a637ca058cc5b05be305c65a822f00f6331416581c11792036c058816b046502c616f8c1718b607045e48033198a036c07d8cb5045e01ec165806102c2059c01380150502073413381ff19ca135467181870162194c32a873d0e7e1ab433a828b023a0a94153831904aa321a133c03301b601ec165805b04ce061c67184d709aa336476d8ce484cf036c117807b059608ce05886530e7a1ab473641c180f632d40e08cc4838f038c1ff8ce08383066413e810b05be305c5b68325038206242008ce2838302cc1538277190d02ce11782cb00b60a2c35887310d4a02cc1a58347106901a6046826700d20b7411981c3038e0b6c0e041c780f60b3464a8bc318ce2fbc1ab80db03a200c415481c6846708cc086429f854a0c6412a423385be0b3403e82331816314c5db8be90066))) (q (q (ReplayFast.packedGroup 6 0x31940258157054a028c21580db045e0b2405c8c77087e31cc01b8e370ca6377416682908173036c1648e670ca619746ee841105220a9c1aa80b918f901c61958071002d02ce0dd81790521019e01e805900d2039c033816b1b5a06140b580e7000a2b1c0c88c1f0502079c113856f0c59019e06d822f0592019c55d82a505120a2a033c0db00ce01c66af865b1ccd019e03380b30096039c11782c904b6367c19580710ca6195432e8ddd02e610441458291054a0d5404f80a306fa07341778239085630842c78c1b054e0f9c60e42a781b6120a059c0e307e630c40c982ab0165019e03382a71abe196c03842a78096039c0ab82a5013e073455d822f0592096c19583f300e219540b98459181208e607d803303f30d1c08e4157845e0b24167828a80cf019c13d40e381b60b2415383848167036c11782c9070a0a2c60786b11b2e0aca01ec059007a02cc11782c901c6055c5d140e384ee038a0c0c22f05922ffc0abc2a90301038e11782c903f20602059c03d00b202cc5dd848f045e0b241538180816700f40b5805901ce055c07180b317ae05bc5d581891a9e2f62059c0e301ce01a40b58045016608e415280a30dc62aec22083cc8167038c05982bf1575055e0738069010200f40b5805905e605bc5d583431782012c11c82a5014605c40c48bb117b2353c030842b00b60b2403e8bd708b20cac00b86ab1abe104423b8bdd0bca11540ab848488ef0bbc066844d08ea1bdc0ff8bda88b3042c0b042f380b209dc17944419576039c0b58045183a119c0c48335044e33d4192850704aa009c0b143cd983a05c462442f3880208e415282a71576303c0c48c92847308bc164818185161ac46e8834904b500f601e80e301aa06045ff83ff1745060601e80e303022eec1ff8c7683030bcc03480590472038c5eb8a8f030202ac067822f05920a2c35886b31ba2237c12d832b07e62ec416f8bab01f606340e682cd037508e6179806901c6016411c819907fe0e2a17bc4410ae20fcc22c4239845e0b2414586b11ba2096c195805f0102038c06782f7044e08e4233838a8473122c11c887287170fcc624423985de0cf2059c3ff183a0d0c648403d80b208bc16480b3007a2fac5dd82a905161ac470e8dd10cca096c195823908ee0fcc615810102c108e65f582570716303201ec22f00b60b2403e823917460aa41e8828b0d6238746ca8dd10cca096c195848705be2ec40fd80fd02a61bdc26383cd089a2f540dc838f0732004401e8bd0890f2e8c178838b175508e611c8277033e08bc16482bd03f20a2c3588dd104b60d2c415423984ee08e217ac3f317c508e6076822f03f2121c17a8489033208e2244c227085314840f842f5845e07e42438d1b047308bc16482f505161ac42178dd104b60fcc1a38c3104722f8a1c5c039011d02ce02c8069016610a45dd847709120e2c247c27718c90e2e11782c9054e0a2c41386b11ba20d8c12d85fb06560e2a244c277057d11de0ca82f88853039c0f1821f033e064c1f98bb081670164117806901662eec07280450852121c1528476890f0b242e4828a88530114072842908ef362c051852703d910a611782c9054a0f4414586b11ba2096c195834708fa31f419e837f0b860da4186894885f30fcc61540b380b201a405982ab045e0b2414586b11b7e374435d825b05f20cac23e85e317b902ce059804501ce0a940518d8b03ce10a2236c1ff08b7117437b410b804e042c192825488b32b8c570862c88530fe41ff844287e70cc400b878f078902e6177837c816701a402c822f05920a2c35884291ba2096c19580b906620d1c05980fb06860474020827707f2323a059c07d181206640b080b302160c9205cc22f05920a2c3588dd104b60cac6df86bb05f201f445081cd1a360cc457080b9189211f42f28c4a873f06ec1cec32b06aa0df21c2c22d006a02361458eed1c6d016602c808c838300ec1168093811e37a4145408d871a319a02cc06900b22fbc06a82a9011a32040498c1103a600e404786631b2e09dc5e181851c6d024e5f780d505520b240e08bc300620e140b58e370caa196c47786bd012616cc17c43858062023464080d505522ce459b83f3017602f405f84591866040416f816306720e74080804f070a088c68884a30a3a140411a85ff06a20e7c0164459806205ec0a8c15106560e0a1f9c031043e0e760e6808f08b2198a110c0f30441070604681c0850f030c1be41cb9dda01b2046c0d505520b2401d822d05161ac470e8d971b2a10bc3328241011e07341a68347078a38dc6198d1b17850166046832b00d22ce459b82c90396304407d834319020a1c0b5805901c6036c6548bc307fa06646558c33078a19ec0b98dbf05e60a2c00180b9039a047c25983f3194902e6073818c80b305ac07d832b01ce0204164807d00b22f0c0198e370ca6195432d8d7f02e61af41e28c3300c20ce419a815d02b6066c655804b02d6020459c8b370172073408f84af096632940c3802d095a08d20c3c39f073a17fa05cc04b01ce2ce459b809f044a0a941b4856305f232a42f28187070101660b5832b033230cc02c81fb01720f12143c32b039630440738b39166e0b2403e828103ce0a1c5e1805701b600cc0c28e371b2e089c31685630ace32a465682db83fe114c6e042878656072c60883430381) (ReplayFast.packedGroup 6 0x30e40cc806901620a042338c15039a0cac07d80170d4605cc01c803c806f003c6598c9718b20fcc61c8037007e2fca008c277192e08bc03d82d100b6321401d82ad03820fbc1fc828b035e33246638e1d0722004201fc22f05a200fc19580170d4636fc033c28b055a00f202cc45108a6332426e8cce807f0b4416f8c1503a6070401ec277190900de0078cb3192e31641f98c39033203b4034822f00f60b4402d8b5d16be01140588281182a073407d846706560ce419a8017064a1a8c6af81731b7e0a2c15280370dee07fc6678039190a0954013823509b6058a01cc03f063a047201bc08116ba2d7c0ab82671995003e02c805b059600dc62b807b001e05ac01c8bc501b6062c0c8817b030a31ac65f8c37182605bc0808bf102c6386401884d7198232ec0ff8eda807300e4635818f007900e601c8bf100ce30dc03880ed02d60cac16f81671826062400f8cbe80cf05fc01ec401197d00e60b580b10125003e01b800f071a31aa007c037001e036c0e48bc4801f01a402c803718ae0b2c01c8bc5022630dc01e8bf1006238dc32986551ad223bc0b98067016e07fc660800f0336064c65f8c1301f6074c08e811f011e0c6418e84b3054a320c65c8053068e096c1148254801f2f140188e370ca635a437482cb022630dc05c801502c6058426384dd065632ec12d800f079d02e65e280311c6e19540b988ef0ca635a437482cb022630dc05c825b0452003c005822b19060554609810102c6131c26e83cf197505565e2803103a6047414f808e80cf2f140188e370caa23bc1658113186e019c0c98c1303a602442dd808e80cf016c165807b178a00c471b8653084e11340898c3700ce058c01481b91976114422e8cbd02aa3302033c0671982114c22e8cbd07ce32ea033c44d09ba32ec22f8067198502e65e280311c6e19540b9832b02c20b7c07b8c1303a607e201ec03700b20b2c62b8039178a044c61b806100d22d345a5808101ce00f405b81ff1982035466180b90326304c01982b30ca619546b48425033e097c2c78cbb08e213740dc8029074a0e8c0b48339066a17fa0cfcc5701f601ec165819f0b9e17946808cbc833f016c12c858f07aa32ec1c78471047106061cb840681732f1401e81ff19822d345a5828103ce02e206ac2ef1a3102e631685670c6d00f607380810596044c61b806100f6016c01e819318260acc3298427089a02e40668cbd05de330c230845f198232ec2b28542807b039c04082cb022630dc030807b00b60dac0e1816f0502194c32a8c13039a0034213817301f600cc0de81bb089a047408f849b019a0c6c177835b19861b1423081808073016401b8c5700722fc401e81fb186e071c06a415994ca0f4a06ac19902b100f601b803917e2016462b803d0332067c61b80d5182500f601b803917e2016462b8159007a071e16f832b00e30ae4038403d80f60b2c61b80fd0079056613b8c5717e2304c0e980ed19060af415884891029035607d807b059600f6198815900e100e60348059006e315c16580b1007200f40fd8c370332024e14081e704ee071a01ec08100f6016c01e825b045601c613b8c82807b03b402f8d5f0dee113405c80cd197a0bbc66183e908be32ea01cc32b0662119c61b403780b20b2c117803705520a2c3588dd100720d2400b403980b208bc165803705520a2c3588dd11b2e0354044803d002e0e341958331189a309c16f8c0b00e200e45db8201012500de01e8be905560b341c68036859b05ac0b78c0b030a06245db840118c10aae1c68059007a2fa411782cb189a0aac55d816f054a064c1458c270d620cc41c342ab807a2fa46268059059a2edc11782cb18160acc3298ddd05560a2a166c0b118160d0c13b8c4e8593154c733869704290a9e19883c483830ab40e040938552024a02ccc5300b232520e5c03301b207d403d82d11c6e194c0e580bf0119080e69083dc82af055c22880651991072e06e82d100b638dc329808d084e031c0ab41818842145a05cc0b908a2019465d4037806e31320abc44d08aa03ce06682ef19a102e62268455019a0bbc661406785de177201ec38d006f016411782c9007a036c01b806717d60aa4018828b0d62365c0718e3680cf00dc01e80db00b20b240348067017e03cc05c816b011a194c71b80710062064c17a40b981b608bc16480b902ae060410182a90062072c145420380b601f40c8817b18022f8c16f81010656386400b8c0302f3374416d4157845e0b240bc82a902ae377414541578ca6036c018806c8173036c11782c90172399c3298d691bba096c145832b05520b7c17a40b9859201c4329808d845e02e2038c0db056638dc0188bde80cf00dc01e80db00b208bc164806700e205ac0c982f5055200c4046407181b608bc02d82c900fa080c038819102f630045f182df02020cac0b18e19002e135c6018d5f08da2ff2038c22f0406036c17a807105bd019e01e805900ce0aac0ab423989ba06e20abc16b02ad019e01b80668407036c164807d055200c41014179830a2f7a033c2270852087a01bc03d01b601641648067006e038e03e8185181a05ac02d819102f631e4615810102c2058c70c832b09ae31ec00b8c7503fe357c22d403780ce00f406d8059045e0b240348037017e399c32980b99ad2377412d839d052100de06d807101c6)) (q (ReplayFast.packedGroup 6 0x7540598291001608540008dbf0cbe382c23d8090800f003c003804784f22eda01dc3891899001e01b822f001e001c02b803b008e090c5e4404785a2070403382d1038209cc1c48c6480770224168822f039a074412b8bbb18de011c1ab82910d623654217816d185609840ca82730286319418c803b055a090202bc2d1045e035402b8bc906ae0434045829117562ec435880b105bd015e16881c100ce0b44117835703660a4407b86b11ba2015c049827c81ab0224168822f039a03545e482f106ae0a443588d9502da2ec40c9821e81ab03541f98d1b18790356168822f06ae0a443588dd11a36015a003c03705a208bc03e805b001e001c06a804d00222f245d18bbb06ae022c04081d505222ec410a86b31b7e01842a688df1c1606fc226852f17b6348c0668bd505c6117c5ee40d5800e00dc117801117922e8c0d9808b01f62ec45d580d3832636b2058cdd101270cac00b406784e6321a02cc22f011d001e01b800700ce01645e4838917750166168822f00b22fdc047c357011e0a4202cc05f009a0734168822f00fa016c0408d8b054a0162047c6b11ba201ee196801680cf001c0e6803705a208bc03e805b00ce2f245d1835703fa020414886b11b7e3654705816d089a2ec4034c0610199019e01b82d1045e019c5fb835705221ac46ca816d1a362f8a033c2d1045e362c152828b0d6236546e88d1b003a015e05a8016803b0a9c61e4007839a00dc007800700ae2e8c17d801c80af0ffc17182d1045e016c033805717fd019e0e682fb1b1501360fe81f518dd00760e68d8b013e2eec02481cf1755001e00782e305a208bc03e805b044a01342b2800717922f745ed835703fa118400e4007801e0b8c1128565000e0b4403e805b1a360cec0338bf7180a300c5f18357016a034c230819d03ed019e022848d01410136112800f05c601f4033805700d22f240268bdc80d315341718d8b008a0a94050828b0856147c35b844308220f94240845508a233c2033cce117ae0d5c68d833b016a0c1c034405780fa2fdc602804d86ae07f422a801c806f003c6298c9500222f0c01b8bef009a015c06880311c6e195447782af011d015e17080d1006207340e881d318ce30440788105043d01360088bc3006e2fbc0688031192a314c64d804d0016194c71b404d98a632540088bc3006e2fbc0688031001e38dc0e88c6701e2073464d81fd06ae0b4c068805700f6194c6ee8427051a0a9417f80f105c632bc22a8461195232b42b28224806f003c074808100222f0c6298c95009a319c06c80370006326c1708067006a320415d82fe80cf03640fa805700f638dc32986591b2e35fc006840f042a019c61980fd073e05d2033c061019a11346e082d5195e038406a81dd1951000e00586531c6e000400181b280170d5c169800d1bba019c0058290806f036407481cd039e350c6088c81009208b401a809f1c6e0a9432983851bba0b1c169828f006e326a026c00f00223254629804d01262f0c07981e3182203ec019806701621a1a033c35703fa06ea026c00f01d202040088bc3192a314c0e68d43190200d40798c9b05c208942a6804d015a02ac05780dd195202542b2856d194e32b465584c900de194c6ee870900ce05f2026c21f006a08b402b8e37009a3044082c19302a230ca026c655081a05cc329807b01f60c741e38241048a048415283b1009903ce5e18d43190200d407482d306ae05f4076c6b10163365c037404d813e01346524093993601c6170838107060c4c1b44069867a2562033c1b50a7501661458dbf1aee382a01fc14502960414191403d8a06128c69e403786aa0e02017c2a505fd004613c800f80d2003c64b8c591966016c168807b005e05ac0088bc7031606440bd818518da333461c8c1502de0b7c0808bf3065638640b180d1002e333c26b8d5f03fe116c6644011802200dc0498c6c806f00f40384011996602c45f98037192e05ac07680f3187200fc64b807b002208bc168805b0dee3874033403f807e01640ab802102c503ce03d82d100b607ec0bf8331199a005c1fe83ed1abe332c7068cc8816300f401bcc6d031e00da01ec16b02de30540c4803788023332017c00f18b201ec6598c9705a2016c0348037178e0fcc61c8061005e31b40fa80d901622fcc0188e370ca6109c04680c3017e00f2058c08101b207d4030807b05a2016c73386531ad2109c00b832b007a03ac66581cb00b230540808168807b055c01e8ccb07ce3322017ccb307e630e416880b1019e03740688ccb17e602041f38cc901c233442c78d9f005e357c0f1865b182a00cc03740e180c208ca017c2d107a2367c1528d5f013e196c017806e81af0a1403740b187e630e4030822f00f60b4402d8e670ca619546b48ddd11de05cc00b8d9f05220cac16f8c1501f600cc1e3838f01622fcc0e981c1023e024464284af08560ebc66380b980a60f0a058c07b00b6020407380b1199200f42c7842719a207fc06a8cce816303ec03d83eb07ce0f8c6668ccb198e055c25984270362047a01bc00f192e32cc11782d100b6316401b8c6d07fe332c07081f500f60fbc2008cc9199a11442a98e0b084e36fc349828b042a0a940e681d11b162fca049c0e1007d00f6226845f01e500de0078037007a01c65f980d7007f0ffc665403d801e32cc64b8c5907e6) (ReplayFast.packedGroup 6 0x1f42079c5310f8903c61a587a681df08ec11e85fe81db1c442ab40e381ea1252070c22b0481037e09a832881bb03a415b80a281b7183c31940d98e861cca06bc3d90059034e03080d281ab1d3428c40d380ca1382067c08505ce033205cc053005902de0848168816b0a0c2e08cb68167149c04e81f281630cbc61a40af893213b425b40a589320292056c53304fe02ae2ab84230e950296276827f096e1be43a4409582620c92049c51d06a102461738382811f03ac051408d861a0da2045c30d064901f6185806880f7186419f407189460d9a036c50d06a101a630c815d067d019e14c836880b712dc20a873b0c39016630c815d0a16138a02bc49b009b34b438240478c0e1872022c4f9096e12d408783ad03e6112c10384790ab100ee10d80cc806f04cc1b340338d821a3200fc29905d9007609f8328802f08340ec40118936146a007c3e11a0a0e6c686400781ba034406d8bf4800b011405040038af218a42ba4001801e00040018279178a00140c58c6a800b09e45e2816b032205ec0c28cbf186e304c08081631c32131c26b8cc1197611740028bf10062034403686530dd20f3c1c883f5197100160788dac800700040b5800f0006004406780af000e036406e80d1000a313463b8beb010200cc0bd82b5185631bc08082e101c201a463e846502c2058c63a832b098e163c0ac8016800b00140b5801d003e2fa401b8185181500de55d81e300920aec111803f0c02158a00fc16b00e2007a00ec16b17fe36b400e40118002001c00880370316313201bc011000e000c01b800080731614107403785a2062c0714033830a062c6064011800e000c000816b001e03c4008803318be089c2b6819118c100ce019807118b500ce07882d100b601f40b5822703220cb400b8c611abe15846318453040a1bda008c00f00e2003c0008003000e0044078816b003f089c2b682b50322338a008c00f0002000c003801100e2007a017c6030c59007e07882d100b601f40b58227056a33840c8817b19c630f42b082df065633940bc8016802301c4008401d830a3072008c2d100b2061460b4007801e000c0088bb700e20b440034003800200445e180030316319a006c3a5074617fa001c00102d600445e18191195605ec619800f030a3044080816301e2007a000c00f006e000406780ad015600745a58b4d00222f1406c80dd01a231ac65e8bf10072315c0268c13169a2d2c00682e10006158c0e68224801b08ac6098033196a0cb406b825a800703ec11580030ce600346b481bb073a096a00ec001015a033c01b800f0076001406c80dd01a2007457e8c4d18be2fa40178c0b0073078c0c6402f806600e4170802e8073316c019832d01ae005a00ec0010076034406c80ad006e003c00e8beb0072011c0388bf6808f08bc1ab82910d6236546e8816d17c6024c16f403997be01645fb82e1006600be046865300dd0076000803b01ba03640678037001e020401c801d05c2011c63b82f901c2025463e802f18e9011e02481e301a6089405082f70715007601c80010076036401b822f015a00740478c6e803b08bc55d82a505161ac46ca8dd1002e0cac16f80b5003900e60078071000200ec06c8037045e02b401c8c6f181a0d5c01980ed052100e6000803b01ba02b40678037001e011c02b80fb00b200cc033804b190e037c1528039014a12341124067806609d464380df054a027c01cc1cd007205cc32a806e80af08bc0478c16808f08bc0478ce08077003c023800f00e200ea017c58f005e0f4201dc00f006e00040568279000f08bc0478bc88003003c0388007000200dc0078cb505ae0cb401d804d84ea320a01dc22b1c7e0a1412d400b86160c8a003c001001e09e45e2400381f600e2000c037001e000400182d11cce194c1178ddd05220d546b4801706563882001c001000600dc0038c5b17d200c471b86531ad201ea003cc5b0076316c168822f065a005c3518d5f1b7e196c1458e37054a00cc55d8c0a8007000401b82d100fa016c007800301d203c407a804d00ae2fdc6378ce1006207441f98067059238dc61e8c1719c6194c08081971c32109c2298ce48007000401b82d1045e01f402d800f0006002c0fe804d000e2fdc0188e370ca619546b48ddd11de05cc00b829105160cac0d881b7055a0b7c04883c7190e305c215838f023e12bc1d780b919a5001e0fe804d03fe02dc168822f00fa016c0038abb182e03ec0198e370ca619546b48ddd084a0f1c0b980171b3e0a44145857f0c2e0d640d8811f093a1ca43a385b51a5617440458ce68017003c01b800100060b44117807d00b602c4144829106ae0d645fb80311c6e194c32a86591ad2109c4778173081e005c6cf844d0656185c0058c1705be31bc0e88091042a10ac2a6847b092a3382005c00d001502c6007803700020b4403e805b00ae001c7338653084e022c673845508be33841f38cd881170b8c17f406781f600cc0e78e370ca619546b4817303f2005a02bc2d1045e0d5c1448290801703ec0e983c7037a024408f857f079212841d7818080070b441178057187a0d5c0018291039a1ac46cb8e3f1c6e30c4018800a80af0b44089400b9a862f8a003c2a505760e146434001801e01c401b82d1045e01f402d800f000e03bc07480f101ea2edc5e48bbb174601345eb835703a2)))) (q (q (ReplayFast.packedGroup 6 0x11220dbc15f036d086e177821a82b7056c1a041e385e2078a1a1c61909c90ce62fd85ef067d0cde131823e866b0dbc41b431f89520eaa18ec31305a1075630c81d48577039415d428d81760a3217fc08705fd0c261b8836f11610c1e1088c7e821304240b042ff873600b217cc5fd06490a0e141891285ef274c1b6899c850729d414189d28437186410d42f5825200b2179c30f062200b2177c31505dd0bc603180c705990bbe18b802c85db149467c802d02560d9a0f8c59103e1055604e815485cf057419d42e382620ca2170c21900050b6e14e861c85b30db442642d786e20dbc4ad425d8c0e097216ac52708910b36030838106750aee3048a24855b13dc42c400f9a2e003c20c88e085330a6427784fd103d0a6646784f710390a4646c88e309e220aa0f6c16109c902de05b81ec84ff0b4c1914267842a1e7a12fc61104aa18c212ec6110c2625f20acc34910b903ee0ac80fb059a293a100c52506cd03ee0ac820114ba09fc14c81590402297452f8a07146e03ec13f42018402056412f8267040205642d78353104a0d3c69a825c84cf08040ac82c90522056410082c902b208041a5826684fb13cc4fd426792e6260407d898c84bf0c4c18682c88403097c0acc159069e0aea0a8c13302a105662d58201061a05644a3420185120d3c10085ab126e0a241a982ac84ab0c24268420184aa08042d5827c84ab0d3c144420185220a24100825504cd0b4e12482510059095607d85ab0b7223a2100c28904aa16ac100425585a634d42d5825485a716ac1a5899685a3186469c42cd859a0b3e1a78934859b0c3404a835310cd0b2e1a588b285930d2c1a78914858f0d3c49242bd869622da15dc5b90b56242a133c5b904cd070e27e84ef10bd0356308849f0a6e035431a40998132070a055c0ab0c690a1e14385a90b5e16ac47e42b98a6214cc50a42b587760a2a159c00d03710ac627184e508e2151a157c34b0f610ab604a8868855716b44f941d5895217fa07dc53109360c3427c82ab0e0a1d2407d8d37035a0dac0ea42ab8df212dc0878324845314cc114409186d202441b242a9878e1b4c1d940e783da07c407380a281f7126c07d42a780be01840d4429f80c2017c0d3429d8c0e1834304899085330c34148c13f06490a3e041808103e10a3611381ee848b09142244289851216bc38d428b8a4a04cc2878360851329c42da890a850f0a1c2da85b111f50a1e52d85b9121108f6298823c84e70c4c139810306d10a161b4836505ce0a72140c537143109fe1a7893c840308044a4427d8b7222b2139c313038a0da2133c5ab11a9097e2d788fe83eb07d418f425d8b56097a12dc25b04b905be1d3816e84c313bc27c8a1884bf16bc455425d84ba16e42db88c884bb23ec2dd89e884b716b42d585af118d0966106820910cd095e1fd81b084ab0d4c43b42459a0a118c22542439a66155a11ec533142108ee1a58988847312a401640458a4e1cd439d82690846011211ac50909bd08ce2fc85ef09bd08be2e188f883eb179c25b4159862607d2026c159093613e4026405780ae0562114c60f0b8618c20acc49b02b1086e25585fe83c7078c1a78215868e1ef2107c36f1381081620a873b008d07de2d581f684070d3c1a3898a84030d3c53a41fd869e29820fcc34f14c5036e2e180da83ef16a453041f58696245a0f9c9190696252a0f5c4f310a5079e53885b114b9078e3cf819786961e42085c101021505a6300816881c300d4070407985c22dca018c03100f101b628e806c820b04140cb41b18a4e06c208fc5bb023d077623a82e9019907662fe834083ab0c341b241d3809e05220e8c51d06cd039630a860b0c2229ba002c0e50009073e2c1841d0665072e19b85d6839313c427a84f71409071e0e387db09e61f620e3c4f909de1f820bec58f02f9070e29381f28383148c1a241bf893612d20cbc06100ca065c27041bb97ae10cc5d241b78bf217bc27241b38c061c620d8c09d089506be087819f840e06920cec36b0149066e24c84b483330dc465041978192151a0cac17f1759064e0bb8ba6831b2eb40b88ba8830b062c0c2817b180d0626031806106160d020c0c5f90bfa08fa0bec2d904b905e636a86e682eb10f40b9c39b06f505be1d485fe81a7141c2b980d3091505b61a9884282d3128c30c85fe82cf186426f41598a62145a090c51f0241055e0ab8be5085a2f820abc4310866311a054c20301510486043808102410556293844681e316ec07841518a1e0d9a0a5c077035104862468446823f16dc3c341058a3a140403840f18b721f5a010c11f020a008407880c306fa1efc3bc8081010a1fbc0da8121068e1e2c08e87a0824302040418be7010a0abc62a411f81e2044e1b6836f0f810416040808506960414089877d023b093416141138b721eda07dc5310a3103de0188e371c02104a010c0f1004205840b48081010603dc07d8287022618a40f782df03e1044e04380091a520214082860302620c94316810d0bf6149c1b1834b010e021404187ad0f661ea43d787b909f2102c65f8ce306ae3182086c0810106148410c81ee820b0d2c1a7879281f703ec16f87bf010e02141a387a106520c9412685fb0f160d8c2d7880881f700840b08081010607ac09887bf068e1e8207bc0810106065c0cd81ea81eb113c3a440f181e2) (q (ReplayFast.packedGroup 6 0xbae30785310c69082e10584fb022905e625180710a0a05e409b839906a1052e0ae814a80b314ac02c41a7880a0cf200dc61905d5004e009801b00be069a175c4e5044e0bac0ec437381860bbc1b943c7848e093c01643738c3235641b943c58946024a1e1c5b1123d0ece49a820d11050ec61a7891c875f26242d589928753213c2d88850874f3934274433586a620ca0fec1fd127d0c26184833485770a9c437834d1281034621880d0826f049c09b802c82f314140bc40a988de02a2063c063018d042e00a810a83f7181c15d415383f6054a0ecc5f103b10aa62be858105510e8e1bb822e868f142427041f383e60d1c1a7899886db0db453585c714e10db62e085c314cd08265378a770b7e29d20ebc36306660ba42ee41938a460d42019c1b504120db40eb80330325059e09881aa815b13b405640d7831a059c0af80d6873f1d1c36187031a750e765e9843117a10e5e0ab8c448473139c201846306f5041e0838238872b040c0e2417586c60b0c2378174872700ac14d82a105d2073a1c8c61f0c590e361858135064d0e2e18582d0867f0c2c1be41c983920cfc27e84ff13f10cfe0e4833f14390e0e2468d0c867f072427d89fe85b314b451541eb94620ae452541c3838621ac42d84ed10c9070e0f581c310a907ae27c81ea845708ac617817b177d08ae0c581771769089e2f885fd067d0656113819480e3141403841a5877608aa05bc0b7034903ae221844901d6027a16bc2d706e20b6205cc18701710dd62a784e883f307e44a1414b8a16052a19ac98d06da270a184c37106de255217bc30911720db446242d985b20b5e19a8846832b06545de817b185906560c88194828f0b5c17b41438286051a1b9c2ef00f5063630c84e281ef149c22140d181a203da0a4c049029106164bc836d1355060e0c2818303190d7609f8525051d0cbe098828e865702ec1124307893213bc25b411d8102021408e43058102021416142c18102021416043038ede0d243df42fd810e02141b1408d810a020c04642e5849a0b8a074c2c3014303a405042d5849a0afa166c5b910550abe2d88a28854f0d4c1a7883085330f6c27242918b6221e2069c62b0c4e03342a080d284cf13f4430425585fa0b1210dc21b005905e6251861902ba1392047c61104aa18d203fc39300fe05e41d9404b8096023a12fc525068908ae291836080bb117c115839100b9089e0bb818b031e2eca0a9c0fd02a503be077829a842b14340e84193860a0d720c1c183040e06140c9421386620cba0f1cd43056e08fa0dcc46b074206e20e3c10102c906f60ae81a8835f04e419441998a5a155a0cbc2f3005a049419240f581ea18d20a1c143104613e440e414791b223d427d882a828713fc27e88d0822f0a6414841058a7606f46ae870a81f3144417040c980a60bfa063c08505ca033205ec457072a0f3a054c59d1d5d01563fc85b1101900de02a803700c601841a780a906960d043c840a9818e018c1a5879106260b3202ac03700c6018413381e306260d0201bc1a100aa02a42798037069e1e5a01bc0371a16068402a80a909fe13e4275801b00260a9c0a181050eb900de02a80a90be202f40d084ff09e613ac0e380370ebd02f60d08055015213fc27c861906961eac694875681531e7c0d0805509d6018402f80a91a160e343f484f503521db2054c0550be20e5c27581a105aa13d401b876c80ab0e740cb82af0e9e06843028055102602a418387df0932133c37e8417087609a43a58713033618d431885570aaa10d41b983750bc211541098ed88153065c157839d028e03242638549034202f403180a901f2143c3b68227042231a207cc39d055e065c06484c70a9202a407c806300c2204c3cf81a100be1f7c08b819906d60cea0ccc0ad035e029207cc813018e018c3de8383033102a61ce82af032e204c3cf81a1060e1f7c10a84990e9e181402a832b10020f2c2c7858d0c62097c3a3874b04d21ca421180af01f20c0c2ab811b01510c1e0cb82af073a051c28781970f3e0d343b641478192131c2a48813034217c405e806500c6051c6798cb10fbe0e2c3a5842306b21ddc01b876d044e0c1a1cec197072d0abe0cb82af072f1e7c3f4838d8c320852157c1970342131c1574197869e0e5c0d081970c320e343cb439780c601841a7834b0f220cec3d1836b008d054622f822b00b900de292803681ff14940a840f981fe03e425b438d8a661e8a197c32f1931051e24c806500c6017c6588cf307161d1c3a58269084612d42aa83ad08f2100a08bc1a1055e03242a487e905aa1f7c00d80130eda051c289811718450e2e30286310b1e2002157c8130a661fa20d3c149034d06860d087e1055e1ec430c818907150e1e18083de855f0d2c3fa41a18fea0e5c3fa8387071a1fd41cf81a1073a0aba1cfc38d09d61fd4305806100be069408781390fb6126425b84150e7618743fa439d80c2017c0d28d351a150e363fa838d072f0d4c3b1438d80c2017c0d481a7071604c4685438b8fea0e1e1a78798870b126402d42d5898e071c3ef84ed0fe905f604e82d480bb163c02e817c86fb0934191435b86220c9208ac49b022a12dc34881d686b308342ab42ab80ee057428581a681b3036453885b313e103662d482aa808f036402343578a6234aa146c08301020a321aac081010e) (ReplayFast.packedGroup 6 0xdfc07941038c060c8c2fb8329097614340ef4091861a022c08180908217042c0b0422b908616c44204191875216cc2db886c80bf16c42db896713ea0ddc4d2403380be00cc44a405580aa0c92089c113187e05ec5e5411382fe06445d740f380420314111854705e2062c11581130f8e03cc3ea42f18eb21d943b8875b0ea20bc43b04033934e25a401989e283170db40c58177175d0db6614817b177109fe186827f07260db21b9c86f069621020e2c1c501210db62fd833d04fd029e053800886d3141c0ff435f84ee100a1adc2fd0391029e30f81cb04ea029a11bc583044208dc2ee433d883a0d8a02bc9f713c6015c4eb433193ce16dc527432d94121b3c51c432793e616dc53042fb85f616d42d985b1118d0bee17d88fd0b7627aa17dc5b70b72232a0d3c287034e0132105c8a7141a29244e7887904162952129c5b50b722982026c04d0496094a09dc5f30bfa0e9a026c13b05f616c447388f11202234c02688fe85f7244447988d700ae23aa129c819102a206c411882105e220b2125c5b50b7221b209dc5b50b72226c52689bf1412082c51c40618276092c129806085bf0b7c1ba428185be0d6c0b04115913a28ec4e08115141505ce0b981d680a30144043839b04fe0a0217cc2f906bd0bae043841d004d0ba641d88470a6e20f2003c0071ccd0b66174829a84430de419e8087007105162b18220816302c4198832d187d02c60588c9e80a700a400c8144807f00fc194405180a2014c19442b99452292429b8a7683d70ae40f5414f93fe053c4bb41eb9436295c29b81ea85730ae416c81ea809f0c8c192804f1a1d0806100832885a7276c27789d48547226c0da8a38818f0aac0ae861906260c741b48263018e041c0a64259869609620dcc48d00ee100c0dc8442808b126402241b1870a2484279892282ab06c41698154852b25c44ba897905d625ba082c6cf020907fe2f9816d07b209fa0c0c193052a0602056c30d015905d60ba8378820b07fc0824259875e16c42d489868423096440b821111310806028803e83ab04fc0ea820084ab0ed41c14097812e095201bc189006e0bec15141a18bfa129c25281a1064d0bde18485b905ed01b60b3806c8437030c10d402784fe009a1b3c34b06d90d761a58372842b0d741b34167877e0edc18b819304290196288821902cd009e0cb802700c907460b281c7094e0742056c0ad01150ab615689fd09fa218a1b9c37309f213fc41c438589f213bc49441ab941213bc50f4101835604040d44281862e0c9213ec6cf060e285a11ec23d05010986130827c86e720fc27e897086cf04fc12f832506c30efc1db827e868f0d2c423429982760944124806082cf01dc0b3416d8bfa0c440f6413b86460ca409d827e80c309fc0308324826f0d2c0b640718a0a128c2918063026e01c2133c34b033d08961a58966833f0d4c420415b82ba0d1a065c0bf019612520a6c50b053102ae0608224814b056c13389fa811f1264299808f014a02ac087814d033d0d5e1a7892c85030a04516427d84fa280218bc141062d0d2629184a5032604dc1e08360837b141c03b821903790c5e096802c82b713dc277885682570c5c0ad40138256004a1a1c34f12550cee1a7888285ff0d3c49f42f584a20e32179c34f1275040e081814485e30ddc1ab8531036a0e7a0f8c501078906ce31b81b280bb33b466a8c9f1916017466e41bb8182087a0abc52506ce129c0f8405f82ae05ec02f81bb085a10dc5d140b784ee02da0eac13f05f1004e00981d483bb004c0ee41c9802607220bcc01302f10bbe00983c6826f004c09b42ed80260dca083c013020d035e00980d68173004c05c40c980260322069c01301a5065e009819685a7004c17f429f80260bb213fc01305e5076600982ee8343004c16940cf8026033a03cc01300f100ee009803a819b004c066402d802600b20c9c01319f101fe297807e831302741614039802600e2056c12500cb004c13f40638772064a030c01302760bd202fc39d174101562fe81d0806f0274162401380aa0d2c00987bb0b621ed2009c05f00c6018419d81d906d60194009850f0a22068401b8d3505e2022c08780ad0eea1dcc052877a815b08341f0833f031216c440880ad069106263ff80ad0fb9004e02f806100c6076402a834f053e0624009429f80be0a7c087806100c6076403280550c0a0d0c09c833f06920f7c277838486931e042dc87dc8687017c030806303b201541a78013806e004c69e87950b6e1e6a032c06500c2142c1a1405f80be0d4c02a405f86921db41a78755067e1d4c2dc87668027018402f80130351097e09f82f904bd004e10c801287c30cfc1efc7830b721f921a4c34906960d4c3ab43498f7a0d243b64213842630ea154c57f05510f76277819a84b703bc12d439798a20cc461240ef86660d8c17480ee80d30c5c03440038a96000a10dc08d0701075667c83448393075410d41c38392070a0abc157072e2f8c21b8c48866b0d3c19a434d90f20d344a543d59406295451484ed14190f4e1268328855b13bc15641dd810a0772140c28114a10f4647f85b1121d0db61b683d1108a13bc41d43d189e213f44be436d907225b427b897684130db410443cf813a09121e6c3cd13da16ec47f43cd8b7216dc4664337852e161419b43cb852e08fa1e4c50f0349))) (q (q (ReplayFast.packedGroup 6 0x16440734057876a107424680f6809f187403a873480930d2c174402f8a4204c41718219016d0026004808d061a000c14c837d01f600bc0e782fa806f07ac2d8823c805f0024001808b061a1884301863708fa0d940f0862c8013000c0048299010a149c08e8048801300bc001802b0012073c1438035849a00da017c003005e0e6412f83a500c200241bf83d907d60f9c1998259028e082466b8ceb19da00d425981c302623062017c02f04b20362017c0090b060ccc001839b001218dc12f841f080a187c1c7837f05f609341e982e5009e043c01781a303d20b1413c80e3080613ac0488147064e0cc402b847f19b63274644815119d5024616d87350e6633ec03a809105b61cd413486cf014216dc0cf8a39146a26cc1d18a3c814327844ef822f13c902461a5829480eb09a418480550b6e1b3c4cf836f13c90026001800908e601d414c80c30bb90216197828c80eb072c00483a50006018423981d680c3021c1d08298808f149c1aa817d0532160c1c9833c80130dfc0308009000606cc0234061808e000c0438299083a072a018cbcd17f600c4620817b1799017e05f80c10bb9014e2fe85fb00bd011e001804700a602542fe82e506fe00242fd86030be6096a02fc3ab05fa0a62023c2fb06fa17ec2fe805f00a6000c02383f904f20eac1608060808f18dc0ea837d0bfa0c442f981ed03860f4c0e382a506fe002402383f1005e07940f4819505ae0242023c40308d2011a02fc00300ea017c14c4075818603142ee405f80a6000c0e58583042a144c1fa831e80a70bec001837d0bee0f4c12680a90c6e013e16181e9005d011e06585dc808727742db8a22807f01d410e81a8804f187439a826904fa283c2da88da8007009c0468003015a00a418681c4806b2814506847f13ad009e01f824d0006014c02180350a3e0c1401380770a2212341da840307b206e201ac03f049a0a941bf800302d60c6403b804704b2051c01a40478006010c03b803f049a06bc1be85fb0be617dc2fe82a500a6180c08e8047004e013c0d1827b014203cc037851106fe05ac042839b02e60fc41998475046a017c048cbf919d2338c0688bca80df0e840374085834614441bf84030756156c054823500ba017e02f82d30b6606aa039c5b10b6e27ca02fc5b10b6e0892023c0e9057d010e0018053007e011c08e802706fa0934152837f02d60c6403b83b500e609640e581470412323466b8bcf0086017a039c3b50bf617f417583ab00df0f5c0eb40358412072c6468bcf006a017e0378655081a0904070822d1946068c65b4047800600fc12681af06fa17dc31b8529005d001602982eb0242001401382490b06011a02ac18506de0dc44a7405384a2037a002c61f06520c8c09a85fd0be617ec002403f83820bec001803f04a2092417580470bf6160c1928197024a013604280c3046d0126078811f0efd011e1b182d9066500fe1918003065204d42fd85f30bee17f401f82fb000a0a2201fc5fb0be617dc2fe825905f6001630182eb01dd000e001800505ba09440484033849620a42d88824800b00140018047049a0f4c100803f00920e0c0c880050006011c126820107a600fc024838300e6014c087837d06fe01340a38055038e044c0c581bb0ada0dec01940558622141c0b08112809b00140018047049a08041e9803f00920e0c039805306fa0dfc12c804d038e0154027811280ab001402383d306fa000c126820100a600fc03980490706096402681c70bee0dfc02f80550315017e2b78569005d0156002804707a6000c1268201007e01241c1804f80be0c22026c5fb0be6141c0b683db0472075a023c04d008e04dc2d88372809b0704001800506fe015417b82510c060bec28f8121072209fc0278277009a15bc089409384b2072c1048ced02fe310a036c875109621e441580b510f501560018201000a0ca401f804907060bea026c10b031500160368251049a0924001827704da0244002403d84a60f42002c37f000a08ac02a804d064a0c440b0803d01610136002837f00aa08ac190804f016213ac026809f017e030414d85dd021e069a026c3f507f613ac08782fb088a1014026400584460014192818306220582002c2230642013c002406d800600fc100807300da024c08182dd06fe0b5c133835d1916162466a409386460c441118161032901b6049806d02070a4443740f3864e16cc2d889ec8127000c16e84eb00da082c2d88211022901b613385b1026d01561258142807b088c2758513027614ac00282d7007a011e166886e807b011c1a3400586fe062c1a98146800703cc2868055000a0944126824904ee1434190803d03a2186c04981950006064c05d82590edd000e286851d06a201b41f880c5000502ee2fc82fd0325024e30181bb0126059c05d821e8127143404985f505660514201403d807a0bea079c00504ee040c0028251049a09240ef8325025a07140798317032607fe03182fa83bf0c3419080f306c20be2081c103064a12ec002824d0c6e180c1c881c184b20a22081c30d02060d841fb80f28207001412683210bfa070417d4005864617f418781ff000a0c14036400586520c8c16e81410206077c0e381ff0bfa34f4158800504f20b12158c2230bfa34f40ca819083ff0c8c08185fd1a7a0bea0efc5f30bfa07fc01082b081e7) (ReplayFast.packedGroup 6 0x33c0344041829601dc00c82e700f209ea01cc0330012000400680390a3e16c419a851103720eb4013861d0e6a09a41a7892f07ba249a013c34f004d00ee12380c905de020468b40398002003400480130c3a1cec21180130b620d3c4978939110a08340cc8932806f141c06680d30a820f6c06b82330bfa072200cc61900020aac09581d280270d3c0d84009806e1494019802f077600641aa8013001100c629280770516143c07f8133077e0edc2fc85fd094e0a3c14f82ef04c608fc13d818101ba00c201bc001006600d4008c52307760d5403b850f07920d4400c81270bf217f41a482ef04c6004413d81e3048900d62d883348067000400a40318a1e04cc0ab40138032149c1dd8d3d034a004c09e8189052e064a009c247049e004c177402f87ea095a015c12f013100a600085b103e5009e49384ef125d00962d885b9115d007613182d0802b0d3c00a893f0b66247200cc4a500c5005e308808e802b16dc1e1401184c60f2a006c60b0c120d5a005c29702e9002629383ce800707dc0f3400180020cfc001803c800f083c53140059442282c0578a4e8007000c19f8000800700bc1858005000e000c00582490012003401280870b0e029c0b4400d9a62092409686190616180c18b800d00a2029c05c400d89461864275830b0c0607c41a8862502d200341198cff06bd00260178005000e34c409681410616187c00c8168800f0a1c002801104a2092405d800309d600bc6988007025a00240ff83168013086c17e81630671001e0178017000b0a1c00184eb005e0c2c301861f000a023416e808b0492094400380090c320d6c083858300720a640af81b704e60bec0c6834107b6167c2a3826b0ab6345c55d81950065002605285b10559001e0178005011a0b741288d35015a160c17d82eb039e075c02f8469013e0ed422240058c0600bc0018005000e0c2c30f8011049209441ad8583003200540af807b05da0e02003c1170b6a0ab2002c61f005e0c2c30182f5002209240048125000a01f41ad821b007100160018005000d0026698802e800f011c1304005800a0bea001c00305f6001c2918008800f000c09c8006802f04e46984011801600ba001c02f000634d400340038006001e1a98032800700bc17a80030116043c16e8249011a02b4310830b0c0600a42c181c903f618743998cfb004e0bec17581cf03ae16f402f84690c62027c68b8036800700bc17a828705f6010c00181fb0c3a1cd4003851f05f609a4381801d002216d45048a390546005a008c8d311ce21f40df81b5075a004420280ea803b1c0c13485b10b7200c446b88eb002f00440df8405075a03aa003c2fb08560a1c2c987350e7609a43818423000e00ec00b832d021e34c200bc5b511a6239c43e849b037e1b3c0da83590a36010403f40078e76108c39a870304d210e400e80070b6216e4015803111ae23ac2ac8017002206fc23c8089080a0eb422240038c3e0bd41858603071623dc131835b000617e4092806a8063001c2d885b9036a23aa017c031006a00ba023c5b1003a16e427c88d68087010c2d885b91185010e45f85b5137d00ee52685b511e100d62d8803080130eec0044031859616d411d402f8b720af2015c007041a0072014c3950509008604e825480130d54004401d8b7216c447940198b0a000a004c1a10689001e2d885b910fd000e026803880030004186837d050e00041868003011a0a64004837d010900060048003000209640038299021a0c0a003c009000601940158001000e0f4c1508259028e0dfc0e58209183200a400c806d02ca05c462140078006000412c8009042a00ac0988019000e00d406c400784b2051c1bf82090396071c621810f0a9a0734150806d196e024c003817f029e05dc14183fd07da31c412e863319d6337c0ed85610e8e114462e8cef04d203f426681048033000412c8009028e0dfc0e582090032009401583690a0e0df467682a100da024c0c7828118e1001e621817b179d0006001801d06fa002400080070532048417d40078c360df430f8603030e05bc02382fa8003000c00e8325027e043c04a837f00121484000829901060204010812105fa07bc2fc85ef05be141c003802f07de044a017c76b0b621da2003c147053a00ba000c003003a0c9409f810f064602541be861f0012180c25485830bfe181428383d900ae00bc01d835f0736000c004861f003a0df41918095064a04a401d82510b260dfc13a827704da0ccc263852100be028c01884e102260774115859100020e5c10980bd0dba1b84690865d02a6001c5d7403b8a42180c02580310ab61382018c109050207ba017c14700aa0b5c27e804e803b00240018075005e000c2fd82fd05320024290801900c217ec00182fd05320244037800900ae0074194810f00ea00c420083f904f209c402982d5015203cc1bf829d06ce013c02e40318bf6000c17e8299012201bc301861f001214843168057003a0ca4087831100ea03cc152816500320bf41bf81cd053a0d9c02780430b7a0ccc110839b083e068c149827b00ba00ec15b855f031601240184043853a0b6c02788f90e6a010c134830702b225e2048c003001217ec17e8299010b015c17d4075800617ec17e829900320024290806105c6000c00485fb05fa0a6400c836880c30c84126831104fe)) (q (ReplayFast.packedGroup 5 0x1ff2001c001000600140048019057500160058009000a001c17f40058006003400d800b001201c4155814b05e60b3c002810f040e182427c805b0486125c02c400d80160024153400b81e6000c00482bb0036007400480030576006c0388037002d000e00481fd0006002407980078b660ec2002c2c71415000e01080170012001428f8511001a07f4012802703720eb41dd83b503b2002c0fc8003058e0f7427782048007250444e8a0b0232126425c86f519f6036c001836b003e001a002c02100220ad4004842b004e07e400480250c2a008c0fe82290e8e1d2439b800500261872002c2690c2a25043fd87f7141600142768499001d004600b802100120044012802700461854015833b00260b1c30e84990e76016c21181190766066400a402b928222745058119041a13b405782690e22066451d402785e62962012c3431441008e1678a4e8043002415d40198036006428e8178802f00f400482ff0b6a34ba00ac34f1261003e088811b0636066c1548728801714442908219013a02cc246800d00420e0c68b81ef02460b84016800f083616442c2800b0a9608c418e40098012000400a85b10699005600480150b62203a00ac015002e009400c80230626002401385b1000628a400f806706d606b406a8a48804f16c453b4025802a005c0048019004a0abc24c80e5000216c44a589cf14d629dc180836f0afa0ae407a4019837a0062012c5b11419005e0128015001200ac00a802700ee00042d88009129629545068a6b14520f542be861514ee14cc00b85890712010407640278b62009400a8001001229ac013802b8036007401b803c804f15f40048a0d14aa252c1ea8a29093218540cd86f5082a0e1c4e78313007a000c204801f0636067453b4015802a008c0088025801201ca011c0090079005600a8009056a0f3200cc15d0a1200fc00c8265019a15041ed815a803b057430c82ab0a16048c097802d020e0f64272401b862a0072004c00100120d3c0124015856a00c2006c09b077a0e0a004c0090072000401980350a4e0aac0a58123025e076c10b800d00460d541f88154801b142c0ae800d0c32031c066814d0702089a006c2ed07b2006a004c001006a01dc01c8009000200342d88015004e149c04e802f0c3a00ac1a78939125e0114493402b821a086424680210372345c080802b02aa03e401d81d9066e2382020c2690d7e124c2c581f5063612c439440398066002400080390b620cd401bc0410296087400c826f04da099413182c5057e020404d8e05006d006603b8019063a0b9c6b8827a808300040a582ab065602ac020826f04da0b1415f80970292) (ReplayFast.packedGroup 1 0xa000400389410006080a003c0030591001601480038002000c004879d069e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28690 : (runProg 6 (evenMask 217) (s28690,get4 s28690 0) p28690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s28690 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4702 u115 115) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),(R Z5768 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7023,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4936 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z5972,Z1028,Z1028⟩,⟨(R Z2052 u36 36),Z7495,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R (R Z5302 u114 114) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z6276,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2269,Z3722⟩,⟨⟨Z557,(R (R Z5482 u109 109) u114 114),Z557,Z557⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6628,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u57 Z2522 57),Z4214⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4776 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z806 u79 79),(R (R Z5805 u114 114) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1918 u109 109),Z7162,(R Z1918 u109 109),(R Z1918 u109 109)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z295,(R (R Z5048 u115 115) u120 120),Z295,Z295⟩,⟨Z1074,Z6044,Z1074,Z1074⟩,⟨(R u57 Z2100 57),Z7602,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3498⟩,⟨⟨Z464,Z5373,Z464,Z464⟩,⟨Z1322,Z6368,Z1322,Z1322⟩,(R u126 Z2390 126),Z3823⟩,⟨⟨Z585,(R Z5537 u115 115),Z585,Z585⟩,⟨(R u65 Z1698 65),Z6723,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2766 u118 118),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4807 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5829 u109 109) u115 115) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1965,Z7262,Z1965,Z1965⟩,Z3321⟩,⟨⟨(R u71 Z322 71),Z5231,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6128,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2186,Z7675,Z2186,Z2186⟩,Z3589⟩,⟨⟨Z486,(R (R Z5406 u114 114) u124 124),Z486,Z486⟩,⟨(R Z1391 u92 92),Z6448,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2432,Z3875⟩,⟨⟨Z624,(R (R Z5575 u114 114) u124 124),Z624,Z624⟩,⟨Z1756,Z6800,Z1756,Z1756⟩,Z2827,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4870 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R (R Z5860 u114 114) u120 120) u124 124),Z943,Z943⟩,⟨(R u7 Z1997 7),Z7384,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373⟩,⟨⟨(R u7 Z343 7),Z5281,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z6210,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2237,Z7782,Z2237,Z2237⟩,Z3651⟩,⟨⟨(R Z540 u79 79),(R Z5456 u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6516,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2487,(R Z4020 u109 109)⟩,⟨⟨Z685,(R (R Z5729 u109 109) u120 120),Z685,Z685⟩,⟨(R u100 Z1846 100),Z6909,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u54 Z2881 54),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4716 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z770 32),(R (R Z5776 u114 114) u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1876,Z7047,Z1876,Z1876⟩,(R u57 Z3020 57)⟩,⟨⟨Z247,Z4955,Z247,Z247⟩,⟨Z1044,Z5988,Z1044,Z1044⟩,⟨(R Z2056 u36 36),Z7534,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3446⟩,⟨⟨(R u65 Z424 65),(R Z5307 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z6300,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2275,Z3750⟩,⟨⟨(R u28 Z562 28),(R (R Z5496 u114 114) u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6644,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u54 Z2579 54),Z4240⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4781 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R Z5814 u120 120) u124 124),Z811,Z811⟩,⟨(R Z1923 u109 109),Z7193,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z303 7),(R (R Z5055 u120 120) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1079,Z6060,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z7618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3505⟩,⟨⟨Z472,Z5383,Z472,Z472⟩,⟨(R (R Z1340 u92 92) u94 94),Z6392,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2396 u109 109),Z3835⟩,⟨⟨(R Z597 u92 92),(R Z5541 u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1704 65),Z6733,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u54 Z2774 54) 62),Z4328⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4818 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5835 u109 109) u120 120) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1975 u118 118),Z7278,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3325⟩,⟨⟨(R u71 Z329 71),Z5264,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z6148,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z7712,Z2194,Z2194⟩,Z3610⟩,⟨⟨Z491,(R Z5414 u127 127),Z491,Z491⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6468,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R (R Z2452 u79 79) u127 127),Z3883⟩,⟨⟨(R Z650 u109 109),(R (R Z5580 u115 115) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1777,Z6850,Z1777,Z1777⟩,Z2837,(R Z4402 u115 115)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4885,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5865 u115 115) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2013 71),Z7420,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384⟩,⟨⟨(R u71 Z363 71),(R Z5288 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z6224,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2241,Z7787,Z2241,Z2241⟩,Z3666⟩,⟨⟨(R Z545 u79 79),(R Z5462 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1498 u94 94),Z6572,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2493,(R Z4028 u114 114)⟩,⟨⟨Z696,(R Z5739 u114 114),Z696,Z696⟩,⟨(R u100 Z1851 100),Z6926,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4726 u120 120) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z777 32),(R (R Z5790 u109 109) u114 114),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1893,Z7101,Z1893,Z1893⟩,(R u57 Z3030 57)⟩,⟨⟨Z269,Z5005,Z269,Z269⟩,⟨Z1049,Z6008,Z1049,Z1049⟩,⟨Z2071,Z7552,Z2071,Z2071⟩,Z3454⟩,⟨⟨Z450,(R (R Z5311 u120 120) u127 127),Z450,Z450⟩,⟨(R u121 Z1271 121),Z6324,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2286 100),Z3759⟩,⟨⟨(R u28 Z566 28),(R (R Z5502 u115 115) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1663 1),Z6664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2638 u52 52),Z4254⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4793 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R (R Z5820 u109 109) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z7209,Z1928,Z1928⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z308 7),Z5208,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,Z6084,Z1088,Z1088⟩,⟨Z2145,Z7627,Z2145,Z2145⟩,Z3521⟩,⟨⟨Z478,(R (R Z5391 u109 109) u114 114),Z478,Z478⟩,⟨(R u28 Z1349 28),Z6416,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2404,Z3854⟩,⟨⟨Z602,(R Z5559 u109 109),Z602,Z602⟩,⟨Z1720,Z6758,Z1720,Z1720⟩,(R u62 (R u54 Z2783 54) 62),Z4342⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4856 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z5842 u114 114) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1984 7),Z7323,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3341⟩,⟨⟨(R u7 Z335 7),Z5270,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z6172,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z7722,Z2212,Z2212⟩,Z3627⟩,⟨⟨Z514,Z5422,Z514,Z514⟩,⟨(R u28 Z1410 28),Z6480,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2463,Z3976⟩,⟨⟨Z654,(R (R Z5585 u120 120) u127 127),Z654,Z654⟩,⟨(R Z1788 u36 36),Z6857,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2849,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4895 u115 115) u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5869 u120 120) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2021 71),Z7460,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390⟩,⟨⟨(R u71 Z368 71),(R Z5292 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,Z6244,Z1177,Z1177⟩,⟨Z2246,Z7822,Z2246,Z2246⟩,Z3691⟩,⟨⟨(R u28 Z549 28),Z5466,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 Z1560 32),Z6584,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2500,(R Z4048 u127 127)⟩,⟨⟨(R Z703 u94 94),(R Z5748 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6976,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u121 Z2956 121),(R (R Z4646 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4769,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,(R Z5796 u114 114),Z797,Z797⟩,⟨Z1898,Z7144,Z1898,Z1898⟩,(R u121 Z3060 121)⟩,⟨⟨Z291,(R Z5036 u114 114),Z291,Z291⟩,⟨Z1058,Z6028,Z1058,Z1058⟩,⟨(R u57 Z2086 57),Z7598,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472⟩,⟨⟨Z459,(R Z5324 u120 120),Z459,Z459⟩,⟨Z1288,Z6340,Z1288,Z1288⟩,(R (R Z2318 u46 46) u61 61),Z3776⟩,⟨⟨Z577,(R (R Z5506 u120 120) u124 124),Z577,Z577⟩,⟨(R u65 Z1689 65),Z6688,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u54 Z2729 54),Z4286⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5825 u109 109) u114 114) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z7242,Z1951,Z1951⟩,Z3317⟩,⟨⟨(R u7 Z317 7),(R Z5221 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z6108,Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z7661,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3545⟩,⟨⟨Z482,(R Z5400 u120 120),Z482,Z482⟩,⟨Z1386,Z6428,Z1386,Z1386⟩,Z2415,Z3861⟩,⟨⟨Z615,(R (R Z5563 u109 109) u120 120),Z615,Z615⟩,⟨Z1743,Z6784,Z1743,Z1743⟩,(R u62 (R u54 Z2790 54) 62),Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4865 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R (R (R Z5855 u114 114) u115 115) u124 124),Z932,Z932⟩,⟨(R u7 Z1992 7),Z7347,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3355⟩,⟨⟨(R u7 Z339 7),(R Z5275 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z6188,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2226,Z7776,Z2226,Z2226⟩,Z3644⟩,⟨⟨Z519,Z5427,Z519,Z519⟩,⟨Z1464,Z6504,Z1464,Z1464⟩,(R (R Z2480 u46 46) u64 64),Z3992⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5717 u109 109),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1793 100),Z6870,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),Z4554⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4901 u120 120) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5956,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2030,Z7475,Z2030,Z2030⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R (R Z5298 u114 114) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z6264,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2254,Z3710⟩,⟨⟨Z553,(R Z5472 u127 127),Z553,Z553⟩,⟨Z1569,Z6604,Z1569,Z1569⟩,Z2505,(R Z4116 u124 124)⟩,⟨⟨(R u7 Z713 7),Z5754,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7005,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2961 121),(R (R Z4686 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4706 u115 115) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),(R Z5771 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1866 100),Z7024,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5976,Z1032,Z1032⟩,⟨(R Z2053 u36 36),Z7506,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3441⟩,⟨⟨(R u65 Z418 65),(R Z5303 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z6280,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u100 Z2270 100),Z3735⟩,⟨⟨(R u28 Z558 28),(R (R Z5483 u109 109) u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6632,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u121 Z2550 121),Z4218⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4777,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z807 u79 79) u96 96),(R (R Z5806 u114 114) u127 127),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R Z1919 u109 109),Z7167,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 Z3195 126)⟩,⟨⟨Z296,(R (R Z5050 u115 115) u127 127),Z296,Z296⟩,⟨Z1075,Z6048,Z1075,Z1075⟩,⟨(R u121 Z2112 121),Z7604,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3500⟩,⟨⟨Z467,Z5375,Z467,Z467⟩,⟨(R (R Z1336 u92 92) u94 94),Z6376,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u126 Z2391 126),Z3824⟩,⟨⟨Z590,Z5538,Z590,Z590⟩,⟨(R u65 Z1700 65),Z6725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2767 u118 118),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4810 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5831 u109 109) u115 115) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1971 u118 118),Z7264,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3322⟩,⟨⟨(R u71 Z325 71),(R Z5232 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6136,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2187,Z7677,Z2187,Z2187⟩,Z3591⟩,⟨⟨Z487,(R (R Z5407 u114 114) u127 127),Z487,Z487⟩,⟨(R Z1392 u92 92),Z6452,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2449 u79 79) u109 109),Z3880⟩,⟨⟨Z625,(R (R Z5576 u114 114) u127 127),Z625,Z625⟩,⟨(R Z1763 u114 114),Z6812,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2830,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4873 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2007 71),Z7385,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375⟩,⟨⟨(R u7 Z344 7),(R Z5283 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z6212,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2238,Z7783,Z2238,Z2238⟩,Z3661⟩,⟨⟨(R Z541 u79 79),(R Z5459 u115 115),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u94 94),Z6520,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2488,Z4022⟩,⟨⟨Z689,(R (R Z5730 u109 109) u124 124),Z689,Z689⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6911,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u54 Z2882 54),Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4720 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,(R (R Z5777 u114 114) u124 124),Z771,Z771⟩,⟨Z1879,Z7062,Z1879,Z1879⟩,(R u57 Z3021 57)⟩,⟨⟨Z259,(R Z4965 u127 127),Z259,Z259⟩,⟨Z1046,Z5996,Z1046,Z1046⟩,⟨(R u100 Z2061 100),Z7535,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3447⟩,⟨⟨(R u65 Z427 65),(R Z5308 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z6304,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z2277 100),Z3752⟩,⟨⟨(R u28 Z563 28),(R (R Z5497 u114 114) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 Z1614 32),Z6652,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2584 u52 52) u58 58),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4782 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R Z5815 u120 120) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z7196,Z1924,Z1924⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z304 7),(R Z5202 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1080 54),Z6068,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2125 121),Z7619,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3506⟩,⟨⟨Z473,(R Z5384 u114 114),Z473,Z473⟩,⟨Z1341,Z6400,Z1341,Z1341⟩,Z2401,Z3837⟩,⟨⟨(R Z598 u92 92),(R Z5550 u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1706,Z6742,Z1706,Z1706⟩,(R u62 (R u54 Z2777 54) 62),Z4330⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4824 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,(R (R (R Z5836 u109 109) u120 120) u127 127),Z895,Z895⟩,⟨(R Z1976 u118 118),Z7282,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R Z5265 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z6152,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z7718,Z2198,Z2198⟩,Z3611⟩,⟨⟨Z492,(R (R Z5415 u120 120) u124 124),Z492,Z492⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6470,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3885⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5581 u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1779,Z6852,Z1779,Z1779⟩,Z2839,Z4405⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4887 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z999 84),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2016 71),Z7428,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨(R u71 Z364 71),(R (R Z5289 u109 109) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z6232,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z7790,Z2242,Z2242⟩,Z3668⟩,⟨⟨Z546,(R Z5463 u127 127),Z546,Z546⟩,⟨Z1553,Z6576,Z1553,Z1553⟩,Z2495,(R Z4040 u120 120)⟩,⟨⟨(R Z699 u94 94),(R (R Z5740 u114 114) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6940,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u121 Z2950 121),(R Z4636 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4730 u124 124) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z778 32),(R (R Z5791 u109 109) u115 115),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1894,Z7112,Z1894,Z1894⟩,(R u57 Z3031 57)⟩,⟨⟨Z270,(R Z5007 u115 115),Z270,Z270⟩,⟨Z1053,Z6012,Z1053,Z1053⟩,⟨(R u100 Z2074 100),Z7553,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3469⟩,⟨⟨Z452,(R (R Z5312 u124 124) u127 127),Z452,Z452⟩,⟨(R u121 Z1274 121),Z6328,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2291 u124 124),Z3760⟩,⟨⟨Z573,(R Z5503 u120 120),Z573,Z573⟩,⟨(R u1 Z1666 1),Z6672,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2719,Z4256⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4796 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R Z5822 u109 109) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z7221,Z1931,Z1931⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z311 7),(R Z5216 u114 114),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u54 Z1089 54),Z6092,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2151,Z7637,Z2151,Z2151⟩,Z3522⟩,⟨⟨Z479,(R (R Z5394 u109 109) u120 120),Z479,Z479⟩,⟨Z1358,Z6420,Z1358,Z1358⟩,Z2407,Z3858⟩,⟨⟨Z606,(R (R Z5560 u109 109) u114 114),Z606,Z606⟩,⟨(R Z1735 u36 36),Z6760,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u62 (R u54 Z2786 54) 62),Z4344⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z5847 u120 120),Z907,Z907⟩,⟨(R u7 Z1986 7),Z7326,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351⟩,⟨⟨(R u7 Z336 7),(R Z5271 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6176,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,Z7770,Z2220,Z2220⟩,Z3632⟩,⟨⟨Z515,(R Z5423 u109 109),Z515,Z515⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6484,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2472,Z3982⟩,⟨⟨Z657,(R (R Z5586 u124 124) u127 127),Z657,Z657⟩,⟨(R Z1790 u36 36),Z6858,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2850,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4898 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1008 84),(R (R Z5870 u120 120) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2022 71),Z7462,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3412⟩,⟨⟨(R u71 Z369 71),(R Z5295 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1196 32),Z6248,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2248,Z7827,Z2248,Z2248⟩,Z3696⟩,⟨⟨Z550,(R Z5467 u114 114),Z550,Z550⟩,⟨(R u32 Z1562 32),Z6588,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2501,Z4082⟩,⟨⟨(R Z704 u94 94),(R (R Z5750 u120 120) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1857 100),Z6986,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2957 121),(R (R Z4648 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R Z5799 u120 120),Z799,Z799⟩,⟨Z1900,Z7152,Z1900,Z1900⟩,(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,⟨⟨Z292,(R (R Z5044 u114 114) u120 120),Z292,Z292⟩,⟨Z1070,Z6032,Z1070,Z1070⟩,⟨(R u57 Z2089 57),Z7599,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3488⟩,⟨⟨Z460,Z5336,Z460,Z460⟩,⟨(R u28 Z1291 28),Z6348,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2320 u46 46) u61 61),Z3787⟩,⟨⟨Z579,(R (R Z5507 u120 120) u127 127),Z579,Z579⟩,⟨(R u65 Z1692 65),Z6692,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4804,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z7258,Z1954,Z1954⟩,Z3318⟩,⟨⟨(R u71 Z318 71),Z5224,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z6112,Z1114,Z1114⟩,⟨Z2175,Z7667,Z2175,Z2175⟩,Z3546⟩,⟨⟨Z483,(R (R Z5403 u114 114) u115 115),Z483,Z483⟩,⟨(R Z1388 u92 92),Z6432,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2423,Z3863⟩,⟨⟨Z620,(R (R Z5565 u109 109) u127 127),Z620,Z620⟩,⟨(R u100 Z1749 100),Z6787,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5857 u114 114) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z7364,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357⟩,⟨⟨(R u7 Z340 7),(R Z5276 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z6192,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2228,Z7777,Z2228,Z2228⟩,Z3645⟩,⟨⟨Z522,(R Z5429 u124 124),Z522,Z522⟩,⟨(R (R Z1469 u30 30) u61 61),Z6508,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2482,Z3996⟩,⟨⟨Z679,(R Z5719 u114 114),Z679,Z679⟩,⟨(R u100 Z1796 100),Z6871,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2875 u120 120) u127 127),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4903 u124 124) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5960,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2032,Z7476,Z2032,Z2032⟩,Z3424⟩,⟨⟨(R u1 Z392 1),(R Z5299 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z6268,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2255,Z3713⟩,⟨⟨(R u28 Z554 28),(R Z5473 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1579,Z6608,Z1579,Z1579⟩,Z2506,(R Z4118 u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5755 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7006,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2962 121),(R (R Z4687 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4707 u115 115) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z725 7),(R Z5772 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z7026,Z1871,Z1871⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4949 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5980,Z1038,Z1038⟩,⟨Z2054,Z7516,Z2054,Z2054⟩,Z3443⟩,⟨⟨(R u65 Z421 65),(R (R Z5304 u115 115) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z6284,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2272,Z3737⟩,⟨⟨(R u28 Z560 28),(R (R Z5487 u109 109) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6636,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u121 Z2551 121),(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4778 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z808 u79 79) u96 96),(R (R Z5810 u115 115) u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1921 u109 109),Z7179,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u126 Z3198 126)⟩,⟨⟨Z297,(R Z5053 u127 127),Z297,Z297⟩,⟨Z1076,Z6052,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z7606,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3501⟩,⟨⟨Z469,(R Z5376 u114 114),Z469,Z469⟩,⟨(R (R Z1337 u92 92) u94 94),Z6380,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u126 Z2393 126),Z3830⟩,⟨⟨(R Z593 u92 92),(R Z5539 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1701 65),Z6726,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2769 u118 118),Z4313⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4811 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R (R Z5832 u109 109) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1973 u118 118),Z7266,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3323⟩,⟨⟨(R u71 Z326 71),(R Z5234 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6144,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2188,Z7699,Z2188,Z2188⟩,Z3595⟩,⟨⟨Z488,(R (R Z5409 u115 115) u120 120),Z488,Z488⟩,⟨Z1393,Z6460,Z1393,Z1393⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3881⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5577 u115 115),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,Z2834,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4874 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5863 u115 115) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2010 71),Z7405,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3378⟩,⟨⟨(R u71 Z361 71),(R Z5284 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z6216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2239,Z7784,Z2239,Z2239⟩,Z3663⟩,⟨⟨Z543,Z5460,Z543,Z543⟩,⟨(R Z1496 u94 94),Z6524,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2489,Z4024⟩,⟨⟨Z691,(R (R Z5731 u109 109) u127 127),Z691,Z691⟩,⟨(R u100 Z1848 100),Z6912,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2888,(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4722 u120 120) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z774 32),(R (R Z5786 u120 120) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1885,Z7076,Z1885,Z1885⟩,(R u57 Z3022 57)⟩,⟨⟨Z267,Z4968,Z267,Z267⟩,⟨Z1047,Z6004,Z1047,Z1047⟩,⟨(R u100 Z2067 100),Z7538,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3451⟩,⟨⟨Z436,(R Z5309 u127 127),Z436,Z436⟩,⟨(R u121 Z1268 121),Z6308,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2279 100),Z3754⟩,⟨⟨Z564,(R (R Z5498 u114 114) u127 127),Z564,Z564⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6656,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2629,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4783 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R Z5817 u109 109) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z7198,Z1925,Z1925⟩,(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩,⟨⟨(R u7 Z305 7),Z5204,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z6076,Z1082,Z1082⟩,⟨(R Z2131 u109 109),Z7620,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3517⟩,⟨⟨Z476,(R Z5385 u115 115),Z476,Z476⟩,⟨(R u28 Z1346 28),Z6404,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2402,Z3839⟩,⟨⟨Z599,(R Z5551 u109 109),Z599,Z599⟩,⟨Z1712,Z6749,Z1712,Z1712⟩,(R u62 (R u54 Z2780 54) 62),Z4332⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4825 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R (R Z5840 u114 114) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,Z7301,Z1977,Z1977⟩,Z3328⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5266 u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1137 7),Z6160,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z7719,Z2207,Z2207⟩,Z3613⟩,⟨⟨Z493,Z5420,Z493,Z493⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6472,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2454,Z3886⟩,⟨⟨Z652,(R Z5583 u127 127),Z652,Z652⟩,⟨Z1782,Z6853,Z1782,Z1782⟩,Z2842,Z4406⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4891 u114 114) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5867 u115 115) u120 120) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2018 71),Z7438,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨(R u71 Z365 71),(R (R Z5290 u109 109) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z6236,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z7793,Z2243,Z2243⟩,Z3689⟩,⟨⟨Z547,Z5464,Z547,Z547⟩,⟨(R u32 Z1554 32),Z6578,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2498,(R Z4042 u124 124)⟩,⟨⟨(R Z701 u94 94),(R (R Z5741 u114 114) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1853 100),Z6953,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2954 121),(R (R Z4640 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4734,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R Z5793 u109 109) u120 120),Z780,Z780⟩,⟨Z1895,Z7122,Z1895,Z1895⟩,(R u57 Z3032 57)⟩,⟨⟨Z271,(R Z5010 u124 124),Z271,Z271⟩,⟨Z1054,Z6016,Z1054,Z1054⟩,⟨(R Z2080 u120 120),Z7572,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3470⟩,⟨⟨Z453,(R Z5321 u114 114),Z453,Z453⟩,⟨(R u121 Z1276 121),Z6332,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,Z3762⟩,⟨⟨Z574,(R Z5504 u124 124),Z574,Z574⟩,⟨(R u1 Z1672 1),Z6676,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u54 Z2722 54),Z4270⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4797 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u54 Z1936 54),Z7223,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z314 7),Z5218,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z6100,Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),Z7654,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3524⟩,⟨⟨Z480,(R Z5397 u114 114),Z480,Z480⟩,⟨Z1379,Z6424,Z1379,Z1379⟩,Z2412,Z3859⟩,⟨⟨Z609,(R (R Z5561 u109 109) u115 115),Z609,Z609⟩,⟨(R u100 Z1739 100),Z6761,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u62 (R u54 Z2787 54) 62),(R Z4346 u114 114)⟩⟩,⟨⟨⟨Z88,Z4861,Z88,Z88⟩,⟨(R Z915 u114 114),(R (R Z5850 u120 120) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1987 7),Z7334,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352⟩,⟨⟨(R u7 Z337 7),Z5273,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z6180,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,Z7772,Z2222,Z2222⟩,Z3635⟩,⟨⟨Z517,(R Z5425 u114 114),Z517,Z517⟩,⟨Z1447,Z6492,Z1447,Z1447⟩,(R (R Z2475 u46 46) u64 64),Z3986⟩,⟨⟨Z663,(R Z5711 u114 114),Z663,Z663⟩,⟨Z1791,Z6863,Z1791,Z1791⟩,Z2851,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4899 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5871 u124 124) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2023 71),Z7468,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413⟩,⟨⟨(R u71 Z370 71),(R Z5296 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1197 32),Z6252,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2249,Z7833,Z2249,Z2249⟩,Z3707⟩,⟨⟨Z551,(R Z5468 u115 115),Z551,Z551⟩,⟨(R u32 Z1563 32),Z6592,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2502,Z4086⟩,⟨⟨(R u7 Z707 7),(R (R Z5751 u120 120) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6987,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2959 121),(R Z4666 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R Z5800 u124 124),Z802,Z802⟩,⟨Z1903,Z7158,Z1903,Z1903⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z293,(R (R Z5045 u114 114) u124 124),Z293,Z293⟩,⟨Z1072,Z6036,Z1072,Z1072⟩,⟨(R u57 Z2091 57),Z7600,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3489⟩,⟨⟨Z461,(R Z5367 u114 114),Z461,Z461⟩,⟨(R u28 Z1302 28),Z6352,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u126 Z2386 126),Z3818⟩,⟨⟨Z581,(R (R Z5508 u124 124) u127 127),Z581,Z581⟩,⟨(R u65 Z1694 65),Z6700,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4805 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z7259,Z1957,Z1957⟩,Z3319⟩,⟨⟨(R u71 Z319 71),(R Z5227 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z6120,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,Z7673,Z2183,Z2183⟩,Z3550⟩,⟨⟨Z484,(R Z5404 u114 114),Z484,Z484⟩,⟨(R Z1389 u92 92),Z6436,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2425,Z3866⟩,⟨⟨Z621,(R Z5571 u127 127),Z621,Z621⟩,⟨(R u100 Z1751 100),Z6789,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2825,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4867 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5858 u114 114) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z7369,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3359⟩,⟨⟨(R u7 Z341 7),(R Z5277 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z6200,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2233,Z7778,Z2233,Z2233⟩,Z3647⟩,⟨⟨Z529,(R Z5430 u127 127),Z529,Z529⟩,⟨(R (R Z1470 u30 30) u61 61),Z6510,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2485,Z4010⟩,⟨⟨Z680,(R Z5724 u127 127),Z680,Z680⟩,⟨(R Z1817 u115 115),Z6873,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5964,Z1023,Z1023⟩,⟨Z2033,Z7478,Z2033,Z2033⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R (R Z5300 u114 114) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z6270,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2258,Z3718⟩,⟨⟨Z555,(R Z5479 u124 124),Z555,Z555⟩,⟨(R (R Z1600 u79 79) u96 96),Z6612,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u57 Z2509 57),Z4196⟩,⟨⟨(R u7 Z719 7),(R Z5758 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1862 100),Z7016,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2963 121),(R (R Z4688 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4709 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z758,(R Z5775 u114 114),Z758,Z758⟩,⟨Z1873,Z7038,Z1873,Z1873⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4952,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,Z5984,Z1041,Z1041⟩,⟨(R Z2055 u36 36),Z7533,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3445⟩,⟨⟨(R u65 Z422 65),(R (R Z5306 u115 115) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),Z6292,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u100 Z2273 100),Z3739⟩,⟨⟨Z561,(R Z5495 u114 114),Z561,Z561⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6640,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2556 u114 114) u115 115),(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z5811 u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1922 u109 109),Z7182,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z5054 u120 120) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,Z6056,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z7612,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3503⟩,⟨⟨Z470,(R Z5379 u120 120),Z470,Z470⟩,⟨(R Z1339 u94 94),Z6384,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2394 126),Z3833⟩,⟨⟨(R Z596 u92 92),(R Z5540 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1703 65),Z6731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2770 u118 118),Z4316⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4812 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R (R Z5834 u109 109) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1974 u118 118),Z7267,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3324⟩,⟨⟨(R u71 Z328 71),(R Z5262 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z6146,Z1129,Z1129⟩,⟨Z2189,Z7706,Z2189,Z2189⟩,Z3596⟩,⟨⟨Z490,(R Z5413 u124 124),Z490,Z490⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6464,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3882⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5578 u115 115) u120 120),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1776,Z6833,Z1776,Z1776⟩,Z2836,Z4396⟩⟩,⟨⟨⟨Z141,(R Z4883 u114 114),Z141,Z141⟩,⟨(R Z969 u115 115),(R (R Z5864 u115 115) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2012 71),Z7417,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨(R u71 Z362 71),(R (R Z5286 u109 109) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z6220,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2240,Z7786,Z2240,Z2240⟩,Z3665⟩,⟨⟨(R Z544 u79 79),(R Z5461 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1497 u94 94),Z6532,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2490,(R Z4026 u114 114)⟩,⟨⟨Z693,(R Z5736 u124 124),Z693,Z693⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6923,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u57 Z2947 57),(R Z4603 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4724 u120 120) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z776,(R (R Z5787 u120 120) u127 127),Z776,Z776⟩,⟨Z1888,Z7089,Z1888,Z1888⟩,(R u57 Z3029 57)⟩,⟨⟨Z268,(R Z4971 u109 109),Z268,Z268⟩,⟨Z1048,Z6006,Z1048,Z1048⟩,⟨(R u100 Z2069 100),Z7540,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3452⟩,⟨⟨Z440,(R (R Z5310 u120 120) u124 124),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6316,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u100 Z2283 100),Z3756⟩,⟨⟨(R u28 Z565 28),(R Z5499 u115 115),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1659,Z6660,Z1659,Z1659⟩,Z2632,(R Z4252 u127 127)⟩⟩,⟨⟨⟨Z35,Z4789,Z35,Z35⟩,⟨(R u1 Z823 1),(R (R Z5818 u109 109) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u54 Z1927 54),Z7199,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3231⟩,⟨⟨(R u7 Z306 7),(R Z5205 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1086 54),Z6080,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2136,Z7622,Z2136,Z2136⟩,Z3519⟩,⟨⟨Z477,(R Z5387 u120 120),Z477,Z477⟩,⟨(R u28 Z1347 28),Z6408,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2403,Z3840⟩,⟨⟨Z600,(R Z5558 u127 127),Z600,Z600⟩,⟨Z1717,Z6755,Z1717,Z1717⟩,(R u62 (R u54 Z2781 54) 62),(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4853 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R (R Z5841 u114 114) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),Z7314,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333⟩,⟨⟨Z334,Z5268,Z334,Z334⟩,⟨(R u7 Z1139 7),Z6168,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z7720,Z2210,Z2210⟩,Z3620⟩,⟨⟨Z503,Z5421,Z503,Z503⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6476,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2459,(R Z3967 u124 124)⟩,⟨⟨Z653,(R (R Z5584 u120 120) u124 124),Z653,Z653⟩,⟨(R Z1787 u36 36),Z6855,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2848,Z4408⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4892 u114 114) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2019 71),Z7455,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388⟩,⟨⟨(R u71 Z366 71),(R (R Z5291 u109 109) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z6240,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z7795,Z2245,Z2245⟩,Z3690⟩,⟨⟨Z548,(R Z5465 u109 109),Z548,Z548⟩,⟨(R u32 Z1557 32),Z6580,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2499,(R Z4044 u124 124)⟩,⟨⟨(R Z702 u94 94),(R (R Z5746 u115 115) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6965,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2955 121),(R (R Z4644 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4745 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z795,(R (R Z5795 u109 109) u127 127),Z795,Z795⟩,⟨Z1897,Z7139,Z1897,Z1897⟩,(R u57 Z3033 57)⟩,⟨⟨Z289,(R (R Z5035 u109 109) u127 127),Z289,Z289⟩,⟨Z1056,Z6020,Z1056,Z1056⟩,⟨Z2083,Z7582,Z2083,Z2083⟩,Z3471⟩,⟨⟨Z456,Z5323,Z456,Z456⟩,⟨(R u121 Z1277 121),Z6336,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2316 u46 46) u61 61),Z3763⟩,⟨⟨Z576,(R Z5505 u127 127),Z576,Z576⟩,⟨Z1680,Z6680,Z1680,Z1680⟩,(R u54 Z2723 54),Z4278⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R Z5824 u109 109) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z7232,Z1937,Z1937⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨(R u7 Z315 7),(R Z5219 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z6104,Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),Z7659,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3525⟩,⟨⟨Z481,Z5399,Z481,Z481⟩,⟨Z1384,Z6426,Z1384,Z1384⟩,Z2413,Z3860⟩,⟨⟨Z611,(R Z5562 u109 109),Z611,Z611⟩,⟨(R u100 Z1740 100),Z6773,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4862 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R (R Z5851 u120 120) u127 127),Z917,Z917⟩,⟨(R u7 Z1990 7),Z7337,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3353⟩,⟨⟨(R u7 Z338 7),(R Z5274 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z6184,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2224,Z7775,Z2224,Z2224⟩,Z3642⟩,⟨⟨Z518,(R Z5426 u115 115),Z518,Z518⟩,⟨Z1461,Z6500,Z1461,Z1461⟩,(R (R Z2477 u46 46) u64 64),Z3990⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5715 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1792 100),Z6869,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4900 u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2024,Z7474,Z2024,Z2024⟩,Z3415⟩,⟨⟨Z387,(R Z5297 u127 127),Z387,Z387⟩,⟨(R u32 Z1202 32),Z6260,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2252,Z3708⟩,⟨⟨(R u28 Z552 28),(R Z5471 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1566,Z6600,Z1566,Z1566⟩,Z2504,(R Z4114 u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z5752 u124 124) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1859 100),Z7003,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2960 121),(R (R Z4685 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z5804 u114 114) u120 120),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1909,Z7159,Z1909,Z1909⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z294,(R Z5047 u115 115),Z294,Z294⟩,⟨Z1073,Z6040,Z1073,Z1073⟩,⟨(R u57 Z2095 57),Z7601,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3491⟩,⟨⟨Z462,(R Z5370 u120 120),Z462,Z462⟩,⟨(R (R Z1313 u30 30) u58 58),Z6360,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2388 126),Z3821⟩,⟨⟨Z583,(R Z5534 u109 109),Z583,Z583⟩,⟨(R u65 Z1695 65),Z6708,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4806,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R (R Z5828 u109 109) u115 115),Z859,Z859⟩,⟨Z1963,Z7261,Z1963,Z1963⟩,Z3320⟩,⟨⟨(R u71 Z321 71),(R Z5229 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6124,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2185,Z7674,Z2185,Z2185⟩,Z3564⟩,⟨⟨Z485,(R (R Z5405 u114 114) u120 120),Z485,Z485⟩,⟨(R Z1390 u92 92),Z6440,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2427,Z3868⟩,⟨⟨Z623,(R (R Z5574 u114 114) u120 120),Z623,Z623⟩,⟨(R u100 Z1753 100),Z6790,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2826,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4869,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5859 u114 114) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1996 7),Z7383,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372⟩,⟨⟨(R u7 Z342 7),(R Z5279 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z6208,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2236,Z7781,Z2236,Z2236⟩,Z3649⟩,⟨⟨Z535,Z5455,Z535,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),Z6512,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2486,Z4014⟩,⟨⟨Z683,(R (R Z5727 u109 109) u115 115),Z683,Z683⟩,⟨(R u100 Z1845 100),Z6895,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2877 u115 115) u127 127),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4934 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z5968,Z1025,Z1025⟩,⟨Z2044,Z7483,Z2044,Z2044⟩,Z3427⟩,⟨⟨(R u1 Z402 1),(R (R Z5301 u114 114) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6272,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2261,Z3719⟩,⟨⟨(R u28 Z556 28),(R Z5480 u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6616,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u57 Z2521 57),Z4212⟩,⟨⟨(R u7 Z720 7),(R Z5759 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7022,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2964 121),(R (R Z4690 u114 114) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28690 ok28690)
