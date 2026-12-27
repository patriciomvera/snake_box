import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s40209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244383) (lf 855785095276511268) (lf 57349)) (node (lf 87046201075363972919820304) (lf 1144040758250029158) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 129206375243971) (lf 1053967664244621370) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121098343) (lf 6493992579054663139336) (lf 8121098343) (lf 8121098343))) (node (node (lf 106507) (lf 918817896196046872) (lf 999903577189843006) (lf 106507)) (node (lf 7315218445) (lf 8043744270026546003992) (lf 7315218445) (lf 7315218445)) (node (lf 15101206735) (lf 8486457149184428113996) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452463) (lf 7453205258689818394636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 100064618807350) (lf 1812111379) (lf 1812111379)) (node (lf 101167016476820) (lf 1026932871938015260) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426882073) (lf 8412697199984778100822) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114710238) (lf 855785094202769428) (lf 17114710238) (lf 17114710238))) (node (node (lf 101715631349911) (lf 1080976070084001868) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235326147) (lf 918834387595395126) (lf 15235326147) (lf 15235326147)) (node (lf 140202699579551) (lf 1080992561483350122) (lf 140202699579551) (lf 140202699579551)) (node (lf 3391789) (lf 7453232287984164061210) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597573) (lf 3539307) (lf 101166210547750) (lf 1597573)) (node (lf 11476983971) (lf 139647305891960) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162573) (lf 1035940071326974016) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411962059) (lf 828759097586614280) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139275) (lf 83572212826136) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 8486529178191163850776) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8634085144969901506636) (lf 6107603027) (lf 6107603027)) (node (lf 132507124760752) (lf 7010555458514021908492) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10182728842672787832836) (lf 126453166161978) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015642742935) (lf 1080981565829988380) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 8855491115348650704982) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 7010456384819777716246) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1144030862645379156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 8634058111277509328950) (lf 15369543875) (lf 15369543875)) (node (lf 123710025113761) (lf 792721503199559712) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 999883785980543002) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 999900283755282474) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 819738699360550936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968211596) (lf 1053959967663112256) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315693645) (lf 7010429357724455305228) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695883) (lf 125353386082332) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 954863182198259740) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632852) (lf 1144026463994839116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 675621313871790100) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 117657073008704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244527) (lf 125352379449372) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321693) (lf 8855491117547673960538) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 7453232285785140805654) (lf 3277077) (lf 3277077))) (node (node (lf 10478164980977407000588) (lf 1144034161180262490) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736550504384708614) (lf 1053942376416755766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007363) (lf 936859781019861066) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 855785095008075808) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 936845485422542896) (lf 7231862348606289805445)) (node (lf 303113) (lf 83570937298968) (lf 303113) (lf 303113)) (node (lf 13893198023) (lf 1053967664244621376) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 675616915825278988) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288604689) (lf 100064618348598) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 139646432919580) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 8855446078252865290324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 828750302298767380) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 131948912050187) (lf 1253401) (lf 1253401)) (node (lf 139650795946142) (lf 1080963973643714614) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658223678075989245982) (lf 1144037459111116896) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391773) (lf 8191210135125922136086) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 1080989262411497479) (lf 14966595743) (lf 14966595743)) (node (lf 114362498449544) (lf 1080980466318344250) (lf 114362498449544) (lf 114362498449544)) (node (lf 7449927751) (lf 5903633718300100444168) (lf 7449927751) (lf 7449927751)) (node (lf 3473749) (lf 828753601907441700) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 7010528451209908797478) (lf 155655)) (node (lf 88521290481808) (lf 1080992562758418538) (lf 88521290481808) (lf 88521290481808)) (node (lf 8043708269824413548682) (lf 1053968763756265530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 925797) (lf 6272640657369000624136) (lf 925797) (lf 925797))) (node (node (lf 1155211) (lf 981868290979348504) (lf 936859779073704010) (lf 1155211)) (node (lf 1351139265060618276) (lf 8634040080386325397528) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 16174948557) (lf 9371900864724097204300) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762365821102) (lf 738667310608580620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013707411) (lf 1144014370239397942) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1144026463994478620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 8412724221582542372950) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203706269886) (lf 7453340371076686266388) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101715094446217) (lf 963886877550231636) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161633475) (lf 8634031089679745056822) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 792708309462679560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408183) (lf 8191120065332397817882) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3342703) (lf 891803991590617126) (lf 1597575)) (node (lf 15235113123) (lf 918817891967795224) (lf 15235113123) (lf 15235113123)) (node (lf 100344237589254090412032012) (lf 963886874261880896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857656139978) (lf 8781442887394336833544) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 385035) (lf 3892543499) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 9371972893730832941080) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 8634103159368411021388) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 7453340366678639755276) (lf 958563) (lf 958563))) (node (node (lf 10268876947) (lf 9060679738) (lf 10268876947) (lf 10268876947)) (node (lf 855785096552431766) (lf 1035947767908483100) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410684874907) (lf 1144031961552978006) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 828750302432985110) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 1035945568885194763) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369609413) (lf 8486511180285328752694) (lf 15369609413) (lf 15369609413)) (node (lf 123709957996704) (lf 101166210785318) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 738678305724858400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 855785096081817648) (lf 4630683653)) (node (lf 1035923583015338118) (lf 819738703118647320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 1026940568519524416) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 7674512144379207122956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 126453166161948) (lf 1433759) (lf 1433759)) (node (lf 925745) (lf 1053942375476805660) (lf 925745) (lf 925745)) (node (lf 14295908548) (lf 8486466160781729382484) (lf 14295908548) (lf 14295908548)) (node (lf 991349) (lf 6125012668180596998164) (lf 991349) (lf 991349))) (node (node (lf 118207768879251) (lf 123154362794048) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823350956087) (lf 1144040757645852700) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 9372026973210245202010) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1035951068658057312) (lf 2214846487) (lf 2214846487)) (node (lf 15503777987) (lf 116553870213178) (lf 15503777987) (lf 15503777987)) (node (lf 8634112179769926238370) (lf 5903588682303826657288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391821) (lf 999900283084193824) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 9328361479) (lf 891817192172601406) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8265060162915189489688) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1080990361923141696) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 828747003226963980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715085) (lf 954863185889493046) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 119852807749660) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 8634103163766457532500) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 7674566191972782178324) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768329) (lf 9329115200) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028272) (lf 981884780365217846) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 9371981942711529554020) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 999881586957287446) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 125353654681700) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1080981565829988410) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 828744803935240200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 6494019616045590200356) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 7453277330577507614758) (lf 286739)) (node (lf 1008894837821472912) (lf 131950456012912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478159274122) (lf 128650914381882) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030211084331) (lf 7453232278088559411208) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1155085) (lf 1026904287253135384) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8265123213309972791320) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 8265123241897275113548) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211025) (lf 7010510422517748121612) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 116557292929082) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1026937269984591900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987481624) (lf 9371954913417183887446) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3449251) (lf 7674737328758622568468) (lf 3449251) (lf 3449251))) (node (node (lf 828750302635278484) (lf 1026937272601968724) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55531042086981) (lf 8412679167994082541622) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 720652914447876108) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 909828290133966874) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3359091) (lf 7010555475006696325162) (lf 1335443)) (node (lf 827429) (lf 1008889885857382424) (lf 827429) (lf 827429)) (node (lf 114912724082885) (lf 1035944469373550656) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 5534689831825006821388) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81605370723245044590002182) (lf 9328656412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8855491081263790243864) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 8634112166567665778764) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 909804096448970764) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 139646432919563) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 1035951066443415580) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 8486529214475047567450) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211535) (lf 7674566193072293806102) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1008926172627337306) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 8634103147273783115830) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 101166881923120) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 828755800662294560) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 7231979457584931782704) (lf 11074084997)) (node (lf 3288653861) (lf 1026904284635545624) (lf 3288653861) (lf 3288653861)) (node (lf 7449731147) (lf 1144034160575987776) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574767) (lf 5682272791614206427148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187857) (lf 9060679708) (lf 1187857) (lf 1187857)) (node (lf 7583834161) (lf 4295442460) (lf 7583834161) (lf 7583834161)) (node (lf 14295793812) (lf 8265123246295321624660) (lf 14295793812) (lf 14295793812)) (node (lf 8121147495) (lf 7305604288900155785236) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 125351036977163) (lf 100615985488019) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 139646433427484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701911) (lf 1026943868396666976) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 909828289865531414) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 1080987065200279648) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 125351036977210) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 6493884492663606050824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211601) (lf 7453376406470775062560) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 83571943637016) (lf 107764488273988) (lf 1630343)) (node (lf 128654538793098) (lf 8043735262827291246616) (lf 128654538793098) (lf 128654538793098)) (node (lf 62128917192781) (lf 128650914381888) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 7674539165976971395084) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456905) (lf 1008906381418037302) (lf 11879456905) (lf 11879456905)) (node (lf 12416606357) (lf 128649974513692) (lf 12416606357) (lf 12416606357)) (node (lf 118211594469526) (lf 8855473099850629562452) (lf 118211594469526) (lf 118211594469526)) (node (lf 1711434936395595868) (lf 6494001592850987663380) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 48930482233365) (lf 954875280248963148) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926222913568) (lf 1053942375476887606) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862863) (lf 1080989262948466788) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 828750302701420570) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749213) (lf 1053968763756265483) (lf 35736342749213) (lf 35736342749213)) (node (lf 58829979623499) (lf 1053962166686400570) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857387704518) (lf 7010456377123196321800) (lf 130857387704518) (lf 130857387704518)) (node (lf 3359067) (lf 7674611236765148987428) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 882806693175001126) (lf 1106053)) (node (lf 11208532131) (lf 1144046256076603504) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 954875276826345536) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609034) (lf 6494019600652427411464) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 79174300680324) (lf 1053925884748972056) (lf 79174300680324) (lf 79174300680324)) (node (lf 7449485359) (lf 8486511163792654336024) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 981896877006602316) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 7010528436916257636364) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 123154631229498) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 116556286296092) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 9371972927815693402198) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 5903651740395191353366) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1080980467862077524) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 963870383869182006) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517712) (lf 855760903269236748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 8191210137324945391642) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3539315) (lf 792726998811541546) (lf 872488965)) (node (lf 1368103) (lf 1080947480969052184) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 1144030862041055296) (lf 114362968260804) (lf 114362968260804)) (node (lf 893035) (lf 6124985642184786214924) (lf 893035) (lf 893035))) (node (node (lf 1433745) (lf 116557561364508) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1143997876692516888) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8855491109851092566092) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 6493929535256949604372) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 112159514787904) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 1144037459110920220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869901) (lf 9371972930014716657754) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 6493992586751244533782) (lf 3326223) (lf 3326223))) (node (node (lf 51129237020685) (lf 1053962168901124186) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412670172895966150788) (lf 8855473083357955145782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772459235) (lf 104465953677374) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 828759099197227040) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 7674737344151785357360) (lf 13221601413)) (node (lf 401447) (lf 1143997876692008984) (lf 401447) (lf 401447)) (node (lf 14027448523) (lf 1080987063388209216) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324303) (lf 6493929530858903093260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957261) (lf 139647305891868) (lf 5435957261) (lf 5435957261)) (node (lf 131953275027600) (lf 123151745237020) (lf 131953275027600) (lf 131953275027600)) (node (lf 48934106488855) (lf 9371927890719907987540) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 6051252713483388846100) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 126453166161984) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 140200551833759) (lf 1008906378532044854) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658228184424664186958) (lf 9371981940512506298464) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3277083) (lf 7305766419586253045782) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 123154631426144) (lf 6375858207) (lf 6375858207)) (node (lf 14027382921) (lf 1035940071326974010) (lf 14027382921) (lf 14027382921)) (node (lf 125909249589412) (lf 6124985639985762959368) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342673) (lf 8191264183819008819232) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10268778629) (lf 83571943882776) (lf 130854232637528) (lf 10268778629)) (node (lf 3288686605) (lf 8634031073187070640152) (lf 3288686605) (lf 3288686605)) (node (lf 12396716473473078755344) (lf 7896161338824648720460) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 131407411994799) (lf 6272613637970259607564) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 1053942377691824182) (lf 14027202705) (lf 14027202705)) (node (lf 1515685) (lf 954875276826345500) (lf 1515685) (lf 1515685)) (node (lf 66526426882133) (lf 1053958869091172436) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529086) (lf 7453250299084138692628) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88520954929301) (lf 1026932874555457612) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 8043699250522946633782) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 1053968764695822438) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309863) (lf 7674566195271317061658) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 1080990363735162982) (lf 53330676293661) (lf 53330676293661)) (node (lf 113813212455107) (lf 1035951066443415610) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071983720075411622) (lf 828750301493461000) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 7231916400593078714404) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3277151) (lf 101166076330020) (lf 90117)) (node (lf 87046201075363972919787536) (lf 1144040757645852683) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129207314784459) (lf 1080989262411497530) (lf 129207314784459) (lf 129207314784459)) (node (lf 925799) (lf 828752500516749320) (lf 925799) (lf 925799))) (node (node (lf 221195) (lf 954846692946640920) (lf 909834882774548548) (lf 221195)) (node (lf 3288637453) (lf 8265105198911463276568) (lf 3288637453) (lf 3288637453)) (node (lf 16174948559) (lf 8634031101774372962380) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 7674566187574735667212) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 100064887242806) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1035940071326973980) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 8855419057754612645974) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114710206) (lf 936849887495585812) (lf 17114710206) (lf 17114710206))) (node (node (lf 101715094462601) (lf 112159246712908) (lf 101715094462601) (lf 101715094462601)) (node (lf 13624729795) (lf 8265096208204882935862) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194702) (lf 9372026982006338224234) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3457325) (lf 6494019610548032061466) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3162479) (lf 999900283486847014) (lf 1138823)) (node (lf 12013854883) (lf 819738698689249304) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 1053954470104891456) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411962027) (lf 7010555456314998652936) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 1143997877296545816) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 8634103130781108699160) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1008918474770874444) (lf 6107619411) (lf 6107619411)) (node (lf 132507124760752) (lf 792710506137124876) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83418980732527781374738436) (lf 128652189450298) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855785096552530086) (lf 117655797940252) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066955) (lf 1053959968602800214) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 7674539171474529533974) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1008923970718318599) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 981884782378696758) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101313232) (lf 101165808132128) (lf 15101313232) (lf 15101313232)) (node (lf 3440961) (lf 6125057710773940551712) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7453340383171314171946) (lf 2483134469)) (node (lf 127005875298467) (lf 8412535036313332006936) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1080981565829988416) (lf 1695823) (lf 1695823)) (node (lf 893029) (lf 7231790286609372577804) (lf 893029) (lf 893029))) (node (node (lf 1302663) (lf 125353654517788) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 981884780365135900) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726246480931749908) (lf 8043744303011894837332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 8191029990041315360788) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 119852807749643) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 1144039658134208540) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 1053962167626055770) (lf 6241820749) (lf 6241820749)) (node (lf 3326229) (lf 747680007421476886) (lf 3326229) (lf 3326229))) (node (node (lf 10478164982626875768844) (lf 1144034161448697946) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504854511622) (lf 1080963974181027894) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007331) (lf 999913474338046032) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 891813892027105312) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 3473791) (lf 999895880608448560) (lf 73735)) (node (lf 401417) (lf 1143997876692058136) (lf 401417) (lf 401417)) (node (lf 14966972619) (lf 1080989262411497536) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 6051225687487578062860) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5436088337) (lf 100064886784054) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 112155286831132) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631495) (lf 1008922872817385556) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264583256) (lf 7010483405318030360596) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143619768341) (lf 131950724382784) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019320927797406) (lf 100063611666486) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195735) (lf 8634112179761805312100) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440925) (lf 8191246163922941165590) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 1080989262411497483) (lf 10671579287) (lf 10671579287)) (node (lf 13289160840) (lf 116556286296122) (lf 13289160840) (lf 13289160840)) (node (lf 7449927719) (lf 6051207670890045292552) (lf 7449927719) (lf 7449927719)) (node (lf 3490133) (lf 7010510435711887654948) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 828759099599880230) (lf 155659)) (node (lf 1008894837821472912) (lf 128652189565034) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634004080183119200394) (lf 1080990361923141690) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 991333) (lf 6494001586253917896712) (lf 991333) (lf 991333))) (node (node (lf 1269899) (lf 1008889885857349639) (lf 8191291228506517274698) (lf 1269899)) (node (lf 1351139265060618252) (lf 8855401009271242670104) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14027432081) (lf 8265105227498765598796) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762097385646) (lf 6272640659568023879692) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 9060220986) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 963886874261880860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210438565912) (lf 8486511197877514797142) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195139) (lf 855765298966937620) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349897) (lf 963886877818667092) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235375299) (lf 8855392018564662329398) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918370892693662) (lf 666609718919331852) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3424567) (lf 828759098794573850) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3408241) (lf 8781559997477323096102) (lf 1204363)) (node (lf 8338730055520019054755) (lf 954846689523630104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947084) (lf 981901273039798336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857656139946) (lf 855785093397463048) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385055) (lf 9328607260) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8855473066865280729112) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 8855464088253328293964) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 855760900920426508) (lf 958547) (lf 958547))) (node (node (lf 117108257235091) (lf 8053538827) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 1080983764853276700) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489244874) (lf 8412724223781565628506) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260685) (lf 7010483406417541988374) (lf 3260685) (lf 3260685))) (node (node (lf 119857371897994) (lf 1080981567373705302) (lf 119857371897994) (lf 119857371897994)) (node (lf 15369674949) (lf 8855446061760190873654) (lf 15369674949) (lf 15369674949)) (node (lf 15101198496) (lf 101166210834470) (lf 15101198496) (lf 15101198496)) (node (lf 3178821) (lf 6494001599448057430048) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 909828291610361904) (lf 4630814725)) (node (lf 1035927981061849222) (lf 9371765728147973521432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 1035947767908483136) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 666609716570521612) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695903) (lf 128652189450268) (lf 1695903) (lf 1695903)) (node (lf 4362477585) (lf 1080963973643681820) (lf 4362477585) (lf 4362477585)) (node (lf 14295908500) (lf 8855401042256591503444) (lf 14295908500) (lf 14295908500)) (node (lf 958565) (lf 6272586620770541846548) (lf 958565) (lf 958565))) (node (node (lf 100615985504407) (lf 123151745286155) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576148527) (lf 1080992560946429980) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 1144034160576233562) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 792716003695263766) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1035951066443415563) (lf 4228128799) (lf 4228128799)) (node (lf 14430101703) (lf 117653516058682) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 7674701306558673305632) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 9328607239) (lf 909831590682116158) (lf 1122439)) (node (lf 129204361715875) (lf 918817894920978456) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040845519) (lf 126451891093568) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 7010456379322219577356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 123151745286172) (lf 12282388643) (lf 12282388643)) (node (lf 122060220809414) (lf 8855464092651374805076) (lf 122060220809414) (lf 122060220809414)) (node (lf 1007675) (lf 720657310145576980) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233367) (lf 139647037456448) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926223028256) (lf 1008906378532094006) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025162959) (lf 8855491123045232099428) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 6051252716781923729434) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 1144039658134208523) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 117655797940282) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526567) (lf 675614716802023432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 828755800930730020) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 792724799788285990) (lf 548883)) (node (lf 123156108083344) (lf 131949449314315) (lf 123156108083344) (lf 123156108083344)) (node (lf 1679437) (lf 1144042956669141050) (lf 1679437) (lf 1679437)) (node (lf 59930565173291) (lf 747672310840082440) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5167521805) (lf 1035911486239457304) (lf 5167521805) (lf 5167521805)) (node (lf 3288719403) (lf 981868289704280088) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 8412697194487219961932) (lf 16175079633) (lf 16175079633)) (node (lf 7584210993) (lf 7453232280287582666764) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013756563) (lf 116557561364538) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1035944469373550620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 8486529212276024311894) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 7674755343157132083220) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 1035944469373550603) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412128261) (lf 8486466144289054965814) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690018337) (lf 792710508083281932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 101165405241370) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7231916403891613597738) (lf 1597587)) (node (lf 15369281699) (lf 1026904284635299864) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 1053958868151468096) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194667) (lf 5682263784414951669772) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187979) (lf 112159246352412) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1053925883742339096) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8855473095452583051340) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 8191291194421656813580) (lf 974931) (lf 974931))) (node (node (lf 14295441557) (lf 139647305891898) (lf 14295441557) (lf 14295441557)) (node (lf 32439015923739) (lf 1053965465221333020) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 8634103167064992415834) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 720658409657204758) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1026940571136852058) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 8855464076158700388406) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 855780694075883568) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 7453250305681208459296) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 7305766433879904206896) (lf 13221568645)) (node (lf 2617548809) (lf 1035911484024504344) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 1026943867054456896) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 5903633720499123699724) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 8053293067) (lf 1140957193) (lf 1140957193)) (node (lf 11879694480) (lf 112155286781980) (lf 11879694480) (lf 11879694480)) (node (lf 1761367) (lf 8412697198885266473044) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7453178241490100633620) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 125353654517824) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608588390430) (lf 954863182198292534) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001951) (lf 9371972933313251541088) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 936849887629803542) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 123153356161031) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 126450682822714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 5534689829625983565832) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 7674737335355692335136) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 83572212072472) (lf 1071965575314260038) (lf 1122313)) (node (lf 128654337392778) (lf 8265096191712208519192) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396644407632502292496) (lf 131949449314368) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735727) (lf 693631314334793740) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026940553) (lf 1026920779927552054) (lf 14026940553) (lf 14026940553)) (node (lf 1466533) (lf 131948912050204) (lf 1466533) (lf 1466533)) (node (lf 122060220711062) (lf 1035944470581657684) (lf 122060220711062) (lf 122060220711062)) (node (lf 2089087) (lf 828753600833699860) (lf 2089087) (lf 2089087))) (node (node (lf 48929945329673) (lf 954875280517398604) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 100063611715638) (lf 1597507) (lf 1597507)) (node (lf 140202833862815) (lf 9372026978707803340900) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 7010483408616565243930) (lf 3326241) (lf 3326241))) (node (node (lf 35736342732825) (lf 1053968765970890854) (lf 35736342732825) (lf 35736342732825)) (node (lf 99739700883462732043010058) (lf 119854821228602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857387704486) (lf 6051252706886319079432) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391835) (lf 765702102512386084) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 891813892429758502) (lf 1138821)) (node (lf 11476967587) (lf 139646433427463) (lf 11476967587) (lf 11476967587)) (node (lf 59928551710733) (lf 963882476215304256) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261609002) (lf 828755799051681800) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 918813498284261508) (lf 1053925885017407512) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 8855446045267516456984) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 9371927886321861476428) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 7453250294686092181516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190509587) (lf 125351036928011) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642841255) (lf 1144030862041055260) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 8855473100950141190230) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 6051225692985136201750) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 1080980468130512980) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953940565910645915652) (lf 9371909859828724056118) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12986944728738600517664) (lf 909804098797781004) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 882790195266093082) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 855785095679164458) (lf 1409359877)) (node (lf 3691372583) (lf 83570937004056) (lf 3691372583) (lf 3691372583)) (node (lf 936861435992506508) (lf 981902372551442496) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194661) (lf 6272559594774731063308) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695889) (lf 117657073008668) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 100059450884124) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1053954471044661324) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 828744804740546580) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 116557292929088) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104749883086422042) (lf 1035953265466703900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 8855473103149164445786) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 738672808166719510) (lf 3178773) (lf 3178773))) (node (node (lf 85837127537679366701088780) (lf 1080983766665396314) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 1035927977907241014) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 12348989528) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 7674638256163890004000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 891809489148756016) (lf 11074183301)) (node (lf 319497) (lf 954846689523925016) (lf 319497) (lf 319497)) (node (lf 14027448519) (lf 123153356161088) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291503) (lf 828744804203675660) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731785) (lf 100064618299446) (lf 2214731785) (lf 2214731785)) (node (lf 131953275027600) (lf 125351036928028) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232641372183) (lf 8412724220483030745172) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 6125039689778361270292) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026202252887867526) (lf 128649974513675) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015575691422) (lf 1026920777309962294) (lf 105015575691422) (lf 105015575691422)) (node (lf 105784551419033653416149022) (lf 8855491120846208843872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 1035953265466703883) (lf 10805829787) (lf 10805829787)) (node (lf 14027366537) (lf 112158239719482) (lf 14027366537) (lf 14027366537)) (node (lf 125909249589412) (lf 6493920521460625080328) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375445) (lf 936836689329520672) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10268844169) (lf 83572212318232) (lf 7674737351848366751806) (lf 10268844169)) (node (lf 7315267627) (lf 8855392002071987912728) (lf 7315267627) (lf 7315267627)) (node (lf 14027448525) (lf 8043735291414593568844) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485263) (lf 828750301761896460) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252833928) (lf 1080963975187660854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515669) (lf 963882476215304220) (lf 1515669) (lf 1515669)) (node (lf 48934106603545) (lf 1080980466855444564) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544902398014) (lf 828759098391920660) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84122774184073) (lf 1035940071326973963) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 1080990362460094566) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195179) (lf 720660608680460314) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 126452897874022) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410416455883) (lf 1080987063388209210) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584145509) (lf 720650713075810312) (lf 7584145509) (lf 7584145509)) (node (lf 3539291) (lf 7674638258362913259556) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7231979450987862016036) (lf 155653)) (node (lf 123705863954585) (lf 1144040758518464614) (lf 123705863954585) (lf 123705863954585)) (node (lf 129207314800843) (lf 125352379449402) (lf 129207314800843) (lf 129207314800843)) (node (lf 991335) (lf 738665111585325064) (lf 991335) (lf 991335))) (node (node (lf 352267) (lf 963853892201398296) (lf 909835982286176326) (lf 352267)) (node (lf 7315267597) (lf 8412679151501408124952) (lf 7315267597) (lf 7315267597)) (node (lf 132506252353743) (lf 8855392030659290234956) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017710) (lf 720652912099065868) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 1144014369970962486) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1080976068271767580) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 981902374564741206) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114579134) (lf 101165002588180) (lf 17114579134) (lf 17114579134))) (node (node (lf 88520954912905) (lf 112159515148364) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161600707) (lf 8412670160794827784246) (lf 14161600707) (lf 14161600707)) (node (lf 8265145767599913156766) (lf 1144042956669255786) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522861) (lf 828755800259641370) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3285391) (lf 1071957877524906022) (lf 1204359)) (node (lf 15235080355) (lf 83566776254488) (lf 15235080355) (lf 15235080355)) (node (lf 59928551661581) (lf 1080976068271767616) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411765419) (lf 792708307113869320) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385041) (lf 100064618266652) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8855464059666025971736) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 16174940336) (lf 855785093665898508) (lf 16174940336) (lf 16174940336))) (node (node (lf 10182981044251920580612) (lf 131948912001035) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855785096552530070) (lf 1008926169741606940) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610245066907) (lf 1080981566367072342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 693636811892932630) (lf 3178765) (lf 3178765))) (node (node (lf 120407194820755) (lf 1008923973604081750) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182403) (lf 9371927874227233570870) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101313184) (lf 792723702625468452) (lf 15101313184) (lf 15101313184)) (node (lf 3506497) (lf 6493992592248802672672) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 855777393594843178) (lf 4630618117)) (node (lf 127005875364007) (lf 8633895965198249279512) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 117655797940288) (lf 5436465227) (lf 5436465227)) (node (lf 893005) (lf 7305577262904345001996) (lf 893005) (lf 893005))) (node (node (lf 1433735) (lf 126452897726492) (lf 1433735) (lf 1433735)) (node (lf 532529) (lf 1008906378532012060) (lf 532529) (lf 532529)) (node (lf 102762974726248130400518164) (lf 8265105231896812109908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 5903651739295679725588) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 119856096297024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 1080990361923141660) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820701) (lf 9371999951612480929882) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 6494019608349008805910) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1026943869403299936) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 9372026953419035902006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 5460866824533992112136) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 909828290536620064) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 3506559) (lf 1071953475720118320) (lf 188423)) (node (lf 1400875) (lf 7822338305145354944536) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 125352379449408) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735787) (lf 6125012663782550487052) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436219409) (lf 918834388870463542) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 116553870213148) (lf 1499315) (lf 1499315)) (node (lf 122609976631447) (lf 9371954912317672259668) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 7305631310497920057364) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 9060679744) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019320927797406) (lf 954863182198341686) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195727) (lf 8855473108646722584676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473693) (lf 909809594007109654) (lf 3473693) (lf 3473693))) (node (node (lf 12819095707) (lf 1080989264223535204) (lf 12819095707) (lf 12819095707)) (node (lf 13960265864) (lf 1144030862041055290) (lf 13960265864) (lf 13960265864)) (node (lf 6912794663) (lf 6124994647185017716744) (lf 6912794663) (lf 6912794663)) (node (lf 3539285) (lf 747687704002871332) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7010555472807673069606) (lf 286731)) (node (lf 123156108132504) (lf 1144042957273284714) (lf 123156108132504) (lf 123156108132504)) (node (lf 8634058124478226456714) (lf 126451891093562) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991345) (lf 828753600028393480) (lf 991345) (lf 991345))) (node (node (lf 1400971) (lf 1008889888743620632) (lf 999910174259609674) (lf 1400971)) (node (lf 1351139264657915916) (lf 963853891194765336) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 132506252353741) (lf 8412679180088710447180) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372022478413690945710) (lf 6494001588452941152268) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 9328656442) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 981901273039798300) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900403601495457816) (lf 8855446079352376918102) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3318163) (lf 8191210134026410508308) (lf 3318163) (lf 3318163))) (node (node (lf 6789122479188201341064) (lf 981901276328181844) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8338874188302428700867) (lf 954863184614424630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371950412022486253726) (lf 693631316683603980) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522871) (lf 792718202718519322) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3457393) (lf 999890383050309670) (lf 1335435)) (node (lf 1351717) (lf 963853888912588824) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 1008922871206674496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857655943338) (lf 101164197281800) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647199) (lf 9060220956) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1035911485232824344) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1026932873280389196) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 8191210129628363997196) (lf 958515) (lf 958515))) (node (node (lf 14295408787) (lf 9329115194) (lf 14295408787) (lf 14295408787)) (node (lf 12416639129) (lf 119854821228572) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244826) (lf 1008926171352268890) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326221) (lf 7305631311597431685142) (lf 3326221) (lf 3326221))) (node (node (lf 119857170497674) (lf 117656804851798) (lf 119857170497674) (lf 119857170497674)) (node (lf 14295801989) (lf 1008906380142968886) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 855777395541000234) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 828753601639006240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 101166881636400) (lf 9463472261)) (node (lf 1035927981531652230) (lf 83567179153432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 1053962166686400576) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 8191020978444014092300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 131950455947292) (lf 1695919) (lf 1695919)) (node (lf 7583834161) (lf 100063611633692) (lf 7583834161) (lf 7583834161)) (node (lf 117112082825364) (lf 963886876543598676) (lf 117112082825364) (lf 117112082825364)) (node (lf 958549) (lf 828747003763834900) (lf 958549) (lf 958549))) (node (node (lf 118208171548823) (lf 123154631229504) (lf 118208171548823) (lf 118208171548823)) (node (lf 69823216705591) (lf 128650914381852) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 8486529217773582450784) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 8191147084731138834454) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 1035951068926492768) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 119852807749690) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 6124949611188743929864) (lf 6778560549) (lf 6778560549)) (node (lf 3490125) (lf 855771896036704288) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 9328656391) (lf 104465953390654) (lf 1237127)) (node (lf 95668988559498) (lf 9371864807339775852568) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 1144040757645852736) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 7305604284502109274124) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940557) (lf 981884783385329718) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 125351036977180) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 1026937271326900308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007709) (lf 6493992585651732906004) (lf 1007709) (lf 1007709))) (node (node (lf 48929945346057) (lf 139646432968715) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047604256) (lf 1026920777310011446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862871) (lf 1053967665184194660) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211553) (lf 6125039693076896153626) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 1144039659006836836) (lf 14966841503) (lf 14966841503)) (node (lf 58829174317131) (lf 1144031961552699450) (lf 58829174317131) (lf 58829174317131)) (node (lf 127008828350631) (lf 5903651732698609958920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277145) (lf 7010528450110397169700) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 8191147093527231856678) (lf 548899)) (node (lf 2617548835) (lf 131950724448368) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 131949449314362) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 8191102041038283653128) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5167620109) (lf 1035911484024225803) (lf 5167620109) (lf 5167620109)) (node (lf 3288719399) (lf 9371927857734559154200) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 8486484170782192386124) (lf 15101206673) (lf 15101206673)) (node (lf 62129856716849) (lf 6494019602851450667020) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 117656804573242) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1053958868151468060) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398212635) (lf 8855464093750886432854) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 936830092259754004) (lf 3514795) (lf 3514795))) (node (node (lf 828750302635278472) (lf 1035944471856726100) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11953940565911115702338) (lf 8634040096878999814198) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 53332689952801) (lf 792710508485935116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 1071957876719599642) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7453277332776530870314) (lf 1597603)) (node (lf 15369281669) (lf 1035911484024258584) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 1080980466318344256) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 5903624713299868942348) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187975) (lf 112159514787868) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 9371999915328597213208) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1035940072535146572) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 5682272796012252938260) (lf 974899) (lf 974899))) (node (node (lf 14295408773) (lf 112159246352448) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909034) (lf 1080987063388209180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 8855464095949909688410) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 8191075027137100775446) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1026920778652483638) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 96764875702320) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7674611234566125731872) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 855780692129726512) (lf 10000375941)) (node (lf 319525) (lf 1080947480969297944) (lf 319525) (lf 319525)) (node (lf 7449731143) (lf 1035951066443415616) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 6051207673089068548108) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 9329115164) (lf 2214731789) (lf 2214731789)) (node (lf 16107577518) (lf 116553870163996) (lf 16107577518) (lf 16107577518)) (node (lf 52232775721031) (lf 8855419056655101018196) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 7674539170375017906196) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782210711) (lf 126452897726528) (lf 118209782210711) (lf 118209782210711)) (node (lf 96114251522628260181950494) (lf 963870381587251254) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 8855473106447699329120) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 101165136805910) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 123154362990688) (lf 4228112407) (lf 4228112407)) (node (lf 14027382981) (lf 8053588026) (lf 14027382981) (lf 14027382981)) (node (lf 15369781444) (lf 5682263782215928414216) (lf 15369781444) (lf 15369781444)) (node (lf 3260753) (lf 7674755349754201849888) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9739988966106397196292) (lf 819738704125280280) (lf 114361558040656) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 8412670144302153367576) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716465226540220432) (lf 1144046255204073536) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773485287) (lf 6051252709085342334988) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 1466517) (lf 8053587996) (lf 1466517) (lf 1466517)) (node (lf 999917328870719638) (lf 9371981933915436531796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826438225983) (lf 747678907909849108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233353) (lf 981896878281670732) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 1144014369366474806) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 1144039658134372452) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227943) (lf 7305631313796454940698) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777241) (lf 1080990363466727526) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 1144034160575987770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008761233574) (lf 6125039683181291503624) (lf 127008761233574) (lf 127008761233574)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 909828290939273254) (lf 1204357)) (node (lf 12013838499) (lf 139647037456504) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 981896874993221696) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 7305676339897124077576) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112159850864778) (lf 1080947482513244184) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228243499) (lf 1008889887468552216) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 8412724216084984234060) (lf 1728595) (lf 1728595)) (node (lf 16175186128) (lf 765688908372852748) (lf 16175186128) (lf 16175186128))) (node (node (lf 46731190542357) (lf 125353654517818) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 1008923970718318620) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 1035945570093285462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 6493947550754970746902) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 116557293224020) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940565911115702276) (lf 8412697182392592056374) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 12986944728738600452128) (lf 720658411603361814) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 8191264180520473935898) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 909828291207708714) (lf 2483101701)) (node (lf 6912598055) (lf 1143997876691763224) (lf 6912598055) (lf 6912598055)) (node (lf 114362968260748) (lf 1008923970718318656) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194637) (lf 6493920523659648335884) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302667) (lf 119856096296988) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 100059853537308) (lf 401455) (lf 401455)) (node (lf 51132995510293) (lf 9371999943915899535436) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 7010438369321756573716) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 116557561364544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1053967664244621340) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1035947769116541018) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 6494001593950499291158) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875818004) (lf 119855828107354) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027664488512300269574) (lf 9371981917422762115126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789603) (lf 12349038680) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 792721501253402656) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 8191246178216592326704) (lf 13221666949)) (node (lf 3288637449) (lf 963853888912883736) (lf 3288637449) (lf 3288637449)) (node (lf 14966989007) (lf 1144037459110920256) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 7010438364923710062604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 100059450884107) (lf 3288473609) (lf 3288473609)) (node (lf 16107577488) (lf 131948912001052) (lf 16107577488) (lf 16107577488)) (node (lf 103367511432038939215151174) (lf 8486511196778003169364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6272613642368306118676) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900678) (lf 128652189450304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 139650796011694) (lf 1035927976698921014) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658228184424664121374) (lf 1053965466160939104) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 7674701301061115166742) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 1035953267949748324) (lf 10805829783) (lf 10805829783)) (node (lf 13960265924) (lf 1144026463994478650) (lf 13960265924) (lf 13960265924)) (node (lf 15369535652) (lf 828743704423596040) (lf 15369535652) (lf 15369535652)) (node (lf 3391829) (lf 999887084515426336) (lf 3391829) (lf 3391829)))) (node (node (node (lf 684626317392527492) (lf 83567178874887) (lf 936853182003937342) (lf 684626317392527492)) (node (lf 2885984269) (lf 954846691940007960) (lf 2885984269) (lf 2885984269)) (node (lf 123709085573325) (lf 8265096220299510841420) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485231) (lf 7010483400919983849484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 1080963973643681803) (lf 1204243) (lf 1204243)) (node (lf 12416491669) (lf 981896874993221660) (lf 12416491669) (lf 12416491669)) (node (lf 66526963769431) (lf 9372026969911710318676) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544365527102) (lf 7010555462912068419604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094462613) (lf 1035940073810214988) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624713411) (lf 8486421108292781178934) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 9372026979807314968678) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260715) (lf 8191075029336124031002) (lf 3260715) (lf 3260715))) (node (node (lf 87045020344130017658339344) (lf 126451891093515) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129206509478091) (lf 123153356161082) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121016421) (lf 6125057697579801018376) (lf 8121016421) (lf 8121016421)) (node (lf 3162463) (lf 792723700276658212) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 828755801064947750) (lf 548869)) (node (lf 123705863905425) (lf 1080992562489983082) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314768067) (lf 1144039658134208570) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121098341) (lf 8781388844198808289288) (lf 8121098341) (lf 8121098341))) (node (node (lf 614411) (lf 981868290710913048) (lf 8781560015069509140550) (lf 614411)) (node (lf 1351106279309082636) (lf 8486466127796380549144) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 15101206733) (lf 954875279242330188) (lf 15101206733) (lf 15101206733)) (node (lf 8855513644349823500462) (lf 7010501415318493364236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 1144014369366392843) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 112158239719452) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865689) (lf 9371927891819419615318) (lf 66526426865689) (lf 66526426865689)) (node (lf 140203706269886) (lf 7231979442191768993812) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101715631349909) (lf 1144026464867303500) (lf 101715631349909) (lf 101715631349909)) (node (lf 15235342531) (lf 8486457137089800208438) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194654) (lf 1144046255204139120) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3359031) (lf 7010528444612839030810) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3309935) (lf 7453376409769309945894) (lf 1335431)) (node (lf 12013887651) (lf 83567178907672) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947140) (lf 112158239719488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 129207851638955) (lf 8191147077034557440008) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 100064886702108) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1026904285978066968) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 8486529206778466173004) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 101164465717260) (lf 974965) (lf 974965))) (node (node (lf 10182981046451145187332) (lf 131950724382778) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 828762948696850582) (lf 1026940568519524380) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245001371) (lf 9372026971011221946454) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 6493974572352735019030) (lf 3195149) (lf 3195149))) (node (node (lf 86871821664394) (lf 1026938372113596502) (lf 86871821664394) (lf 86871821664394)) (node (lf 14295867589) (lf 8412724203990356328502) (lf 14295867589) (lf 14295867589)) (node (lf 123709957996704) (lf 855774097408770084) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522881) (lf 828752502127362080) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 8781505956480817807402) (lf 2483200005)) (node (lf 819750800901554310) (lf 8855256894083166552088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 1144031961552699456) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 126450682527755) (lf 1695879) (lf 1695879)) (node (lf 401425) (lf 1026920777309929500) (lf 401425) (lf 401425)) (node (lf 117112149942421) (lf 8412679184486756958292) (lf 117112149942421) (lf 117112149942421)) (node (lf 15168323762) (lf 6051225691885624573972) (lf 15168323762) (lf 15168323762))) (node (node (lf 100615582834835) (lf 123151745286151) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356211743) (lf 126451891093532) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 1080983765390327898) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 7453277321781414592534) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1026943869671735392) (lf 2214846491) (lf 2214846491)) (node (lf 14430036163) (lf 1144014369366933558) (lf 14430036163) (lf 14430036163)) (node (lf 15772442787) (lf 5682227753418909384712) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 101165807894560) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 3539327) (lf 882809992917844030) (lf 319495)) (node (lf 7181131819) (lf 7896125281440327368728) (lf 7181131819) (lf 7181131819)) (node (lf 14966972615) (lf 1144039658134208576) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 6272586616372495335436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9731940489) (lf 954863185621057590) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 117653516058652) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 8486529211176512684116) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007723) (lf 7453205263087864905748) (lf 1007723) (lf 1007723))) (node (node (lf 48929945346069) (lf 8053587979) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356162593) (lf 963870381587300406) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 1035953266674679908) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490077) (lf 936831191771381782) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 125353386246244) (lf 14966579355) (lf 14966579355)) (node (lf 13960249480) (lf 1026938369496236090) (lf 13960249480) (lf 13960249480)) (node (lf 61029808136231) (lf 6493929528659879837704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 8781397866791225835556) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 7305703377987562766374) (lf 548875)) (node (lf 123156108132496) (lf 1144042957541720170) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058123378647646346) (lf 1144040757645852730) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 7010510420318724866056) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 1026904286984699928) (lf 1071971067906162768) (lf 1663115)) (node (lf 1351139265060569100) (lf 9371909843336049639448) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 123709085556881) (lf 963882478497087564) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 828753600296828940) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 112159514787898) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 1008922871206674460) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900407449987498008) (lf 1008923972329013334) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3350935) (lf 7453376399873705295892) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 1008922874092453972) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 720652914045222924) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 855785094605422618) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3482023) (lf 828759099868315690) (lf 1597579)) (node (lf 303139) (lf 981868287690506264) (lf 303139) (lf 303139)) (node (lf 100344827939109294114897932) (lf 1026937269984591936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 129207784521898) (lf 999873890375893000) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647215) (lf 4295196683) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 9371981900930087698456) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9371972922318135263308) (lf 14430134467) (lf 14430134467)) (node (lf 1007735) (lf 7453376395475658784780) (lf 1007735) (lf 1007735))) (node (node (lf 10268876933) (lf 139647037456442) (lf 10268876933) (lf 10268876933)) (node (lf 12416630936) (lf 1026943867054456860) (lf 12416630936) (lf 12416630936)) (node (lf 122060489179290) (lf 9371954915616207143002) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162383) (lf 7453205264187376533526) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 117657073287254) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369543813) (lf 8486529194683838267446) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 101166881873968) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 747685504979615776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 1071957878195994672) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 963853888912834584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 119854821228608) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 8781316788803793485836) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7600842271574581133446) (lf 131950724382748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 1144014369366392860) (lf 4362477585) (lf 4362477585)) (node (lf 117112082825364) (lf 9371909876321398472788) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523817079) (lf 7010456383720266088468) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782161559) (lf 125353386082368) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823216672815) (lf 131949449314332) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 8855464099248444571744) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326231) (lf 855785094336987158) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1053965467436007520) (lf 2080595991) (lf 2080595991)) (node (lf 15503909063) (lf 123151745286202) (lf 15503909063) (lf 15503909063)) (node (lf 59930162274341) (lf 6272523563778688778248) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178833) (lf 8191210140623480274976) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 126452897726475) (lf 1071961177267748926) (lf 1368199)) (node (lf 1053937981793255562) (lf 7896161310237346398232) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412365) (lf 1080992560946430016) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 7453178237092054122508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715081) (lf 981884783653765174) (lf 10805715081) (lf 10805715081)) (node (lf 12416606373) (lf 126450682822684) (lf 12416606373) (lf 12416606373)) (node (lf 122060220809366) (lf 9371972926716181774420) (lf 122060220809366) (lf 122060220809366)) (node (lf 893021) (lf 7010501419716539875348) (lf 893021) (lf 893021))) (node (node (lf 18143619751945) (lf 139647305891904) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 1035927976698970166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025162911) (lf 9371999957110039068772) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 6272613645666841002010) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1053968765702455398) (lf 1318945) (lf 1318945)) (node (lf 58829040083011) (lf 1026940568519524410) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407143297191) (lf 828747002958528520) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 7231889378995314442276) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 855785095410728998) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1144046255808168048) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 139646433427514) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 8781397851398063046664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 1035911486507892760) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 8412724187497681911832) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 8855419052257054507084) (lf 16174948497) (lf 16174948497)) (node (lf 7583965233) (lf 828755799320117260) (lf 7583965233) (lf 7583965233))) (node (node (lf 7748434236364146507923) (lf 119856096297018) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1080980466318344220) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1026938370838528086) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 999880487445659668) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635262088) (lf 1053958870366240852) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11953868503918561476612) (lf 8855401025763917086774) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332287299617) (lf 101164466003980) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 7453340374375221149722) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7674638261661448142890) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1053925882802176024) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 116556286296128) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 6051198665889813790732) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 116557292929052) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1080947481506611224) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 9371981929517390020684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007699) (lf 5903633724897170210836) (lf 1007699) (lf 1007699))) (node (node (lf 954846693886673028) (lf 112155286831115) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 123153356161052) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869909) (lf 1026940569861783642) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 6272631657866327261206) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 1035947770391609434) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 9371972910223507357750) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 104465953628222) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 765699903489130528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 8781505959779352690736) (lf 11074117765)) (node (lf 3288653833) (lf 83570937249816) (lf 3288653833) (lf 3288653833)) (node (lf 7449862223) (lf 1053965465221333056) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 6272568601973985820684) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473613) (lf 139647037456412) (lf 3288473613) (lf 3288473613)) (node (lf 131953275027600) (lf 119852807700508) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232775720983) (lf 981901275053113428) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 693635712381304852) (lf 8523800679) (lf 8523800679))) (node (node (lf 6715326495144419672198) (lf 126450682822667) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833775) (lf 981884780365168694) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451359) (lf 1035951067651424352) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 999900282413105174) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 123153356161035) (lf 6375596055) (lf 6375596055)) (node (lf 13356277897) (lf 981896874993221690) (lf 13356277897) (lf 13356277897)) (node (lf 15369781412) (lf 5903624711100845686792) (lf 15369781412) (lf 15369781412)) (node (lf 3293521) (lf 909815091565248544) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9731907717) (lf 819738704393715736) (lf 122058139484248) (lf 9731907717)) (node (lf 3288686629) (lf 8486457120597125791768) (lf 3288686629) (lf 3288686629)) (node (lf 12396716473473078771728) (lf 139646433427520) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407411994831) (lf 6125039685380314759180) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 1053942377423388726) (lf 14027071633) (lf 14027071633)) (node (lf 12013838485) (lf 139646432968732) (lf 12013838485) (lf 12013838485)) (node (lf 53332287348821) (lf 8855491114249139077204) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529118) (lf 6494019607249497178132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330573015638421438472) (lf 1008918476045942860) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 7822338321638029361206) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 8855491124144743727206) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260711) (lf 7453205266386399789082) (lf 3260711) (lf 3260711))) (node (node (lf 35736342732817) (lf 1080990361923141643) (lf 35736342732817) (lf 35736342732817)) (node (lf 99740291233317385788735498) (lf 1026943867054456890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857387475110) (lf 6493974564656153624584) (lf 130857387475110) (lf 130857387475110)) (node (lf 3473755) (lf 7010555471708161441828) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 936849888703545382) (lf 1335429)) (node (lf 15235063971) (lf 139646433427467) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140365) (lf 1026932871938015296) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288167125515646877738) (lf 7453250292487068925960) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112159649513604) (lf 83571944390680) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449468971) (lf 9371954879332323426328) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 8486511192379956658252) (lf 5839167571) (lf 5839167571)) (node (lf 16175186096) (lf 828759097855049740) (lf 16175186096) (lf 16175186096))) (node (node (lf 46731190509573) (lf 126450682773515) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 1026938369496236060) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 9371981935014948159574) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 828747003898052630) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 116557561659476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 8486484158687564480566) (lf 14295802051) (lf 14295802051)) (node (lf 12986944727638820388896) (lf 82471224541206) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375425) (lf 8191291202118238208026) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 101166478983210) (lf 4630585349)) (node (lf 6912663591) (lf 819738698957897752) (lf 6912663591) (lf 6912663591)) (node (lf 112713499443340) (lf 1026938369496236096) (lf 112713499443340) (lf 112713499443340)) (node (lf 925805) (lf 828743704692031500) (lf 925805) (lf 925805))) (node (node (lf 1433739) (lf 123154631229468) (lf 1433739) (lf 1433739)) (node (lf 4362477615) (lf 918834384642424860) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 1080976068808933452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395718072385586) (lf 7674521155976508391444) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 117656804573248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 1080989262411497500) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 9371981937213971415130) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 828753600967917590) (lf 3227925) (lf 3227925))) (node (node (lf 10478164982626875817996) (lf 119856096542810) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736546106338197510) (lf 8855491097756464660534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772475619) (lf 999903578733396030) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 8191147090228696973344) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 909823887658270768) (lf 13221798021)) (node (lf 401445) (lf 1026904284635594776) (lf 401445) (lf 401445)) (node (lf 16040730831) (lf 1035953265466703936) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332299202606) (lf 7674521151578461880332) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957257) (lf 100064886734902) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8053538844) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 8634085149367948017748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 6493974571253223391252) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551422750854) (lf 131950455947328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 139650796011678) (lf 1053942375476838454) (lf 139650796011678) (lf 139650796011678)) (node (lf 105785658228184424395685918) (lf 1080987063925211232) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375389) (lf 855766398478565398) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 1053967666459263076) (lf 12819112095) (lf 12819112095)) (node (lf 114362498449544) (lf 1008922871206674490) (lf 114362498449544) (lf 114362498449544)) (node (lf 1892455) (lf 666607517547266056) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 6494001601647080685604) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 83571943931928) (lf 8191291221909447508030) (lf 1138699)) (node (lf 7315218469) (lf 9371900836136794882072) (lf 7315218469) (lf 7315218469)) (node (lf 132505178595533) (lf 8412670172889455689804) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 7305631306099873546252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 1080963975456096310) (lf 1543675923) (lf 1543675923)) (node (lf 1351829) (lf 1008918473160097820) (lf 1351829) (lf 1351829)) (node (lf 53332287348761) (lf 1144030862041350228) (lf 53332287348761) (lf 53332287348761)) (node (lf 140203773386943) (lf 792714904183635988) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954929289) (lf 1053954472319729740) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 8633995060882726027318) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1144040757646000230) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375405) (lf 828753601236353050) (lf 3375405) (lf 3375405))) (node (node (lf 87046200935750735069642768) (lf 126453166309478) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410282221763) (lf 1035953265466703930) (lf 120410282221763) (lf 120410282221763)) (node (lf 843877) (lf 6272631650169745866760) (lf 843877) (lf 843877)) (node (lf 3211615) (lf 8781442902787499622436) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p40209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1994383479b900a1e6a3e3c79d0f8d47de02890fe80fb013c03e51f5891210e23a9c8490ea547ce07f8163027947c601983b8a3df022c0f391e4a3db077406751eb843208da85ac3cf09e11dee3bd82688e6b023485a40b18e6a02c28f4c05121a9479e07c845b019d479607c91c588ba033a55dcabb06922b423a4c157003a463203ec17b00f91d0641287408e67018c05880630e6620ec3a491c50279478e34a8474a3c30d9c0fe51df810a46028eec7b50e35476e8d18202a3b31edc3e1c84b0f85459e04682a7019d1036047840c8ac31bd42b047b98162459c09f472f81621cbc399884910761c6c3dc8075000e0ef28ebc32106c910460478410a3ab01bc15480cea307460c10151d183a2020c8e851d381ea16aa8e8c103060a46028e7c063077d47363e784748e731ce405851cb85fa0c928e4c06302d204fa8e3c61707ed47161818246a387165486451c18e3e1f4a8dfc72f016120ce42888330d7d46f61968324a377018c01f8074a2bb165423b515986862d5a385c0b122b2080a00bc017016245743854275811a09d28dcc2ad0d191ebe41d87ae8f7f1e743df47318e6202c2864c0b108ee432439751b7855a1a728dac03b00c6036c0d8807523671cf409051b1a33e0dc28b1c21922c546be38f8728a35b14d4251854b0a3546ae2a58d52a28b01bc8a251a9858a0dc28d3c34306d1469642f879190a21e428d1d1690edd46863ec879d0e5945e604480eb22f1467e42087a2a33b0aa4123519b8de220fc428884ea2db02dc061916c8dc71b2425085070a6e1b8a38ac7150fc545161549144a20b44142cd519990be1fce42887f2a32f0b441b4513b8daa0c2412c83688f1f1e3c42e913a9083210c42047378e6e02c23eec8510fb946562fe8c00a3270da438cc7190f1d1bee36c85510df54646170834d066d463e074914890b7217442d91348e7b1cf4425871ca31b03bc0bf807ca317117c067518981ce45d28c3c06d03d20c5c0ab5185831603bc104477b816245743bd477590761dd28c1c76f0e3f20ec38f518180ca02c48b38144a16f21743c7472790961c9a418c6bf0de242dc418517fa2f61bea8bec6c9226a45ee37890b710b545e602b8098a2ef212c3bd4725838e06cc05880970e5e212439251758112013404c470f8f7e02c43878738a2e71ccc058517190761ee28b7c37909b60f128b6c04f00f945ae0478459019d45968b280b0a2d320ec3a451678e9220ec39951658e6a43bc09e5149811245223a2c8490e89452e058914b0e35458e15a806f062a091a3acc8250eb145860e7813ca2bf01ac03e475590961d5213ac21b04e91ed642487b4a2bb212c398515b8ed607fa8acd14b0ed506ae04581aaa2af02dc1694777820a055a3a5c74b104a1dda8aac74510921c6a8a9c1fd024245463b6914d90961cf2874c08d22991de604790e88e1b1c343bc514f90be20664288818a29b0ac413841af811604340d7514b90921cba8a4c0550131451e05b80b906c9451610c8246905b01bc15a821904911c4e389882ca2870eac2645141811606ba1afc4670b190d761af80c906b944fe33587028f1b0e9c26447178e2e1e32111c223044a1b1a371c4c10fc61b8c38ac715108944f62a081f50b3544ee3cf836aa273053c1935137833a06f289ac6cf2245446688c878ea2670aec1b451258de21674892884ea2631e941b5512f843e00da38cc7190f3d44b636d86faa2570dac18591298f3e1e1e42e8786a24f16643ee912590a22022891c6e50df5448636486e2a23f04ec1854835906a1afa3b1c7630fbf210c3ef47f18fe221743af47518e2a1d4288ec7f9101e1e5a3edc7db223721743f8511990ba20f288bc0f505a51c46388878b0615445628d86bf0fea210c41a47e790ba1f9a889c6c7222300c401985c8a21f1b8427f813b09bd4436158826ca2170abc1375109880610e2883c599220b2104421880aa207086c136510189d2138c08b50ff80d603c403e50c38706430a87ec08f08c20e0c20850fba1f643f42fd8607196943f665f85fd196543ee6568cab0c02329a87ccc870c1631fa87bc605181543d623381eb09d21612879c4f121b543c63dd90ef904a1d2a876c0c1018e00da875c6f11026210c429421f843a087c36350e988c61042873c0ef03ba05fc10450e58d3a1a9415690e388d6033a870c10b096d437e36084eea1bb117486dc1e10b09436617b86c6a1af03bc0ee817f04154356077806b031601f23fec8490ff9434e0bc8105026d084e05a80c3041d083610980b704194346064820ea19f03d416d50cd88e6432e3da90c990921f3a863c2ad0d15430e0478461081113b61ea84ec8b0f023c1be90c28b07161c0658582a18b11742c450c38862116420450c18de20da442788510f4142fe11a8233006d42f636a85090dc542ee29c86e907e218dc28c90b98de21fc485bc85d109942d61598270a167088413650b18dd218dc1f8861c9023214440850af851242b63788783105e2152855c6e90a720fc428f50a98a6a146a853c481092a033a852c83d2147217442d50a18d921b4c28086e2835304540d4509f8d8217d42f882b7048d427684e8ce109f2343284ec4fd0a06332a84dc6c90daa1b8a84cc4a9095600da84bc6eb05c20cfc19a50958a6a1ba42a584a30a31424e31e853f084d4246166863f0511) (ReplayFast.packedGroup 6 0x42dc3af52f1a5d61bbc0418087010a191431c863f12f627c44fb85b90cca18a438087030a920cf42018339136a1e5c3fc851ca5d74bac2a088c6a5d7255c975891ea5df1bc43579120a5db16e42eb52eb8106021497686ad06761e5c3b392eaa5db1bac378876925d74b9c46352e98676247a973c08301024b960fc81bea5c746b4970c7f525bf210489052dd88ba126406752d9810e0214323866525b14b6e2d8861ea5b318744f852d78942147a96ac08901d2033a969c05901350d561988354a5a31034208837d0881488607b9220a59f1c9c3db52cd83b61492965c1e101ee471242bc06509b6215c8788144a59316fc3144f97807e0efc784d1dd00e93aa67cb8f09036a3aa2963c04d01354b160f192c3821a069a292c52503514b0634885e10cb94afe08981a6a57b0754182813ca57712b42b1852aa573041c95bc1db034d4ad60d381ab022a14aa959c1dd04214a8e06492a2a40b171c90252b1855a4a82957c0330212042c1e992ad8bd21b1a955c5c90d8d4aa60b092a781ea0822952c0c904114a8e07c92a18d360b6a94fc56d0b454a7607a820901920b4a94dc387070a1b1a3bdc085053a0cc43bd5299894a132294bc6710e01455e0649156a52b03c4169529388ce0f4a948c449101d4a3e0759148a51b01b40f480cea51700e403a52898b420842943c56d0e094a1601c841d250701d48d7d1af012d4a063ec8476a4ff07ac0ab527da2520da293dc67b0e0149e631788caa4ef00748af515b8e8a456a93ac5b90ba948ce0f482ab246549ce332862c8313013c0c45271830647da937c2ad05a547b603691eca4db0aac88b526b853e45ca934c03d00e9499e225880ea4cb07b41ad5263855607b48f2526183da438a92fc5bf0c5d4976252878ca4b7165c239525986ea0ef292bc667019d495615582d2a4a704140af520b83d201b4905525183fe025c393876ca49f150c3784015802a0efa924c46b2491438e15c90e2a49b16e4317524b8e7e1ca2924c6ff246d491e0808120a48b107404b52438b2e07fa920c21f046d48fe2c984d703fe468c09f523d89b6051291dc80f22b5473640791cca4731e6435f523785721a2a91ac4bb024506260c4915ea4670c5c1ad52318dfe0d72917c37b07a548b62a391f2a457134c2ef83d2a45301448af522786ba48961ad82b90e01488e1ba83bea4431684107521f88b60f4a90ec10502ad486e24986a4a3a303bc8e8521988d2033a90bc4890d4948563e78472a42743ac2e852118e3e01d2907c0ed086e026a8f9c6f123cf1e9c1b5438187020dfc36351e383a6203a8e8c1df0411473e2b68700a39303bc8e3c185237f013c8af51b590aa20342cc51918f9a21521a8c2c506a145fe0b49160a2fb03b404c516f81d20822399c06f0e654576372917e8e4b0354392512d81ca478a854c0df08e5424e224915c90bb021c8e3456188ae158242cc2a123a1215e227916e90a304048da484f8dca45f2425c1c923e5212603891e6908707248e4483b888e473a41ac6eb232120be372912c80eb018c03a461d8dce187230fc6e70c3d186e373861a8c331b9c30c45218dd2148228ec6e90a39146637485188ba31b2c2e841a1810606820d1c08303450f0603483c0877f01a41df43f5810e0fd21dec06907790f1603483c4878701a41e1424180ce09020a2c065028904fe032813e828301940a0414380ca050a09ec06502790fce04383f2812f020404b482988e2424a262c6cd0989130e36684c289831b342604269810a09a21fbc08707ed1bde37286f6866b1bac19a451f8dd2147a28dc6e90a35209e37490a886771bac19d43398dd60ce219bc6eb066d12fe36684be8df31b9437c46fd8dca1bf203ec06d00f9209642188348f17210c3c548139086204a411c851109d1f2642887c88f0321443c0476190a21d8239fc83b0e7d203e42491be8f83212441147a990921f023d3c7a90f4d1e663d487988f0b1ea43c247698f521da2406c80f10191fe640787f88fd3203c3f447e3901e1f8a3e6c80f0f991d9e4078766903b20bc40e47cb905e1f2a40ac82f1029205e42e88168f3b1e7441448078f3a201a3f7c79d0fdd1f663ce87d88f671e743d94805900a209a401c82510051fb641287ec8ee320943b847ad90961eb2378c8590de1215642b86f0909f213c378484d909a1bc2429c8550de120e642986f08d7f20e435f4837906e1afa1a8c33103a20a741a85161820601948b0419f838e067a906c0e7009a457a8cec06f233946b637491ac8df71b9437d518d80d646328c2c1df2309442e046910aa21b02348865103811a440a204c08f0811027e044809e848f01bc123440b811e102a207c08f081d093e037824e849701bc125424980de0922126c06f049909b6046826c84df02341374271811a09c2859c08d216509ce046827282af01b40ab415d80da05720afc06d02bd026e044809a813b022404e415b80da056a0acc06d02b106a604581a8834f022c0d341ad811606b2905c2b9231548260ba81fea40f01b40ee818102ad1dde0ee806d02f21dda0cfc083020206c40cf52058b8a00da3c1c82f0f05480e0ee82088133022404c4e819d0206cc0d88e469d033a040da8ee68e9301b40ee817f0e9143762d090dca4030224074809887a701c41e951ff83c216328fec5890b1647ee2568530a3f3)) (q (ReplayFast.packedGroup 6 0x4dce0ef80cea6e303d49b7c1e1019d4db61539102a6d700cc99a9099026d48a6077922890b7216c41e5369878e00da9aec06d26b94d9e2d885d0a6cb1b248cd909aa6c70b348604f099e120ef29b0ce4b02da38c28ccd1990a354d7e28787ef0e454d7603884f2861f03dc0748e48860f0c1c35a830ea6b700e420b8096a6b3145c1f953578bde093a9aac61707e94d4e15a835aa6a3203442a534f81be11143dc5235809248d29a6c08d0562033a9a5c5871c8d4d2625d850a8e7b12ec39e8074a68f044c8a0857706b94d1607f81031c654d0e155835a8e7b1cf4091534183be0d6a99fc0b906b51ee603287b8a67b017c01b53398ada0d7299ac5c10d8d4cb622a85e1077d4cae0f1810d02bd4c760f282b106b54bd615482d685bb03ac04d42d585ba02e416a504784ce192c8234a03893e13dc26049fd895a14b24fbc64b0df106ee0dd89fc93e34c7498249db874e13424e5c3ab09921b042ea49b5894e1e324c9c4a7099125ee1599102918f03b404d486f8fc621523e4c5350b35147625384ca87f7100c95d41bb8376182c4ed41bb837621bc41f87f30f92272c97a897b132620f4851876107f6280c36786c90dca020c04380811046231c31f8639037e27dc4f881ef091a169c2a486f70a3a191c4da84032669264e463853b0a8a26d499c8992a647129c267530386860ce297ad2f510de20fc1fd8a030d921b9432288228f931f241c7886f107e1fcc0dd932d132614f41fd8a030d921b94411863926451f26043886f107e1fcc04181bb265a264c96b89b50a7a140c41e90a310321f741fd8a03010a12fc24e86b90f9225ec99586cf0b72100c29593030c514cee32386f68f9306ec437883f0f921fcc99689930a7a021c040864508594cb699d932d0756133a99dc5350a7e26d44bd9339894e4cde1d884ce8c3b18e442688170c3926a60a784f490df21bc4e581bb07f6280c36791210a0613f44c989a9265f0eac980c4a5099921be0dd886f12f64c844c985432602231a990c3ab09a14c064379300a63b486c24980f50b460784872530192f60fec50186c90dca4c7498087670c8a215298ed3050c1a27da982c4930b554c0e32385490ded4c06041808126014be6429881d0c3d4ba625284ca912b0ec4268486fa63a06ec437807f090e0ea421c84d1132613e428389a9112a0f9c1ee85d50bba01441e583c70b7216f420880370ac6052486f47e585ca0c020ddc1bb0fca264c2a288c68fcb1f944da84a70376231c2a3878d12f5255e1d885da923f041c0d347e5a60a06ee08c8083010206ec9904769891a16aa3b2c14f064906ee3af90b7010602140dd89b5010e446c28f86bd25d106ee0dd811907f6280c36486e510aa1d9c97c41c18a9214b20ddc119010602040dd849d094e12b44c989a909f213043f28769264106ee0dd89cb0232247c29692b90232020c04085a7118e07043b28783260627dc246864512f5247e1fd8a030d9e1524997885f2246247c1a18956a66b190c31c89db13e24cc62dc8628837704640dd883f265f1d8497c531f880614aa97cc08301024c820ddc3fb140606ec4c9850326353e6e3b3885483773e6c1fd8a030376129c252932d136a26a43f9854d09fa20242cc41bb8376231c0fa92f88853053c27741bb9f36046404180810376021c04087650f961e34264897b071e10a27cdd31f13263e6c28492f8a1070eac2ea41bb8376231a7cdd31f132602049979083136a4cc42a485951f36129c296852b266a4ae47425335820e017421a809b266702dc0d34f9b8106021c7cd5331a63e264c1fd8a030d9e4484422880d118e44f497c508387f6280c3678083010e1534970851c9f37420c7cd84c9020e14a40d6532fa63e264c236838f07ba13242c783fb1406021c2538385094a26d42c183d30a9a1184846532d8106021c24e84a70a3e26d2995c9f10c72187a994c7e3264f211489053258fbe1302991d27513e14c7e08c808301024c7c41f876126430704463531f8a064c761fd8a0326371b3c89053198f5a1f42405c80910161f7498bc84109821acc89053158b7a16ec01b52e78a824b9a96cc4a70a550fee96c89f707f61fdc3c193038c7e020404282c905154b6696c9302a627123434e53038e060cf41fd87fb0f32020c0429302a5b3199496c89f0a62306fc0f785a4a5b30fec3fb881d0c724b62987c1e5034d4b5e29b92d6a61b19cc067530b8da64484975d19f06d5148624685a287f74bac4e5852107f64c1e24985a2904311b40f785a687f74bac4e5852107f6208498289b5260e4bd44bd5309859a0a2a983c40325f5148604180870a92159c2b689b51352128c29048218dde2082982c53b118d20864f88083010e02143828701067a191c30e88210f324c0e19c891ea5ef0ae434352f58a8e231a1fdc9f725d6272c97a89b50ace4bdc4c986cd07f625ec31e92eb13964c0c375891ea607020c043808110aa1d9c3e6842b08da231c2d3930183de06fa97fc4f925fb466c89043fba5d6272c2b387050e020ae497e840307f61a1a97ed2eb1396159c97dc52f0e0a079495a52f98266225297bd2eb1396159c253852d0a561c1438081e5057211943438621257e1b1a97ad2eb1396020c04392d70a3a147c4c98549093a128c4d484eb0b464bc61ea84c8a5d74bac978864313b54bc6978891ea5e7) (q (ReplayFast.packedGroup 6 0x2549e753dd8cd61c029edc4a50d8d487e1f1921f07cd4f660ef934c92f716e4926897b0c514f5e201843ea7ab16dc2ea53d38c8a025442987cb085d464629a854d0a3120a629f919110514f461d083af006d4f3e0e18763098547c600e91f0a79b190c11882c5051d4f2e1a4836aa793016404f525f811e023492f53c7a00e407430b9024a78b180c4ff53c387560f8a9e0c6e50dce24cc4368922a77f023c04686530c5a248a75ac11d1d694ef60478089087920c636f85b510614eee1418e969ca318dc72853b9805a091a9dbc47123694ed69a8859aa767121c2d54837906e1f8c25f53b18a864bf29d7c3f1212939ae3228e6aa75b152442753ab8c8e1be29d4c6630d3d3b367708ecd036638fa9d2c48708794e86405859aa73f151c29d897483373b2c2ab833103354e76047808d0c72190c491924d12394e5e76c81b31c6d2776302860b13b9066e044808b0336155a98bc64525f93bde044808d1d2a06d477b530184fa09dc75052799d0e09e47fb5207811e0224246843ca257023c04585670a5d3b2e0468ecb225606cc0da8edca2573b2c044808d1c7606c473c511f8a7a1b24281885510721f8c98b4e6b811e023431c86431cd53f0e1f885188e1f023c045870e9d6b3ad471881b31d6d3e3e370911e9dc7127c27d84c090df1bac4374e518b62099c1f8861e8e1f129c298419b9f0e0c1475a8f19036e39420becee303361c3c01580bd02ae057c05f835b12063e3c0be88d49f1f2354170808f01163e3c3cc8337033a47ec4df4f8f8116219c7e189bf033a3e3a7e1c08f011612b46f8853314421524417417d830205f42ab4ee383363b8c3874f878112022c7b68ec9036e3992771c903067e25a2767c63904ce0cec30d8795903a1e52765c089011a022c7338f6f036e3b2a484cecf12120d0c4714ecf867e0d344b748e5867e2392754d17b0df139f642987130d3139ae4bf924d12f137c6047808b095a15dc299486d811e0234939486b8dd64e32309c6130c7618d4504461393be18cc4f245578112022c188c6132601066e05e802b02be4e940cd83110aad1e2e36a93a88c273f0c77181b51cf9155e38788bd11de1b541708139017e02f4044835b128a0cfc435830b1f860cdc28ac7910f110c4605e802b02be066c974870f017e0224045835b0622229c471819d0a2a4a1c48483431d9e39ac0db8f73240e3e3a28ac0bd0166083c9cf4311805602f40ab816102be4e5c188833f069a145489543118272184c0ce853b0daa0b84047808900fe02340458ea9066e3b3c7c38e6b0f261e5c02081b70f161fe44358f73062224f4436939d21ce0a6c25092871be2146c4b780d300ea113c2ab914a8c271b5417086c90dd6023c04688b91162128429b833f06161e243c888331046425c2d6861324f14e5e36a82e102724e5c458833f27514e5e015819d2742481c9cb47118e222182980d3011ee54e8e9d1830aa73f229c9cf819d2743022404593a11dad4ea6185912127471c5c42353a19ef606dc739419b817a02fc1ad819aa0d71f8c422909a837b15b42d2419b805602f40af93a5275206f40cd808f011a18e432193a111f106f601580bd02ae05f43878139037a06749d1819a8a2b4a1c4b7419b817a00ac0cd8156837b22c436a82e10d921bac0478089011a022c19f8f8f061640ec752906b0f1614541408838833704cc05e802b02be4e949d4877702ae05f408c86c90e1e1bac0cd88a711d2238c29d819d094221543b387f9037a146c0fc85490b4a23c20cdc6c90dd604e417086d5033622e44588537067e1c4441c419ba74a1b24375819b0a7624f425093ab273a4c929d5d2870b4a25bc2a4834d109d4ea63bb802b017a055c0be815f11de22f40cd8944a74f153428d53a5811e022c8fd53a3811202340458e6905023e129d0d24d11e526364c6850313614e7e474850311e14e7649e8503129944ae8958503127a0cfc474512b929a0cfc478486b8daa0b8419f912a8e1f22ac435870e9ce306dc0d88e70a64b4c9441c539b90de12fa9cbc08901164e5a435c02b017a055c0be81830302237c0af80bf011200b4045892d048e0d6c486886b03f22464943893306923f0c980cecf036e39aa7e1c1b103663902435c90d0112022c7e18919250e24cc1a4886a9f8702247e193011dd64e660da8e84a603140c48993010756182c48e4fc3811637b412d8f6c90d739f47b981b51dc51c3e48688df005602f40ab815f017e0d6c0478089011621ac9cc819b0e1e12b429983490aee24ca435c90d11be02f4015815f017e0d6c059808901161ddc107928712660d247c78ea5036a3c020cdc08927321c3c19f819b122d1c3e75281b31f81066e9cc819b10d6134c047808900fe0d141a48933250e24640fc8e7b1f8a06d428b8ee11f9205ec2748df91f86034c1bc844d0e1e0ef29ccc08b1ee23e3c0fc833f069224649438932a72f3c147c981b51d4d4e56157822104914e4e8dd915502794e461549384a71f1b9431c86531046217c9bb538d8c72099c42690b706694e2e11382290d8d4e263f988090b354e1e04282930e6d4e1610c8248a70703e424d538188a20de42f383c4a6ff179c1e1537d82061ee29bdc9fd08214de6043844f101d42360b681429fb316442af4fd79fb242342ca8fd69fb316442cb8fd8a6ef1b5c37c537581ea) (ReplayFast.packedGroup 6 0x18ec6b654bf85661a22a5ec4fd25f94f3e2a293cea7a7151c9e9523f839a48fa3bdc1d10ef5528e02494a2a7ff037ca41537b88ca4dea9fac0df27fd4c061bb93f4a4f34c0493c520981b648227ecc4491fb14d1e0f6934690af075c42b4355853a0d52960c45525814abe23492aea25b112c89654bb81ea083a9ccc6352731438e04490e2a8a70404a2953e383a64f8a9bfc45526fd491606c9244a6eb0aac9ba528581b24a12849c0e321252176228885c8ac307642b0485182de2142a3ac44528e951c60f39470a973079c7ba545580825152767c1dd1d9d4d9e31a9366a3af07a48eb52f581e24bd29abc2b726ad52de1a4882e940714f4501522183c24882425c065109542f636490bca96b0ac488153c18dd64f02292c1e70a4942ce15790b2a967103420584a706fa133aa58c6b90a3d52be23594ad8566033aa55c219048d52a6856828aa94f1e0414554a585520932a51c4bb02491cbe3978003001e3c22a50c2190495527e36185f4a93b1b14193549b86ea0f02a4cc0ed0139525e23282b30c4a1a1aa4ac46b03da1bfc2c44b61842e2d82a49c57713f952463ee84c095fb14dc57e548f8c0e18045ff539987224d9a7bdcf7b273218f431d8ca8a7333dec6b5864119713dee31986370c6a32aa57ec5450a862bf2739ce7327323deaa46c6dd0da61b646bf548b81f203d42d454898b6e17c2a43c0f105b55216679839119690d7e271835ea1c701ac07390e2a907165c23b52c781ce4b1aa40c04f020a05ec09b547f843608daa3ec4a70a5951ee0f3891ea26f14ec89b54798d8e0e04a3bc5c3006d51d61bb841507e54dee312937aa2170884885404b809617341cc54738e020d82a38c4630a4e1622342c5c5080218a2341c683019a1a12a37c2a90491432614b80e50d2e4322a36c05901314c6620e804501b2111c1ba931924b21edc8b887ad0fa60e5c2828472a633107402280d909f613fc1cb931908e5005e0418103039e005aa35c4fb09fe1404671546985f2176aa33c13f0e8e453409254658a6e128425f54639012167aa30c6f7214a4482a2fc30506d14d469a8859ea8bb198c2fb545b896e1b1a739c1b7036239ca3d2c3710b3e20343d2545983ae515e26d813ea64f12e409144dd8da613743f49326a8ab06dc06a8096a8a701040da81229cff010406a8e7ea8a31b04267544f80e201bc2fa544d84ce425aa25c6d3224151260fc859ea88f0314061835aa88b031405a82daa887189413754418f7645c48779173001604faa1fc5b70bad50f636084f0a877031405a82d2a87323440fc8964a49716dc2ed4f758a4e4502392c0830e4939fe0db924a9cdb39b47ba81b51cfd39b60db81b11cd94cde2529336a86f1b3c37b537d880618a26f6c37907e537560e7937c9b93371c6eb8dc5036637526e3cdc71b9206d46f64dc7836e06c46e3524b812e492c0915435807e01d41cc87ad0e394b3e9678096a867127c25f543180e201ac1f2542f85a20dc27cbc3751f2d50b649f82d1135550ae12882531c49508e06380c300e201b42c594230b1150a6037806d00d6384c7a181691f5d509e038806d284b12942785423895a13c2a10ce2d02d637a2a0fc1631bd15076a0e816902de3aeaa0ecee102ca3ca2a0dc2410e960512a0cc0c5018601bc03683610651505e1a4882f282b0da4a09c7a710cd5046038806f0cd617daa07c33f10f1502ea058df504b237daa06c0c5016a4a82a05c25b04c63eaa6edcddb04b63bc2893d127097d502612b82531fe9501e037806d05ca0c9aa02c07100de500e2db85f4804f00640138236a803007c12353ff8e421eec1de800700e94ff631286270be144a6894836aa7f71b04362822aa7f30084014802f006a4fde84c84cca7eb111420a83f3072e1ebc3e253bf811e02343238617277e248c49086318b7e18c29f9c67727e316fc2f851d7856a475a9f7c37d08114fb608081b503414fa61118246a7c7145c0d1538d839e040c0a2531187161b1a767c17902b12d8614d8240940f0444273815e93eb07540a2441b8daa3b3c94391cf0ada0ae420d892716c20d64357c5a326ba429a20dc6d1140e2d147679287239e0ae43688a0713f21b549c693ed06b227d46bb867b019e4fa469d93e3067a15b435a86b30d5e1b240ce83370f2e1e643b387f90de2147c1f4841b262232ca503cecf250e1b5436891cf271a4fb41ac93e927c60cf435a86b30d5e1b2433f86751a822d2c0ce83370f2e1e643b387f90de2147c1f49287239e0ae45038a09019e15b420d8cb92623123c2d392d50879106e20d9310a71b4f8c7679287067a4e329f6cbb90cea2efa9f1cecf25e24f8c9f4cecf095a15b49f489fca7d71194310838b08154fa62b693e7a58a13ba978c56d0b46129497884eaa7c74f8c29b853b162d4f8e66a854516553b3e36886d31a363b3c68185670e0a1c0419e86470cea2fa4690938d0dde4f8c2538ccb0a8a2c829f1c6b50d6214b4295819907d20cdc3ca8618a71b1ad435786c927193b3e36886d31a361ad435986b127ce2fa49f187010c8e19d476753e3867a15249f183370f2e1fe428d853b16414f9e36986b10d6a1b4468d87030c8e19d47678be8a7cb20743fb4ecf9a423b3c9f1c19d16414f8603681590056033a9efc06f049200b406751158a761ba4170819d22291fc63f881bea79f)))) (q (q (ReplayFast.packedGroup 6 0x4f72ae4d5c91099586636c86db1731585ea0986f8ac2b02ec2c6561390be1be2b08c5fb18d5583e25084a319995836247847d019d342654b85011a114f969f290aaac1716d430d560789fa581ab04c38f07c5581e2848a84ab9f13f466354bd8d9252f2544d5cf1511581636394778b8251da8fac3a723e9344627c8d10ac07560401b56018746133aaffc6bd0a354b7e3ec877290b71b3c42d48618df64b7c43052e389fa4b8aafec161065d57ee1e783dcabf31e043d055f7a34211caafac66b27ba1a7c931869caa7b1b2c373953cabe7141c27c8a82885b1b9c21655f18162200c2ad55ef879e17da8ccc6d9094615548cc9122a71315248ae442d87e210b284ac53509fe4e2484a55ed88e24d42af5c38f087d561631c9584abd315342a88a80abcf16c430d4d418dd21b9c6a04d338dd21b9c69955e58afe0f2c27955e388c61612245c47b09154b5e96b95e1a7ca186290cc0712431577e01a84b6aa7b54f441c55dd82321312654c6391951576e94d83d2abb30adc9f455d78176162aaead121214a1be2971c6d325c5574e25790beaba3428c9d54e7d859a39f2aacc1fb2ab21bc2ae7c4630819573625786c6ab9745343db55c9a236146a887c4a30a96443aae3d3d10ba957161d785d8ab870b14a0b55c1843217d2adfc82310be1bdaadec6e50dce3612addc463081556e63738822ab6f16dcad755b58ce2120c34e55b3856e091aad8c3cf07c9566e10d959aab5f0f3c2f855ad8da64bfaad5c5490e0956a620b869899233244ad44b7f8c8a18e45bf5107a20e4482641c6450c72320aad4d5a90a7e14d463d55a998fa14e466855a78b6e1b1a970c3f125c135163738d44a74f12849d34ca18c7219146504b878daa1b445c355a58a7a14dc69655a3858a0da2a6fc53d29bd568629a8cd6ab3f1b3c36a86d1177953fe2da86490c35420636492fca0ff02ec2c24fcf8a9634927e5cfcb20fe165c7e74fcb8b2616447e54fcd9f9a41f42ca9080a69f021c9a74a89a1fa1034a7f84f494cf2a241f88a66ab3b1ba43738ba0a5df211c9775509aa1210faacdc2a704dd5666091915103fd565e1be840a997b18e43228cbc997318e465c55878c72561aacac6390c8a32eaa0ad4150df1564e15b8688ab23192c30c86b10df1351637286e91a89563e411958d8f420dc2ac5d18907c156261c585d4ab0f18fc6c0513d8aa244f265cc63f0c8a32e2ac2c63f0c8635aa59ec6431679560e2518518aa0f1534a834e538276394aac0c5c30d8d55fe2aa854d1a1d55f6abe8d2d0a762cdaabec5350a822cb2abdc5551a1155e68829120aaef0254972557598b6150457a55738da2356265bc6cf0da232da898c767226155c6ab88b070a7e2cdaab8c5470a82328a64ecc9d0a7e15045804c9d993a151c5975545894e017c02d84cea6ef0b14860514f8ca655148a79376aadf55bc29a853b161d55be6688541161953f6a7e84eaaadb190c41147db8a6e1f6aab5c4a12ad3127c6824b258a8a2c923edc3910fb5559e40287bcaa7354e420655658c820e449cd4b258a6e14f459255638ca61b5c37b4c918a6e150c29e8c90aac3124c350555f8aa21bdaaaec54310a5556e29e8ac49027191c40951b7a36e1a928dcd1b90d4955663d391a8aaaf12b4275539b8d9a4e6aaaac0eb0d41554e2568428aaa312342d3554f879e13aaaa6c4890d39552e323869ca98754e4205539980ae027a409c2bb0d4110b61c886370d9a215441c94c30f9a204c216827d27314c461c49310aa9308b4a1f554789f2140c6845539819a02eca9c55458b6a194c30c55438d3a1a7c15480f905a55506249869caa7f0254146553d90264e62a9dc46d0d4932a63218645195154e61699520aa6f42b41465535812a21543e6842c95ff2bfca9a8af90a7e2c3aa9ac5410a8e31f257fc5430a7a151457f553380ae026aa98cb190a8e321aa97cc190a8e2b92a96c1f923e554ae236842aaa530d248f9552788b2168a899c7a72265549631b86351959548e0fc91b0aa43116423286a2aa3f1164205551d9aa213dc68b551b8aa24ed2a8cc38308c2102aa8bc3dd00a60f92a8ac4f91639544e36c915caa2310c422c84c90952129c20854f5817202eca7a550f83f207cc54b550d8a964ed2a85c6d90aaa4572a84c41108b21102a65d4cb15d9541e2a88d00a5bf1b3c96f550583f2540e19f92eaaa03447419d54ff8196055aa5ec6d329794b6e40e92da8917122c06754fd8d8217c2a7dc4af006d46c68d89120a5b718d496d54f9829e13caa58c6db06921be2355c465056653d230fd4b10d521aac30f93e50a3d52c642692f9223652c285cd0b925ad53de1c5837d0ba953d6137803508214b86367850325c24642a79c6c109d553c61d493d4835f078c0d754ef901a167aa76cf9b0385330e2a68551198553ae0fc8b4ca32312848c854e9a1c21b1aa73c4b10d8d1f6e25087db25ad53963058aec8fb71f6c25f54e38962054c27a54e18c6a314a371c11d0dc5537e28184c490b7216c89052398b6a48e2a6ec8251036187aa6dc343180953661d485daa9af07e4975d2eb2135535624483a907c1534e3269376a9a3076c06752f98dce4be2a67c1f926a153363198d70a99707d452f54c98d96530aa63c1f918e529be27e8a6ea98b076c10751a5a34a1be2a61c6e70c6a16c497c54c19b02) (q (ReplayFast.packedGroup 6 0x102ab85c19d23595c261708308ae0f0e3c23683deae0b228c2a88884aaf314f4281957893ab01c403684ad0aee13d24e2c9c513a92726170833f061127164e289c8ae07150ca1949c58c1650144e25701907e1f74a195451a8a2176ab65c38f07bd579e1d593d4ab3b0acc9c5826eaadf17bcb31435583a20d5297ec16325f955b631a95e6964b2c94ab746ab8c4a1aaa871c1ed21c5510637296ca98271b946094ecf820a3b3a9b5c03526d520c63738830a423059c908516580ca459230ec6e70c394fd60329440808f011c1ba85cd09760e6a97ec1c92d413c260b493f521de210c00980051e1137560418dd4a25f01448974ba18d9655b25cac53910712d7e2b685a691ef2d7c47b4b8983e61d8a5afc49316bd2dfe340870296e357d489f4b5f978218345df4ac98266132a47bc8f70b55291607b918a91ef23dc9a048f983be489247bcb710ada2e542b38ba10946152447b8bbf03de2b2429d82d106e21e843f9851b033a2d7a47bc1ef11f223dc5bf8b892682159c2b6857317422e5497e8703261a081c5648a4509f61d8c5af52fda5fa4d06380870505724d025bfc8f911ee2dfc3808705252e0ae40ef80cf01ee168a5bfcb7f17814bf62d0857111f223dc37f92fc96ff16842b888f911ee2dfc38192fda6ea1a8a5bfd2f1172a1b4c3648567174256742d085710ae623e447b8673261a4b541038ac9148a14ec28092fd07f22dfa986c67126191d8e29d84a1023a13043b19136adff0ab49b856fd8ace169a2cdc1f90a82166a8dcd1b90d395beeb7d8d810c7a32eab7dc6330c6e32fab7ccf051c5a05947aa504d8192032c3445003a09a400c1289020adef0224047843eadeb022c0478530ade7054ca1e56f182a60c9ab77d01529cd5bb60a38326add7053c21496e98d8a0c92b73c5bb074a1752b72c6c306495b8e3aa871cac431b3cb1056e18a921692b6fc343147d5b760f68360adb714fca5e557f83b64502668d57f19a234b2b44d68918ed5b6680b82531c5552362de85d69a3f523468f56d78aa246d2b6ac21922715b4e1729334ada3099c98156cf8cd25aec35156cd84ce0a22a0fc56313f95076a0e8df9283e37728a7c3f1229d304e37586e718255b2e37486eb17e94fe61d293f8ad93198c3155691ad561a82b2ec6b52245308e322863918454eee1329690a07f40fc671853f190d40fe29e854319453fae81793bb1fd540e681f904d04f23a9a7f9d2d10d413b0693c90311d320a0c7f64ca5acba33942a18ca49d3b023c7604e899d1240e4751827d1ff93a26744827705063a72744ce8904f23fcab63c343066d5b1622e858aad8702cc05f82d2ad830a9c13856bf895a1b1ab5ed1fd0a5d5aae06696aaad770a9c156862aad7316e4a1f866326da18aab5bc2a704d95ad61338334ad670cbc83656b183c60562b57d0491d4a0a0c80056adacde4952937d2d124dd5aae05d82d2a48b011492256a9843609ca98bc6c9262d5a9e0f1810d02ad5a7e1c484b69d830df401b4ddfad3e3bac6ef81691d815a9609f96a38016203ab50c0ff027d5a7eb4f8deb02de3ccab4fc16302ca37eab4ec2b104dd5a6e1c48408ad330c9c19181e902b15a5eb4095d3a9ce574ab4ace2d209a095c810569388ee04848a687d0ac2b02dcb0a56918c8e18aab10d48d2c415a3e0a79139064a5a3615a8248ad17136c6ea5689982e0cfc5e3568786860daab42c5b9266218bc10d966aad0714f4435568185ca1b1ab3fc267051959f60a4818eaad3583cab48cd6a7471b3c9d1931aacc34054363564dac9a5982b3dd6690d8d59e6322828ea813205c30d4e219c42380ca048fe0acef0b141435675986e0d0c5f15673864e59c608886c6acdf02e405b8360acdb36141338c16acd718bc334826cacd30b9c1748036accf1b24acf92fca02b0bac80a520f80b2483ab32c1eb03294b4605c80bb0d1938869688e20a02b0bb401b4e278d1a1a8270ace27202a098c70a4e2784b2096c7135663856e0922aeac6cf2ba91bde37b86fd0dae30341a18c6aa8c31b3ca30566197aa0d345b94cd18aa23412661ccc319a1597e60886531819597629e853f19114b4612e82511c19296e52d92d0acb712c417686c696af1be45ab86f6acb352542c481eb06552d5ea58834316b215345ab51a58d8a0c8a19cc343234a0ce25aac34306922d52b2bc50316a559565f990971745594e836904d06ce3f1ab28c343066957a619f8a5899a333142aa8cd0952357a454885551505593e54a854b151d388680594091c411cbe034872e97932f241a68b64ac9b0d241a18b62ac97055427a41098212042c36356198d9e5862b24c1e10b15591e0ef8360ac8b58f4805825b1c41272630289c8ac8718144aa5641821e13c2a69c34329a558fe29c950a9a3f1b4468f563d84b258ee1318e0ca7631b2427c93b0a5a34b4461b4a5b94b613e452d850714b958e6259840a80530064014806b00e20ee41f15637854e0b5ab1ac2ad05ad58ce0f785aaac63119c1f2562f8a0229ea52dcc290a02296ab16ccfb156e13ec69252d1988a13ec53043f9887a4b441fc8778ac57128429b95c8ac534cac0c7562789e249fc275562587ca545c8af4d278d9e1b4c6934bc58d9e1b545e25623a3920f7ab10c6d71a39587e24983e49a07128424f8d02ac3b0d241b44c3b8942127c61d561b8ada) (ReplayFast.packedGroup 6 0x99c4dc4edb84ce245c1f8890e9cef587c10741898166022400d808b21aa062446a8dcf0bca3e1c76481b11c3b06d473b4e19b04e5b0c70e97fd011a282c49682671c320b144b44e1daffa53c450589852d86387450a892d011e022404682c904ce3a5481a8419082e40cc1ed90369c3b4f541ed86a49c1338742f28e089cdb4f1450a4dcf9cda3b6a011d8170045372e6e793b91b9609dc6e853b984f209f470040238046609a804c541299d3b06044808d1d81008e4b48903125a0cfc4818023017a030405980bf27725ff4505808d305627fc11f8267201160ae0598023017a030405f93b9280560a671b85cd1c856036c06899eb04f27a404685ff0c1227fc50a8e69141627a4046892d12d2609cb6182c50462099c7f45827803600b411b5825869252c443387a72b45608e047808d0c5d60860d988d4b03f06cc0ff581da2e20efac0dc7bf2f3d37fe6ff89e8b03328241338926b02f02fc05e835ab02b19ac6ffc6091429373e6e78dff05063862bdec5bf2f79604e05f80bd06c160464ff980f8bfe27a2c06c70f137d602e2568532b01312241d484410bba45e490b58078dce18dc2a3882295ab601c56c853d15a9601e2a0854517bd601601984b32ef714c4bbd852ab00730b42a08ae4929325242a088acb0032c6429e8b36afff150429e8b10affb0234047924caff715dc38056178686585cb4357f98a82208abfbc2b90c5548de2329236afeb158c2d1414181fe0502bf9c7b50fd55fc6ab383c2a3bb4774b9357ef888e4334b9352cf81b25c9c20b92ceafdb0754b5057eb81be46eabf4c343109d15fe2bf929689331264b2757e799ba142453b57e58a06141c54c57e38a06141c54d573fae7e354abf0c46907c95f7eb7f869cafbb141c54257db892e1a92b8fc4952c9f081c2d54a9f80925c7a548ca912c9e2a7abecc5bf0c555f5ebac94a50d3d5f562df97d38cea18aabe8c10729715f3e0f68584af9b0cfcbe5c6eb21815f261ac8158af8f0e242918410af8b042401b57c386460c9c0f4967327b60562be0c4a709965efe298947b0a555ef633a85f096e3015404f488d953a27144468b710c1a2a6abddc3b109915bbeb778036adff11acb7f57b98b021c12bdbc6750be55ed6256969aae1308fcb8457b3839e071c0e98f34af63165410057af80c6037414980b0af5b12940a784f0af571534a1b559981fe0724acc57a9894a10a2bd3d2e900ba1322bcbc34d05c20cd27e1c4a31f855b26325861a9cd316fcb644e659cca5e5c73457a5820e042c29657a38cc64b22732c1b71cd12f4e0db81b11cc92dbe6368bd3069a2dbabd0c4d925f95e7e0e580e30e715e76341868708d61c12431c6e70c66218c40e86192b221aa48bd486390c6214c35386f8af371b7c11f89c8af33425c19f91929feb3fd412f825520153fd67fa82591fc1421ea0993caa057168c07b85a4a04f1b342a288229dcb3b9481385e120553b962f285e3210d3b6e76d8e449d933b2471c4ed79c963b5c0d98eea9db73b940d98ed09d933b240d98eda9cd339ec0d88e68af2f06d47b85793af265e56302860b0c1a3592bc9d7931ae2180c6b357938bfe18246bd53b9a772033abc8c2b90d115086a10817502d23d5279dcf3b02ea05a47a54f3baf22379a6f1cde302ea3ceabc8c16b1c49378e702816b1bc55e3e1118248af1b040c09f578b820606829c5d38b04d95e26231852727dd5e1e23193eeaf0b4e2c8864f2183963c82bc1c4d90a155e061bc844d077d5dfe088815eab2f1164acb577d85c20cdabbdc1e7034d5de60f5815caeef29ac647813b1701476e0e491db02795dd61ed85aaaee7406c1829068aee31ecc3965243966228d40fd8aeea18b07ac8624fcd81c6490a7e5cfcb1f99088611082af048d45b6082916d02ad5dbea5580510172457ab58c10d2d615db60778210aed7353467385031acd5da6230838307a55d9e2a88a5d94ba07ec0fc8a2c94bb29740fa8ae6aecb5d9462e8a6303ea2bdabb2d765167207cc54f576583f607e451e5763ae8a14c429685d92ec30df4add5567aace1972330c4570cc15d7e2018530aebb159c296575b820a056abacc2b704995d5e0f4815caa4f1594a93852aaeab141c2a29080aea7053c0ca47c98a961f2238ac71528955d462228474ae9f15049da486189fa2182ba6c5b72d2e50faba5c5c107a217d2b6ac32d05ca5b54b47574982661332ba3c6cf0dca4202ba2c6c10a5a14c41c595baae871c042bb974188c610223ffc55b03421d543ff573f97ee0d345d355218b7e17ca333d5210cce18a2b9ec4b109e15cee170854125ca0cfc3af90b7066d5ce602f8e9cad1f0cb4b47511da23a146ab80c4f92e024c6ab9bc5171efd1c4636d8711105d5cd6a9286291ada5cce3208cbaae63088c12556e3807604040d880db03425b8c03a404b882a012ab97c1d709ae5a82b96c45324b15cae22384d924b14716079806b03da4712b94c0ef0b555c9e226837907795c9608081c703414a0e20c9282845309c413682290c515c8e2c981cd24115c8608694b88e7b00ec39e523d83ae48f2b8fc3752e3b12ec1cb571b8b7218aab8cc6650d3d5c5e332862a9e7705a479d55ab867a56aab8ac72100e95c1e29e94332e0e167ab89c07100da13cc47548db8686236ab88c3e90c515c3e037806d205a0c147b4570d8c4a))) (q (ReplayFast.packedGroup 6 0x2864044808b1d9639bc44b8edb132e25fc491811d012a06747194ed389124eda740c08f0112122421e4e739ce63b5a4e7c9cf136326c404788bd12e614e48fa88b4939f1c3c4b9c9cf0a8a151c2a08973240e263a4e7c8b90a8614f445a9207117d26c62a0853b273e481c4d849cd804602344e797fd1cd2271c2fe89cc912f008c046888911020fc444d97fd112d39be047808901163a047698f77036e39ba44bc8911cd217f444b4a05804628142fe89ec9da7023c044808b1d023b4a309d25f0c253d061e983dc9d670ec4b7b4eb1804626ec30389b292f3008c4c0860712f139b60118e1b8c1a26ea708c3ab2531370e011860b12f127764ee80229b831e847358822943302f40598208942b008c4a9860712c5207e011891d0c0e249a40dc0231432181c4f647f7affa02cc00d915f017e0b5c011808d0c1a606470d8263205d19560c4842b8c1a27920c4c60b00470624011842b0caa26fa35cc70f0056006c09b465591422764387899f0a0a02f4059802b003625a410881fb026e3bac08e88d4885723542898023114206244ec80c1017a02cc04581f5041610ac5058f89144216242a691271ef910ae01188a1031227640fa80bd0166082c046808b224e3dbc213c2671259008e0118189084e195421589850e1e26fc4ec808f0d7215242a5854d135e288425292e92f523e24277877714160fc47eb8fd50b26422235cc4270046062432a842b130a1c3c4df86e913b21ae450a94cf103e206c1f88a211f12282a35cc9d90e1e26fc29a86b9141621b43fb8a208d7337044ec870f137e14d435c4dc18d9627a4414c13326411ae638789bf07e218dc374884d2176205c35c954b0c31207e38780c1017a023c238908b1b821614414838f2531206e4ec870f137e14d437480c1017a022404586f30b121fdc50a94cf08e23acc7cf8dc3304244923fbc70f137e030401787f713d20eac9ea929907a51fde32086cb0dd2023c0468823109a217c88d87f7141639a44ff862d0dae4cea3fbcfc32ac626bc1e789fe8cab109c9de842b0045185609992e888570f5409984d0884f0624011808f0116267c30a8f890856109c3fb899f0caa206c01193b7079e604240dc6550046030401783d3276e4f746ff46559f12282c373818913b214f4366846d0912195450a89af299e13dc2a591b48cab3e2401180c1017e0f3c24484298d0e1c02213ca0b13b214f4060802f130a18dc38086470caa0f4c4ff8df10b6a26fc25083f12a26186440d881f0fbe1f347088427071e0e444f485d50d82437c214817c9c2314f404780890b223ac420e84be8cab26144ec80c10166023c04593dd142a126c23886550fef14bc4df4655811e0fc484583cf0a9626ba215c6151f12282c0c489d9133e14f40b08023018200bc2a48f9d07a627fc6f884e90b6a26fc25095e11cda26141f886372a2614642f186490caa195c3fb8a150f96030401783d309a6023c045869d0d3e11b41ec83d5084e10ac1c889e90bba4e447c08e111e82034c6ea4e6d831227644cf853d0c2a3e7401180c1005e0f4c6f889bf09425784aa68e6cabc3008c060802f07a637c44df8f89141627fc2da8549017e191c3439513130a12249db980eaa270fc431b95e10a314ede0478089075210ea7cec5490c2a3e24505899f031227640118f9d2a2619ac50a94cf0dce14f436693b6aa27152437389d90a7a1b348fe8a15299e4ede1e794f1135e261427b93b6a3fb4f541ea869c9f3b18547c48a0b0dce267c0c489d9004627a431a8f9d0c1228541e7853d135e13dc24f939b072255344c24f9db02a18527c4d7fd10da27a450a85fb13fe19d431846158312008c06080bd011e022c30a91fd018200bc7c498230b7e0f4c277814f02f93e2636098228c2b062430a80c1017a023c04596bc8c2b282c4ec8a21018202f44df8589133e153437286cd011e022c46a8f89125a06747ce86152c553e2646a808d01163e24893c19d1259411e29e808f011210f4b7b846d071e449a778c25b04c63bc2776c27d04f23bb20c4c189208e25a49038985301a02347348a0b0c6e24b41339513137e0fc494f892d12d202fc05e808f011a28841b083432085544e047808b0e1e44aca0f852f133e28844d785490d9a0d0ca89580d8a8614e4c06529f8cd65502823c0bf017a411c1b0912b137e24b40c4925f141625a450a80bf0166023404582d9059a099c7c1819d11a9411e0c4925f141625a450a892d208e44ac4df929f07e22614a78860913d14a7e4b48a15017e02cc047808d05b20b341339034a08f282c50a80c1017e023451086890686411a0c4c023018200bc1e98e6d0312124c94f91b88c63023c0468630ac3f1b0c2f85409ad9a099ca04877ea99f18ec31989e92ffa282a9e2c63f26c54e5e1339798885f02542174fe9a16e425a76ccfc102d23d3a46fc3430692237a763d3971d8d39d673a8f6b036a3b6277bc25b04c609847ef4023925a23540c48a0b0046098413180bf0166023404582d304ce3fa48178f8305fa3bda70cc5410dd638260fc958e83130234bfe89e90bfe18244ff8e691429008e05f802d304e5ff40118e190492282c4ff892d1c12062417288d504ce0c9c059801b00fa46347654e09b04e38644ff97fd125a282c01680bf049202341338e08a77324cc1338a0e9f0f0ea4b7b49b9922e) (q (ReplayFast.packedGroup 6 0x8c0c483410dd2144c36480bd27aa1f2c9ce836112660b142ce97472182486c1d5858911bd184e05980bf05a6008c0c4807f05b2206cbfe83410dd2144c05e887712ba256431c93d50f960e3c1b0859d103e184c90d83ab09424e6c2c4c32d0b1121de05980bf05a6008c03f82d910365ff41a086c9058a167443b89f31da61f2c7358a0f114f0d0cbe548778dd2023c046863904ce1bc481a878507e25b34aa48ed312f9207e4ac95e71279206e30280228f9716dc33591fd0be1162606080bd0b125bac3fb465587aa1752309c90d0d9202fc05e88e306b60b8489f890910d50b66011860b05b1167628989b08aaf1b2486042d980fe0d04289818900461b24046891d13ba39a44ef89530aae0b6447989b1123a0b8443542d9811a39a44ef891d0a26023c045832d05ca230c4d8819d05b23e447c2866b0c2e3e5216cc953123a02fc05e836113da1d941a19199134d01fe011865506825ff416c841300fd0b66458898129e20b622ccc3a90bb90b66011860d0c0a27e203fc5130312058405f80bd0166184c16c835b02fa16644bf807f11691666bfe80230c1a282203fc08f011a099c03f898111fe0fc419f904286830d0438780230c1618144d995e7136d155e4ee8023067a0d0c89f860b13d90d0605980bf05a6262c73583412782008c047808b12e6155c2ce8599117a22ac89588d90a5e0d0c9d6459d8116251449e89392256507c4b789410d9e4ec22ccc3410aae25cc4c58e6b2782008c36480bf017a023c045882310a6217c3e5859d0b3244ac1b0852f0a92207c04a881b2772213ca1b83430c8e4efca9586a0903702240468e991d2a0d9c40d481f921e5fa44c3481b8112023473c92210d4916664c58975012a16623c5c32d0fc91676bfe878a8b33245c1a093c112e6008c36488530f06213485b81890112023443b89b9212e0a34477822d1035155e4c58e6b06824f044b980230d9220e44208599117a155c45c909b1192229a2ccc599045a0d044b9898b1cd64f0401186c9109a42dc0c48089011a16744a689cd1232099c84b88f110370cb47f5459d93160d044b98e6b00461664044808d0b3a07e449c88cb012a097c74a459da78216722ccc98b068225cc9e08e6b00461b2442987831036207c2cc859daa761b244118809011e022c2ce93510a921fdcc05898c903f262c1a08e6b278225cc01186c91072210445e85572136207c4534877affa265a40fc0230aae370a40dc977139a246445f80952cfd16660fc8939119654fa1a0c98b0046386c01186c90b325ff4309860d103501fe133808f011201fc046808b059a0d0447290308683099c81a8f831e8a3a5481883ed039e040c0498341067e459240dc99b1302258c49388ff1412150c35cc2e1067e21aa309d7fd03120224046832d116226044679819012a3a5a2ccc87712f2150c40f86eb13ba184c01186c9142a208c404881b0d72140c2a1808f011614bc2988549093a16649cd84710722279240dc9dd0c26008c364808f011644ac40d852f0d9e0d0c9c4498b811e0224045898b1d0239b4298849d0a5e15247c38877208e4e9435c498b8046023c045898b23f61fdc045808f0a5e022421e85a12765262e74080231d6226ec30094f1136d1ae635c802291770f542f848918a7e57b23fbc7f709f2140c4d247f7931613f44c746b993a2181c4e345578e1e22e404584f90a0622eca0f88be8857127c27c84c0831310ac0c485570046224435c87f713761804a1f89b691230624bfe8557143222424bfc0230c1a249a215ca1908560624bfe85571123008c30688909227099c474c2cd2f3110ae2ab842b119e22c630680228fef06242ab82fd0fed10ae0c497fd0aae008c015801b026e3acc3069819124626020c4c1890aae10ac0114897823a1302448c8cf30323b2a43bc0231336181c4c8478b8046023c04692731cd218b450286470d9e25fc37c45579432225c35c89cf00464f044588e9b0f1621dc2ab860b11225ff4133889a8aaf21dc0118a190aae1c3c36480b30112006c04581f311d2244c8af8dc70c1618141318991132a0dc4a788dc09227286435c80b30112006c0458ee11d8a0cc48af83111bae096c18a8ec891d31ae4044808b1dad21de50c86b90e1e02fc059801b122621ec08e81f322be375c13182d31dbd155e35c870f0112022c2ab89131dae21ea2abc6b9017e02f41ad85570e1e0224045833f11d221dc76bc5071ce51e2e0118a19112e1ae4458870f139e02fc05e8873115622e42838dc3114e0d6c170833f0f164bac0b18f0a9d37008c50c88970d7222c438789cf1d9621cc45588b90a0e370c4538e1fa136446484b4dc38e1e22e4464c2e52782008c305860511862324ad393d529e212741c78e6b273522c64588ecb119724346e197fd1195370e486808d1c3e39a4465c26712b922d6458895d128a24e4737890c912f273c7408897132e370c45e88ab118622d4465826707e253226e1cdc3031226cc48e89df1cdf099c4914e1f8046254c2fe8958932f023473489dc92ff008c4bf85fd123a0d0c4a9497f92420d0c4ac48979396225a491c08f0112023404580951d36399c1f8819d1245225ebfe8a190056006c09b8897117a26e4765489794323a0400d802b026e02cc047808d112e21cc45588b511960fc41338ef91f6605bc8af8e1e912f) (ReplayFast.packedGroup 6 0x144196915e8e673714064826104c638dc71f8e3d29560c6418a8e310e66445c71a4f778e9e1efc76d4eb19c9602dc06481611df237143a48e3522be05ac00f8e311c7e3ac471c8319048d3ac677c8dc502c202dc8af80511d613dbe26a972d0abe3c2e40187ba9df3392c9b0817503ba38d276dc4db07853ade16d8e3c878b003c71d83c50bbe4e52399cdc501b639040e280c9018602f43998e4f1dee098471b8e3f043252ac9c88edb06260c0c2ef85eb1c8a1b1c75b8e4d03ce38cc9a2917f27261d3c8778e430f7e1c845e78075096a001c41d83bf1c9211349a54ef79de23712399cdc50e663bc61318e3c8e67371406d87331c66079c72684571de239040e280c9018602f403182611c6e38fc10c94ab1d6e4e4418183131c8a17b43638115179e390c8dd93932d461c6a76dc0c90bde4e1275bc0db038a02dc06484db08a61cbc78482a5052e392472792a11c791cce7788dc51d6e391422a8edb0e653ade6e28edb02063bc46e287330896392475b81c501923714a55830327260f5472147338206020c0e280c90e653bc66e2829f053238ec71e936d1d6d3b7e18182469db7086475b4ed784320ad41698a4a9da7392407c825d1c793b365078e309d9711a41e94ec583d2057a75bc2611c6d3a5614b82a51c7a393c07c845f23a921de0788876942b03d48f64a0980de0c7c36383810222426425b4a05888a0ddc1fa47499c7e1d247188a151c8a281c74a8e41004603bc03591e921aa281471b9829003e097c5048e3d1c920aa495892cb0492393c72584f31c9a1c24a4484d90dea346250aca071c7e47a486a8e37003e0f6412f956f1c7a1a7497a4749940e27b43a44a079c72285471e8a0723ee3ac612a8e369d370f647244e959c7e0ad418a940121a9197e2ef879d1c920abc71d8085055238f415b8e4f00ca0a449c3880f100a1dac74a86930cbd3a661e18e449d2b033406486f30dea39342c5858f0b4238d4725836702d6080a3cec2af1c7602141548e3d056e393c0328291019a0324072844b0d2a1ce4398879d0eaa197432f86170de61bd47238e4d0b1a144c2938e33268a0cc40d14e8183aa0194182800d22e646043ba801104810036005800d283539e614882a9055638e47208217060a09043a5938c9cdb07240e58e310642390270dc0bb016e02e405982611b8a373450c4bed821e59c24dcc0f11b8a03e472480b7088a111c224844b1c8e39147268e4f09d25da45f689b89c0713a47264e018892470a6fec2631b89376e0788e3d04b2097c71c8dd99c7e458c71b4dd18fa61f3c8b496a49b9b01ac07880ce9b8f072c14b880e9b83069c7194c5d810a0a748b941819b8231740c08e3e9b8305fc6e04dc384ae38e26e0c99b18bb37140cb8319181f096c71c4bf184ae38f25f6c2531c7e0c6471c4bcf87024cf25c7ce3f063238c2479c0e50fa61a5c4794b6f83d605625aec4d51c952d66077825d1b89298e2258e4e9497286471b4a4181e2286612f8e3c939b114c4e68e4c942b38fc8f482511c6d283e26c8e4a941309846e283bb08da28141ee4a07831638fa502c05321aa38fa4fcc0e50d2e11da4f9c625221527b618c8e3e93cb096c1308e39295638da4efc4632f8d27760a5832493a30c5471f49cf8862565a4e6c44d088e391c724808f2389271e29390fc9377043498749b982be281c08792ac936f5c8471949b3a72a38ea4d8c25d1c6d269e14c869501ca111c034826304b2097c6e28e3f1c7238dc8f491631c6a39040e589a7265a0dcc00783790e7243248e68e470f3a165420992c11c9a183cadd49a784be38dc1318dc51c7e47a471a82591c72458c72081cb01ca0a6422380690f7a45c4402917325820214307910b1c75269612a8e3724e238fa4cdc1831c7d265e067930d252e117435149458dce25124caca2b1462140c51d4991813211024c7caa9168633bc60387631a7126367328ecc9317536c632498796de303c19f8bbc93032edc633833f180d25fe4bf8b6d069a2f424bfc34906862d6a16ccb6f06920b624bec8b92bd2298a4bccf310b223cd245cc8b9149525de7e38df902da3ca24bad64d2d1125be84d8bb692c75934455c963068622ac1a4965692c72f242818b6b069a2f3a4aecc3918ba140c63b495982da05cc0ba8eb692a7254c13e82771cb1254e72a82791e71253622491cc928b1ba43758bf09283250478984191c91250620e84151c8d24f60b4814292730dd4996493388d255bc2f7803507a5249ea428d669243072426c8142923b111ca4149198b26342a48bc0ff22c9243e2b89296921b017c1dc4909882a23cc30b88ff8fa21f0c1fa48f3882a5d42478c0df08ee470403a48ef89b6344a472c60b1a39238e8d084748f4b15043d248df8cc6548246cc7b927ea233e00983bc9197232c12d82551c05232e7f082611c19232610285a8918708142d248bd917a374412c8dcc917b096c1318e8c91735b7c52048b584aa096c70348b191623e8c12d8df29163098412a8df491570d0c1a48b5890ef0aa4169481f83c208422cecddb1de209646ec45898b3a3bdc2c4859d1dee380240dcb8f17ca0cfc61c461397da2e6c19f8c468b3b097c13082551c15162612c8dfc86835aec334869e85b30d0c5ae418985f24bb203fc5450a8e3202011c81b0c26248403f82d90c26243405980bf05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2db826f1c76085c198873104d2185c723877d01621d640d182370a2638dc3bc82311c9a1c2437a8c068efb00cc012802b0022110c225840b09163922398c083053603f43be91770eb21cc40d1845508a2144c72290fd1c8d431e4f690c686cb17b4363429b852200c414d8365048d468672480f91eef03cc77b4365a36a393c8d08e4506ca0a6c05780fd00220c0c17691d70bbe17ac33a86771282539c08884b51c6216347268f772479475e14d8291238b00c412451b585360a440188247054a46d472051c3806600c49ab85ef0c420bb48e151a1853646847c882ed06ca0a6c01982a5053a393c71d85ef0c46470ea738ecaa36b274414d51a185360a44863c031048d0d9614d82910062091c14d83651c9e0a947c8483ba34205121b2c29b052203f401890c708d211ac2328e451c9a391c1b2824f060620ec71884db247a46868789726907700c414d829106ca093c08883211c82567441d4365a18e19fc2ef84651c8e11ac72684691c8a0a6c14880fd006200441378e3b053a39041b291d70606215c71850c785360a44012802b00620044067826f1c760a747208e1b9c3637624a0c5eb0d8d0a6e71c82a11c820a6c71d8031221915666e285911bfa38f47ce855924d238dc12d93911c71156623084491f3a1c6c39187fd0fb211dc239868f0d22104c72790c3218e144c379855891ff112c2368e471282422430b837711fd462e0e68e00a233090c2f949b3889611542288e491c8a391c047884890770a7471d400b83aa01947ce81692232449c38d871f0f6a1d1449e813d09a6002c00990c91c9e24cc7228447107631742ef89b2a24f3e7403a511983aa01947ce8003000e001401e813d1c6e1d3c8b493910f7e177c41d8e450bde393c864c44b054a45ca85dc7bf1c86165c7ce8011211639140348447123a0dd4b95925924b61a3c34a83bf1c62134c26a84131c9e177c72693eb292e492471d8e41010a072c1b38dc70ed6080c0b081592ef20bb4b38508b8b2e422c726844913f1422e1c185971f3a11b41f3869713f211e422584131c9e4fac861825f0a4638dc038912f05d21b1a844cf9d08da391c4a0844508e5411e2348011055a40be0118dcc9f2b0ab48c54eb184b238f26c5c0db140f05d403a4921a7ea0ef2151c44b05450936008829105320932151c1c900ca3e742cb86911ba211da126cdcd1c7902a63868b60809746ec72140119c96093471c8f951c9200442248e4d03da39040f58e31060a078471a81e7268a248472284451c8e0e0c2258e4f1f3a165c0b592bd23b61d3c81787d90d1e11e420995192186198c2bc8eca80233e547248f9d049a38e40e28d8b0096281c71a80a9002239040f481e503da38c49a28e4d0b2a3e2472584d7247e1ee409f82a30e9e1f643f78807212611cc287850b1fb218f481386cf2c2500467ca8e491f3a012c0548a071c6a093471c8067038a0a840588771002238c40f58e4d0b2a3804347902f1d62080a817c0b701920d9c75b4011849a38e40338f951c923e7405481c5054245cc3ba8305048200447c4916481533e547248f9d049a38e404180a91c66078c0f281e71c6239047268e811df3135c7254a079f2a39247ce824d1c72071450381dd03b6077c6e28e311c664d14720808305420c1477c91649f3b037c0718f9c8097177c4908e451f2a39241268e39019603248178dc50e9238d41eb8e431c96178c2cb8e4f208e24847228f951c92093471c8067038a012cbb484d3211202c440788030f9e11cc20990c30a2615e42ad8e4ca11324847228383049a38e4150829b1c8238ec0f281ed26f5012e7ca8e49049a38e403381c50192391c4a0837708e61f4c3e887cf0f5e1f0c407804b07ea0a6c71b860f04ea38ea823c085010e020c71d8e471c665da431281e52f721a3281ac075000e0efa490cf951c92111c4908e3103c638cc04181c5049a38e403381dd1c6a038c0f48e41054202c4401917322e207ac72680cb019238043478e4b09aa3f641e1937f0de6177c3458e4e9243392c7ca8e49088e093471c84d9124238d450381db03be37147198e4101be2162490c4d91f2a392422380e30b2e05ac490874f0f7e1f643f783c3123a3f5e300850e9f2b093471c902f1b8a1d2471a90471c7a095471f8e3724e2392c1ec90351c6239143dd90ef124305ac1268e3912423e547eb5035a05e37141268e3907b20f6c7258e451c861794a4d84d509b240d47265047849a410e12c8e38a06b07ac718502f849a303a7f5c5bf0c4a17ca7ebc3051c813ecea218e469f3f038406e8f9d9c6a1d246e24f95838a07a40f281ed1c624d14a2b8e4c9f2327447204f8188a63b6a399d36d1c75093605b80c9049a38c47c887331f02091c00f899b9336457a7c8c24d1c6202dc06481611df237148af801f13da091a126c24d1f033e046e28ef90e653b5e3a787bf0785093605b80c9048e007c126816122be3be46e2424d844238ec04280c9048e093403280b70e661d2471a8f910bde0f6476b8e4f1c963924720829f08961a44071859725025e7a7c8c0c9048e1ccc3a48e35044238ec04282191c6e09342ef81c51c8a3e4412f8e3d1c9613649518e4901c6111c1e188d90f760a748778e41027e07949a24f918192091c11285f104993e0605b8f809f1305ac7254f8190ee38f412f8e3f1c6e) (q (ReplayFast.packedGroup 6 0x393c1aa8e39021a38c40e7804b1c8a03f40198011019a0ae41598e411c760c141988351100a068c229844d0a26393472384110cfa5cf42c6401586aa38e47588015009639141aa8e390bce043471882a71c76283c73c4015809639141aa8e390bce04347188011002a1cdc33089d1860a1e761ad8e408e6f043471883551c721cdc1828e41002a2fc239bc04b0f3a391200ac04b1c8a11541aa8e390bce043471881cf0106019414d83030cc21cdc39c870d0f7e00541204661809639140868e3101fa0094015801101a23e740678e4908ba116472688571c8d0d5601883550cc23e7ca378e3c8cc30d544e880310cc220124e8c04b1c8a009401580110886115422984471c9e393472482b723ca3ddc067435580620d5415a89d1048d266e37f96148f3b11543ce4805809639143cec10d1c62020c0e780fd0536283c8c043559c8206640258e45021a009401580110f3a0adc1aa8443088e46840674355821a012c0cc879d056e09a42f585df1c62073c0418e4500ca0a6c07e8033003a0094015803100221cdc39c80b10f361efc877899b247a4e3472684d308d60efc1bc8e4706aa1bcc2c684b52cc2091a1aac35513e638ea3ced61f0be21b0408b404b821a38c4402879d1c720c14720804b1b8a0c0c0088a6306b52fc6008835a94c70aac5f8479d80963714402830300624674778404b8096177c4028303021a38c401887491c6a07245318e41060a38e412383cf0f39298e0258025005600441e68ddb019e0aac15a90431c791e763ce8e9a938f0c149188e4085470434718802500560044785404b821a38c407e803314c60f4c26982a31c920f646e29361138e02b4053813f22aa012a4e3ca63054639241ec8dc5021a38c4012802b0022271c72681d71df2034406e80cf1f1338f41548c0e938f0a8c7248a63100a04347188025005600444e38e3d1e17498c07c8e4123aa0c1471c49c7854639241ec8dfc8547298c0868e31004a00ac15189c70392075471a8e4126ea3bda4e3c03314c60f4c08682a31b8a4d847ce84d31c620a6c07e8ef9269e391c4e38c0e854700cc53183d31c96134c0868e31053603f4015874907ae3e2471a8e430392165c151813f1c9e1d3c82387d91c7a422c8444ef98066298c1e984d3021a38c414d80fd1df204fc81a87b89df3043477c4a63821a38c414d80fd0886119c230845b1c9a391c72481d7010e3e7453187b91df3431c7184a63821a38c42338ef91c9920160868e31053603f4402844308ce118422d8e4d1c8e39240eb80871f3a3be48c0480594c637147ec8e39100a3bc2025c3d50095271e0868031089611247278e4d26ae470c17689c72f8e045a402c031002220141548f0a9fb30854531cfd90e9e1f64015874907b20f5c71a8e491c86392c2cb9089217638f4402904714c5012e9b0804a9fb3043471891771c82440405681c9100a38d471e87491b8a370c15a8fd8a203043471880fd220145de0868e3101fa0754880c13d218f3e249b08dc49f131d247c48e34900b04347188065053603f401990c7055a0aa415582a71c9e38e47208e3b03aa021440291731f3a39242f18b610e1a0f643a68dc526c24af23a5c74b16c1431e0868e31053603f4012802b0022033c6e680d101ea371471a8169039204f48b29035a1de000cb8a4fd9821a38c401881d70392073c7268e351c664b34089836504913c2e4d98e4f0bde09225aec2a9133700c476f4805a2d21dd40a2922b16c11d6e8c086618606092a1a8c75b0f360c141a8410d821a198471e82a91c72269410a46619bfa043405c801d133515863be8e38821b043472090c71c72096471f92331c79085612d8dc4821b431c71c8067021a38cc041829b01fa00c40e8821504d219843ac8805088611a423584650e7239147268e470f8e145c9f18379066215841fb4805a18e38e4015877d8022096412d8e3d1b9a3712330c21504d2043471981d1218e38e403380830222043c14d8025005600440588443019e1984726877d088e11147228e4709d24ab4bb4477d842a043471981d101060a6c8638e3900ce09a4058802b004a004422180cf0cc2393472491e501e638f4398c2571b89198622491a084d30094015801101a23e74067845f1c9108560868e33218e38e4012802b0022393c10a80d11f3a033c724845b08ba11647228e4d1c8e145c5ae82688ac3183c1378e3a84d34e047858560842b393c0868e3303a2431c71c806701060a6c8bb8731016245cc4019171042a134c134937f1c8909a6269810d1c660744012802b002213a47268e4b0dea15847ec85130a2e3924723848b218508560868e3301060a6c0e890c71c72019c3988737100a1c3410a8e4d0bc61bd48638e39053600c400886610c1e09bc71d8b61060609a40ae42158e6200cc9498e451c7e431c71c85e700ce04347198083053607448b9871f22e20854bbc8161030640d46e24215a18e38e42f38067021a38cc041829b03a21cdc386830316c2090471d821504b238dc9b68e3c8e63043c086845708aa11447268e451c8e4404bb44269821a38cc0e890c71c72019c041829b01fa00cc018826f1c76085c198873104d238fc30b81831c8e37143be80b10eb2095c0d18e3d0a265aac20851779c9e043471981d1067a431c71c806701060444087829b01fa00cc00e80310d8e) (ReplayFast.packedGroup 6 0x411c71e83850482019c72790471c7a085c05c9385208509060338e4f208e38f42f79042842f019c72790471c7a11a4011806b0022068e06782b72085019e011806b001a019c2ef85e30bc238e472293951c760f647248f9d08961a440d18e3700a2086401b837306f60e0c72189091c8d068e52080670bbe178472283d91c92178c71c93951c76008c3a48e3500220f5c7218e4b0b2e23fc23091d51431019e0d18e4900ce391422a83db1c860dd41df87bd0e1a090471c821701e6008c035801104b238f44d28e31060a39041558351019d085e079806b00222d8412c8e3b1c7a459c1538216848309340dd80671c8a11540d18e4907b6390c1ba83bf0f7e03cc03480230e9238d400893951c760a7c1c38e6d0e723e7c1208e3c870f5294a508a4a870b097c71b424d80ce191c011806b001a17dc1268051043200dc177c5c10be1093632380670bee068c72480f3004600445258241a3aa0aa410bc48305ad068e72581a30376019c72286911f3a115403480230e9238d448e87d30fb245c41df83c306f2135426c8e471c9a38c432f8463049a1ce20d1c0671c8a191c0d185f680cf019c1e6806708b6392434887491c6a119c7268595042e16a46aa42178c8e019c22d869c80cf008c035800d00ce38f412c825f1c7238dc71f8051043200dc1c2838705de1b1a033c023049a1d2471a806b002203c48b38dcd23aa38ec1558e39010a085c4d28e4100ce38c40e583d9060a39241208f9d0eea4322398c44704064b7c4fc4627888e07240b584d90c4e003c46c462782d6189a330c465055a373232fce35039a071c4db8e4c8c4f072426c8920878b111c91143558e9238d4223846b1c9a16544fc42af8022119c77882a905364f7a151c169171d0a6ea5280f51c6a03e4724800b9c7e0c0c18c83151c62002c7204269807a362c71a825d01ea38f20a2c5b90bb504360118f9f1c7a3e74724801100e605144248e451c62283c0118f9f1c7a3e74724801100e605140868e4d23ca11740378560821b4d8471880231f3e38f47ce8e49002201cc0a288491c8a029c0518269021a3b6c03785e51c7109a63dd90ef02860c0c4f241459b8a3e7c7c4410d802203447ce8e4900463e7c71e8f951c9e21240678e4508b24cb41bc8e46815307349bc40a181f23e52025cdc50142012ca068e3c8143008c0088ef7055a4792025c06f1b850056a5589b0801b00cc0258e45002a38cc0898115001a110c22a8453089a393c7268e470a4e104431086c6801b003472680a9014209a400a8e33009639140868e31053603f400e8025005600440a28e3d23de39241518e3503923c246e28dcd01e2118c8af8e4702c2021c3dc42a3815200347268025028a38f401596ab26e105161579042815309a41578e39009639140868e31053602a41aa8e4f0bce3a0472082ab1d6102a60668269055e38e40068e4d009639140868e3101fa028c7ce8f9f1c9238f415182ad054e05147278e3b0e9a179c054435584d20abc71c810d1c620a6c07e82b90566390471d81d5060a477a157c04b1c8a04347188a0f078a177c0868e3100ca0d541548e3d1f3e0a6c1578e3b010a0ad472081d522e645c40258e98878b0434718804b1c8a283c1aa82a91c7a3e7c0868e31056a39040ea82af1c76021414d80fd00621d6a1aac269009639140868e3101fa00c48e285df07861eec8778247060627d47c84269809639140868ecc834721dc4d38e3c81430094015801101a23e74067845d1c910036018800d1c72028415a8edf001a38e405082b5021a38c40eb804b1c8a136c00a8e33022a044c14d80fd0346460404280871c76391c88586270d8d068e01886610bbe0922050ce410096391407e810d1c62028491e874f0f7e45a40068e3903ae136c032829b0346460462e83c48347005471981151f3e38f4154978f0bbe1982050c00d1c722d7471e8f9f0606043471881d70096152400a8e33022a00c4125824709ea197a006c10d1c62003418280a11c81003612c8e3d009639140d18e4f0bce0d540868e3103ae136c14d80fd0cc200348c040a1814238d412c8e3d009639140d18e4f0bce0d5400a8e33021a38c414d80fd004a00ac00883031c7e4c7471d808504d203447ce80db019e39246e283518906521a134c1d709b657f43dc40a184b238f40258e450346393c2f38355021a38c40eb84db0536004413480a1001a3a04181879c84d3096471e804b1c8a068c72785e706aa0434718801104d20d443304355809639140868e3101fa0a9c1558e3b1c820c143a5923c84d3012c72282591c7a043471881d709b60a6c07e801125521ee20d1c2591c7a043471881d70096391426d829b01fa00441568269034646041a8c30313a1068e0188085010e3ecc71d40158346005472783551c72043471881cf0106012c722829b01fa00940158011055a09a41a880cf1b9a03d407c8dc51c6a39240b484472d1645947268303138d0d4600a8e4f021a38c40e7808300963914032829b0886119423587391c8e39343df837909b60ef20d1ce3d021a38c41aa8e3906a20c14720830303462fc21a8ce3d03460d5471c804b1c8a0d447208737139a1cc239bce3d1f3e20121a8c1a31f3e0d5471c810d1c62012c7228351141e21621a8c04b1c8a009401580110886111c0678e4901e61cc20d1cf9f002a))) (q (ReplayFast.packedGroup 6 0x29c03a4df383d24d4a6f4c459081137760b88fcd22a248d239ec1010e79376e22793589bb3077c99f820e9b8b02cc05e820e9b87175cbc94dc1821653ea6a4c61b0f2a0cd269fc2e52da6580a683cf9b226d3316083957e98bb03a4607c05501352fc625a84b3217d2ea6bb2820d1f8d2d9e5aa8b6686db0cfc84b871906d92e3e6688d608d0b00d4136827305661a125b0c40324e52d765ae8b611bee094c7d54b6184ba09446fa4b5d9f4a37cc12b8fa296b300c400e823694df1bac8404a638b0607b489f4a4ba62a1762520c38b081d22d645a8e1704c23f9a50cc6650e05283ebd18e6921864ff24fac66924ad0ece1d984ce93e716dcae249ed85ca0cb409783008ecb0b94196876493cb07cc91649d18c1634e24e6c05b00a2064a4e3c2e5065a44e24dcc3130486539c5e749b7879e500a4d9c60d1a9126c63688d3f0daa2e943698d071382182c69c82e52e99269e2f784f2934b59bc946497d888210f41be841092ef081c2d448ff8a8a23fa357d28706b215b435748ff823a4c923e3d46b0f8e141c2848cc491e75f94bf348b9811e118c9b748778a96425242cc85904f209f47fc841d1ff5216642c82832066107481b48599fde10747f847c7a8d61f1c6874805890e11023e3d46b0a0a33323dec1db2ed91d6e3ad8a9d14fa13dc546479d81b64e4a3bec1e72bc51dd6b7c87751d7605cc6f4477582da059c6ee475b8e9a57cc539474d8a0629ba3a5d6630c551d266c78d9129d912664878499019d1cde03781a28e6750844bb472b8c8a54d2386c645012a151ca9b465f8c6653fa2b0c6472e35157e39f81228ab34bb4bb1443f8616135c41743bf869a0b8409d850127450e1e1339796870b0d24ad14355893e0e442a184be86a3182c6a9431783da162a187c4030c5d0abe04c80b901da4424137429bb00215142a08ce2852b5694ad08ce284d310e48be843e847b1ba4366962a842b1b0c19141818c7e19242da940882af11240ec880e821b0ae49b940af820e4502033cf1f0366396a025c8b912fa0d241a68a4c807b112406c84170a2e06843ae87590f8e1cac1f98007012d0056071929080230ddc9aa400d87fa4b22005c10d017602e40598561009638d400680af021a02cc0338dc50022005472082971d2a38f4724800b0079012e08680f51c7a003414b8e41052a38e45ac8dd8801b003408680bb017202cc2b0810d00ce37140ab8e371da6012c72280671b8a11242258e4d1c9e17bc157404b80ce111c22a84531c92393c0258e4c82af086408680b900ce37141248ef1021a02e400880f91366392472784470bde3912006c2151c72003400ace1b021900360338dc5181e005471e800d1c8200f60338dc5228a38dc01e810d02ae38c407a8e3502d203e472481d501a2018c1108e3b18ba1c7c893401580ce37146e18015001b390410a8e390302020c719800d0022069a0c0c30302ae38c40ea810d01a2019c6e2806322e645a411e81811de108f60ab8e31021a019c6e2800d00220c3c71a917f1b81068e10c8bce830304340338dc501ea068a0abc10d00ce37140ab80f51c6a06040ba8e4a83030a6c71c823d030209a4086815701ea38d406880671b8a018c1298e371c7e0c5c72081cb0542203c0428732830304340ab80f91c92060422384491c063912151c5950abd0a6e4f6823d847a0a6c71c423d821a055c07a8e3503020a8c72284e91c9a073407c8e490892392c2cb80671b8a522c13480d100c608f41e78ba9037608ec407423d821a055c07a8e3501f239240c082a31c8a392c2748e4d04d2134c06880671b8a018c2ef85591c8e08f405442a384d21ed4086815701f239240c084d3088e17941e1429b84d21ed408681570302134c05c80671b8a0a6c8a285df1c6e4fa42738e4513720f0a134ce4b021a019c6e28157042a38e438d80f51c6a034405a80b3001a05d413491bb1c6e390c8a28219063e2f3a0abc0671b8a38f46e1800d00220a8c4f68156854706040a78e3d002b043405c8067002a371210ac0670429090627e850318510606006801102b206040af410d821a019c6fe410d821a38f20d1c00b1c69043608685df0345085e1569218821b019c6e2810d00de303a086c02300ce3714006801104b609840d18e391c6e38fc8ea914504320c642218313021a2f3c72183cd1c8a3e5c0b082a3254e38d20d1c0671b8a096c1308e39272238da033c01100d6008c0338e4f04820e140d18e3d055a0d4433680ce83470e140338e4f004601ac00882171c92117c0d14217870a09042ef82171c8a019c727802300d600442239043056e033c23283551c8e1f4c1bc981c870b09042ef82171c8a019c727802300d6003405c80f101e638f47248447070a38e412f8e371c7e0144a558219062600dc4a08bcf06e60e2472183bf1c8e45c44794385817602e4011877c8483008c1208e39070a02e405d877c870b085c72282411c7217940338e4f00461d2471a806b00220e148218e3d01420ab43308e49019e391c223846b06f239341df90cb21250e161208e390d1e3ac41a8c0672c6a393a126c05322bd09060338e4f00461d2471a806b00220adcbac9395270a39b471d8e371482033c22f8e4904821a3c34b8eb684831d2471a80671c9e117c724846b1c9a3e7404282171c8a01a470082932d5638f210bc0671c9e) (q (ReplayFast.packedGroup 6 0x4746035804f2f89461602983b88acb12b427742b5833246148e8817f0aca0ad49d693b70d821b0cbae832706b94ede0cc856505625fda9d8d5310a8a150c58353ad81de4eae0ef820e8acb03bc0ef820f01de077c0358565019e44ac1b04565880a15929d3c4a7096a04da847d08f0d2641822b2c5650a5d4e9627483dea7471c0cb7f87049e8b43c489c4f379e8a3cda8eccded23b25c9a9cfc48d0d4a10f40759388a73b07ccb0b539389aa135c7ac538d8d8617ca9c4c43d28da10e29c3c6430c8a32b29c0c6430c7235b230cc4a3033a18629bfc46527dd4dee31e884ca6f3100c9645373af761b044ab536f8dae1534891536983ea4da29b5c19d0f1d4da62828762a6c30674954527d867e49f4bcd5359a2525e6a28ad2a90a2a5e6a413c7910fe60cdc35e8826a64b079c0d5423d89420674375823d264a164c683478f867e1e3c9545357945219045195137875249d2898d131226d4b2e1a18e32917f22fc3068605166a45f459849c184be469a4d0c60b168524be2a68e3291f3168c2d5854926ad21962328408837b15b438288f903791fee3fd87f90f3221949654905925e24144d088d713820cfc88e535783de3e429aac11925d1374e4ac817102d6374a9a9c2d1169d4d3e27990df0ca94d2e36186c102a6045a9a2c0f322bd2f361328e6895a32b4429d8bcca67f19e4964511d8a8a0674250911c95ef2bdc3b7511da23a5df299ec07107c938ce0ce853b1c654cee861969b09e14ce6b7482b529392aee5678abaa61f4ce491352f58106145c22795f095ef45a489c4acf959e2bdc1a68abca5e740ac10485a4a5df07bcb7052e58a8254b296fc6b52d8d4b361a192cbacba5b1a960cbfd0a822b7a95ed64d1b0d4ad60fc93caa5530cfcbbe52a5963615046724acf86860cfc56752a383f25a1a889d2bf2226069a950c1f92e9d2baec0185450a7a2baa619cc310ca630ca949c1f92c2d497e24686a48c4312b42bb97fb29261c1492f835706b214ac23292c507164fac31081a709ea00c42f485c930121a1a7cacf952635315ea708c56a52312b42bb93e729254a361b2832685430a845528635156144065ff910118bd3f0638281e51be92a8e7808fc102c63d3a150c63b0c662a8a14ec2a1053a401a945cd5f298e2d3a944d66f041d4a061ea943ca4e30d0c42d525f895a15dca4987050d8e26060f292be92ff25fc4c052578cca5fea5cdc6d50d9e2e6a098ccd11a9504ae0958131006d45460e391509f3703dc7cd510183f6440271fc1c71c7d1d36284874c8c4f038c313493d839224f248ec0e31239494e36c955e87ff0ffcc0252498c665b2291fc6392d993f0e29c8fc2a47b0214bd7523383c24a228bed17d227d48be2a092e49bdb11346f6522d882a28124bbc49512ed48ae22392589be70c846f9522580a247aa330c08f0cc1488e07c92b0a43316fcbdb51fd81a64a2a8b6c17b22d947ee0b3972ea3df1354b9651df83625c928edc6f32c41475e25297a6a38b00bc9b551c385ca574a8ddc6e52a5144be035912e8def50dc37b51b58d9a56b241bc6cd106d187e374861ea3430bb4b39519f88d65962216c53708594676320953ca3031b24977517f8c66564273ec63f1cf9005e0328016a2fb5044afa4d1f8d9e347a8bbc537274d0bae175958088d318a431784692959455607492d28efb149c3be515181aa607a89cc1cf2f19449e159862504e9442633683cd2911441624383a908714406b43919f1c991e960fc87a4a1970cfc7fc50c9823a3baa863c551206542ee36590ad85a2563a84ac38f27a5422e85b977ca1131b7cb84508784924e44a4650478aa20d348ae5043a20a512a2bdc57b252d40de3c1828ea06b0f9c91783e4a06707e47c84fb38b6e500c2f882b71f653fee121822a9ff30b847c74ff18d9a4c927f7c6d90686469ca0991229fcf5dfc92984ca9fb30e7c2644fcd8a760674ae44fb388d61a227d2c3cf29f93e8e1c795dc91ff1b3447f4f9f879e12942754f9d9326273c96c4f9b88be04327cbc1f321423e568cf96869f23421ca5b4f898722127c08e93ce9eef16ac1ed818e9e8b3d146bd86531b013d16325864d1af13cde6bf8d870c92361276cced91c553c2e95a852e9e1302542a390ad051d3be633a92c89def0c8cbe483269de31914bfc4edf8752175272bc4032f7e12d409b805d00aa4f5a547cccf0a0e2a3a718d7df0d49254e71889531cad3b6e05d80b912821a2a769c4f1020a589a766c325064e0ad4bc741699f5a3cfc0b48e0c9d77401c19890169d6f0ad41274eb1833a07cc19f913725e65df26cec13b1b3918661f893e50c313a6e0ce977c9d330b94b4b4e958aee554a419c6eb05c220ca740c5771cf312b498f4e6d808a0e5cbb880968d6316b435893ab0c55393e18786c12ebd3936284931a9c97194cb054e4989fa512a723c1eb0b151bee1a186fa9c8b07240ff4e4382e23f32720c171246938fe0b796e29c7b1b0c17682eb2b8d38ee2d786dd0d7d38e625384032f7e133a157c5b9061e05149eb821b00ae0aba71bc5710cfe1c0271ac4ef09d6054c9b44e33a26a217c3c887f32bfe0cda008c451002138c604889531e6e0a0c7a24e1b803e00c409b4e17856a4992701c0b925493806074809c9bfb1bac4114df788a6164c26a83bd2fe6142a6fad2250e09029e3db871d077a) (ReplayFast.packedGroup 6 0x10aa730c24b1cbb16f410c85d69cb70d64bdc4cc399863b1a72cc6910d2e41926e7c08b29a1330e73a81b70362398a490cd370a9a354246cc5d5046d003e46c800f124131d60838f749857148c231969a97533b5c09f4acf8b2a2b3a5cdc19d2331218e325886296430b1463a49b988aa0f0a4cdc4f91a352656278943d0d8a1d6a4bccd6b1a2a34d47e18caa8fb70fc43ed48bf8d961b3467648578da62e6a425cf11162d1f1e303948a8eb75734b77413d8f8e1d6a033c4d909ae417201ec03d00a204f442580670432014403594a10492051c11b80bf262a1752425c13d1096528410c968d007a014411b832d2dca1752425c03d00a2019a41dc4bb1bed1f5eb4696630e051e6e09584cc822f06ac08b474d85ca46f2398c4a318550e6e25d804907350e263638353896a12cc01b41fd978631cc19f8c1483470e24b69413d80a2457c05c9385007a019e9ea91ea807b014403580230e9a5dbc8af80b9270a0b940d18ee7027a1d34bb7805122be02e49c2802300d6086417283d7034603f41c0920d245207f476a835323d60c942e9948928da4f3cb2d93c113363ca478f8f511cb63d5c03381c700790d4e01180510e9a457c05c93851daa07f409e976f00d60b941eb91f70346034405d80b7241a48a41ed9163137220eca1083531d06250425a85ab0b090d4e8b183531ec23af47958f591ebe3d6c72e9393008206dc96743538b52458c07e83031d06250408a84b51e423c0c425873106a639cc7928e611eca00f47b447319cb23d347a38f1d1dd23ae21a9c59706ce0d4c7618f6302e21cc21a9c367052e424c3eb87d50f361dc41a9820104063ad4661484b9e4e3cb47998f2f1e6a3c6414b806912f2135497a483b80d6014401182192132132a09ec74d00a2457c05c9385107601443a6915f01724e141eb806b00465dbc1728f0f03fa3afc09c81a301fa0c0c90692290be21b1cb2d93c10956045425a8eab064a266c42b884b0279215e09c81c92f66075c7be413d87b601448af899b0b5248342ef91f707ae04f445f899520b6417c42b9062932b1f1c4ca413d9ce604f46e748bf8c8e0f6c2d48b21166e2c3c5188507117e57545d44b2187b616a434b91f70d4a2c845958f730a9641da755c74d24525dbc906805122be02e4035802305ca4e141eb81a31d7e3c3c2f8965b27821b1c2558115096a07f409c80fd06060f6c8b18f21109647dcbb7830300a2457c05c93850bbe458c09c92291e423c8c906831104323c541378eab058a296a755ceab04f2411209eceaf02793c8e82a90531d5e3bf278ac6630cea58542d48fcb166e183459a4f0f80a2457c05c9385004601ac0d18ee7821220ee2db91ea827b04f426c816b10763b9a757c1670279212e22284471e1e3abc8428fd1036e390c8d1884a9d7f1d34bb7833d05ca04e472fc2f906491d3601183db00a20864035874d1cbe51bca50968d2cc61a84bc983a1202a3afc8f483249d7f086403580231cbe52841ed966328de1a84bc993d10e9a3afa789c7030b193afe09494569cbf1d3403d802307ae0f6c10c805100d6397c741922507424f4480a8ebe9e232bf42a38c8495f72be45838afb15fa46d209ed46b02793c0e34b8f1d0d2e3d3475c8f271cb23d1c774c1b100793afe1968129064a064493085a327553a0ea4491ea9cbf397c9124e71a57a25fa72fc3d70432091c15b8e5e8e9b008c1eb821900a201ac3a6824729420adc8f58e5f8ba617c23a6c237028e4f420fed4ab00460f5c1ed805100d648a48fb976f22be483418180d11d7e3b5472f874d1e423a0c42581631ce245a43b781fd137228b4774907d06ce4182774d07b09b20d9c82c49b989e250f44dc96e89d073c8407f8f791fb63f4c7dd8e83036a059c26c8279145a20ec7da84f1095a3f549fe94f48e9b0f5ca558ebf00a20f6c91491f7241a008c76a8e5f01fe457c068976f060601ac8b1831b0346045c36084ab096217c49e0874d1ef23f6c7e98fd5039e510a3a6c1c91096058c8b4876f1ce241d451d874d03fd397e7918f671e92397c79881c702e2454c1b38f5d22c63d4a76ac0512ede01ac18f81a30222569c8f54ebfa4524834bb7830307b60864028806b1daa3ba400581b31e223afca0d8f029e23071c7888f150272040c26c816b107628b478984f109623a7283dcf5d09b241eaa55c0230432014403592250ba60e849e881152cf5522e631860b18e54af6304860b2579454e0d8810101aa01048a95421a7825082a42c37d290950861be821900a250849ca8249019a08dca42c3a92e36102a9e0c37d00a201ac10c8e9d011e0adca55901527820ea48f5548388961a5423b546d8742022c9e881152cc151ae26c8ed6a8af0cb40c85421a8424892a21c4d910755086a4483d727a9506e0c183192edd504e2d581e10b45503626390e0a81314e42da86492a25500698284932c453e6e38285a51f36168a9fac0cb08114fa610380faa7cf1b943758c169ee742746af8d2509ee33ea790cf21039e07240ea8f729e433c840e381d11e553c867908f18a7c742cc8748322a7af13e4b1753cf80de00dc12484b52b4d4f06232966327de12d44a053bf88ca5c329dec4b5022d4ee686f85f2a76f0234a5751e38106478a9d6c4d722712b3e22280e30152485255dcabb159e2b826a9d57b1aa5429684d90a52961)))) (q (q (ReplayFast.packedGroup 6 0x19c10989c500e201b408d84f9068e0dac3cf90a3023e52c441786930a9213cc4d54347818e0d2408fc0c700e201b4168942d142e15b4279411b818e009436a816100e201bc036806b25d60d1c26281870f923bd48148e131e86047c08d8ec700ea1c6c3a29459027e40b41b785a12d951f26036806b060a095c6f544c580de01b47d783051e65084e063806f00da163c28181f904263ebc4b58f3280cf0b4446640298e2a0d8c03380288147028c03a4067818602d403387c903de083c26289ad018a02d4038806f00da0b6c11f8f3d201e136480947c980ce031c4688025018a02d4038806f00da01ac16d823f1f563cf48078e0b03f207dc0c7816105fa404c7ef84d926be49a2033ca1105a2031a014c715018e2844168871506c6009406280b500de01ac16d802905fa1622014c0c5016a0b6c01480c300de01b4035818f03de083c26289ad00ce379c12d8f3c80cf031405a82db00e201ac03385a107c91316063807100da13cc2b685491f222872014c9fb097201c403583e507c611b41c784c5090e501401444c580da01ac4e282130a7a063c08c84c50fba50e4a31471580e201ac38a87c9130612241f247c98f920d8c06388751276202a43ac3631276151484d883f0fba01c403588711f460f8a405c80b118921c606180b500e201b403588828f930d8c43887c910e9220e73b818e8f93031c037943109262714109850303f21f2243ac71506c601c4035898329aa08fc43a487f85f6063a43ac9e7018e0314061806f004e24a41ad8231067e3f8a438c8d100e201ac38a88b329aa17f4460480b80e201bc2fb94110c8e429446b47158972104c4858213138a1b341b1802500da01ac405818f02320bf438a887513f6140c4384875a87e00a238ac07100d62344b04871490e3031c84d88470f4e2114406883f03f2601c2cd93cb25d6152419e8871282247e44f7487180e201bc506945d1401202e1b18025082612e4038806f00da01aca188493138a084c0c7811905fa0f8c01485d7071e50f438a89ad287213dc3e4c23f1f5d1c56281906b29bd0dbe27c871506dd0d8e1b189011216183447d436f8a8a21fa1b1c36300da01ac0c7811906de239c035806d0266063a1b7c36f138a13dc50187e3108a512c480436f86c6031c4e2806d00d65c4c2a4818f0232240409988e70a7a140c405859b11490d8e4e2802500e201b40f7818706c623acb89943d25d2152447389012af21b44a2788f486c700940c381ef138a2404038806b1c9213f441f88450fba20343e488ed0a3a5c1c473402580e201ac1f189a906de227c01288830756223c2fe889306c65044303889c86c726a41b780251106509c44288a306c6506443a436f90e23a0c099836f004a26244a488da86df3a0c0998025018e501c4739447129e0cfc48840259352031c038806d00d6009444f836f120a3a0c0ca811903de23442a289150942127c4de89ad0ac613ca48ac36b00e201ac3d087dd2c12130a482c0251352227c438c2131da90dbe037806d067a0ca4480833f125100964d480c700de01b41b78905004a0cf4194940f10e900964e280c300de01ac0128915110a13e4a258df9107e211c3ee87a710e215140d38369085606c46f782571efd2456038806d26ba50f42b685491146513c42d8ebf112524161b789c5018e12e4037806d00d63a0c0ca811903de501c46d84f9289637e47aa9021107e0c143ee895f1149236e035806d032a031c0388eaf11b613cc482971291b7031c46d88eb120b0cfc48a48db8a920cf40f792870ac624147c888da9d5f01bc03594471c57405c12d8e2a9bf313e4985436fa80e140c2c78ed706de3b6475780c700de01ac1098fad1bf2095c8d84ed98a0614f4038806d09e63a0c2a4811927410dbe76b85030b1e031c4d480c3016a01bc036806b042221d47948fad1bf2426c18288470f4e095c1b74ed7818e26a40f781f910e23b56036806b03293b1e06d80dd23613b0e0e681fe9d7f180449d889c86c7031c06280c306060d241b1894e9d730cfc76c49a982c2030c05a820900da01ac399496b860a4baa4b2c4d92041253e036894f1e9e1364836495f8a8a10aa4a7c07100de01b44a7495585a241224a7d7731eb12526036806f293a01c44d4856d2831031e03780c700d650ecb22493b80e201ac28183e509262712063c965018e25ac49d895f2822590a49fc53b1bf924ee4b2860112aa01c403786072806253a470d37d0d824c7a43fc4f92865031e43f89c50de6031c061806f00da24d449f858b0aa2259443084fd067a5c3c49d88e0926b1bcca11935c90ff21fc49a8949127d24ee172832a926b3ae443f89650d9e448441f87dd00e201ac303933d07c6253c243838f075624d4b81893a9d7b094412ec25d1c253ae64b2887f129224fc038806b09f224ec30383e30756253a75ac1330a392526038806d287a2594a27860112a922b625383a7099d21fe4af88ad127e2594367890b138a2524a18846d26ba152488385030a1224ec30a887e915b257c456890b892650c2456c95f115a23844e2896510c20d3448548ad92ca3ad4422880d115a030c05a832d041221fc2809305227a271275ac32d10fe2594280931a9d5f1b4c36a88ea9ceb39d46544eab8d861b142fa95d92c3d3a0e035806d032539d6314862f05664e2a731c545023a) (q (ReplayFast.packedGroup 6 0xa1441f8845108e1d8440687a7245e167c1b581d112993c8690c8f1fa1665f5271ad25d074e38e471a860118be2cec6988d13119b07e44664e359c6a2cfa78ec60d1c6b300c68a8e351a693c66bff8545165d3c563068d4e9e23183459f4f0f895e2832781c107026d3bd60b195989dd347cc773d2ef22b93b662b185649daf5b844274ed5880e18a2388c13b05c20d343888f8e9d8f0d3485190b71d8e20ba388c7890e221e44763c5492efa20d60cc947c8617067429d830a8db70994358430b909a42dc41a42398db6208c8ae878910be1524184830b0df208e409c864727713afe33b8679019d3af633b93f308c24b22757c2671c913a762a591149d3307e43a4c0950e913a0e2c28df49cef099ca6e4e31833a128c7184e4987e2128c0ce95010a3d38f62b988c2919b13f44664e35833a4b8a43bc3f110ed1fc63f8851e9c634f947284e2584ce55b21a3ca19068e1c02709c95302da372a705d79d0e0537eeb2780ce9bf3236c2654b95972a1c026f7c19d215537ae2a081f90d92460480487a70d2e0dc26f3c2cd06d9379605c90d09bc71c1c0ef94729bc319d43844dd78176032c1044dd38ae61c125bfc35716fd373e19f81fb22523fe26e0c73521d21c226c4c0c3065534fe065868697e303ac04e401980324fda5f6c019276d2f3e00c8dce932b00644ca438980320e221a9c01906a52e5600c8f9a8eb700643ad479b80321e6a5b0c019274504ae00c812a93e300644f84469803211a25aec0191c61292e00c8a4a948b006471e4a1d80322fc245cc0191171285e00c8dc094230064a3b4a0d80325812500c0191c6927ee00c967a93eb006469f4499803212624f7c01913e9279e00c916a93ab00645e749c580325ce2050c0190141043600c810c932f00644cb49bd803259824d6c019262926ae00c8a4493530064986499d80325bfa4ccc0191d39262600c91c29307006474c4971803259a24b5c0192c19257e00c9014891700642454959803251e24a7c01927a1252600c93d8927700648b3493580324712494c01926e1245600c934c922300649ba490b80324b52482c01925b9240600c926091f7006493148f580324792476c01921c923ae00c90be819f006406748e78032429a01bc019006d236e00c909891af006484f48d183e60dc2466c54b208523162b3975d2c7214ba460c66508062d8411488bd8562286245bc6650e0122ce3228a6e916319941a548a5859a3862451d39b0d66420244fc19d0a292276b61869e91331b0c1738a19221a5c5a3bcc48d0a4216ac1fc80e924024e24010877891270cfc9b1488f833a422a3f0c2e110610d1e1a382b1045221e4bc24347a4e60d1cb8b47dbae32221434e43558b620fc425083910a721f6c1aa88370fc20ccc96d48878032199434e971910da1c049318a18910b006438192630e01220e01895de90ff5ef48618ef890f35a6c615927a90eb19f41364871a16e4dea405c09f2792015c0a247c98d8e1c5600c9204898b00642b3912b1f360d2a1b1c2072df90d2e2b38700868f1714ba043058cea1c02128c5670b4908ee2bb84ee824f0e8c26440c781f24752062c10502b1030e5f68158816b0dd41cb406f8d6e5242036c49f1fe101ae36284f080cf152c7e6402985c208ec1a58308804b128447f4019818a006401280c3016a01b4035806700520bf41048dde8053019c00c80c300d601bc7028029018e3892037c06f0032030c12b8305018f4a9c063406f80ce031400c80c300de50a47f292a70052404a033c019018602d410480c5004a01b4035812705fa374c0334127818e0314037806d00d62d7479d817502d6378c1288de4818f031c9829444818f031400c80c7018602d4037806b138a08440fd834700ce049ca1d8b5c868f031c06289c503f6030c00c80b5042201b40358dfb1bbe50a409382531f510c16062806f060a05b47fe825320250c16037806d1e72094c79e412785fa0092062c019004a0cbc037806d05ca0cac19e8019060a228c1a38879113e1b2409389c513aa221c29a86e9018e031405a82d3058a5f2c9e28639113a5c6444c43478032227c0938019110a031c4e2802500de01b4724832f108e0b943d3832b067a568a182c127138a006406386f3113e0c14442970509fa49c443c4305926a049e00c890b113a183444f411b888e0ef2049c513034101c636284ce80cf01b403589591bc2059c6eb402980de01ac75e4019804a0cb400c40278dd22e5200cc02506c600a4033802702361b2417e8019264218344cc4019816a03141698161018e01c4037806d00d60064a6a932112e2026c90d8645117a27142ce82c50082024c04a853f024e1d0439080751bce362470583052181046e014899d0236009e0138066842713f4821411b80e201ac9e1406780ce031405a82db00de01ac2c4406780520094033811b030e21c208dc0c7116e242c4e281f900de01ac4584067826621c2014c7150052019c06280b505b601ac038802502360f940368213031e4884279860d1355084e037806b030e502a08dc02500da01ac0f7887e80cf00a41b184f92136211c3d380670e2a5114063806f00da404ca2f8f4a80cf00a438a8363004a031c036806b00ce151408d81ef031e046417e821309f241ac2154213a85a01c4036943d289e047e2eb979482370d8c01480c70e2a) (ReplayFast.packedGroup 6 0xc7e3058cee862f0c5c305831bab9e336a18bc60b2a8d0c4e1e7814f0ad63cd20aac285152a0d842a48f4d050a0c0c011831702aa04f421686c3063e0c4c18d8f55227e162c05b81e103ce3e4c041810309ba41d4b1283131f8e038c18d906d063e3d540ea8303079224cc4af907908960a948b2873302c6013c78244dda0da3d540ea913f09ba17c4323869b28c2594c7b244dd9f8e3d541ec83d51c5a1ccc3ce9070885b3d340aa831704860d841428023085a17b42f4866b1266160ca8b8388885b3d340aa813d062e09141b08549050a008c244849714da033c89f8a6303ce3d8c21684dd0c8e198ca3087e689bb3c742f8442d87760d9424e84dc82ab0b9418b8155085a0f3c12180232a2e1d6a216c155062e0a142f5869c82ab0f3c18b8243048a0d842a48f4d050a1b240118489092e48cc0678e5b02aa15e40f68325141e32441378d450ade17c4323869b1952526417d82f9109a263c851943712a65d94216816700163bb476e456f850a17acaa1431786c23d3414280230ade237c18b8a6d0cd629fa46fc2e511bd29b618b81ed06ae033a46fd13f1c8e0caa2b7c28500460f3c2fb85f5293e19ac337856f019e125c46f96dd0655237e1e7802302a6545c5084361850a0d84241866d079a3cec2f685f086c329b414280231ed20b941b082430bda17a4331893307ca0f74a8b920d07120e044be91848bd31a741424361850a4f745368f4d027a3e3c33786471ed217a4270833d2baa0d848ab828527ba237c7b1813d242e1f9e6528aa889c30b947b186c7224220f43f384e11ec23d9caea83430c162f9a2f4c5e907ca545c7c8d15f01e21a927c7c2851ed21a722f6c5ed0bd60f94a8b90ff0d413da61428f691eeb39a485988de9ed30a14244828527ba304c5368f631e9a04f46548aff21013d7e5ac84b6956b43846ef8a909553304c654908094db0a145368a95890619b434e498f98261b2454a883f26365d94305898e952b3244654882294db3da414283cf14da2a542f58243048a3d7a54ac3cf048a008c2f886c12c96033c53fc4970d3929b6362831f09e910b653f8aa9156a2a542168a6c9ebf0f3c01184f302aa1d6c7af80ce9ed30f3ca7985f49ebf125ca8b4f4d850a3d7c7b4866b0cda3dd47c789331e993e3e7ba82e5050a3da4337866d0cd63d7cb6e832b03d6056408892ad1e993dd61428f5f1ed20b947ba4f7d896612d420592b70a5d3de601089349eeb19bc3368493004640ac2d48f7523da0434499832a9e9b3d7c2498f3d07ca0f74a8b918523e20df48af837f016e3d327bac493205658927b1c6cf1ec53da6aa0828489bb3da430584dd187d3da626e860b1ec249c45f34f678c1630fa7b2c60b18cd3d8e3698f618c1634627afc49300460f3c1f283dd2a2e3cf48c291f1006a5d2c2578995063e28327aec5f11eb71b042e08f3109953d6619682e506460c9c0f48360920b008c48280cf23a61a82798c1351e613d4e2e18f529eaf079c2984f538d82170409584ca9ea3182c56d4f4daef616327a5c6c109c617c27a4c36106553d1e92f80eb07f1121624296909e8758cc1b54f3d804612342908b5d0ed115be2b78579233d2a3e54784f90a0229fa79dc66d079a17da79ad0b529f250f425685f1292a1d92142c60b05093c468f586009a67041c0d64d0d88d60ab40674a9b8dd62e82190c3211a1a140454d43218a1213f45454285af261834699828500460f3c2b583211e6a2a946b98d350d9e3c443718ceb2532475ca12839f02a600dc5088e349e7315b45ca4321879e4a1c2b694f309e60c842fa4f358ac6555a2b5c14f004642d41e786c129f217d42b7856b048a033c473807b2b6134ce69997929e5319147844d338c1a34547948aa50a021b4c59f828518c642840f988470f4e0dac19e8f350e0a1c0c2b386751a6a34cc29d958521013cd63068f291a2a2cfc6318aa51ae63e5c6014f31825a00da794c2851e6218346b98c631a2a2cfc0118f351e5234d42aa92cb18053cd66318ceb09f24c6c42387a718063cce16291a691ff127c47f4f3196fe38dc0118dfb9c7a239c6fd4f2f8b5616942b488e69e5b140427c8a749e571b042f94f29894e14744c982eb1e4f0e7c09544e1893a1b0436285f506560eec09c84e09e4b151429b8b269e4758544bb4f1d8b7e5d1271cc2ed2dd938d612185f49bd714fc29e8c7e9acb0d4c4fa4b438dca3aa258fc6e50dce35ba142cf15050a5614788860d180615043648dfd0f42318c4a6c1f9235124be37392e48ec3051c0c94601a3425a62165c55109fa5182142c2850ec23c5416586c9125e180458f8adb168625345764b1f85ca2c7a300c6010d9235a462f894d291d2c7e2df93db0d8e129c78e492f8d92300c6318d73167e1bac95183430f4224bc7788d35136a32aa4a6c63f114f0b344534761850a1d8478a48a590c22c7a3b0cf110c1a300c6318d7319d607e42818f94850b3c5414282cb0d923c8471a90fb0ec21804a47863d18be229459d47618d92300c6318b3f1aca1bac0fc86450da247cca5e8a6f067a3454284876515490b2e64e85410a6a0e9c71c8b26850b3c5479097ff0596300c6758d65050a1bac28186d1262d0b2e300948f18be2cecbb586eb0c7e37aa142d7ff13c6300c4f08c63167e33ac6b286eb03f2140c36895792362420489082bf0596))) (q (ReplayFast.packedGroup 6 0x26b2515c14b1e76008c52285b727aa0ebca1f82330712283c1d088eb1e9a333caf393c91c5a04f4514c20d0b6e569c0848111022a377c7398a3d145228dc5158a3125c228ba7a6c14b0b6e3d349ea83a1287e008c19688eb0252051c0c896470e993d3633782450be5333e1eb803d280530f667284fd199d09061208c3d09f230b27a1cca10a06320a587d515161d3cee1d4927509121664a78823508823cd604c91791fe52a6692181f303f22a62581c64516053cb6124803d1bca0632793c6c31c993c7601189ad13aa1752776d6632a853b7647585bb130539361938e4d06490aa6154978e9d2b124423f80ce9c9b3974b464e478176032c1074e2d8b6e008c4c14e158b6e260a6f5d1110211374e1ac8dd29ac73cb4bee8cc69a034f2496383e699cf339c664850114ed339e28384f9150d320624f95649543150c5814a7f807a0f8a472c53d0a7e32023edc6650fb5167e04f80fa8acb1474793899288d35da423442858a3a51f4bd292c5256e06520a5c14b050a1594323859f1542339c47986650c1629fc3028c5f17fe358c3758f3d11ca18dc59d86c913ca340419e86d3250e298a680c6c913ca151c19e9081250e14045314ce78d9e182c53f860518be2ffc9ce8b3a9543167c2b2828500462a8433886731bf52aa631b83f1033a4b5a550c2850b3e052c24985650c8e23cc367860b0c0a317c5ff83430df2219c430c7a71e85167e2b2814b050a1b244308d530b3e23cc332860b14fe17c43028c5f17fe358c0fd86eb1542239429f863723e656ac9da4aa18296181462f81fb050a1b2490b82bb23621b4c531925d19ce14f431c955890c31594323814b050a1b2443088f30cca182c2f8860517fe358c3758aa111ca14fc31b96db109a298c40b8e951a62099c8584aa18296181462f8285242e0aec31c8bff0d92386459d48618aca191c0a586cf0c1617c43028c5f17fe4a4c59d4565850a55042b2459f8c1629fc2f8860522011596142869d02960a14011846d09122a843f388f30b3e008c1428aa10fce2a8419e814b050a122423688f30d9e182c2f8886114c6053c2b28aa91a0115962a4854d0aca18146984aa182960a14244846d0e0623cc550859f9aa6182c53f85f111ca393429f8845101a167c0fd8ca49aa7182c53f85090be13406680860b0be2441c6a2c6052ed534063058deb0be132963028c5e95430a14381814b0eca12245508c9d8c8619144724aa182960a142448aa111e52c3601a8021046d2aa6bd683d525312a863728a9491e7182c4794a958c16298c2f88c9d297929fe3028aa094c7181468949a59aa634aa49ad47d08c61332479c6051ad123963028ca68cdb17f447245f18c0a35322b7c60511e5133625397be890b14e45864155816e575a0a8c66d0be1052e142802302960b940a88133065a1e2c5ac917d1ea6132c26889d50e6e446479d8323293a19bc4d2415185ca052c142802302a2055409a812d1422120c2b78485099a0f3c25284f1092643122b7c023026a04b450882e50cd624d488c8f30899b0b940118135025a284424184850ade57ea0aac15105ca052c142802302aa133489f87e786b20d5c2f444cd8fce120c26647e780461b0426783d5075a147450896f3090905560a882e502960a140aa8483099a19ac34e44cda5d212162c1930523fe19b4242415582961b04265415185ca052c142802302a2055424b84cd026a457c5318f9f07c61f9c499920b14db0bec1934a63804604d40968a11073e0f5471a8f30899b05540a584cd09a116763058c9c899b0b9401183d5075a133436385f50486236a2b7c2e5004604d40968a1109c3131c3634155850a4f740a896ad0d4905460a582e502a23e7c270828500461b1c0aa88db04860cac06191570d4913860a58023099b170c7ad4483894e1b1a0a8c023050a15bc33785e905ca052c0a886c70952120c798824305f65f0a241c14b05ca0a14241856f0cc63e74011866f0bd205449ee8f9f0d36191c24984970b3a007c121915f065613848f684cd281516760a582e5050a15bc011866f0bd2054436388db075a1342266c59d1c2a05c4548415185ca1b042e185c10bd63cc419584cd02a20eb44ac498f9e62133a2b7c023029615bc1218f5d0fcf008c2b7824307920f5479884d08adf008c2f985f70d82170c2e08f310add0b2e36486f910be219c41187a706d23d9c1658c568bdb182c597456f87aa1332189c1fb236105561d683e7009e13420a5c28500460554189814b0ade07b42f6866b06ae1e762f4869c8bdb15bc0f680230f3a19b42f6479d8ade07b43ce95431e751e76aa0858a8adf0cb41728023227e1d3419181eb048a15bc33695428bdb19bc2b7c58b0b1a033c1038f2e89bb0cb42b7878a82970a140aa831309ba4f747b1814b067a1e749839121107e1f743f385ed2a86191caea8f61063e0d4429e8a03286604641c7878b11bf00f41f047e7850a05549ee879d0d3a19bc7ac479d850a0554189814b067a13749ee8f630926122424b879d2a86191caea86630fcd1e7619682e500460c9c71c81e92416083c2f985f714220f64097819682970cb417280230e9a0c8c0a582450bd217b41f2803d02f61e2a2f6c9332a8517a62418497019d15be01e818c8ad7182c68044dda60e0c5a216c32303060caa1b0c3e507920cac9568147096d) (q (ReplayFast.packedGroup 6 0x9c6594a2f8046175c2ee86c10b7a0e3c1d78a0128ca158c69d476182aa052c7c98321846a08cc19682e51906051c72641558c1a052c234811f287e08d41198c83064216dc2ea94f105ca008c1c4838f0ec2349c0aa8c8514f633f46658cd50c8a1b942808539210105562348d271a0605549949465097e150c64b432199160c823b0c14b0b6e175c11a8233065a17546418ccf02521d8246fc3a9090e441493a868ba1fa0f72190c3cf11be5224a0184812b25055627c850706c1047e234814b0d92008c0aa811f075649d42ee8f4d046608d468f88db2e9218343028d551aee0c843738639224220fcbfc8b44823f29dc17c814b14ee08cc08f805108d2055476d915f017202ec3458a2f04da5c6a517c46902aa29dc0a5811f00a200f41198a2f1db6457c0798f9507523d6c3448cb69f2b02ec7ca83dc9db7052c53b8233023e01440aa8edb190529de23481551eb629da7cbc6051af9047e23481550296008c08f8f5b07560f9c1f1845b0bba0b947a695da9eb718343028d550a0633c208fc14b023e0eac2ee82350466008c00c814b023e0eac17f85dc9e9b4cbc0968edc85af032405b82d686271b0c3608ecd020a056406481e91e99047e0aa8469023e18343028d551afa1b3c796832d155631a416283129e5b0b54b224edb84663cb265bc15508d232da517c2e500460c9c4c8c1531db9176651785d4823f05540a58023023e3b6c10c8249019a17642e9894f2cb640d22ecc5d902aa052c9ca8edb0432598cb8d82490172047c2348689065a08d44c88cb79972304c7ad8cb71eb917660aa8edb04325a3408f814b0bb2047c1f34f9587a63c5e0198c829db705542348a778d12052c717838f25da304c2cc8cb92e8e29da717c5dd029532deba390810da232dc6be84711ab1176601183af0742257c124894f019a40d40a98324823f047c17c85d88d1318343028cf10a7a35522ecc15508d2052c2cc8689049216f42eb814a823f11a40aa814b0bb20ea434482490b7a08642348155023d17660aa8469029617642ea85bb1e4e38bc0a9921e9c5f052c2dd802311d528a631c8d768bb316642ec85bd04921a2605c80cd093505560a595e702a90d863068a8a82ab11a40a58a09075e0d840aa915f07ae333c05c80bb29124bb43444155829611a40aa88df06c2008c50483af0742257c2db83e5079a28a42f9860103124134bc88d889453052c2db8a09075e008c1d0895f04860e24234815511be0d841f2893329e2430c9988851006e53c46808a2886c3052c50485b706c2333c2eb48518c1a42721b0c023029628241d783a112be11a40aa885106c22ad61968e3911d50d86a0185b70be64ab41e688df00464bb4a5f979127f60e241b04851829616dc50483af0742008c1218037028e04244288f950e9a077c26e48df8b6e008c1e794030486237c4a78c8b1f66538a46fc8df0bb128269ea814a90a350fc0a54155829611a4a7885b7004650fc2ea95e70caa333c1d783a12912500c4af845f04860914344849b19060e2464580b701ee055476d8a091f2a042409e8ab5022a3e847ee8f1710a238ba7cac8eb028e0cb4094874d2512063237bcdd70b4d11a60a58f950dee550490d8493236e0b4c96885b901e2455c9768023130611a27cac14b0dee486c24991b705a603c488b8023148a4f54a1f85b7075e08cc1c495b12c2a169a7a4c6e70c72208a713d2810d41322e2dc965a94ef420435986d1273633d252ec50309f2322a37bc14b00461bdc515c3ab21065b9c36085bd131d2396b5591b88def052c52e92ed004616e41199275129e2914b3888e5029629749768a2b1f2a16e4119874b0046260c2b7820d25da5a14bb483e523ee1a8432386f72eca389a37bcd1f224220f4851820d0dee181453b8e279f5e09647de4a77aece2a6462a48e59c4e052c5158f95041a297497680230b72260c68f9275071e15bc79d88e507b6377c890883f0fba181453b9433150d389e0a58a5d25da28ac7ca85b904661d2c011898305fa0ca47138f4888d3008c81a83e5017611a27a4d2ed2d0a59bcbb496249c4f052c5158a5d0b724bb4119874b065249d41ed96ad2c891d2e9ca874a94bb052c52e82351e76027c5158f95041a389c68f856f11ca304cb548f5b21023edc1408e849c4f052c5158023148a297411a82331906054c7ca856f1e7623946098f5b1eba11b47a480cb1c4d3d6e60986c92eca4c6cba38605107e32845818a991de23082641c0231ed12976609814b14563e547ad8d1f0bba08341c78f3b291a15bc47282732102328465e8c832e0229747db827f1f513d6e0a58a2b1ece52340a985d70bba4a040118a451e92032c7ad4f9580460cb47c98235046628bc2ea894f1e5b051c0948f2c9f270cb42eb89ed145d3da64a78f59935a175264fcf692c492fe63028bf891cb327c30288e4993f3d642a18605193d3e3e3028d589ebb1b247c78cbd26a23d727c7d31b2e8e2114a778ca09e9346e406682491e913da6765869c9ecf008c2ee948d129d3d76ab990809eb7008c2ee85d725da0ebc4d691b902a64a02685cd0b199213f47ac4d0b8a0613e43028d0a9e9b16f412482149e5b06447968de51e993d663028cdc999318146644f4d8322591c1944e278192455c7134e2d8d92140c27c8b0f1e12322a51ec60519e928be0118f27028e) (ReplayFast.packedGroup 6 0x213a776c60b17a13b6e8ab8027018e3b669a1913e818f339c3678b1f22ae5aac06380230d3a46dc3238dcd1db256c418b4ed9804e575473bc60b12fd031e01184890d36031c6548e7699cf009c7b28351063e07e42818ebd2a06339a75ec60b180d3abe01183cf2b6203c46e691d50cde17da72fc0271926332431c860b1cbd2cf631c8b3c9d57009c3058ac691af570446b4e778bee0f3c18b90809cc7009c3058b5a9cbf2edc5d38e4d8a065d1a724c0270c162dea0a8c51d09264c142d1941309964ba48ff835f0d820542674c6430c7233a25bbce4916ee151c5604e498a8a150c55f4e2f8d163cf470fd7ff1e32336a693c027158e151429d854719922e744da8b7a8d1712241d391f5136a1a2a680d4991a01339e3058bb6963f182c58f4cc9804e182c5c24c93804e182c5d84c4185c239da604d3130ce6497c246911705a65544b7e8f4697b32cec2a38ca6978b1bac3738c0897271b4c36a8b9290970254425442d99622df4610842d17b12de636491211e9220fa59cc2e11c912c1642690a3296e0d242c991f2956b29e45828539165529e62a3853b192d29c62b38a708837106c5e24a7193021c12532c5470a762de2504cc6104ce2f424eecb270a722c02451c53b1925212e08e800a8ec315142a18b04829750fc11993d500be008c2db814b0d8e12c44ea44bf8d6e12fa357c5450a7a2ce22cfc69f228a167a2ecc2e11d5d167e34e83d50bed12662a2955a88d31b9c9b2442d84ce387a190ca110be5052e0118eab07a225c2013c14b004e33f41d5802305ca08cc11a88db0d8e16ec4c7421594ee374c24c41a386b22772013c0270296008c172859f14ca068c2cf80271ba60b94357814b08d20c8410a85d30186176210ac59f004e052c0d1846906421abc11a82e50baa1d8436088a3004e1abc2cf814b034610b42348321128a32dc6738a2904661b2417c884b042a420419e93c508350856381966304291d862438805241a1d82451c2e52eba5ac42ec44698b3e10b40a5859908d2009c3578f9319ce068c3648e2f071e13144a2884b10722104451944b1991167e0d18027029638dc2cf8ef90cea49d41a583a927dd167e0a582e5004e569c01186af287e28744a281a31ba62dfc47385b71c6e033c21682d5046a53c42cf80c31412333c53c833d19721b2404f884b01f607bc53891f314b529c60a580270d5e50fc5048ccf0346374c0118b7f11ce10b416a8e37019e53c411a809f01f607bc17295a7143a212c2db859f018629e419e8cb914e129e61728e5e94e3349c4a286c910722104620459f80f6081c2cf4a658b724bb493a86c704660e841d489d5143a1d2c088832b111b443426ed71b249a0d8633d84088347052c17286af03460d8426e86c7046a08cc64181110bb30be472644dd846a16ec2e984dd243e457c07980bb1e81137619685d886c310b416a86af0296068c7c98cb710a22a641068fa904be3ef20d1c2e5004e052c01195a706c23be497692751d7a068c50e83a908110d860a582e52b4e008c731836119222874a1f449d821204da1b0c14b05ca009cad380230d5e50fc50e8ed9128a0cf411a8233085a398c65c849d10a21b249ea8c83071e0e84667940d02223b6c42a939b0ff2349c0f784dd1bbe0d844468a7914ca4ebc53844dd8046137455a4edb885a008c357885102960b94ad38e6319723b64a1f8a1d128a3b6c41f833d18813b6e364882298831b24890944b0d6a31044358bca9db3052c17295a7287e08d41198c830222397a731d4f10295360e3028cf090972bf44254ce78c0a339a68fcdfb0ae22e5268dc2c50aad212e306884a91472bf4451442d8d5e009c0a5802322fa29dc442867105ca360c11982351dda3c740198ab51cc6008c8be88850ce2576c53b87051a3e10b40f593e10bd2346cbed4d83804e008c442867114ee45f43578d831cc70d643f38a450d49360e011814b004e22142eb917d0b7a3bb47c982e50ce229dc3578705065607ac9f085e92fb629166e69034885b174c0118a450d8e22143388a7722fa1c1468f811103d6056439b85e9085a40d268fd3850655346e6e683e0910b008c34e88850d3d1abe0a586af00463d3467ec3ab0bb928a63028a288d5f008c0a586af1a363b740a9898305f23c9a514c63f14511abe0a580231c5e0ebc3578153135a175a357c023004e346c67e814b25da1abc7c986891eb616642348cb71a3e0cf454c8d27a3ce460254cc6051531347e01180271a3633f40a592ed1c5e0ebc1d0895f19ab382c66a870299fb346c013814b0046396c53b85e90d4a421c68f8cfd004e29dc0118e5b0bd21a942bf80cf01e20f9a68fc02314ee396c2f4869d148a175c7b386c102a60cac37f84ee9a37052c681c0230b6e0f3cb2d94030486253c4c1924a99fb174c4c14cd5856e0caa357d28706ae1aba65bc60d1917181463444698c0a11a2612c3a9088111a62348d770c6e32ca53bc3570ce61c0a517c53f22f6494a46fc64518491d861f097692bb610ec05d809888d318cc31e8cb082ab1b943738d82823f5f8c670850914f5009e0a589cb0ec211a40aa80271a3e18343028cf11a362aac6739121107e1f747318b44804f1d842348155023e052c364860d0c0a33c46be8aab0d9e141c890883f10821f745178233046a320c64581531aee3b6431c88df1a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354c27e861504a90c7e0638317004e0c7c197820d15323f1a18fc0c704721a2c2ce8ca9004e1b2418f908112c6214c36a86d11d6a20747248c93173e39445d740fb80f603ea12ac66d14c508e6165823910c256d424980c715e240d211cc42d0472602406380272fae15bc013832f041a1b248108dbd1f8e2a64302825504b2308c5778f091841069625a857d034a14ca216c2cb0472602457f80c7004e2c0c05c80b7092e01ecbed80f506b610b438283e509d22c240c74b03818e0b2c11c980915fe009c581842d9582342c3028bc5085a420258dcec917a638747b64b09825e04a47b38b058466320a581c02316064954352869f241648c49a74b03af7226a43814b018b6a0fc462048618926008c2b6857f239e4a1c815810d0b510c7e37586e7232a2f1218dd547063508e606382cb0472302465483170bda124c36489630dd621843788eab1c920c7c3c280950e1a097c1454af180461a948db91571b992186375833f10c21bc211cc0c71156268457882391952258c37580270d67420435986d50da22e1c7249565175d08e690b82bb018e22ac57889a1004e258c18b8b01167a541411c4b01862e258c37588ab004e1b24840860b1c321b545634af18c165ffa560c6d117252a5636182e705d228f64a785d492c7182c3028bfe92bb009c4bf85fd05b10b2e06382cb1177124c352926f2a810c4603f8b1285970b2c4e58311018e23ca345c48924ba0e9c8fa84410ad75da4ac543118596031c188868b1396354c65486e50c2a2a5218bc60b19490c4616589cb004e031cacf860b194a0c44244859d0ad50c4601383111a4e0c5a32accf50a0635622b5d7470c0a2572216c64508590b2e6098027018e567c36482cb134228f44b188bb15822bfc7a188230caa217c37c86050ad522ee01382cb018e28f44b18c132b3e1b242448aff1e86208c3d0885f0df21814ad1856b98aa140c61942cb818e0b2c2b58ac115fe22ec06380272e8e308c18886050c8a2df2560cc25158216622b5c0c708da122457f88bb15fe304cba38f5d184632840fc860516050b2e6098027018e567c4798af10ad60b2a578cc13004e12243058aff1952204a560c0571e6928f67c78503147928262508dee9343182c6a2495d8c8a2de465848bb804e567c890883f18261b2465e88229157182c2f8484f875a0e7c4b8482f879e129476992e88cdf17dca8c866e90275d1c84086d5176d19be795852a8597420418b82ca8cab1b2442690a30d9e5d1c4b1855710261be22cfc59f1636150c584459f8a8a151c6444499aa5e15142a18ae282a312645c185411581031e063859f2bce19542ce8493260a0544335913f24da1a820a8d30502a2486a32ac02309120e9c8fa844123120f841e490fd094e4c8c09a897101324ab4aaa459f818e167ca788aff0c23124c90d91b7222e4c122cfc0c70b3e17b630583508b3f167c063456b95d60c442b5459f8c1638ba2b5c027093233221a8c241061743e42a38b10848315142a18b00818f031ca78802322fa090465e8027029650fc11691092bce304c1858493243646dc8ab859f05a50c2e42b830b210230f41628e2c8483031c1a88027004645f40a5910929e2579c2b586470cde0904067921b0b3f03d48158f2f0b1915ae063802727aa167ca1f4351804e052ca1f823329e2579c0649157048e486c1a8864704831b94013856b04823d0c4558d1a8ad7009cba395d528c2308c650855116a90d462db85f70caa1a8218bc31104725d1a188d09b108e1e9c85288132c390c2e364882310be0c2c36a908112ba258c120882f0df20f3c2a4864729f90c2e5ba8b6b1c9a2d9211cc6390c862ec2063c02322fa1b2458f80c7167a3aac4d094e506925d1c8f98b0503de3b5c2f640c7818e486c063802704720cbc58f86c91e3a0c2c09989db19520c443238e5f1eca4b941a8431180461a842688f5311750c2e78e8b1f19ce1b3c1858ca919d2122435086470df2575443385030f4e568c62b430b9e3a397cba3884f0c8e0c5c2a48fa48597190c31c8c60818f0aec58f86c91e3a031c78c8f3d1eca32a486040c79e3a009c1ae915704720cbca5d80c70266276c28e8d0103560c4211cc02322fa08e213dc05b006d08e611c8b3d163e09ec75586d5004e1b2455d8f5106ba208c82482e10f120964184427b963e009c11c8b3d05762aec7a896c106ba155c81d826715e108e6011917d04720b2c90d827b0d920c2c7b283511d7a184421fc2c51c310c2e013835d163e3c74757903b063e0c2c3458ca886170b8436786c910462134427974706161e2442f8ec70a9210fc7cf856a859708e4165930502a3054488b81331c050b2e15d86c905963d941a88ebd1c32184632186391add0b2e013835d05762c7c11c86cf1e3a184432382cb1cbe49746544611ad8240ec18f82bb047241bc3088a092a9a32a2504c6c9109a214c2ab830b1d8e1e0c5048231247e3132308c6c91dda4304321861118010c7e7a08e6284730c7c011917d04f6486c11c4e5f8d921b3c78e8ea884f71cd434f423999ce3c74013835d163e3abc72f904920760b8413d86cf0d92420411c83169d5f3bb41629048863f009c8ab8ed91db6455cb558f47063e2c7c24986c91d5e3cf47b18f6119524bfa7a3cedb1e3a3c627a0c26719253c760138e769e334c1c79e85491952) (q (ReplayFast.packedGroup 6 0x121c2b5880496275da41ef430798760c1a587c5490a412c2e4759372945b28c427e8a2c960716dc9ed4ac583e62b1257ed4e714192bce1d2897095df08fc7d64abd9bd604da150c2a1018221822d3c15d2ef207742d346f78dee2af2562caf303f62cd2398c7312a1e532c6294a7181a629c21b5c6c506d52ac607294828547112415149a581c626924c3c0e3130d15963878564955707940d54a99891a11021bfc37f28192a2e15590ce81ef03dc91948bf8d9222fa53dc6eb1a0d242622289088e57151c3954a7980ca3742538c04525051ffe0e987fe93131b044c44a4780764842514c6cb1c751cf60b9873c944703846e34015839a0052151c1cd054527862298f6e934b111c92d4987839a5ec24bcc2e52d1d24d62a1919c91571504abb4897867a1c0a398caed146607ec59746f7958a07ec51146ed961e140c27e8b0a8d17133420580cb123e24d2344c6c514e25d7232cc3810b8301741dc4553859e13222a7c493260a2bf42d18dd723fd14d62e095cc8a0f337c2a08b1489032b8429d8bf488d314d42a08b2688371b14b00836a8767129c2b38fc12eb90eb6576853b18910dae1738f31076625c2185c5ab02790c1e3988c2885c7159c9a096fc859f0eb41cf8f311bf107de9a283dc83e339648474155981617f4601414bac0e342208fc9b72b6656da063c4a911d501be30680c700de2a64063806f0616052c4e5868a80df1b540a5806f018e1b2408f89e102663ad44ed8d41156a3dec411883f224218544c3411f8296272c34586c90aa6047c37380c715de052c0aa8541104620fc36a81bb9eb644820a5c1bb018e2a640dd80c7004e0c2c0a582ce8377106c03786150836134c063806f00460dac0f8979306d6031c2a98d83196e2bbc2a281ba83e3218424083cb2bca0f940bf8b5e83771b2408f86e70de21e9c4268787214601bc0b080c71f2e0d248dd961d296207dc0f882590582194c32c913b060e06ec17187b8883701bc16780c700461b242a7948b0dda5e4c373836b02663ad458189db14f2213488d841b0a922e542d281ef2376269220dc0c70c1625e2167c027018e106c06386c90aa6272c1b588ab15de360c08f91210a8a1b9c8cd41778c0a32ca0aac6051aa901be0bb89cb00dd047e06386051aed01be0bb8553018e009c08f841b00de28e458b8b4b15de141c37394f10cda4202037c027018e047c20d81770aa60b3c0aa8d830a8a141c08e975500de44820aac11f02ee154c063802729e205540a5881c82ab031c33680270836055484042cf82ee154c0638027156229ec55586e70a8a46d40a58a8a823f05dc2a980c7004e1a2408f82cf159611a45a542cf82ee154c0638027059e2eac5c58bbf148e1b9c08e911e8aa7031c51494f1197101be037883e859f1b54063811f0d120b3c84d8b79210220fc67b86b70fba225a167c6d5018e2de455842a18ada218424086f682ef031c54c82a10a9e1b9c36a86ed2f2605dc0138b130aa6150428490bd291642044228847105e182c31b880d0f4e0b3c5844b13818e0a842a79793004e1b244178b09214220fcc038b1313bb121c4ee4b138c1632aa584c60b1a292c0e7bd8af1890e0e9c4da8af107b92bf64c989b5094e549cbe0839f0815278e25185551f991d46019840a82ef009c06389e30836522c376899b02ee141c150c60b154905de2a2854f0dce031c84091210542211408e81f30ea205dc13191b093c7031c013811f041a0cbc2a9948b0dda07e47e3436b8c1a009c063868b06d6052ca78841b02aa19b465c86c90de242043cc89e309f233dc5c58c35289a2f824f1cb971a42310ca268be886d71834063836b0dda15144cd436b818e1a2c0aa8a990d92522c1b595850de21e9c30595a3067a0d249438d7286d7009c063841b06d626a4840468b8c1a278c013814b0d15091e15b8e5d048d27ce11a89f28d17009c063868b213a278ca788689018e32e48408afd0dce2d2a57ec0c7197246043d38b791ab6253463749e38c1a278634480c715321b542a786e713c20dac84049e18aa6140c4cdc60b19d5154e3058d4e8a9f031c3058d6a86d7031cac242cf93c2278c6a7899b03f2166c1b583710aa6153c1a282cf23992bbe3068aee93bb0e9c4ed83e7239216aa451c9dd0a8e228a578d0fd08712aae3028aaa82ab05542628d40954312b42b1954e903b4f5c665850715151d865d5850317151bb63058b3e890b2bf424285470a7631ea344c0c715fe1a244ae94f10c0e387a240c481103a2182188c3110a7a1514598431199ba1504589407f862201fc55044858dda2bf42428afa8cdb1d843364aef8c0a2d12185c02706152a66013860b176526a630586d2934b182c6b949878c16261a4cdcd4f28922cfa4c3cd4f09fa34524aec95d162e1504670495d8a7a151459a48ab8c0a266c6784861a50e4bdc8e7481d892a0f3c943856d239e482c27946d399d613e468a468b8da61b545cb430b8c0a2ee2120c2410616181c336cc850a8e2c5a120c7610c0e09022cec3a7088104ae2658fd902550b2e2fe82ca8b03541c4d245338b021c02216cc3d0a06344218fc3d9007a17da16cc95d2ba90b2e16c898684ab0fc477242398bfa2a12063c0c7059608e418f89cb04a90c7e011849325e2168c98295b5206a15cc07789a9019e1a841558b6084ab08e406388ab063e) (ReplayFast.packedGroup 6 0x218643092870ada032c9134e4f847a316a726cbfd067e2eb271dce3b2789367610686cb1a2e1cc45538d9d1769392660a8ab718e62f0c6928dcf1abd38ee85681fb1c0938be57a8c271a8a1d226b7cd6f1aa130960fe8c248cf7008400f867d0cf609b4204862e89cb12c427291870e0938b60d581e503ce1c12593cb270a59387688682b106b600d49fa4e0594ae0cfc5244a178c8a18fc65f44ef806e285c08284ee9bf3499438043b7876e4f6a6f7c38128b5310e2049787188537ae2e494e89ba327bc315438d86a60e325aacecb2ed22d52657c643195d371e5cb808d0e2a3b5401b447f8cca123423f8a192f9e1c026dec58523f130f661e8f309b3316ac2d183df08ce47fa6a4c0cf040a3cba658c2e5025232c418044f9988e13e461c4a01898a04f42bb84ad1be22802663cdd30ada4bca658c1471c7200f40c948758e2a21d4363803521c121d638a8037262218a443a862e87470e8c988826896d31c3c6a44b1396d232c2357c6af254910e658984388a331464ac184a1198d358e9548d63212d055609e815495b70cfc5d3459b97ee2b6c2cd8bd0868f199492b83469b071bac3594c038cca0d1a0aacaff183a46043d386b30dd605545e88731285e300a0aac6eb0c0e055253fc06f12ea31ac6388b7318ee29fc5ea41fb83f607cc59b4d778e222c8a6b7caa7176a30146e78d169ad7198c60fc5bf2b5d204e60f8c5318ce191429f86e51025358e13281991c9d324e6498d4503f62cda6adcd6d195a359c6ba8d372a4a453a6a9d5252e652e9645f806f270256f46b68cad19da359c5da8d75174a194c2a186df1d5132be3228cae93cb32b45538d7518ca2d045d286e513c9353e2498af29a931c542414d4594c2324c57a4d418912167269ccb4d0a8e32ea695ca3b0a822a72694c5491843191c470402598420092640d3b11901349e02e83e09a4333e45f18b8d289a30da688c547012a52a2685d05109763bf2684c975009614043094d079576206c309836f12e90e7e1cf8f30903b358c303881c98a32074b164ba598ca2ed41a48d7496d300c4bbd4ad18b7e42cc4a0862a890335c49e28c64869b2aec29d834d18a2120419f8ba4869b2da41a4834d15a12da68ac8b6899ef2a9c6768d37180a2d045c48c6499eb34a455c813b178d33c655b93c514c131ee63d8a3a99df27541804ceb8cc639a4b5b869e99d312542d54af3a82608242d543b7876e2bca673c5bf267e440c3174cdd84ce3012611cc2317b5334e94d90ed2bb5334667c8cff271e33ca644ccfb00da3492611cc271702513465d4bcbacbe305a5b3ccf904ce2f8a31dcc890c7635c2342c5c50d0a308a5aac5c518ad184e3098b67069a2d545e54ccb8dca56fa5e4c64317910e36203838c9993338c67d8471190d32f60ce973a98ff33ec3258cfe8c7718ec3208cbe9793191463f4b6b9576151440d4b5396d6335c29d8b189037206c5e4834306922d4a640ccf9197632046914ae18dca1bac6cc8ae1012a2f72658c62f173e18a2652c1310b0636fc7cc8f0d1d5a06d45918b512a162cb247fcd2519f623fc5a74ca19b724202649c1f503e6316a644c63d0c7632b2642c97f059625d263dca9d03f2298263ccc61160d31be0378c5498c32f6c5c08c991d62309a62bd66b0c5131565598a3b151a2a4c52b8aa71c6229aa626d56b1fe1310e33d8706987b101c2664c3ba23a34b25b2cb6519d930d637486eb17e527668d58d388fef1fdc4cf89d909ee26ba619cb1919ae2f8c6438619199930a65a68d6d1a4633e47c48cba8ec733ec55b8b4f1a8e1d8c60a4c2599f62f0c5a78d47223a3052611c4010c5d29fe17082670ca635221e4c3c9070229fc2fa4c21955a33cc2828d56804b2d1c5568cf3004a34f260ec63f0c8619146554c09969e33ec6a38c15156e4da46af4b8f8c7e190c6b8413199a22e3c098854b1a51300617b929a824b03fc0924a89951200cc2074bff8d962f4a5fac0952cf12fa61298dc897c316fca738f0f006d2f5e07f9466862716dc1894b1b8b7a176a129ccc304a62c6a5e9c2311e512f165468a930aaa2ae22f2c0bf270905b6810816d1e7d178e5e285e30bca41ca5e2d01b0bc240925dfd47f172d2ec63668f28973f0acc1364b978c5618b4047871484bb08fc58d425784ba50ac70282571ff90976809825d1fc92e5602e849c8e1703543854b939fc23a3c13e9006971700cc010813691231b344484b87819a3c4a5bec03b0072002a5bcc0db0405235e36088d696eb333409d8b8c96d7151429b8b2c96cb2d046028bb5223a34da5b0c5450dd63fc21fcc769091a0fe4a09916e95d32ba4617435f89a2132424993072802504c1af4b5f991a13e463f4ae989f230fa56bcae90a8e14e456b4ae997ae14ec5694ae395d2307429d8ae29623374c2b3834b1e16119420588c50066069a290cf2519a614ec58843639ba638dc5bf896b06c6033a1fcc48d07f21482561caed033a3122532ca65157e14e4561448fa31e026424785aa96670adc381407180e20c02283c5070a7a1514599423b895a08ea5a5c3ab28a123262b68b4b092623225a5c56d1be92ba62a3853915d122560998894967b04cc4ed4b3599de13e468c44858dde1212598c5b707112c9e98e8706963f0ec4119823500312c5e695853b165d2c5663e84fd18f115aea7883a9220a))) (q (ReplayFast.packedGroup 6 0xc046778e171c9e045c1fc806f1a0a31549cc87f106aa2d3208bc06f065e0c04475980909264e6490d85a7236e045c8fb9117022a50744c68a3a9c9f01bc47495870d9a1f8a70bccef00de0cbc1808e1726422d640ad8af1260a31549148774822f1a942d39157022d385e037932112272bc44894cef865e0c0467785b90b8e37a611b805100be487a677ccef065e0c046f48b5928b537a6197830119de385c6f4447f980611fcb8b96cf220537a64bd9769111a37a4579c3df2e522bca6f4c4871bd122361d4888d1885385e018945a99df0cbc1808e170d8216e42e384cf16b233ba70bc32f0602385c99082371c8f017c2684e17865e0c0400f80310436123c1b04e0587e23f126f3d287283e07949874dd7968235c466e8d5118ca30145da81f91bcd33de6eb8f4086c744ac1a583630cea2c42532ceaf059a563c0f793b2900b29943f1cb531d5e21543f188051d5e2d4c6f1876291ef304447b8ab3169a3ac46a14c7998f229aa462ce371189120667b84809bd7309c76b8a6a90ef21dc5304dcf8e06385c2f94d39894e22b438795811e612b5e6088ab318e2348c5e08dcf1ab9299624382e2918b159c7e088c492273abc524863b15c62ad472f86cb1bc6299456b89131a712b760fc8adc86db07e41b64adb95b62fda21ec96b0879367ea6086352999333667c854516990a5614a813d10aa31343f48b8d14fa3334671910f19ad2dd63668d9f16ea29f2668ccd119fd23a65f18b8d186e33ec5b388e88f2b30540fe8d5f2d06360232fcc651c8e1e5432f441b9716386c6f5419b85ce066c20d4e03a70222fc757829b17c62e3461b8b671e11341676d8c36849f30d445f8c65180a359c6768bb51c8e35b4ab586df05c248e20cdc24f033533de78e8c6490733b4c553423d986a0a6c41c86f1047a21524d7cd371a2e2d942a58d508bf730d437887990bf5267e4d7899f0fee01b23efcdef0bb508f63ef87f90f3233dc7028e03047a393c6824e0596322c8c5018b36847b380c682823d033a4aa45d64d059a0a280c6964e03999a335cb858ce299ef2f8c5f58a0317f928a661a8d7b1a4a305467d8d7117862e2424f8a288bf72e2475585fb1e492e265a78c1503fa2f0c74d8d468bf717ec5c48ed496cb319478e8b64971330145da93611a6d1d8e6398b4f2c5a2adc0f987628a0b2a9c2828cf6900b29847a08eb6891f276c1d3848f10090ed63618971076a176a53dcdbb14f522f66388b4d1822350c67c8b89156519ce73188bd1bf1077e8e792870ada19cc1ad81df2aa129ee14d8eed15ea2f546a28c4f1e8229ea6ebc13d1cb23b8c0fd90c91db11a1e6eb86869bc73bf49e2884d1c0a1e1c7644ac59cb23bf471d8ac48d0f380c3438de29e832bd4530811d186d3cd6b18903499a359d46684c5997f6316419f8baa9e5f2d1c2a38cb49a935c7c6a44f2baf7e102cadd80cb123e14b26adc98b1ab5320636592129317262c6ba4935ab2a4ec4757884d190242dc61189351a4117666068b471a3a34f45dd85d9196937e63328df914313c966068b471a7a4d845dd44c3898633ca447cc35195a31946028d7116822ed469b8f1d111e4dea78ecc05067e2ed232fcd6d1ae2359c66e865e8c3f32a46568d6d180a2d0469b8cdd033a0fc430f46b998ca35b460286b91769337666e8d6c9c8f391c5da4f19995a35b46028b41176a34dc2ec8d169c8f35b4a268c04986733cc2da8c329667391c5994f0f9a3a33cc27b8d56997b32b46028b41176a354469b8095197913363459311099931861068c60864b0c945b787049e1b282c46a892d130a39bc4df4ad39ade354c08c8b7115c61d2462a4abf957e0cfc5694e83816e02ec7414f099fd221321b0cb9706c218ba27dcd17154e33dc27d8cec8e633c2436587309e13396441181fb2b193bf68f990ad03f9212e4258a609ddb30d471d8c08833705f40cd4ee5990e025458c419bb02e2354496819b12053b8e5c68ccd17c6373c6714edb986a2e3466b8ccd19e633b45f18edb2c1e28a6170879914512c0661a8b7318d6309c61b8bd5060e313c63886df0d9a2c0276dcb8d19f251345f14eb7988a3b8c61b4e998ba24d9c2d78d789667436c9a044a3956e29ac5568a8d15262a7455984a30a965022127c24f1d6e2cca614c20d15ea2dcc6148c269ca707ec5918b37165a13fca864c619d322982614cc451a8a0254729474998f255c41068ed903f61d223a8c6eb25c9094645882510ace375c7be88c50a561d4495b47f190964ec40f98c611852335c6438be32c1e0fc40ce80950fe10d5661a8c61159a2d1c5838b4116462b7c59686df09f60d52630c11d001602546304ed9959a2c8c56f8dcf166d3b5e6518bdb1702373c6474ae395ea2dcc6138c4517aa2b8c62785d918e13b260f98ec89dab2d1c2fd8b4090972bd4613884b186d34fe0ae8707019234fa74cd57114d628ec74c8a9c9c5f0834ab88e2e9da72d046328bb51a6e3ac46024ec9959a2c8c8658ade956b360465f8bc31a4a2d3c55a8d470bb2305230cc6490c311cc663287311cb9141667685051aa121de6388c27188a351462d8877189d3abe37586e718213ab66398eabac223192731c73521d21c0a72fcb4103e6397669b8b41180a4dac5da4e59953a28ec70292e49ca3099c1b64a4994ae2adc5248a6112262aca6b7cd6f18c9) (q (ReplayFast.packedGroup 6 0x1a721c9cb2f15362b62186cbe90a4e22da163cbf129321a8a117c24b04420894b8b41a58cca37646f2911723f24884351418f8ce649ca014c7a5301200a20c5d2c50a6214bc2be977e80531e947268dbd1c9e093c26287a51c9a14746de9571002e062ca6185bb06fa51a200bceaf2b2a30dc5b98c6b188a2f546138c5b18e21b3413382e10dbe08fc2da849f09ee025462086bf106e0fbc1f687850e2e1e641c9828d051600a4186833b045e0b1c00b418b822e093c26287a50a3a36f40c587f705f252342eb85dd0d825d144a7852b2656069428a818f00f60f6c4764515a4422d720c5c117049e13143d28e4d1b7a0be40c5427d846a08cc9de8f688317523412582731cb24b1c0c58e73033214540fc8fb71f5209f47424e5984ae455ca5d8bf12c5239ca727caf51c3b0b1470e4515975a355c28a8bfc9c9b01bc6dec665068316e4b8d83412206523413647a5af26045c12784c5031201bcac38cc9112a23a414d87a4999301bcac395711d6a23a43d2c6cd199226bc3d24cc980de2916635860318e526be0378eaf2b0e3bf494581f91c9a4d8a157c3a9055d1e969a98c588ea330dc5ea8c2718e61b3416486eb1e510dc650b837119f607f460a8d5f0d9a1d421b8ca1705a20d540fc87a506e2332423887a10d9a37f45ed47f189ee323a1aacbad1aae1fc465142538926159c2d1424f84a60d541278769111a01bc4ed88bf0b5f26bc701956b148a313c57a8b7318d631145ea8c5b0dbe16bc74e4a45891201bc59c87f7148a485a65ecd570bfe3542446c66509122234351494d8cca5c64446c69d2d56455c07c92551b791da6601806f128a4e04571957d197a1b2c23482c50de238743d3894c849f094c718877904a60d54718806f27022b8c72788bf16a6093c44687690bfe1762727ccef022d38c63328c03091a1a8c9d9926d14310d56129980906a92ce61628b391c3b2b7c566939716992ce616289450dee1b343b48639167238646968d0f975a227c6ab4b3997e62fac5fe854b25411da670e8c1086ab1da4129835500de55f4aca8ae32a720b1499082f9291a092c62c86f71c2e1b3470e8e1904ce34b45d68d0f1672328a611c06f15c60b1470b8e1d247e099c3bf911b216e308c84b9655175a4ebc5cc4e1d9c3a2f021aac35525d91da62b587689b773874608476984a61da46dd8f0d1b91223661a8b2d160e2c8c56f8b47159a2d34b0783f10dba223270ecd43113e35e270bcc0d16c62fcc5ed8c11047e0fc404a901117e23a4a6e4c4930d4a29168db95b522ae29126e3c2c518b11da603786650b7236ec24696cf0d46445c3b44dbb8cca4cc4b8d85b91c3a47e4bc3946899ef30d467b8c6515ea309c36582311e5234fe1648c7299ef55f45c78c35197a1b2c3788efd0e2e1e640fc8f2515be5e6c5664cef89a238f46fa8fe70ae23ddc0c592212069094e1299792984b310c6a38c251f9e357a621cc430c7e019a621cb2505a218fc6218c5996322b7c56686cd2f99310e31f8c35164a1bdc366823d10a642b40db9036986744dc0374bbf98b2568a183c3ab2e91019e61a8c4f186e2bd46228bd518b60c1c3668066962f2cdc456cb1909ee2c8a129c2f904a51fc611f80951d191bde66b8b8d19e6227c5f146ab96324d4c36690ae84a7045c12992ed0d560ea42ed85bb1d062ccca848099231200740c7815f1d8a032470546ab84a64bb4037957d2b0e25145718ab5169623a436685a58de21e643018f2484bb53ac6ae42538ad64bb4037932111d21b345a99587128a2b8c55a90ad0de221340f787992236308cb8f8e3d0b4a02740d5854904ba1aac0c1815f1b9200c412582528d573ddc2ee425d965a2d347e18b22822f2c5c08b832f060208b412e8c33041a1fc45ac815b0dee01bc6b78eaf270236745df88ad027a1aaa5dfc06f0a3a04f449a46f7a94219944609399147a551409e86f6947b2d645df47f1860230cc1068233046a28f409e87f12d0a199445b8dc72ef21df49de4c3384a21234171425daf260cbc1808b17022e30cc1068a3d027a310c637806f04ba3d545248f0502c63f1a637c40312f5310e09e94a127321bde1068ea720423c147e381b70dee08fc9214c33962e131408b4b27964e5c6a58fc49707b92c5e045801b011202cc05e817d0412457c197941d131a21ca56bd23f15bd29ee6198cf8911b16d46204877a4ea01ba234cd0f17fa34b46ae8b371c62328a1fcc469162d0976bab97791a7d0606164818082ab2eb46ab825d166d045e1978301022e08341fc813d02aa19c43f8c06f1d5e2b5c31c8dbb0d5733dc78246718cca0d545ac8c03091211fe351917926da110402f8b9686ab16e423f4155827a0cbc0aa806f2b0e29ea0aad79302aa1a14119897b111a49d20aad39906aa05542d3c97b08220df493a441189ba5d04a5a86ab0e0d0fe619787f107f221dc51e8b59035a2c7c8fa85a70ce2104258fc06f041a4e645718c6f131a3b6251ec233046a0eac00c48778cca300c2d3cd41091245e435143f98fe2083419785a707f201bc75788772b0e128c55a957d03f6368c71d47f1a7f22c322d3cb1f2f250fe6a50832f07f22d6479680510e2a51fc1b043f9846608d44bd84dd003252d46214117865e0c0408b803500662c342dd8a3c86ab0b541978c3516a6212c3b18a17059a36bc6f14117865e) (ReplayFast.packedGroup 6 0x1de4014868907de0abc037938100fe197c75686cb04fa28a45a98a6484fb00a416a86c52e6209f417986c5099509f601482f119de0cba03fc2af005201fc1f7806f195255c420884dd0af6154c45f827c8aa701bc17486c52ef652cc17881330b5d1376208807f055e1da2208c2af2f2501fe157802905ce1b1434483ef00de3c340c085310bfe154c03f85d887df00a415788992f250bce17b8ff4855f00a417980290d86175a14ac06f0ace2b8a0d2c1a519920cba0d2c06f2ae2069429842519a46357427b8cf8834b2ad430185d8805309440148119052a104415788bf09ba19c414d822f07de23040d243ef88220abc014811907de094414a84dd0ce208bc14d88bf0d7e06960d286b8845f08bc63246bfa70e19942d7812f025219cc5cb468599c62c6421f8be28ce301bc4608aff158219c44d08d8312c519c65e4842b0636190452e442ba24220fc3ee842b0b4f190c3228c8c89bb5e4c157c411052a09441f78029055e36f4c04806f2b2a0a6c08c85af025e04a4757899f135a175c1b6c2331ed10b8e6718be3171a2d9c1b642af89ba0b8c1578a4506e30a6c4748e1d0d9a26ba171c11909ba0a6c50b82e318b631145ea8c370d9a21bc50142e389ba2dc41b88f731cc20b8a1b8c4dd1cc20a6c16a837105c62d3a26ec06f055e2b0457f84dd196e0b542d282c51b611696428908089bb2b0431f8f7311be18fc89088470f4e46a4ad18bbf0c8a1692208c29504a20fbc01481332eb6083420884dd0b4e36746b786430b5e230417f81a5046235147d345af841a5d6c08c8b711bd631846148ed903f6025473d45a780520fbc128829508221c3c09a812d00de199445b8c3d0e2a5c5c2be826b0f3916960fc8abe89bb1c3c09a812d135a420a208d79305aa1c3c0968133082201bc75795871c9213741ff8b0a89bb04645b88e2f2ae22b141668dae88231c3c61e82330756051214ac251052a1374208824f0ed1104614a98090821159e0378b388a6301bc5e08c711b762d32208c251052a00a4601841100de3c340978129135a0bfc2eb44dd852a09441f780290266104417f84891a82483494786a32eb23882208c11916e2300c0378ae32b2a1d246304295af261044128802902320a5409484dd0a6201bcac385668a635ff434288eb0a61137620882510052046426e8a170acf08f403386cd088113760148295025204bc208806f2ffa21d214ac41104a200a408c975b027a13747248c3516ea18fc14a44dd80520fbc2088e1b171630cc08c8b71091a137413680cd0cfa10249984411af2600a420882ff26e5104601483ef075604cc08c8b7108221232128c02904a2124c2b3930484a30944bc94567a3923cd42d1440585aa3fd2128c56b005209440998405098a01bc9d88eaf2b2a3c3457184410d9a16946e48ab488831bdc58c42518052094417f859880ab0154220453187520512128c3ef005204645b884050a2a09440378c7915c654e447b82c50ace5294b60853104ce385c56f45319d2e14c481e4567a0963a7c298c3f1031514565b88119098a123616a806f1d5e565463c8ae3156a0b4474f8daf031614e46f1441185fe0512202c02905fe4bb21f7c2fb00510e4e118814a849f2234127418d9aa22d040fc8c6482ab08c40aa8e9883172cb404a8c988303228c78c41558bfe249a08bd1c919d2457a014c11700520c040aa8181031622fcbc9818d00de0d5614d827d8d7208bc0d2c06f27020692127c8bf00de16ba0c6cb590cca19c445b8a3d0afa01440af818d1bca488488b86a283175e4c4ed8eb50ed106060c0980900520c040aa8181264236f4a50822d022e093c1808dbd046a08cc1c9818b06aa5f6c0c88dc5298a09f21f6cb8d17020b145d84393811e530c0198f6886ab455cb618f0b0a2a0642127c06f2b2a0a6ca9c8ae3058a308c62c418182aa00a4180822d022e093c44a8c33184a31bc0c0830d982a2f0c67d82e10d9a1e520c0c30d18d62f540c08c70861b561c14d82d505a23164129cdaf135d093e014815505aa0c04a50822d022e4e641278eb515fe094c18682e31ee60dc45a742e3942e2bfc16a82d105c631641aa86031a3a13dc679430d8ea22bd2171c2d505a2285c57f837118b1094e57f8ac110a2183487b88b302ed093e014830102aa08b4990824f00de310c55a424f8052169c180415582aa5e4c127848d05c638c43bc424f80520c040aa9793161a093c2b388b129864bea127c155049e5e4a0aac1550ad6094c127c24f00de3c344f8424f90da27c20aac0290602045c2b581552642093c8958567143a14ac296932b0322168c95b80332a3d093e03793b12732561c16a8b01156a0b4471e81ab1f163bec74f81b518b1055611a82332ffa25ec0aa856b12f63c5c20841558ace28742028b270cfa3522014c117049e13143d2802902aa230403793811d6a22fc14d86b9045e06960d28e1c845f17fc63541a5858a32f470c818f8bfe30320aac029022e093c2628eb515fe22fc0aa806f0307380c35c8231126a22fc03786b9197a13dc2ff8d1c82ab045c12784c50f4a00a475a886d0cca063c0d28405080e08bc16382f9116e15242be877d0726060c18686ed115a05520c1c18300f601e49de80cf172e09ac01b43938cca0b1c57f8e7307264e1c6e38af48727199457f8ac1224220fc1c9910708da)))) (q (q (ReplayFast.packedGroup 6 0x8341578f711f62368c0ce833105634b94627425380de2f5456f82c51c2d06f6bde806f18120ecc30481bc83fb08fc69e41bd9682354469b8ced26d22a9a0ddcd3d155a33cc5a393691aad05de0148177056206ec790806f1d5e367c0fe8b4f18e635c436592e5037a357a0ddc2b1005206ec5e18c15169e31cc0de82f0837700a40bb81bb0b6e01bc33a8f1f2e36094c2fc41bb856205dc0dd859b18e506ee1588177005206ec790806f1d5e367c6c081fd182a2d3c65f8d710d9616c49728d5f239e4bc46f3864719f62aa46a341bb856205dc01481bb00de2f0c60a8b4f06e20bc66af82f103320674a498d4686e30ac40148177037601bc8e78de71c5a0b5439a8618837716dc33a8f1f266206ec2fc42b1876a0ac42388371076a0ac401481771e42367c75785af0a2a497445f829b07a10dc615883b506e211c63048c6487a3224c3048bb486e300a41da82b107a24a441b886cb031a39721b8d57106e10f469788de7276222fc1b8c609111d0ac60bb94f1076a0ac41b88af512d23abc0bb8029184e0f4462d847109c630dc08f89f30d9a00c411990951495138e0bb853300510f461da8371056200a46f38e2d1cc60b5416485fa86e30ed4158817700520b4427183d106e216dc4ab933705ee4f6a1e8c029250e4bc46f3833d16a6561c1e844e385a20ed415881770052138c1b885338b6e4f6c173811e89c75bec014928725e20cf49d883d19d5e430436688e8856305dc2db80290cea3c7cb8d9331056217e21dac59b02ed0ac60dd825384a60ac4299835a84a70f4433a86310b7e378427186c713f608d41da41bb87a219d4ba14177805205dc430806f03762f0c60a8c73251636041628e50837705dc037865f005205dc430806f05aa0b441b88e1d0c2a4a44197957d04a505de2d78177037607f46bd8bc3182a31cc9459358837705dc32f85af02ee00a40dd8e81059255f431f86710be23162338c5af02ee00a40dd8e81059230d4abe863f0c2a0edc39841bb82ee06ec32fc60318d506ee2d7817705a200a431f95710376316494885f184fa0d5461a81f90d9a3bf20ddc5af02ee00a494883b719ee09f20bbc5af0c1a05dc64581bb17721d845658bab0da210fe162952283771b540dd88470f4e2efcad191a9067e2b720bbc02924ba16bc30681770d9218146aa8c0b168a10fc63441778c1a05da1dbc4a50b725ff41db86c7028a0bdc97441778c8a05da2d7c1bd005114e661b8c6518b6309c622849f09ee559228acadf17fa4b0460a8c0517aa07e485d43b3982a1824602439f873e2cb429c8b06873f151c29d8c9886771c3c4c9839f0a3903ee14d8ced1682345c553811d00d900a6014851501f50c36335956081f70ecc01480fb0b3616bc18695871d5e0a6c474837105921b3457a8b7317aa31146388c5b0de20b84133849f09ee1e143cc833b051606d45b0459b9e4201ba07dc3b30052131407d45738d8228742ed40fb8be2166c16a806f1cc638b430c8b5311d21b3432488970d02191c0378e631c5a1864ac38eaf1c6e0b2432485fb067a3bf473e870503de008c23685732766340407d80ce8c933abc16493c50bf5186660a8b4f1b0231cc6a38267033a0b147c145fb95ea2f5463885fb189d17c62cd806f2b0e23a43668805118a1f8a1d9c3b30052145689f981722f90ece1d985af0be2145475a82d5065e08347248a490592324c7dc4515876616bc2f895871d5e55f428a8dd70d96213485b860917111456414957d05aa561c757832f041a39241648daf1f7238ec6a243b3805216bc71b85f10a2a0ecc0998e3d1fce132c2688df50d823ddc1038dcf0d0237fc06743b38766244a28ac0290b6e14546e787008a2b00a41d98e370b5e17c43408515112a04cc71e84d11fce3ddc1038f0d019d14562d78029065e53c428a93208bf7099c0ce8f828be316bc03745d988c63be22d7cf210051166e18285730cea1c0c1ad82b12fb1159eb7d8cf319f6192453d4553981a17fc6024441888213762ff8bba888316c4366807f0822063c1708441104a31ac3c98f2488830b8436685b5106620943c487f52f36313c5048af488232f6c5838cb5184e227c64c425dadf631c467c8cbb1aba09446c0825d11210dae03796fb276201fc75783552ad21b34298836b0b6a10445cc8b63159a2f0c5c08619174510462da841105c22094301844086d732d41b58d7a88831e4c5c4441188223032184c309180910463018c14849f28b4284824e87ff1fc465143efaa3a33b21b5cc6b10e23c921aac441186d0c2669b8b411ace2ed444f8c6484fb09f45fe42f3909e5d22178c1f90f1d0abe0fc8d4484fb316c6968d0f166d093e2808b1c83372b040cd827d049e0b844b1427d87f22db413e8ba6849f17c412784fd14c5093e890883d0f0e0c2411f8c5f29ae2cea0cdc3f91582066c1278b6d04fb2b1c5ce88cd1721093e12784fd055d093e890883d0f0e093c13e82af987e0cfc5f3427d908a203441f87f30a9646b42cd833f1585093e6988bef2f3631220cdcadb18a501fe03f8b990dba2eea03fc6df0dc23472014c2af00521b1403f83ef00de09f40cd83ff2dea0dac45f8354833700a4157807f07de09f4178806f049e2ccc17a819a85e301bc3628ead05e20ffcb7a836b06e10bc60378dd70d964e04abe85fa84fb0fbc03f80290d12) (q (ReplayFast.packedGroup 6 0x7dc360802905ca13140f8890f2bb60494208836109262bca208c02903ee1b046e980c30bae08cc33981f70d820be42eb4125805207dc0f8890f05ca29dc3608dd301864bcc092938506561bfc482412589a200a46e992f309ba12e417281f1121e576c53b822903ee1b0406184c51c5a163c18187e509c61044ab086ff06564f7c0688e8912a6372c7098b7d00ea1c6c38e87210e8a45343f691612f060494768468783ee1b048414681961a3d7a0f8d79300520b540fb86c11ba6030c262822905ca4c8433d8cd5067a0d5c2ab802311ce009c34087630dfe07c22abccb9128a121452d8c51058a4f142ab86cd0acf159c67c46818d0e16a233dc87924990fc61f881f68ceb08cc17c86738d820b943009339049119c616a80272ae2187c30486188bd32c442f44635a5ca394a1b0d1f11bdd0bc6315867b06c107de01482f10ce20b94ac081f7046e017c17c863483ef00a417286712b0207dc26582290ce619d42cd867d8cd65532299c5330cbd19d601482e50ce2560433987e5266a1b1c2df81f7098a1de416a8589241a1044a84467380520b942d785b48ce30bc4338821f161a37a2338c1f705e200a4bc98a770ce24a5490b97928ce300a417286c705e207dc265830d061204f4bc9861b222229dc106865f22ae0b4c889815901d6377c7398a330bfe28d232fc13d04ad186e460888c861300a42628dd325e65e4c53b8779240e138c184430d8446598c2da41f7805207dc32f913f06b20cf49ee82f10c36132c186813d041a0b9411695810d8e16fc9cc8b59046e32a45b781a700a2377c7398a37144e289416282670511197e178802905ca1b1c0fb85bf0c36132c99a8b590bd25d14bbd81a70196102a31ac2e52b0208dc0288b591dee18d46f983248c6b0b9417c928d07c5186e01482e503ee1b1c178822909960c3430d8a7727ba44fc1ac86312dea45f2318c5d90b0a0b4c06089968c3704f42df82d50bd25d1474485fb813e027400e9332861b00a426581f705e2374c5bf92f309c60c342fcc4c50bd107de01482e50d8e0bc426585f90bf6186c2e48021253607dc1f1461b8bf200a417286c705e2132c2fd9793003e00d4ada921f2bb62c7c8af45fb87020ee400f85c88bf30bc444397928be32c3411b890d00a2487a2f4c0270ec6182427d45d9816e41fa2dac0290fca0c5438145af9282598a178c02905ca1b1cad385bd0fae00a417286c70b76569c17885d3046a145690f8471a2be02ec079851485e3177426584710452166c178805307b63e42178c02904520b94ad384710996166c0148a770b12455cb6196ab05e1166e09e82d504ae14ce9068e8888e300a417286c70b7a569c3eb84708a475a34381447180520b942dd84710ba608d490f915f0176125428ad5db07b911c60148dd325e611c453b921b09c75b0c95388f50b55137670094990b5511c601487e505aa17742c4841180a64354bba440d947628cc3038a388453398c859802905ca0fb436082290436440c88680c91b1108a601483ed081a10441149793060b0c142918ef8845329dc46088b70cca30ac1144411882238c44a64411a1664864bc9440d87da0fc636085d687db5e149c5867d0e050d6e1188b40831f0a6c45f938106b618240c7948b25161b9c8f943d185aa16221dac8bf218214e21adcd5127022d04632892f1ad90cce3d095a2861319942f486a285e317a481a42e1858a34fa144c2892bf2568a16ec129025e00da157d769055d0ac603d80ce855f3b2c316427d843e4aaa0c1c06f207e22fc0c1418f8c1236020c5c81910461b343548cf916ce186a0bec05705b905de33a83050e061764be74029805205dc2bb87051bea07944fe417782ee062c335954d02ee05f40c587cb06b601bc9ee85490052232489f861516ca22fc19e89451aa6380c0ef818f06e209f45b9823107d909f688e82b0831f2eb461d8bfc831705dc014817d11920d6c037957d128a062c30a83550d9a14c4c0483090c6a063c5968adf168e2b3425087e0831f55f40c784dd0c6a0b843668dfd109a1e2485b827d0942067441892a918d509f6627979b1a79062e0bb802902fa23241ad806f2afa38b42bf840d03160d54366867303fa077a0aad0eb02a907f603785312b2a5f5c680825304ce07f45dd8b81174616d41f892f883fb104404a8e671d1606740fe41df80de393a0c5c0290c2a05f60149291005205dc0c5961b02fa45f20c5c33302ee00a41ad806f06aa062c0ef820d04fa0bc40378b53065e38b433982af1c9d0bc61978bd514ae2b7c1e881f9023a092c70d8ee083170d6c0378945065e05dc0148e2d0afe10340c5820d04fa0ed4339959505e1062e1ad802902ee15fc206806f065e473c943856d261e5d6405b847100de38b4339809d0a62099c81e8f851d2e410428b818a88e32f6c6068b6317e6304411f83f120390d6e0bb8df91432199460182ab09121a8a199c17700524bc40be9291066505f600d80b3017a02fc0be886d1b8a457c037832f06b625a449689031d722282199c17722fa0cca1b8cbd515be4b945fe4333805249741b842af841a0abc7b88fb11b460674198833310d6350a1e8cbd5181a2d8c56f81f915dd0dc601492f1094a5cc40bb8c0315120dc21dacbd517b62b7c5f98c1103f238121b8c06f04fa25141978e2d0ce6565412982f19c9e) (ReplayFast.packedGroup 6 0x374c1228e1b17160d2c895975d274e17ac2f791d112d6349a0fdc0570052374c48f811705ca019c06381f7045205dc8858b8b21c22504381833d022907de5c585bf1cae53a20bbc02905ca015c0338e1b018e48640bb82d5034e04f429941a78052069c02b4115917e0b540378b530229045e0fb806700ae0b545b890b303f600a417280c703ee42ccbea805700ce2e2c58890e12b4e0d942e083e3009e045a114c5b7172a176a0fbc029018e015c0338e1b05ca0b545b880bd2faa07dc0fdc13d1d1107de5c58b1121c2569c2f440bd84da443405e40c780ae0bfc06385992f25069e1728dd3031f03145364177ad3a09bc05ec0bd065505662dc8b950289031e02b80671c361f5c02b8b7100520b540338e1b02320b940ac801d02160414195833d2f0a05dc0638a011d11031e65c8557018d05de02b8159021216e4bc9415980ae019c09b804f07a104563248618818f2514242806f189a159a05ec0c90189019e02b813500520b9405e80670f1a1b0406382fd1e21031e01482e500ae031c7bc80671a7204540c7878d098e1b047fd96f71e61045679080c680cf00a41728057018e3de405e806702b21b042538177031e04541218ffb05fa180208ac1151e61063e39a827121d237040648b8682b3031c05e80670052015c09a812d05ca1b1cac08a0d0b7e09cc08a40c7af2602f60148067041a015c09682e5018e069c7bc95a70b6e129c263818f03ee0bf44758601017a00f40ac87331102226c43988891cde21ea0fbc057025a00a417280c7034e569c263924a818f5eec9b98eb3018d069e02b8135025a00a417281a716d213320d3c057025a00a417281a70d8e12a40fb82fd11d6179430041f780ae00a417281a70d8e0dfc2ed41a78052019c02b8135025a0b942de85bb135a334c87680b322be126c1d583de80cf015c09a848f00520b9402b80671ef213140d386c110fe398c17f8ffb03e3008c79841a7826a04b4264802312b1019e02b8135022e00a46e992f30ae204b40ac84c505ca576c033837f07c5019e0338028831f5ff44758144824b008c4d641158e1e022c338402f805a00bc2e4406785ca0bec766405780ce015c33e806700ae00a453b81152b6a485c8ab902e822b00a402b806705ca56d424495db07c9015e03381f70d8208a401482e5024a0454be981f113b607ec25a825d00ae063c04592c50a4a069c1ac8709065617bc01e873707c5063e09e9585041a39cc0138eaf01f618245a7405784ba0494014822903ee019c08a86c12fa607c44ed82e500ae02648f580b701860cac19e806f031d09760fd8125005208a40fb8067022a1b044ed82e50fca3fec2cd85b5062a09142f787050afa008c1a9848b2a2d07ee0fb806703e2276c34081250452019c08a81f113b6166c2da85ef037907c608a94f100cd0456bc9806703ee1b04a6c81151f0e287208ac1f70d82019ca6c8235024a04540f881fb0066097404c80b901761764214425d875254220fdc24f0d82536411a823300520b9425b8def19a64c440fd80c319aa0d5c245958b087507ee06483591c1507c60fb86c100ce5364119802905ca1d2c0f8412580ce07dc3608229005213146e992f30ae20494be98b7f13be04540fd824f805600bc25b41fb92d610f448585aa824b019c0fb81250612019a092c0290d82374c061867529b104564ed8067845207dc03397d50d8200a408a93dd227e19ac2928359018604940fd820d027a093c2da803d2732377c739806f1475093e33585f283f700a489f83590cd64f7453b84e32ac1045608a822900ce5f5401482e5024a07ec106813d049e4e645868b59121a097473992c5034e02dc065835909360cac01e83e684bb1034037813d19523abc07d860911fd093e09281fb027a08a468082d51d1107ee0148125022a17e2092c1f7022a1b0401482e509a2049417c805f1e210496268802903ee1b04114806705ca3fec01182ce822b019c3e581250d0e04f4106806703ee1b04a1f9399046a045450e808b016602f4739915f018607ea08ac067024a1a1c014943f273208b411481f72faa32e409e8aff041a1b041728945079212dc08a8e73004e09744258adf04ce1aaa0fdcddf10e50496014822903ee019cbea86c1098a374c94f894501864c84a1f822d024a296c62882cd00de4f5466781fb05f21dd20fdca7d14762ec45354125a73208b411480672faa32e416a84c5128a38b409293b10ec622f41648eff1b6a3a8c7c686f1036a1e1456b41258452019cbea806e80cf07dc01482e500ce093c1c984b3024a24341f84125824a019c127813d03ee1b0411497932e2e32a4037820d1a02212c0fd8aa70bfe2ab20fdc8bf03f61a147758fa9023a0d6a1c9c125049e019c0fb86c104521044b8b806f09f60d862a981bb8bfe06ea127c02903ee1b04172841114ee0d840fb86c104521044b8b84a7095606b40338125041a13449e48471049e55c462a861f08d208c427f8cc31645093e1c98cc3049d11c601484d12792019c0fb86c104521044b8b8ca9094e251425581ad024a083473980272ae2315430f8af50d96394a208c0672f250fc690f805108e1019e0fb806707e2008c50e406783ee1b0401482e500ce29dc2eb8361a70a07c617c860080cf08a40fb867b2642049465c82d5027a083403784a300ce0b140fd8fbc824b))) (q (ReplayFast.packedGroup 6 0x9403389c7048614d43c5802305b9045601482e500ae009403389c7029e045419695a7287e00f44c48dc52ea504568e7856d134d019e0ac8029004a0cb408a803d00ce47ac097805f03260f8c6f989330e05019e0ac81150052015c121806705ca08d40118b30822b056401482e5004a0cb40d18e3900ae0c8c1ab82d50046591402883210cfe0ac2033c15905fe056408a803d00ae00a401282e5031e25040dd8681022a015c01482e5004a056419681bb1962019a0ddd3211c8e47aa0c7c32d0e0637cc0c94115822a0bfc0ac4115805200941968e3902b2015c172811500ce2c3425b818f003649020c7c02905ca015c012832d1c7204540ac8067161a12dc16a912f2c89019e2db80670ba904560ac8115005a006c9908236822b00a4012832d05ca056402b832306ae38e416a81a3031e17d41e68115019d063e36085c313aa133a0acc057005200943c589ed02520b540c781590486008c6b24159805200941b1832d0f1604a409989ed05ca0c8c193817b037605641728a1113ea08ac1a941bba1d20c141f6418f80520b94012832d00ae27b43c581330252068c0dd8243048a06f40f88a1105ba37bc94d82ef0cfe063a0f8c0c1049e16142d78700837b008c0128057005206ec71b82451bf506ee0148025065a10120d3d189231e5d4a02bc029004a015cb6a89c712f208946e1405780ae5e4a0c7c2b107c5051e3c58133028e37cc38196631106088a0a3c32d05ca1d3476688832d19015e02b802905ca009419681a3031e20b41199385046a1d34b3180bf019a051c38488eb135a3c4c25986c6831f00a401280570f1627b409485d702ef08944d680bf0491015e01482e5004a0cb4193805702f63cb20acc7f72d29015e02b9792824b01ec063411580f6591202bc029004a0cb4172878b1c7208cc11a8057004603ee4d6838880af00a41728025065a38e43c5805700ce1e2c11a8233024a2362033c5d31bdd015e990979280ab08dc0168d1e804b009405e80550052188402b80550052009407d81770052019c02b802504860154172853503e103ee17285b7160612745ca82350bb5015e02a80290c42069c07d805700aa056401240fb80520094681805480cf0154012818f00aa009407d81bb00524a44033921905ca0be4191833d16b206b4b548114837700a41728b03094a475c920418f8cd657ba0bbc1a702b103ee01280bd00520154948802501f6019c6638159879e06f207dc02900aa009417293db0b8614d402b81351e6202ccb61915f0b11019e01289b700a9009602a8029004a019c10c9385105a598c05f80c914ee1c242bb81ab2f260b9476e898302a6472c9a540678052019c012805505ca03ec0ac8a770492089470d96bf0fca0c54943818e82b35e4c07dc029004a03ec53b8117a91a092207dc067004a015407d8e1b0fad03ee9ca8029061a16d43f286c1095a12bc25882b7062a53641788e0a80cf009402a802905ca4f6c25282250b5e148a012c06705fe019c08b8e1b171603ec014802500aa0b940ac8abd0b92006c027805d2d0207dc3f383e682b3045c033802900aa0b9417d832702a604dc02e85dc822f33f401480fb004a01542bf8a771cb6019c17d81172d863734465411780520b9417d832300aa12949ed84c9022e0e0401685c8822f1f9c35240fb910e009603382ff00aa4a44bc980fb022e015415085990049045e708805481f7019c07d9792804b251465c806f1812180c01240fb80aa0edc0ac406780ae00a402a82e5022e03ec3108067117e2c340d381bb04fa07dc19e806f270214144a2817683ef4694272832a837700a402a8b591cb629dc1a3886d0cca3a5423f41a78052331c02a406780aa00a4310806701f5062e757818b066503ee02b802900aa4a4407d8cc7031f00a401383610a0905de0dd8370822f5e4c08b802900aa05dc11d8df1132105de08b802900aa019e01182e51dba019c4c14117af2603ee014805525220b942eb80670bba16f41d78c8280cf4d2c0a981ab06b20caa02bd2e900ab015c17f802900ce29dc02b80fb1c36015412480bd8cd622748be405580ae00a403382e500aa44fc1ac818e80ab069c02b80fb00ce02f424485990c362af402e8054817b00a4172805701f6386c05e81a700ce045c0bb8a192e2e0d6436082fb018a3b320bbc057171617040148a7705ca2af420d804f0af6197caed82d301f20f7a08bc05700520b9408b83130c01045e17d805681f700a40338a7700ae0b94096813501f60bec1d18ef7064a42cc1ac8df3022e05dc9ee8d390c6105de01482e5026a0e8c17d8a771d9a092430d84a7098e00b4a848e95231210e208bc02905ca0e8c9038037044a120cb8b877881f7015c09a812d0052019c17280fb099a045c9ee913f1ef20d640bb82431e6243b40598d4f0b09045e02b802905ca019c07d84cd1a6604b453b81770492088c2638b1b03ee07ec19e811683f70b9417d832483ef0b9448795db280105de01482e500ae04b417d9698822f2514654806f2ae2315430f84690d96083431a837115ea35146278231033a3daa07dc135025a2da4601406780ae0bfc03340c789160f92033c02900ae019c063811704520b940fb811902ee03ec037829a81f704f4ac282d500de3abc07d8c8904620b247fe417782ee045c063805700ce00a46e9891f03f6) (q (ReplayFast.packedGroup 6 0x1bc5688ff482b34bb492583a50d1504ee5b18adf14ae30145f58bdb027608c40aac0951ca903ee60b8b511a9633d40a3819d1e3500be00b801f005e03ea09ac6631cd25e8c11090c30bed03ee0998119004a0d7419780fb12ea20e4118900081f701bc5b88f75065e0d7460e82d52d5e215ca20834d1a124202017c02f003f005c012801f287e03ec09a4147846235d209ad3b1025e4f9c4f8805580aa14e2097c97527ce22fc1ae82d509020b841188ff681f701bc07d8f75022b090442b835d022e045437286eb1b4e08c46034115917e169484088230f4204947748114824b568c27c411792fe184c40d8d07236a0e4437286eb17b904563e38ae881f701bc7ba8c1c805b5c6c998826d019a4fba00fc301065e005c75a801e8053025457a401f804a0d74a20801f073e25d4a1f93870052283c0c08ae30d964dda014c2d505c236cc8608c4f18ee3114b1f8c26803f0094a1f806f0d92283c60e860d1ce2182c69a8b09195658fc6b94017802e00a400f802d2f2603ec117802513e201564ba93e727624e1c02a40fb804a215c1ae8659117e2dc408c8c8515c20bec83390011d4a02f4063823106a1031e37887a711e60c5c4e08962817b1bbc5e485cf084a2d7c2154079826e386c027805784960cbc1ae8c852db24002016c029002e4bb4a4680fb004201742b98f2a803f04d424187150999005e014802506020d740168017003e015c0c1401f80520c040168017004a5e4c00f938727624f9c4ba822f13e2015616283b4803f00940148301005a005cbc9805500f2027c8c49499058e007c5aa83de80f300a4180802d004a0d7400b9793190a27c457f8ae100f200941808029005a005cbc98c8513e232bc18b89a105b24c6c323884722661a7a02ac35d071e4f2402a8ae113e22bfc030807993421aca030ccaf17925c042d34055859625fa00bc029060200b4012805515fe4bb4609806f2b2a25d40ef80172b460b143d0902705c50156012835d00aa015e037897513e20b5434182e11e6e415a02ac189060100b675a832e8053015c0148055005a0464012835d2f26018405e812f190a04f4b594057805a04cc014805500ae01bc5694057826604d402b402980aa00b408c8025005e00a4030c58306ba01bcaca8975026236fc11e405580aa00b4012944100c25e4c03c812f017a01bc5d281171a0902f638a80c680f3009409b8493009e01746cc4061804a00b4099813500c201e436387150a9d01e6012837f06bd0186099832f026a2dc408c848d00af1c5436384a906fe145202ac02d004a00bc01488bb06d500be09a89ad09c2176a016c1ad004a0c04197802d00aa00bc02b84d1030602f438a85c500f20abc030949907bd00be02a802d004a0d740d6802f264232443ef8029291a290403782950496094c4ba825103be099c6d681fc80ab00b4180832f035a009402a979300ae13440c180c70e2a01e438a8623058e018202bc35d2792015cabe938712ea329202bc60b033501565a58056805f0c040d28b4b005100b61808025288200bc016979300aa121445f811500de2e946688117aad211042984115804a0cbc05e85c51e464c1424982050b4627bcba0862c817b1b1cb4f862e80ab00bc0169793004a0d74180832f2882132c26886c100aa057c7bb82071ba201bc6548d5b00fe2b8c1cf89750d9608c4774966d1fd9019e1629030805f00b4bc98067005e02f4063c6c7096e220c9888c56817b019c2e386232d6e5582017c301065e132c26886c1005d019e39a96c12ac100be02a815f1eee081c01789ef054e558202bc029291a09ca016c9f10059015610288c303d63dda017c15f1eee445c1038667019d00b6990836b005316e43ef402580ae02f40128029005e015c2bf814f138e0cb453b82e5034625e4b6a939527be3b34112878b095a5c5c0168491034e25f2016c029004a0cb402b802f0c2a271c4bc96d505ca053c766802d272a0894b8b84ad1e725234592894500de187c65488bf02a900be02b80bd0052015c53b82e5004a0cb40d1802f0af601549c283230046033c3f3807b2069015601482e500ae00bc2bd95db14ee009419681a300aa4f7c033807b092e0f7a033c02900aa015c53b8249006a00b4017857b05ca009419681a327be1e2c03381332bb604942e040558052009419682e500ae00bc3c5857b2bb60c9c0bd83e3004a00a43c582e5065a0c9c0bd8057005e019c099857b070217042449034805f019c02b8029004a0b940178b59161a015406384b7043e09f444685f0818f009402b8067005e015401482e5065a29dc0d181330c621344380929700be08dc01680cf00f6134402f8237005a065c88b89ab0d4901560148a77042a006c02a402f8052015c53b82e5004a0cb40d1878b028e0c9c0bc817b260a18c494b95db07c600a41728057004a0cb40d18a7700ce1e2c0a3832702f205ec9828631252e576c3808665025204cc1c08def0b8200bc06340678052015c0338025065a29dc9c28e39046a2c12033c0570052009453b8067022e00a43c58129026627b419682e5064e05ec0ac8dbd27c604544d6822b0711056601482e50fbe26b408ad6c30fee095a033c02900ae29dc08b8029004a0cb4172878b00ae0c9c0bc930480af009402b80670052271c0a78243065a04540ac89cd046d056601482e500ae) (ReplayFast.packedGroup 6 0x445c17c8191283a012c715424fa58a4e4412742a196fa01d214ac5511fdd09f612985d727d61a72138c27d0bae023c1388a1d0a590a263768b1684fb53dc36085b92b7614b2138c52718561564129808f0d3a4fac2ea837d00be27ea12ec08f13e1096e1ff8c8684a7023c22c82530b724bb493a93ef06fa017c50e89fa84af1b1c10f81131389094ea8f89cf2b110946128826304b64032128ce2304b2383a127c2f90651091650c94f7081656ec232870682bb05742ea85bb0b72547c1f0415da4ea54620adc15d02b602dc93b42298452160468c42438d7604ac35842419b4238046c9423d8d9a557211dc26714ad08de20e90cd078908be2228415215108ae3a287b509b6114c4679458845316044ec42258b262a0a111c2c50511085605b92be840b406c229902280cf5b0c0468969144224b40fe834300cd07f62138a0a80f307f402d823300f2260a0fec2e5060208cc11a80790eb507ee1628f2883ef35d44c58b9b180901e636085bb006f257c03c80368373121c2d18af1282606e42c641f18a8a14ec2a38ced1a6e26d465641df8c8e16e49be41bd93de1a720cdc19b2f25062e1a1854d031606743fd41bb85da5bc20dcc0bb07fa11f49c441a78dca5b5a0d2c3e90c5d068e52e8b148337053c1e790b529f212b4b7494951e95063e2008036831706748bb4189a96234a4a5b41838f5248520c0c6472a99055636d9796829b0fa4132862e8017009c012835d02b2182c4bf800b2d863b020a2c4f312ee0534067413b894e0bac2b2412f812a4f32095c2652ca1049e1648bd2824b12a409341178db2411a08ac0e3231503ee1bb8908818f182c3068d72817b606c1de409f892a01ec9f4407f89265fd203cc1531d9901c6323971080c312943cd401d8fba007202bcf270bad00a6332971a803f12c4b2086c6803b12fc4114017affa01ba005c00b02b2009400b860b0c0a228c1a88bd91d6a20ba00bc017003a1b3c372806f0d92007c426860b214625fc37c8647183e00a418b401f802e1b94364801d0de2213430587a7214625fc89a85491f3e568c18b401d80de307432186051ad61914653401780de23cc305860d1ad635ca005c017003e002c00e93b1004a04ba010c4ff2279002e00f801700161b140128ac912ea0d749c3832f1b6e400411889e4803f2a54005401d804a005c00582e90d8a2d446608095003a35d40a3801f19fe0e441ae89751d0e4f24802401f804a2b240ad815516e217ec9e4932301f5007600b802500160b9c3618b51198202545e3835d12ea50fc2ed824b1afe4f2411f8e90802f002c00b801d00421b14361801f004a015c2f686e500de009442b86c90d86045c7548647271a0884315405790ae167c3058b3514de301a02ac6632a81008636286c3003e00840128857190a5e5418b802913e22bfa014c6e50d92599c8f98ee71341008601288f2803f01bc64e8e750042307200ec01d00161b14179401d802e002c17482e70d860094037801d0276315c00f8079004339a41108fea803f002c173806f004a005c00e813b19d6002c17386c300de009400b801d0276315c197835d05d2056c1258c852ed23c047a7901720d2007c833802900aa015c7528021084606e425e8af880af2fc48c48e2080430084197835d190a36e409d805700ee04ac3594055995e2f2432184bb2baa216c2f388ee80530cbc012801d002e32141ae800b05ce0ba4361806f0276315c00f8db91e025da40ad86c512e2027c1c680571d4a06b48af80ef1cca02e424b80f115464d5c57d938b10b1007e4cc805300ad007600582f5065e213c038401780160ba4173806f129e0512005c025002e007404f801f00164ec49f3835d12ea00a403089f100a901860128017003a027c005801f27624f9c1ae8975005200cca1f85d70d8216b42dc9595298629fc0c58061058a2f2c5e3966d2f31018603f897500c214ac2a4912322ba217c36687911a4101864ba93e706aa1b349bb402985aa0b8450b8db321823a840148c268017007c00b8031004a01bc0ac800b19d6307408a400b803e0564012979300162bfc2cf8b770932124c47c400b804a007c0928017025205648f8801d013e0d746428ae110ae1b24030800b1dde3c1c05e80c680c3009400f801702b25e4c00e809f06ba321457089f100c22684b334061995e2f2403084bb2636575442386470f4e1a7c15d864306d2204a0acd2ed00dd049600f8125002d04ae09e8493193d049600e8031004a01bc97691f102b204ec197824b00ae457c077849701e20c2c801402f865e0c0200fc017006204b4255830102560cba00bc025002e007c0178125287e2dc41ae897503024ec4097c12f2c324e1c45f8975276245742a4930700ab4f9c9d8805483032d446608147012a3a1a092c02f003e005ca1f85ed00de009408c943f024a1b947ba8c1d10ae420430689a8824b167c75e86eb195e215c36481811046045c3d0812483031b24890883f0fba208c37586b709822f920acc02500de0514675813b865e0d7460e82d5027605645b5866d12aa12620acc81d2e8d04ee1ae88570b3e2a3c08b8ca0805f007c5b88017004a04cc0ad802f02b206040aa813b06ba0cbc4ba8ea51e9e5ddc04a8a3b1aee2b320aacb51198233d40a381548303060400b8f7500dd060600b801f005e129c099832f05aa))))) (q (q (q (ReplayFast.packedGroup 6 0x39c74780ef1f5a515477980d1016e025c055827b8366144c122c0af1efd08de0778fad01ce3a3c076901f083a01144d287d322e21ebcb9580b5153e3cfc25c94811de505be7bf8157af124072055c0d1016e515404b8ded05d901de0759644806f03b480f9023006e16448104037a04600dc80d80ab1d1e01dc7d680ef01ea0a6a03bc08100d203b480f844901a2073403b811522e605bc70680f10d2e402a03bc15701da407c22482371c1a03c48058293200e01dc3e987d122e21f0c122901d06f2105cb938ddb07e6136c13acf7f0a2606bc79f42458172189414182751fc108de0e681570c8e03b480f844901a202ec6d48dab02de1f4c40084730826105c20f8421083a407480c837d27de4efc289829d0aba156c36c8ea882df00e438f82f282af01a4076901f089203448128157201603d40788fad1c1a05bc80e8379082e11cc56787d30fa20a2c3e1824482df40940ab900b01e2383407a8fad00d203b480f80b704f608dc84987d30f9e1c7c14587fd23fa196c151816102d205bc2698286846f055c80580f51f5a07340788e0d01da407c22480d10176193c328823720320a2c3e9880108e61574209851327dd0a2e05b91710e3e26e47c091fd09a63cfc0b0816f050d09ee70680391f5a0204076901f002a1c6c1794157810201a4076901f0892034414c8ab10f9e203c0ab91e303ae405c1458f7e815703ac80580e72c7900de811803705de40740558e8f01ce03ac80582990526409480391271c4102ae81180ed203e112405587290e5a1c7c3ec8077201603d407882fa8157408c01b82ef203a0e0c05980ab1c1a03c4077900b1f5a0a641499025200e4efc312841321fa0a0ca2a8fe11de65e9410d827a81570af480580f505de407405580ed203e11240688fad05ea1c6c39087230ffa1dc43ec847308ee104c86185130ab6157426986512ed2409495690210a525c8c17ec1b31efd0bd617a8fac85df03b480f844905ce1f4c3e8871f0f860bbc80580eb01ea03c474782fb9f5a383417ac03905e7362c81042ef81da407c14b901705de406413182f187ae3832177d4750a26145c5558f7e85cf03b480f80d108e6105c74780eb13f2402a01bc0ed203e408c22480371d1e039c07580e9201627e47068fad01da407c06880f902b7018c3e987cf0e3e0054001807480ef03b44fc901e806f03b480f90230892034404080371e7e01940eb880f0e721f3c40384730826105c80e90c30a26156c26b9020806f02ec05c80b3006e3eb40778a151c1a098c8054037810203b480f9023089207bc01b84d300ee00540318e0d01da01ec2d4815b004e274a03bc0ed203e034438d87cf08e6107480c902107ae383401c8a06806f408c0e6808101da407c22480d1006e203caf887cf0a2611cc209841705cd00de0f780ed0166018c70680f100f60f5c03b90210b52222c4d181711fea57ec1e384e71de6087c01b916c85db3bcc174c2d920390b9e861901c85c706dc8ad92fc851f402c05c828304f20a3c7f042d9836631d47bf42d384f2401a167d4b91efd0b2e14182791fc2449c80342c78b26408a15bc91f1efd0a9e7bf80fd297103e60ba902081db03e407980ed1d1e0a6e710900b017209e4147d103200d0a2e4dd8f3e850f031477942819efe4b1479f427f9f5a38340b4816f243a3bca06ec7cf0ed603742cb820305a24ffa121c33f2326358a0a8c2430516257457f8b25050e191c13f86af02a22bac1a482810312141c34f82bb06d21e843c8838715a90a2e143864704fe1abc57f8b250c9a192c18893790a0d0a1e575827f0d5e090c0a894b10503219c3d3827f0d5e090c1c2815084ff2bfc1408e1f04fe53c41884281850218244ae428192e645f4188827f848605445758ad5058a49f2121c0270535077e60682a7168e09fc3cf90a30f421e040ef8f2f196a090c635834304620b1432280951ace37f414586a704ca099c37c85611af109fe7998c6a83bf090c1168c6b06861bac79982310f421e7c6b3879121464dcc679902704fe18e498183351af2067435a8d3d03be1be2121cc6b06862d1c15b8f33058a1e843cf87810f22428c91f8d7904862fd465a82c71aae0a3c3218d670b720a0414382652e360c3c3238d3d282a067496f428198d62d1c15b82c51e661e843cf90a30f220d0c3c0923f1af2090c1638d57051e190c6b386ef17ea32d43ee809105022a649818335071e0ec40da86bd09850a3e3c08bf5196a20443759027051e33cc0488a99071e0ec42e88d66858f31ac5a382c51e661e843c08bf5196a48fc6bc879f21460d0c2a082c70df62a6c69e8d1d055e359a163c54d033a209a15bcc6b058a3ccc3d08781247e35e43cf90a306861bcc4ff8d7b05aa424431f8265051e0244bc985b92e3649343239237282a52c493c91db13062eea158c0251e6d049e37286cb024d0abe2dc8403095a2c4a038c54d232201c466542a7804a35fa13ec343044509c60268487118d09762939740849f021493542458cae0fd20dec2f902b1032e16282c918c5012e047825329ee012c20784090176032c0de404b84a61a94a7b825d048a023c13894710a5209f402593d50b6e017c4de91452d72102c232866e809709f4138824f22ae53dc15392c5123e012a153d2752d56102a025c5d326da4e44a7b82452d56102ca4296bb0cc2) (q (ReplayFast.packedGroup 6 0x23681080071f5a059c86b8f3e8037001c7d681610002082400d8161241a001c7d681dd1e7e006c7068165231e3bca00dc08d003605b4706401b803640640b080010499027e156846523d902360038fad02c201ee000920280ef480c0b6405381b2238c04b401b80360584003929d1f59006e747900b00ee1ebc00d900b1d1e014c04682d280ef10743e287d3050644b413c8fe1204a401c10d9127056609bc80e860f1409014e706841d008a001c7d68e21013e3bcc02d805300ee406c0b68ecf017a139c10f8c0109dd01de7798161016a12e409b40539de604140b6401b9d1e014c00d8051009e3f8477985cd1fea107402280071f5a01ac03b87af073a12ec8104077883a03640038fad02c21ca43e9924508e606d42c787bd1efd014e0b0805280d7112c2249025133a408a003c161000203e470680071e7e058c8df8ef280a700048af4043883a39b2003c0071de605c4810400781f23834000807c8007105c2394001816e001c03580011d1e039c02180011d1e039c70680eb2016000c811806b1f5a03b480f80d100ee014c803407780c607342ca8449010a0a4c91e81150ee20b441014053800e02e4029404382c20b9413f40018006408c0358fad039a03b480f85950892034404080bb08e61f443e787d50e4e1dc403b898703fe025c0b08001008600e400a8fe11c1a47dc15f900a80ef01dc779806b1f5a01ec05b81b3048902ee076901f083a02ec80c407781da407c001902300d63eb42ca844901a201040db8077203202ecafb8096817701ec076901f0176104c20b93ef203901ae00380bb016e02e448580f51d1e01ac805409f82e6408203dc003000e1b142968215000d01de20e95f72489000e0018e0d01ce3a3c078828e806f105c1be901c800700dc7d680ed203e02dc039809f00063cfc0e490210b2e01ec39087230ee21f6490480c3203a01dc062c1b70189030e076901f088a0b9a055ce3f1efd000e0038003016e043c172815e813f00dc00180070d8602dc0b080c302d101ae14182791fc2401c10e826c806f02dc05c80bb12163a3c0598929051d000e00380ed203e134c01b9019000601ac70697eb0e361c8c3da87450f521f64915901b09d2408479f809f2272405c7bf97ed02263bcc0558fad01d33314289852728ea4072055c597045e52e480e406b800600dc80c84d3000e03b480f80d1016e039c077806b1d1e3eb480d84e920423cfc2cb81c905c63bcc055872922d244e495f8f7e815703b480f9245036651ec7bf4003800603bc7d6806b203613a4810816b1e7d01ae01b901901ce3a3c02280ed203e1074269922b0f6e1f0c39380aa8007058401b9019000e03b480f8e0d017a406c223806b021e49fc810831d2632405c0018e8e80d7383405e806b000d02f6274816c806f134c076901f006e111c222901b203a13a479f83d71c1a05b405d80b9016602f47d689292c8902f6706807b0e361d144219139054d01ee70691fd00ed00de01b902080a7089c1364037806e001c03d8e0d00a605d40b681731f5a0c743bb8ef280f7001c362807b07ae13c203dc0070d8a0c7408784e900f6589a029c037000e38340298f3f063a00948a3405381da407c0298fad0b2e0cf426980d11b5236ac0e4809f0e9e45a43ec87ef0ede4ffc239850b040618f42a19362813f014c7d684d3000e24f489c8303268e3dfa029c4d3000e02ec05b80b912163a3c8fe871b0e8a014c79f913913023dfa029c007063a043c93f82071bb100de26980070d861b1405d80b90166405c0018e8f006e3eb407789291c1a402c14b902100a607440ea8f7f1e7e13a480d809f23fa1c6c3da9727203a095c710409f82e64ae477940539c1a018c040800701a2203c38d8e2123fa05cc17b8ef2806f405c01b8e0d00a6408401b8e0d01e2402c1b382970396000c747808109a6001c076901f016e02cc2cb809f02c205c40b58ef31e7e13a490e901b12be01a41b980bc813f02043858947013e21f201bc1cb00063a3c04084d301da407c0688063007240842cb817501ba362c38d87210e8a203c3b8834522a24234140400381da407c06880e701d603a4706900b1f5a0d9c0e5902101ba000c01b40dd8b2e05d48c18d8a806f05d403181cb14460372003c007006e01de03b8e8e806f02cc05d80370172055c7d689292016001cb1d4201888a40720abc0071c1a00e4810803701da407c2cb8d8b02ea1c7439087230e4e1dc43ec91511efe080480c82370826105c0ab423781da407c06880b728aa025c2398ef3088a0ba2100c0071c1a408401c8d8b0e461f6438e872701da407c2cb8037016e1074922822f28aa0bb2062c2d91de5001e810803701da407c06880b701ce03bc7478fad0b2e001c80c841d018a06dc0d98ef31efe0b640578183a03a144c222818328e903160738e8f01da407c0039019083a40840778fad0b2e03c480580d1248a1cb43ec869708f1001e00380b187ae406a003c0e71d1e02040778fad01e2402c810803701da407c06880b3046e406402980070826105c80e837d18565d84bc3825d0a263dfc0d981c70162068407e87c88163111c03485970eba1d643a987d901621dac48e82c30401001e076901f088e03bc7d680e71d1e408401b80b7134a1f4c3e891710f861c9ca2a8ef30156001c1de84d309b23cfc0bd80c48157) (ReplayFast.packedGroup 6 0x401c0d9827900223dfc805902503c60ab44244005a0420014027805b1195001679f80030036001426984d709b2408c80d845d07b204f40ca80252c91001679f901d01de001c00183d920365c9c3dd90ef22723dfc00a901900363c0c0c28fad039204fc00280af01eb104c20c92c71d1d02beb9387bb0fda1edc3d6801520320ddc00391d90732144c30580af0a1e079c16340ef9e7e006c00380c90e361d1489c8f7f1e064ae40ca40c99c1a001c07a40158006006c003805d07b60f548108e0d2036005479f84d90192407405b80e7a41e3a3a064ce0d2036408479f84d90192039a00ac00300ba006c00a843101cf0df412983b8802b4b1480e801b000603bc7d683d520360f6c7069021000e3dfc9078e8f016e06cc26982888007407c00190210b2e3eb400a80e7204503be02e90d280070054811800301cf0784000820e8007039c80c9021203e001c0008fad00060f5c03e901b1e7e1364223862703920a4406e87cf123a27e43479487201503763da8745077a004c09f4003a03e3eb407180152046039c80c805d000e38340758e8f01ba47f407481950e4607ac3ec82d9203a111400140eb80024522074c0e3000e00e48fe871d0e421c9c3b8809726b64544209816e802b407c22490210b221524073901900ba006c00380151f5a434c79f84d701d603a470683d7030a13cc54140e989ae001c07440eb89ae075c00387450ffa4eb42ad8f7f0a263312074c0df089216443e787eb08ee18342874015a03e40842c8854901ce406402e801b000e005479f84d701d22a0c78184f31efe0f5c07793ac81d3408479f84d703de1644003819507ae406c11587eb0a1e1f3c306909281bb006c0038f0305fa28c200ac1cd203e038c22490210b22039c80c8007000201f4706806301d2424c239868f08264b4c7478081007247f406e871b01d60052074c1cd01c6001c3e987d502b61c7c3b891fd24d22de474782c11fc245e480540e7a042407c003800101ce408c2c8844901d23eb40818f3f00fa383407cd7eb0e461f6407c4103839a038c2248591000e135c08782a30ab6144c0898f7f275a1d3c3ec81028227001c083808d228211cc0f287d314f2405c8b4834f0285043e07188030faa040e046847281d3407c0739023089240842c88007000203a479f84d70206075c7bf8cc503b6144c105855b030a2004706871f2fd5040e07390232042407c0748f3f09ae16441c7801b000e4eb43a790ef0fde1c8428797eb1c1a061454195fb0add03a600081792565039e0818fad239200041c781031f5a043c79f81e1203e001c70697eb04161c6c3a287a901d23dfc89c84d3004a039a087cecf00fa4e92081d01f2042165c071808d02063dfc08381e72972060c8a041038002001c081901f2042165c086d15101d9040e80f808d02063834810859701c61dcc3ec847308f2112c222868f204a407434b900b05ae1982081c38f00e60f9a07cc08d215103d68fe8e8f01e359148bc88ca811b0004209808c81df3834003800121de1c848fe80eda2923a3a075c29105860b6c80540e78b06144c0038e0d2fd61c6c3d49475203a118cb2496650b1503462c9935f1b150326003843708623a3c05b901c81874b4c74740bb8b2e16447d6902308ce436a00dc1332042006c80f8007000202ec06183ab0192165c2c88fad103e408a064ca970c162a72061d021203e001c80c83e713260f74861901d082a29a42cb85911f5a408c0f0976c817749744da80250185023620e8047981e3a3a00dc133011a02ec80e92991326408480c801b000e011c06480d11d1e106453484fd14d5034600d8001181d03265338a80808f40840618007000249d444392190936011c22e845b2046135480d40c3800e160c54890228177006c22c808d13265a6c264408d8036001c00084c707aa408480d83db075602342c389cf08b2126c05d80bd0192030c811947d179e078c1428fad09da0892061c00703c207ac2bc8195150a182c54640bd8d1e183c011901b0002033c4f78291204a178c22a97f08177008c00084d309b2135479f902303d65b144f78884811b0f6c706801b00020f5480d9021098e017425c901d011a02ec811845d0936221c05e84d30b063d5cb6240bd800e02dc4638e8e81770de400384d51bee02dc7d68c5d1d1d023600d800107aa406c80e837907b6408425c800700de023424d845d08be408c81284d5265a5fcc286408d811a1a6cb22408d8bee178c03781de8037023480d83a708b6049400090190992264c36084a507b20f4c70694f10be6008c00d90f5241602ea00dc4a50d8a1b0479f80bd00363eb205ec00121ba043405dd0230e0a04c43058228811b408420984b9000e02347d683a7203213244c98375094a37dc811847b0b0a07140f381eb1efe3cfc08184d9027e1d1c3a787ad0fde0e54305850c811b0e9c04640b989b202de8ee91fc811b408400390190992264c25290dd198a3b3c8118f7f1e7e135c7a291ee80ef375479f4047950e08e4546401b88f6408420984b9007e362c38d871d0e8a1eb405a83972036004c1bb95db108640742f984d72a22189481197d50b05001e0008161000e3eb400d80771c19006e00d901f000e3eb404685a1204640840b083db20320f6480d91ef0f6e1eb48e492291de6011c7f0408d800e3eb404691c91de5))) (q (ReplayFast.packedGroup 6 0x10c428e971b230901ae26a845300d245ccaf891710a2647bc2c3901880bb0204229806900063bcc0038001039a03540db923b03fe0a443b789e722d2078c79f84db2d41016e0018ef30b1e06d481080031de60404229800709aa1ffc2898587203247bcae59234808f135481040458826105c061403f8046000423b89f90d22402c10b90248037000c779800703d607840f38f3f1f5a3dfc0d88e4480235fac8e0822e801f3834bf5871d229a528a001c0010006006c80c80111e7e0414007901f011a00fca408046807f4a6476785aa801f003c80d803f07b2032201fc0010006121c6078e8f0e421dc40088f3f0b1e001c01f8fad22a24b147bf403f83ba05e42d092f280234084001858f000e000400881071efe00fc022901f01921c6c39087450ee24eb481184870b42303c7d691511d1d011601f8e0d0022041c7bf800f2036006c80c800701ba5fac225871b204a1d1495784d3227100fe0088001025246fa008c03f1efe073c008805b1c1a3eb4007901b00364064001858f000e00041ec901f011a038c8a48e8f008a06cc928405b9f5a006c80c90210006163c003800100721c843b8810c8023006c80c80030002004481185a1203e02348e480479c1a01ac0764011807e3dfc810800700024eb487787210022471c7064011800e004201fd2b928f6408c81084d70272003c80d801b2032000c2c780071f5a16a41ec8e0d032a00fc01c80d10e421fb428584b900de04dc0d68e5700b6002a01cc03f1b15003e00d90210006163c003800f0972132408580391e7e1364bc187eb0f6a1d1411597272272408c167901c8073000c007801b0992042c4c99299097240641ba90210b1e001c0008ecf035e3eb47bf8df720462dbc0bd8e0d007e036c03a871d0e421eb43b880b522a2104c023400f800203b400780030072121c80f400fa042006c80c80070002303c747800f203a106402e8f3f2902383453891fd016e1c6c26984d50f523b3c8118ded1f5a07ac13d405d801e40742268001181e3a3c00d90190832408400384d924b247643dd851321de44e46998f7e801f00046078e8f0072407c1dd90210006163c003800f1e7e136402e82050b423eb403e97d11efd01f657b9150801f00e480f9021003640640018007290238348fe871b0f6a47bc81185a103d65c847d680c5001d0176810801b2032000c2c7800709b249643dd90ef100644e47bf81072972408c0eb80ef0ab500e6810801b2032000c2c78001088e023406c80dd08e638343e9807d22e25cac79f401ba042000c2c780070036406c01c901f241e3a3c02e901d01d638348fe80b70e42135426c877120463cfc2d081eb1f5a454415b40eb80720f6c80f405d8072407c1ed8e0d06fa10c44e7808f241e3a3c00d901b00ba408400391fd0e361c843a287710fda03ac25c83b925da23ac08281071e7e3dfc26c913881d74084001858f000e5e0c2858f3f09a613540828ecf204652e40754039803611b401c83e481d73dfc8a88fac807311b40018001237e06142d54011a3fa004200dc2f100360f5480f401b81d63a3c01c801b06f6000c2c7800723fa1c8c3ec806b0826105c80e808f08c2430ca8c80f911e21a3c081810f8d224092081c58f000227e480582ad05ae033a07cc0010892112c81190250ac615a475f83d280d7001c8fe87230fb21c843b880d30006163c2398449089611148119025203a52e404782cb1efe402c8a8806b1f59006e00d80f19d1e0f5c078401b820a3cfc0838f7f039e020c032802b2042000c2c7800700020f5c1ea8e0d203e034c8fe801b0e3606cc3a28fad275a44e481184d303c2119c95780cf204a0a4493340ef8a2606b2074d00b2c6a409206ec0030b1e001c07c40af87b63832039c413086a0804239404f81a6001c8fe80e90e42408c3b88ec2806b401c13c900a8037073c01c80d3000e00148fe8413082e1c6c391901d0ea61f64bc5851327de4dfc22190250d2211da00ac1c91c8a136406e876a801f3dfc02280030b1e001c002928514e247f4209901f203a1c8422c877122a23eb42d08ecf2f6a507c86184ea800b47f406991ae800700140018001001e10cc607400f8006001400a9019000201cc70683d900fa408480d8f3f09b246fc0c28fad001e3f842e6801b09121774005818c80373f842e683751d1e011422c80010936104c1cc87ab0f6a4cb41e090250bbe525c5c9400f80e63834000801b237e000c1ec901b204201f479f84d9009e001422c808f002a003c24d803510a2349430486031a2e53c47874035a87a17540cd9793293e235c57e400f800601cc70683d920364084000807d1e7e13648e48fad001e402c34d8035063e178c81184f31231003e00080731c1a01f479f91c91f5a3a3c06a800307b2408401a81c9203613640039023040a08ac2c9800f0ed60b04101403580e638348e48fad00060f6480d90210002006c03e8f3f09b2013c747800508b2005401a927528ba02f44d081df03ce17fc7bf81b3168100d6244808f2a3e00d40198f69161901ce747800723fa1c6c3da80732c8a232c16a805b000a005480c80030912057434d90251272406c51e9518800b0014008c0eb1d1d001601180010036001403e801507c6383480c901d06ee000c0038a7123fa034c20c871b286a1ea42e585cd1fc2016c869947f1f5a) (q (ReplayFast.packedGroup 6 0x17423683db203212ec04f8f3f02fe02ac81184d523de1edc3dd914d0fda514c2868f7f004e5a9a055c17f01ed027e80d837500063bcc25d81ef0082001c6d48dab09b2027c0559259015a2f5a055c4bb00821edc3dd87ad0fda0e5c285853f084a449204fd1fb21e247ba02ed01b2042000c7798007203e00dc06c81b51efe439c79f8097013e408c2c8805c813f149c231852521e5025e0018ef3000e163c02e805fa046149c992405d89b203fc22381d704562ea43e787eb1fae11da02dc3e9007e000c7799021000e03540e681b70b2600dc0ff83db0ede40648b891ef00f900fe70680d3000b408480e80031de6383401d8007000a407c2c8844911e2016c01f83e680b74074232810e807f4084002901f0b223834224800700063bcc01d80750e461f64239841327de144c7069021203e000c7798007007601d438d874523f63cfc02987230fb21644224803f07c9014e0018ef303ba078c0558fac800b152481080031de6383401d8007000211640298005093601d438d87210f6a1d143e087ed23f63cfc02d89cf07aa406c10284d5017a0f0c0e281e90bc61cbc80b86250539016e22c8001093640840018ef3000e40640ae84bb23de406ca8c90c30a3a016c7d681970b2629ca02dc60f0d1e023c003800123da0a44334902508ae19742ef976909a62684286400580063bcc01d80070002104c2198e8f000a06dc0da8fad298a3dfa029c4871c1a014cb2288cb07aa05f480d8e8f00ba016c7bf40538b1e40840018ef30076001c80c84d1097601d438d87210f6a1fb48f78511203654642499275009f18344cd4043a3ba01d2009c037015e00dc0018ef30082001c00291fd08261c6c38e87b5229a010c00992471efd004e805802300063bcc003804f00a6409402f83d520364cb41b98013264e243202fd0252e36273c80e805f00ef0f5480d405f86f24cb2029c0012561013e805805f00063bcc003947f2b36086c2e9812100063bcc07e80ff13323cfc31481e30141010e02f80031de601040038279200e51fc10d85d302422e7c13980fd133218a201bc0372c8a00dc7068043012e017c0018ef300ee04047bf808b01fe3cfc00480fd009e407c06c8041000e000400291fd0826105c38f901d06fa266412e821b2046401c22480ed1f5a027c5459025202e07641274037809e407c00080370d221a5c0744037a03e010c04b805f00ee000c77980ff1e7e0f5c80d8447204246347d6804101de00dc0294097809e02440008fe117260a0cb1b900a80ef000c7798041000e01dc70691b323f901de02183d7203e010c81080dd00063bcc02080072036025c209807702461cec3a187530fde040c81184d50b22142a081c37d00063bcc12e97872b763dfc28991df27da3eb40e882b5202d01de80f80d9009e0374021837d2036111c04b807702061a4434b902520160ab4a434103a03e406c22380d900063bcc02080072d2501de2099021000e00042c785970b2213dc7d690231172078412e829104223dfc0bf8076812f407c80d84472042037406c80031de601040038001012e014c394872d22e21cfc3ec812308e626942c884f71f5a408c1e188b90d2e178c156900a81bb407c06c80031de60104003901d082e025c394873f0246010c00380031de6010480f9021203a105c0028e0d01b2025c39687d9088a11cc27b92cf0161010e80f9019000e000c7799021248a1ca439f80d9097648d40098042809f407c06c80031de601040039021009e406425d924500861ca4009855e809f1a3c80f80031de60104027901d082e1114029404f81ba4084347901f00063bcc0208007009e408c2c8844911e20bc2027c0dd2042407c0818fad0b2e013c178410381ba0dec17880f9811e000c7798041000e47f400284132186097428980351efd0376810868f203e03640018ef300820244003901b088e014c2098417203a023c1be80ef1f5a037412e8c2b2f0e56ec7bf84cb0a2603e47068035054103e61be82b50096461206ed01f2036111c810868f000e0004811859111e211dc70687cf0456037479f40ef888e000c779804100a6105c80e841301b2001c2cb891d0faa1dc40ff9151039a3dfc12e902281db000c77981b70b2a013a075c08100063bcc003800101fe075c3dc96a105221d1c5e7872728aa3eb201ac0031de606d4080871b0ea6068400081d303a2408c80b84631292244401a40dd82fe0932068cf3f01a21cfc0018ef301fe06dc00383db203248d481040d180063bcc39494550832034206bc00700e9030e0018ef3036204040039021018648d470680d187b64062062c00113ce11640018ef30eae067c062900b12760aac75d40c580063bcc08081c70eae0684289800113ce0314812800701c207fc810858f0b0e40640018ef302021164003808d246a164c39d90230f6a161487a84d32036115492c40c5800e0ab415c900b00d6405a061c0031de6071c721901f01b61cf480c85870a2638fa046c1c700063bcc0808f3f011a383406d8a470e7a1d5c80c81a1016b144c2c3408d80063cfc7798101000e0f6c80c92350e761d14bd0807d87b2406a035c0e123c1017622c858f000201747d681db179e0a4403581d725863cfa035d021010211640478003000201ac06980d71c1a402c050893b1222409480b86f513c240641be8587139e) (ReplayFast.packedGroup 6 0x1ebcb8e9020802b005480d8013006a03c200ac013006a3a3c004901f0b2a038c002901d00020de400d90192042135408d91710029006e002901d06f20024009901f0b2a038c227841508e61f4c01f9171023500563e9804c80274084002901d010e004c80c8009089e073400a80371c1a000c77984bb06ee001c1ec8df720350056004801b002a00e4706403f808e002201cc3d9007d005600d82910012005401c803f808e406a01cc0031de6000422d902123f6008c79f80cf000a40740f1973700a5006e052801b1c1a000c779801320320124004800700ea1c843f690210b264d2200dc005203a004c80c83770012000c779800707b2406c41d9020802b43bc39080a500063bcc00990190092035a009c013002a3dfc045801b03c602bc002901d0012113c0e680031de6001c00080630076036c03a871b0e421ed43d480a90ee20a440ff80cf08be116c812901b06f25c9cbc0854b0cae0fda00dc00900063bcc0038f3f0036383401d80db00ea1c6c11580768037001480e80d101cd00560048005203a000c77985171c7e02ba009c0031de606dc0734009800a4074004844d088a406c80f801307aa4062009d023000a40740048445203e1144812902100063bcc0098e0d0076362c38e87ad000212ec1bb8397082610641f58e8f1c7e02247bf81e717da0284803900b04ee54cc7f04013800a4074004844d203611141ec901e801300e48128013202e072c8109023000a407404380031de600040048e0d0076036c6c5805d0e420a743b88bed007e006c0f38e8f0b2e3dfc80f81b10e7a483c80c40098072409400990172042408c002901d00063bcc000805f0012010414b829d20162fb49b681e71fc23dfc08081b1002a0f6c80c85cd06ee39041cd87b30e8500560018ef3204600e481280010026405c02f800900820a745f681e71efe06c408081eb1e7e072c8108007203e165c6ee801501624062004d021000a40740018ef300ca00240348f3f203601ac80f83d7203212ec20a805a80d701a403e405fa04611ac81081ef00063bcc00380e301aa038480f8e8f20160224050869b03d645e40c883db04e23f842ee9019270617344ed84bb14e9010601c90250026405c0e58005203a021c000880f0ed600fc8ba8e8e807f072c0018ef3000e06dc01a806b2446402a01cc013202e072c8108005203a021c0018ef3054a00e480c803f1d1e010406a8035015e0176031805c807f004c80b82a503964084002901d010e000c779803f1c1a018c01d80db00bb452c6c5403f807240640099017054a40841eb901b00d200fc02cd20f203d00fe002901d010e00040718597007e5e7a026c07325a500e60099017054a072c8108005203a021c0018ef3000e12ec01b8e0d007201940048f3f009a3a3c02c805b800a40741bb80031de6012400383970f561ec43d4874107e6048c28981b1035e3dfa026c4191cfd00e6002901d010e4084009901703960a9401b8e0d0072038c06a80e1203e3a3c805804d0f561ed449c807c809b001480e837700063bcc25d804907360e5c2e6841302fa3f8201cc005203a021c0e582a5006e38341bb80031de612ec02491730f5e03d41cb403780c6036c8a58038802740848118005203a000c779800103da00dc22e8915200e004c80c804909760ddc0268e0d00c6036c01c871b0e3a1c7c3d487ad072e1064747808912024094127885d038e072413a404d80063bcc8108013203212ec8118005203a001c000804d204a438c4808e8f0116106473f81011efd01360018ef300264064024902303da000401b845d122a401c0f78005203a0a7c02688fb011602247bf898d1d1e21a420c872480b3104c963404da016401c14f8005203a185c80c869300fa24e42f095668027000c779902303da000401b845d122a483c74781b700262e4a01bd021000a40740018ef3000e000480f803501c6165c74780371c1a00ec0088d8b20321c8c01fc0590fb201cc04d4037a042407c0009023006a3a3c0448901204a038c01b901b000a40741bc8691265a45c43e9891c806f00040448901204a07b4002901d08ce033c48a82ab200e402c34a80fb07ae406201ac0031de606dc01b400f8046000434b869120163434812400580063bcc01a8e8f007e10d480c8433203e00147bf8101000202640018ef32042001c026800e807f00d474780010139001602f803f203e00d474783e92312383406f8004807f00d47478433293100d681080031de6001c02080351f5a03540db805b006e408c22c803f1efe149c2c3901909765c8479f80ff1dea39fc2c7841326761df201fc0351f5a016c81180031de606dc01b90210202071c04681eb007e1cfc72080c320321db42c38755012500fe3b780c4806b408404780031de6001c02e8e0d01a647f401f8f7f036a1cf401a8037016a406201fc05d1c1a001c810809f203647f439087ed0e3a1eb438d87b507d200fc81180031de6149c04b858721ba406426984bb06ea526c28685fd0735025e1f4805d007e408c2938e0d2042027c80d81e108c6034c80f81a92e4243cc04b8f3e813f0fa402e803f20460784706809f1efe149c0d5409f8706000c77981b501f1017602e83d900ba0f5c80c84612042000c779901f006e10740da8f7f21ce3cfc02f80d90892135c075405da03640840018ef3000e)))) (q (q (ReplayFast.packedGroup 6 0x114040808502b208b4b3b406b8f02019c04080852ced01a631995b880cf0114033860d12c1019e457802512da019c022806912a20564308822d129615040358639226e256a035c0450dca1b2404080852a6d01a6305804480cf0114005822d126e1b2404180870102021438693990dca1ba43738d8d1b3625b44a1895b080e097445b406581060214162823113d6246c9818719234d018e0418085124a4c0c4b0404592ce01945098081010a0114031877e80cb234c4b3861113ae4b9c3af8063a16e24ac4b38083010a4c0c0128a1e80c3023c0c7405f8c562194317405d992631ea02dcd1703ee34da02ccaa50a02345202bca5700ae183452a4057804a296402b8a4f0c2200d42a88a57004e28fcae18a4c80af295c02b8a5100de016452a83410cc6181452940598c1a295a02bca5700de17f43038a531ad62952015c6390055014e70a8078808f151c02340518b8638d2006c67700190076366801c809b1ba44f140498dca28ba023c645085d011631f9308808708d41b640418f2204aa01fc6a728290046008803d8e1a0534395403b87424f5201cc3b111b6263a009d25d002500dead194a70f4100d601b8bfd006a2fe201bc02717f900d65fe802500de0d742df803517ee0564673860d17f63b7c02540358c162ff2019cd87068631ca018c5b1190100be2dc9082805b2e7c016402b84ce09f2014c34317e5007e53580951475006eb5c93a8802f31dc6b081f916a1005636c8551093e13dc37286cd2a3601b40d38855199645740e580e30fd2112c152891709bd004e4da81b880230e3c43b400f804a5ff4c098066801300946c34007985a00240038b8317be0cfc37581511a36338a004cce30c7e33843228c7d0c72337c3218cdb000e2e0c36a82c517062f7c19f979906d2090c132879f00525c6c8518ce50c8e2d5a003c02719c500161a49414800700144db8003004601e2002c023000a16dc00182191306047a002c00329424e1405f80788007000c2ee85d7287e0ebc00480051196015c0a98176800b002400385d70b7a50fc2ee8003000a1624b3183191c4d0016002802502b250fc0ef85d70d824bb400182a9001e02fc0608a0b0d1a194c45a400f800e50fc2eb800925da17741d78025135a054c94088e48013000c00385d70b7a50fc125858911964bb42ee83af07420094004832f2d86455c4d682dd297659f2002c00719fa000c9768599287e0094004815102b256f46c28cc119fe18dc366800518ee25d49bb40058bba0ebc2eb859902b2009451089ad19824bb46c2943f03be16f43608153001e03341e5824909ea5d8423585750009003e00385dd287e175c1d78159004a28844d6815325024bb48dc400989265504bf091b8800f50fc00392ed02b20ac2003d2ed00060b54009800704c6097c70340079c5209847ff4003800617742eb83d7075e1b0ca1e8023135a5bcc0a48105005d000e01e800700065ff4007400380120e8400188ea8013001c0088008802700943414011a4ea00f4007c025138e0d7400b80668013000c0288f58800f000c028915f016626b42ea800300a2457c05983a111d5000e00185d307ae007a001c033005600c417c80070292000c2ea943d21be002416e819080130f640158b5c8007009401e89b705f206ec0038033006200ac030927500de3cdc34181df006600ac01882dd05aa0b84832835d12ea342c0014007807a0be44db805122be47dc0799275004a4b44350806f1e6e0b84827400584aa352a001c60319f500060008005203a004400a901907aa407c0228007002638340018ef30076004400a901907aa407c06f80750e461f64002901d088a40840048fad08e611d42c8902303c2003a00ac013002a1c74064401580063bcc81084bb00263834002901d06ee00ec1308fe100021eb41cb8413083254cc747401380220f5c8108013203e0044002901d00063bcc003901900920ddc20a84bb072e4c043d587b10a261ea43f6922d0c1e01bc288850d0b1e134c05d401387b2004600d8013203600247d68005203a000c7798007002a407c00890d71c1a00ec06f80428023005480f801b2036001480e858f0022462474780d9082e5fba008c015203e001480e901b089a004470640158036004c80d80091f5a001480e80031de6001c01a858f204200540bf8e0d016e3a3cb93920f0f7640643f69348806b006c0048fad0026001480e901b06f2000c77980070002435c706803b204202dc7479727014e483c3dd87ad20321fb454f84bb08261434a99800a803700247d6801303ba0004107901b2042135481180091f5a004c002901d089a163c2d0901f002238340bf8014802300247d68005203a000c77980070076037c008807520321c8c3ec84730826105c8aa8e8e802b002403d8fac8027406c79f8965000a407480d8f3f00265c9c0018ef301fe001480e8379089a001c00087b70f761f0c87783f50282516489c97ed0606408c7bf90170116240498e93c68027000c7798f3f000a407480d844d000e104c009901908323a3c9638e0d12ca012492c87bb0f7e43bc39180a32d41004e79f8013203e406c00a8e8f015e001480e80070172408200ac0590027104c002901d00123eb420b84151d1e455480c40098012004c80f859501c6001480e844f00063bcc00a901900920ddc20a84730fa6) (q (ReplayFast.packedGroup 6 0x77c02c8d6d0b7e017c2018407195a18ec0398ced094e3b1c5da89bd0906475c16f8d17066e1b640cc81c12245017e95d8d170db2448c37c85490c8e238496c9735195a01cc67640598f3e428c3d0881913ee45fc36c83e92576345a02bcc650686163c16295a3052a1e843cf8d170f22428c02b8cad00b2017c70c8b4080bf31941a195a300ae32b43cf90a30f421e4416282951a2e2e3c9c0805f00224dbc6b581de80bf12b4baf931f03321524966405998ca0d0c35386ad117e448cb2884a50a92248498f8cdc80af1e7c85187a10f221e9c63283430dca163c322853f00e6208c67686a70d5a448cb638549106a248201cc01902a100de622806f004a311c3058c3f02b208b437286c90b7200dc43b8c1b071e00f457340378c163b7c61f4019806e277402c860b136a49740128057074e3acc9b98233046a00e446d801904d20e2c86c4059967a27744da803724ba00942c18131065e01741068fc880af00141fc8229158e2e9c5c88b6d03f2084a01bc9b500ae121c244802524ba2cf40138583006d015e1d38b3d0b3a48341f34037826200da009c5b9002500be0028b6c805b4c6c4b74029869260949dd8222803b091c041401380be00b4135910280230044627801100ae34dc3658b2d004a0074372823100ca3264017801316a600a403e402f80220b1402b8d370c861b2c5968025003a1b94abe802e80af0044012801d0dca01645968d4700ae0b2466b86cd0c06077ca788c992a923ca202cc011165a015c66b86cd0c2234b4012801d0dca3cec64c8ef10f422fcc7998c4e8023009c3058011000a2e72008c059002218343058d350c0a0212008c087001608b4012801d0d921b94037860b0c1a34d464b80111655021e013806f026a021a008c5b90021021e30586051a62016602c806e810b53c469d405982b208b42dc8025003a3b7c50786c90c0a2ca462580651929008e08e8cec800b0014181860b00de1b543648023187e0094633805915d201d4890849f107e20f43c890a317a225fc0aa883280b30014181860b004a319c0118c3f15da2f444bf83bf14be3ad462483ad1735008e01180050c1601bc3028d6b18bd008e30580050c1a318a002c605000a01bc0118025018e16fc18180848047008c3058d690fb65e52002c60506920c0c037860b010e001415d80592066032c90d8d4d0b7e02163318e69044217ca02cc06f0c0a001415d80590d3e01bc30586050196001202cc06f0c160d24302808700b24ad400282bb0196198c90d8d4c80b30d2436a879f2ba20162002c6d52c3a505c002864700b31e8c420909b0f420d2404386e50c161b24306805901120214aa08ca71de2353202cc5492f263e9458486d300b2155475a8d34811315243d1884121363e943cf90a30de6182c73495410452052c02681890aca086c00540878c162cec3068b3f00aa35ac4528b2e810b0d2459d80851a9a07e486392eb1a264974bb540859e7a5e52041c2212fb1013618d83ee80430214613925d188a020caba802518b62bd402b8c650d9631dc37586432ff217fc08b804d1012077c5b98c4f004204ec00f4085804a2bd402b8c650d9631dc3758231024e17fc3868c7303be09941338e6918e1020e4ee805718ca309c4b48af5004a31dc09389f118e50206118806480fb1b2c321937680f7068c12d407987b649d203bc025028d012e1ae804b2d0901d661b80750c0a30c203ac075185e50fc11693d5071e30dc2db86c9004a30e4372806f15ca53c401e8c1880eb182c61b4045837a01b200ac045002901b62db85d5287e333c1d08023075e257cad380270b6e23ac08881090eea064c00f406785922c82030cf33006900be6968e09189d00766a589c31362274403780611a5e00bc2dc927519b2054476f838f0a06326c8908645003a20fa030c6111365015e515870f1d662354bfe89bf130a07f4491403780ba083417082d51f7d007e02b8025157229841a186e51e660b143d08791103200dc53e86cd003e2acc31c823b2d6a430435d8d2b2492184455b401f80c22a9c01b8a7d0d9a007c53082c500ae009455c83430dca01b40338cf10c220abc54e8a3b03162a4a033c025003e2984162806d006e29f4695853707f62a4a030c03714fa007c5308057004a2ae479987a106861b945d082310c8617fc29b8060806f007c5308057004a2ae479987a1068628ec01b8aa70d9608c432185ff127e0186015822303be2a4c55982650b7e0c3a01bc01f14c2015c0128ab911424dcc1d8822d046a08cc00c802b04d204b40308ab2803f298402b802515723ccc3d082c5068629ac3228067154e28ec00f85471bfa00dc3538265047650542b08ab280e71b34927406d95722a3436c8a6100ae0d0c7f794150a9230845e2406ba95208f430e87132b51019e1188025157229ac3658a3b14c2019637281fa80c718e47254045808a009c0318065004a24c2032c0650f120114033808500da1b54035406d804a241a031c06300da020c0428067008a1b3c19c864700ca1e848d382bb0d261a7c47e406d810a019c02286cf00ca1e24035c9c904b25e62031c0630f2e1d9c033806b006a4b9c454406b80ca019c46e885f29621e84308961d0d262492031c06500ce237442f94b10f4222a495a961d006a1a4c308806280cb01b4012806700ca01aa036c78100ce) (ReplayFast.packedGroup 6 0x3892001c023002601143728003000222fc003800f011200b41c88231004a17fc395804d0061003e00188bf008a1b94009802310461e840078f330051003e0118013008a000c45f8001001b1b94378878510461e84799808d2799001e049807501020032001c045004618440018075001a031400382c5010a07e41208bf122ae52ec6c74003808a008c0518089005a02543088099005a1b9400986cd0de21e6442a876710461e24007804300e6000c0e18119023a007c00a832d0f16014c01b400380e6026401681f500ba00541968003006d028e30886cd010b1b94009808390461e8479991a9005207e401a4045804a009c012804f0d9a01bc162802300b23864308805480870c0c054809b21120e1cbcb80c3179a0072011c645008a02ec3088085004a016c0498023010602240c5804a8047011405180ad0b7239ac9768a950086008c3634045808a190c0004045b01244dc05240338066011205bc02b266216e431782b32206176a05ad4f10001028679480a127323692018c01d182600c2057c0172351023e366808e8143025416a80b11b2a3ca2047c5372171023604a804a80fb021c325805a80f717fc0004005800a132a035c6e5109a446c03891910dae01361f497a30185004629780108057100c0084023896a004200ac53d0029006e2a1806a802701f401180130a8e023405f802b00f6028475a80af003e023c388804c802701f403d80bf00460284015801b1d6a007c05780130e2200a2057c4a705d60cea011c02b24ba02840118aa1017d0286015807d017e129c8a18001011717fc061407d803200aa03dc025004e151c02d404d8096151c014402b804600ac0008611009a02bc03cd4f1007100ae03c801d046200aa03cc0790c12013203cc0af016e100c9cf8022805701e403d8545007600ac03a407b805200ac0164079804a013c2a28026809b002c2a2807e8073180c06140238072028200ec07d003a008c045401d80320072011c01d004a01ec60989cb00020b145ff401d804601e436680bd009a0094609807b10461e84799801c8047008c05a4051829e0f3ca8b80511329008e0529809014500060008022804300040104077800201da062c0011dc9007e000801e80670004019405d80020172004c0010011003e000800e802f000400b40c38002077a060c001076502fe000839e817b000466640bb8002285a05cc00118fd02de0008b52816b00049c040b380024f9a058c00105c102be00093b0815b00049c340ab800225d2054c0012c99029e0009674814b0004ac340a380025652050c0012ae1027e0008a1a813b00045f5409b80022f5204cc00118b5025e0008c7281270004643408f80022e02046c001191d022e0008cba811300046134087800232fa042c0011945020e0008b0680ff00045a7407d80022d3203dc00118e101e60008cf880e700045b9406f800231da032c0011b0d016e0008cc080b3000460b405580023582027c00119fd01360008c10809700045ed40458002305201ec00116c500ee0008be2805f0004496402d80022bd2014c00115bd009e0008b50803b00046c2401b80022c8a009c001159900360008b188017000467d4005894e0042000c027001a00140058605000205641168013196e01bc2dc800b0052191431f8c331965004e005860d17710036002815900de009479d804a8003002c01280010c0a2ef2000c00b004a000430886050c1a35f2000c025000a0564005806f1cc208cc02c97fd2b3e00040068605001631b45a48d590caa10fa006c8db060d0006005959f065e5d94000823f18da356455782c50a1246c2002c00b0c1600143028bae8017004c013800d004a002c116860b0d9200140178bb716f60194563400d8026182c013806f00320094006801b009a00b441f87f3003a4b2432397a31cee5754063401d82a20fa420180110452146200dc013004e01bc02a860b000a18345d9400d8026009c00c802500de00342df9823079e4fc433c801d1542006a00ec06f0026182c6b58019003a013c2818f14803b01bc009860b004e0f3c9f88647004a35ac016883d2146031c305802528c257542a4973f1cf25eac008401b8022182c4bf8005005e14845ad8bb7158e2e1471986cf03162e6c3718549174e2e4452183cf0289004e037815929e200ec9ea801300de5ff402c8159046600ec4b88045003a2f849ea838f045a579ca78801b0b7e202c02d86770cf22e7c17c82d52c8a01e481c803d1a9248a42d5405b80de0164bfe803b02b208cc4b88045003a2f849ea838f2bce006cb8d85f707ae0564119802505aa4434128881b0c260dbc55d401b803601ba02cc23502b1015e4c98010807b0094364842d051201ec372803c805f182c017402398ca2d040128d750046354402b8c048047008c0128059002214ec6ba8c0500b63ccc0ce86150f4233b445f87f3127e128428d8b8f161e4e1a011c02500b2004400f81f3180a262c0398023226101ce0128059002214ec602898b00b64d5489840599aea30144c580591a2e1b645a086e51e661e841628fef282a15243238073094e33b4813938711c24e02039cf330f421e443d38b410dca14b40cc96d12d8e35b4356931f03e24e1c3784059931630146ba80571aa23ccc03f805880bf0c3c00840599ae21bac4f487a10f3e1e9c3c890a329a6))) (q (ReplayFast.packedGroup 5 0x1c3419881be800f005460e80190002003400480068033000c010809a802b0064001400d804a02b400980010d9602c416a8015001a016c03b80a0801b1b2c0064015804a009c1a1802880231b2c429881527a61c347948c8126ce03942d9877a801f0094013805b00ee01bc00086cb071e07ec005c0030dd2015a004c6cb00261b9442987830012021c04b812f00fd002637280130d964f1401681270111001e012806f00b6009c03282cd06d21e843c0807717e9000e01180030026001c00580970d9a0b1401280090dca00cc8604007800e004c011800f00ea009402782d10076005445391a70c8e1ab445f87a100825c6a007c01300461b34007802d004a0042007c0070026000c011800f004a01bc372809b0162180c06185bf003608b4118943f0001006e366884d223642bc00d8265094206740d2851e80371bc43c28bf5215e0224132805e801f009401180b3204e1e8400782d111a2007c196803900da1824000400f8156465a003c025000e003c04486030c1202d4061400780361b340098023000e004601388a70051001e001800f00360074366801300d21e84003864b00fa50bc0f793b3002d001e009800300d21e843738023000e016c0339363285e2344304833d0156005c00f80010eca15aa003c0030022001c02540118026008c37386f10f3201a442f834310c62d0c37e83e90d6a1524b638199033a004200dc00300360072007c01d001e000c00dc04f0172005603a8013004600ec05382d1007e229a007c01d0026008c366800f0c96005400d802f005201a43d0882b10be52c401e802b05a2234434c801f0c0611b402880c28057008c366801300d21e84325882b013a1b640248ccb006a1524168942f10421a6200dc09b002b00740118003001e099c373864b0d9a02c400d400f8d9a0074037802700b21b9c16682671a21001e03c80c08007001c79e8002800f00940018007001e304c00a81510046020cc0488be802b0544011804f0d9a208c3d080ae801f05440038003004a008c00a804f0d9a0b1400797a31cd200ac13286e9215e08b4a1f8076802b05440038003002a00c489b88be80631b9401180a726ed00563728151000e000c01186cd10461e8400797a30b7e00ac0358060801f030c001913700f5001e0018025004601d403786cd0dca001c000861102a2026442a884d0ff2205c1d493d501861b5c007801d0b7201c405b400f80c6099c04d4007804a000c01182310136003c00e800704ce0244009801d299200c41f495ea801f01d400180230136009403786e5005a022cbd183e90056067404740078462000c011809b04ce0a343bf88170302) (q (ReplayFast.packedGroup 2 0x1b2c0424005804a002400b8027002a016c0018095001a1ba400593c91b22365c00281870419003603b80250012005c02a80270026000400a805b0c82027c00c86cb10aa47cc3b387cd001e22ac023846f0021002601280270026000400a805b0c8200643658007260a07bc059805910aa47cc3b38077012a) (ReplayFast.packedGroup 1 0x89cb0005000600a80ad000e006400286e500021b2c00986f10f4e002498281ef2351002600c80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40209 : (runProg 6 (evenMask 217) (s40209,get4 s40209 0) p40209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h52 h64 h84 h90 h94 h100 h108 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u116 := (R u52 Z2666 52)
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
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s40209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3753,(R Z7522 u28 28),(R u1 Z3 1)⟩,⟨Z782,Z4706,Z782,Z782⟩,⟨Z1903,(R Z5573 u93 93),Z1903,Z1903⟩,⟨(R u52 Z2671 52),Z6795,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4008,(R Z7791 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1086 22),Z4868,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u100 Z2061 100),Z5712,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2869,Z6940,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4362 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5006 u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2252,Z5790,Z2252,Z2252⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7128 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z578,Z4544,Z578,Z578⟩,⟨(R u65 Z1695 65),(R Z5462 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2446,(R Z5869 u124 124),Z2446,Z2446⟩,⟨Z3528,Z7326,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3809,(R (R Z7593 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4732 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1940,(R Z5603 u96 96),Z1940,Z1940⟩,⟨Z2757,(R Z6829 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z302 7),(R Z4044 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z4889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6983,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4404 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1384,(R Z5026 u78 78),Z1384,Z1384⟩,⟨Z2321,Z5811,Z2321,Z2321⟩,⟨Z3355,Z7179,Z3355,Z3355⟩⟩,⟨⟨Z621,Z4586,Z621,Z621⟩,⟨(R u100 Z1741 100),Z5484,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2489,Z6305,Z2489,Z2489⟩,⟨Z3615,(R Z7392 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z7649 u28 28),(R u1 Z40 1)⟩,⟨Z943,(R Z4800 u96 96),Z943,Z943⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5621 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z6892,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4098 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1187 20),(R Z4956 u78 78),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2159,(R Z5752 u124 124),Z2159,Z2159⟩,⟨(R u121 Z2961 121),(R Z7049 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R Z4436 u96 96),Z517,Z517⟩,⟨Z1555,(R (R Z5045 u78 78) u124 124),Z1555,Z1555⟩,⟨(R u62 Z2364 62),Z5832,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3417,Z7221,Z3417,Z3417⟩⟩,⟨⟨(R Z677 u30 30),Z4646,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1789 u36 36),(R Z5504 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2547 121),Z6653,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7444 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,Z3883,(R Z7723 u108 108),Z87⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z4836 u96 96) u124 124),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u71 Z2016 71),(R Z5639 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,(R Z6913 u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z342 7),(R Z4318 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z4978 u78 78) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z5771,Z2213,Z2213⟩,⟨(R u57 Z3034 57),(R Z7072 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z546,(R Z4459 u96 96),Z546,Z546⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5428 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2427,(R Z5852 u124 124),Z2427,Z2427⟩,⟨Z3452,Z7262,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),Z4681,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5548 u93 93),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u52 Z2619 52),Z6749,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3712,(R Z7491 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7569,(R u1 Z9 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4712,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1919,(R Z5577 u93 93),Z1919,Z1919⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6806,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4020,(R Z7833 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u22 Z1098 22) u30 30),Z4872,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u100 Z2068 100),Z5716,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2875,(R Z6955 u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),Z4368,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5011 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,Z5796,Z2261,Z2261⟩,⟨(R (R Z3263 u123 123) u125 125),Z7139,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z586,Z4554,Z586,Z586⟩,⟨(R u65 Z1703 65),Z5469,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,Z5987,Z2451,Z2451⟩,⟨Z3574,Z7340,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R Z7614 u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4740 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1946,(R Z5608 u96 96),Z1946,Z1946⟩,⟨(R (R Z2766 u118 118) u125 125),Z6838,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4067 u78 78) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z4893,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5739,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),Z7003,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4414 u93 93) u124 124),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1392 u123 123),(R Z5031 u78 78),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2339,(R Z5816 u124 124),Z2339,Z2339⟩,⟨Z3375,(R Z7192 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z647 u78 78),Z4603,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1750 100),Z5489,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6409 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3620,(R Z7407 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4811 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5626 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z6896,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),(R Z4104 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z4962 u78 78),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5756,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7055,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z523,(R Z4442 u96 96),Z523,Z523⟩,⟨Z1560,(R Z5050 u78 78),Z1560,Z1560⟩,⟨Z2401,Z5836,Z2401,Z2401⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4654,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1794 100),(R (R Z5511 u93 93) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2556,Z6716,Z2556,Z2556⟩,⟨Z3672,(R Z7450 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3898 u78 78),(R Z7734 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z4852,Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z5644 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,(R Z6922 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z362 71),Z4332,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4983 u78 78) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2233,Z5775,Z2233,Z2233⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7077,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z551,(R (R Z4464 u96 96) u124 124),Z551,Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5435 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z5856,Z2431,Z2431⟩,⟨Z3458,(R Z7287 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R Z4688 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z5556 u93 93),Z1871,Z1871⟩,⟨Z2651,(R Z6754 u28 28),Z2651,Z2651⟩,⟨Z3722,Z7501,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z7582,(R u1 Z15 1)⟩,⟨(R Z809 u96 96),(R Z4722 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1923,(R (R Z5582 u93 93) u124 124),Z1923,Z1923⟩,⟨Z2723,Z6812,Z2723,Z2723⟩⟩,⟨⟨Z247,Z4028,Z247,Z247⟩,⟨Z1129,Z4876,Z1129,Z1129⟩,⟨Z2072,Z5725,Z2072,Z2072⟩,⟨(R u52 Z2884 52),Z6962,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4382 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,(R Z5015 u78 78),Z1367,Z1367⟩,⟨(R Z2268 u36 36),Z5801,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3333,Z7153,Z3333,Z3333⟩⟩,⟨⟨(R Z595 u108 108),Z4568,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1729,Z5475,Z1729,Z1729⟩,⟨Z2459,Z6043,Z2459,Z2459⟩,⟨Z3591,(R Z7356 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7634,(R u65 Z31 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z4744 u78 78),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨Z1951,(R Z5612 u96 96),Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z6884,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4072 u78 78) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z4898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5743,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),(R Z7023 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,(R Z4419 u93 93),Z481,Z481⟩,⟨Z1461,(R Z5037 u78 78),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z5823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3384,Z7197,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4624,Z653,Z653⟩,⟨Z1755,Z5495,Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z6495 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,(R Z7424 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,Z7697,(R u65 Z64 65)⟩,⟨(R u20 Z971 20),(R Z4820 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1993 7),(R Z5631 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2834,Z6901,Z2834,Z2834⟩⟩,⟨⟨Z334,(R (R Z4114 u78 78) u124 124),Z334,Z334⟩,⟨(R u20 Z1200 20),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5761,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z7061,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,(R Z4447 u96 96),Z531,Z531⟩,⟨Z1574,(R (R Z5056 u78 78) u124 124),Z1574,Z1574⟩,⟨Z2407,(R Z5841 u124 124),Z2407,Z2407⟩,⟨Z3437,(R Z7251 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),Z4664,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,(R (R Z5515 u93 93) u96 96),Z1805,Z1805⟩,⟨Z2585,Z6720,Z2585,Z2585⟩,⟨Z3690,Z7468,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3974 u78 78),(R (R Z7744 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4860,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2044,(R (R Z5648 u96 96) u124 124),Z2044,Z2044⟩,⟨Z2859,Z6927,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z366 71),Z4344,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1317 90),(R (R Z4987 u78 78) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5780,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7096,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z559,Z4514,Z559,Z559⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5439 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2435,(R Z5860 u124 124),Z2435,Z2435⟩,⟨Z3472,(R Z7297 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z761,Z4695,Z761,Z761⟩,⟨Z1879,(R Z5562 u93 93),Z1879,Z1879⟩,⟨(R (R Z2660 u116 116) u123 123),Z6770,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3733,Z7507,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R Z7589 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4728,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z5598 u96 96),Z1931,Z1931⟩,⟨Z2740,Z6818,Z2740,Z2740⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4034,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),Z4884,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,(R Z5730 u124 124),Z2076,Z2076⟩,⟨(R Z2902 u64 64),Z6973,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z440,(R Z4396 u93 93),Z440,Z440⟩,⟨Z1375,(R (R Z5019 u78 78) u124 124),Z1375,Z1375⟩,⟨Z2316,Z5806,Z2316,Z2316⟩,⟨Z3341,Z7173,Z3341,Z3341⟩⟩,⟨⟨Z599,Z4578,Z599,Z599⟩,⟨(R Z1735 u36 36),(R Z5479 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2475 u64 64),Z6067,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,Z7367,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R Z7639 u108 108),(R u1 Z36 1)⟩,⟨Z917,(R Z4748 u78 78),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5616 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6888,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4084 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z4903 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5747,Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z7042,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R Z4428 u96 96),Z493,Z493⟩,⟨(R Z1471 u30 30),(R Z5041 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2356 62),Z5827,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,Z7204,Z3390,Z3390⟩⟩,⟨⟨Z670,Z4636,Z670,Z670⟩,⟨Z1763,Z5500,Z1763,Z1763⟩,⟨(R u121 Z2538 121),(R Z6535 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z7434 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7713,(R u65 Z68 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4825 u93 93),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u71 Z2007 71),(R Z5635 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2839,Z6906,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z338 7),(R Z4120 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4972 u78 78) u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2198,Z5767,Z2198,Z2198⟩,⟨(R u57 Z3030 57),Z7068,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z541,(R Z4452 u96 96),Z541,Z541⟩,⟨Z1598,(R Z5424 u93 93),Z1598,Z1598⟩,⟨Z2422,Z5846,Z2422,Z2422⟩,⟨Z3446,Z7258,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4668 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1851 100),(R Z5537 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6735,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3696,Z7476,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3994 u93 93),(R (R Z7765 u28 28) u108 108),(R u100 Z182 100)⟩,⟨(R u22 Z1079 22),Z4864,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2056 u36 36),Z5708,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2864,Z6934,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),Z4356,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5002 u78 78),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2245,(R Z5784 u124 124),Z2245,Z2245⟩,⟨(R Z3233 u64 64),Z7112,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z573,Z4532,Z573,Z573⟩,⟨(R u1 Z1672 1),Z5456,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,(R Z5864 u124 124),Z2440,Z2440⟩,⟨Z3505,Z7302,Z3505,Z3505⟩⟩,⟨⟨Z774,Z4700,Z774,Z774⟩,⟨Z1898,(R Z5567 u93 93),Z1898,Z1898⟩,⟨(R Z2665 u123 123),(R Z6783 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3739,Z7514,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R (R Z7527 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z783,Z4707,Z783,Z783⟩,⟨Z1905,(R Z5574 u93 93),Z1905,Z1905⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z6796 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R Z7804 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 Z1088 22),Z4869,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u100 Z2062 100),Z5713,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2872,Z6941,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z398 1),(R Z4364 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5007 u78 78),Z1341,Z1341⟩,⟨Z2254,Z5793,Z2254,Z2254⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7132 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z580,(R Z4546 u124 124),Z580,Z580⟩,⟨(R u65 Z1698 65),Z5466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2448,Z5870,Z2448,Z2448⟩,⟨Z3531,Z7332,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3818,(R Z7594 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4736 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,(R Z5604 u96 96),Z1942,Z1942⟩,⟨Z2758,Z6830,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),Z4046,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z4890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z5736 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6988 u108 108),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z462,(R Z4408 u93 93),Z462,Z462⟩,⟨(R Z1389 u123 123),(R (R Z5027 u78 78) u124 124),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2332,(R Z5812 u124 124),Z2332,Z2332⟩,⟨Z3359,Z7183,Z3359,Z3359⟩⟩,⟨⟨Z625,Z4593,Z625,Z625⟩,⟨Z1743,(R Z5486 u124 124),Z1743,Z1743⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6309 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3616,Z7398,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7654,(R u1 Z41 1)⟩,⟨Z958,Z4807,Z958,Z958⟩,⟨Z1977,(R Z5622 u96 96),Z1977,Z1977⟩,⟨(R u62 (R u22 Z2790 22) 62),Z6893,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4100 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,(R Z4958 u78 78),Z1191,Z1191⟩,⟨Z2161,Z5753,Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z7050,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,(R Z4439 u96 96),Z518,Z518⟩,⟨Z1557,(R Z5046 u78 78),Z1557,Z1557⟩,⟨(R u62 Z2365 62),(R Z5833 u124 124),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3420,(R Z7223 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R Z678 u30 30),Z4648,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1790 u36 36),(R Z5506 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2548 121),Z6677,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7446 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R Z7727 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4837 u96 96),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u71 Z2018 71),(R Z5640 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,Z6918,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z343 7),(R Z4320 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),(R (R Z4980 u78 78) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2226,(R Z5772 u124 124),Z2226,Z2226⟩,⟨(R (R Z3094 u28 28) u64 64),Z7073,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z547,(R Z4460 u96 96),Z547,Z547⟩,⟨(R Z1604 u96 96),(R (R Z5429 u93 93) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2428,Z5853,Z2428,Z2428⟩,⟨Z3454,Z7275,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),Z4683,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z5549 u93 93) u124 124),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u52 Z2620 52),Z6750,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3713,Z7492,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7578 u28 28),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),(R Z4716 u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1920,(R Z5578 u93 93),Z1920,Z1920⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6807,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4021,Z7834,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4873,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u100 Z2069 100),Z5718,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2876,Z6959,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4370 u93 93) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5012 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2264 u36 36),Z5797,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3319,(R Z7141 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z589,Z4556,Z589,Z589⟩,⟨(R u65 Z1704 65),Z5470,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2452,Z6031,Z2452,Z2452⟩,⟨Z3575,(R Z7343 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,Z7622,(R u65 Z28 65)⟩,⟨Z859,(R Z4741 u78 78),Z859,Z859⟩,⟨Z1948,(R Z5609 u96 96),Z1948,Z1948⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6839 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4068 u78 78) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z4895,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5740,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),(R Z7005 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z470,(R (R Z4415 u93 93) u124 124),Z470,Z470⟩,⟨(R Z1393 u123 123),(R Z5033 u78 78),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5817,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3376,Z7193,Z3376,Z3376⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4610,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u100 Z1752 100),Z5491,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z6411 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3632,Z7412,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7691 u28 28),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4812,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5627 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2827,(R Z6897 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),(R Z4108 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u22 Z1196 22),(R Z4963 u78 78),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5758,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7056,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z525,(R Z4443 u96 96),Z525,Z525⟩,⟨Z1564,(R Z5051 u78 78),Z1564,Z1564⟩,⟨Z2402,(R Z5837 u124 124),Z2402,Z2402⟩,⟨Z3427,(R Z7244 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4655,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1796 100),(R (R Z5512 u93 93) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2560,Z6717,Z2560,Z2560⟩,⟨Z3675,Z7456,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3918 u93 93),(R Z7735 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,(R Z4857 u124 124),Z1062,Z1062⟩,⟨(R u71 Z2023 71),(R (R Z5645 u96 96) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2856,Z6923,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z4984 u78 78) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5776,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7078 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z553,(R Z4466 u96 96),Z553,Z553⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5436 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2432,Z5857,Z2432,Z2432⟩,⟨Z3469,Z7293,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),Z4691,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1873,(R (R Z5557 u93 93) u124 124),Z1873,Z1873⟩,⟨Z2652,(R Z6760 u108 108),Z2652,Z2652⟩,⟨Z3725,(R Z7502 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R Z7584 u108 108),(R u1 Z16 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4723 u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1924,(R Z5583 u93 93),Z1924,Z1924⟩,⟨Z2726,(R Z6814 u108 108),Z2726,Z2726⟩⟩,⟨⟨(R u22 Z263 22),Z4030,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u7 Z1132 7),(R Z4881 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),Z5726,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u52 Z2885 52),Z6965,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4384 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5016 u78 78),Z1369,Z1369⟩,⟨Z2295,Z5802,Z2295,Z2295⟩,⟨Z3335,Z7158,Z3335,Z3335⟩⟩,⟨⟨(R Z596 u108 108),Z4571,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1730,Z5476,Z1730,Z1730⟩,⟨Z2461,Z6057,Z2461,Z2461⟩,⟨Z3593,(R (R Z7358 u28 28) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7635,(R u65 Z32 65)⟩,⟨(R u90 Z899 90),(R Z4745 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1954,(R Z5613 u96 96),Z1954,Z1954⟩,⟨(R u62 Z2774 62),Z6885,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4078 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z4899 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z7028,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4420 u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1464,(R Z5038 u78 78),Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z5824,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3385,(R Z7198 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z654,Z4628,Z654,Z654⟩,⟨Z1756,Z5496,Z1756,Z1756⟩,⟨(R u57 Z2516 57),Z6497,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,Z7428,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,Z7698,(R u65 Z65 65)⟩,⟨(R u20 Z973 20),(R Z4821 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),(R Z5632 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z6902,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4115 u78 78) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z4968 u78 78) u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z7062,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z535,(R Z4448 u96 96),Z535,Z535⟩,⟨Z1578,(R Z5421 u93 93),Z1578,Z1578⟩,⟨Z2408,Z5842,Z2408,Z2408⟩,⟨Z3441,(R Z7252 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4665 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R (R Z5516 u93 93) u96 96),Z1817,Z1817⟩,⟨Z2596,Z6731,Z2596,Z2596⟩,⟨Z3691,Z7469,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R Z3976 u78 78),(R Z7753 u28 28),Z141⟩,⟨(R (R Z1074 u86 86) u93 93),Z4861,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2052 u36 36),(R (R Z5650 u96 96) u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2860,(R Z6928 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z367 71),Z4348,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4988 u78 78) u96 96),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z5781 u124 124),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3211,(R Z7097 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z561,Z4516,Z561,Z561⟩,⟨Z1659,(R (R Z5441 u96 96) u124 124),Z1659,Z1659⟩,⟨Z2437,Z5861,Z2437,Z2437⟩,⟨Z3475,Z7298,Z3475,Z3475⟩⟩,⟨⟨Z770,Z4696,Z770,Z770⟩,⟨Z1893,(R (R Z5564 u93 93) u124 124),Z1893,Z1893⟩,⟨(R (R Z2661 u116 116) u123 123),Z6779,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3735,(R Z7508 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R Z7590 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4729 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1934,(R Z5599 u96 96),Z1934,Z1934⟩,⟨Z2741,(R Z6819 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R Z295 u78 78),Z4036,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),Z4886,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z5731,Z2080,Z2080⟩,⟨Z2914,Z6976,Z2914,Z2914⟩⟩,⟨⟨Z447,(R Z4399 u93 93),Z447,Z447⟩,⟨Z1378,(R Z5020 u78 78),Z1378,Z1378⟩,⟨Z2318,Z5808,Z2318,Z2318⟩,⟨Z3351,Z7174,Z3351,Z3351⟩⟩,⟨⟨Z603,Z4580,Z603,Z603⟩,⟨(R Z1736 u36 36),Z5480,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2477 u64 64),Z6079,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,(R Z7373 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7643 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z922 20),(R (R Z4749 u78 78) u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1973 u118 118),(R Z5617 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2783 62),Z6889,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4088 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z4952 u78 78) u93 93),Z1182,Z1182⟩,⟨Z2151,(R Z5748 u124 124),Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R Z7043 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4430 u96 96),Z503,Z503⟩,⟨(R Z1472 u30 30),(R Z5042 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),Z5829,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3412,(R Z7211 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z674,Z4640,Z674,Z674⟩,⟨Z1765,(R Z5501 u124 124),Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R (R Z6553 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z7439,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7714 u108 108),(R u65 Z69 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4828 u96 96),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u71 Z2010 71),(R (R Z5636 u96 96) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2843,(R Z6907 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z339 7),(R Z4314 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z4973 u78 78) u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2207,Z5768,Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z7069,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z543,(R Z4455 u96 96),Z543,Z543⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5425 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2423,Z5847,Z2423,Z2423⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),Z4675,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1857 100),(R (R Z5540 u93 93) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6737,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3707,(R Z7479 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3996 u93 93),Z7777,(R u100 Z185 100)⟩,⟨(R u22 Z1080 22),Z4865,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u100 Z2057 100),Z5709,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2865,(R Z6936 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z386,Z4358,Z386,Z386⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5003 u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2246,(R Z5786 u124 124),Z2246,Z2246⟩,⟨(R Z3234 u64 64),(R Z7118 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z574,Z4535,Z574,Z574⟩,⟨(R u65 Z1689 65),Z5458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R Z5866 u124 124),Z2441,Z2441⟩,⟨Z3519,(R Z7303 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z777,(R Z4702 u124 124),Z777,Z777⟩,⟨Z1899,(R Z5569 u93 93),Z1899,Z1899⟩,⟨(R u52 Z2667 52),(R Z6789 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3741,Z7517,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7531,(R u1 Z5 1)⟩,⟨Z791,Z4708,Z791,Z791⟩,⟨Z1911,(R (R Z5575 u93 93) u124 124),Z1911,Z1911⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6802 u108 108),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4014,(R Z7819 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 Z1092 22),Z4870,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2064,Z5714,Z2064,Z2064⟩,⟨Z2873,(R Z6942 u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z415 65),Z4366,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5009 u78 78),Z1358,Z1358⟩,⟨Z2255,(R Z5794 u124 124),Z2255,Z2255⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z7133 u28 28) u108 108),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z583,(R Z4548 u124 124),Z583,Z583⟩,⟨(R u65 Z1700 65),Z5467,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2449,(R Z5871 u124 124),Z2449,Z2449⟩,⟨Z3534,(R Z7333 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7596 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z4737 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1943,(R Z5605 u96 96),Z1943,Z1943⟩,⟨Z2761,(R Z6835 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z305 7),(R Z4062 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z4891,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5737,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6992 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4411 u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1390 u123 123),(R Z5029 u78 78),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2334,(R Z5814 u124 124),Z2334,Z2334⟩,⟨Z3372,(R Z7184 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z638,Z4596,Z638,Z638⟩,⟨Z1746,Z5487,Z1746,Z1746⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6359,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3618,Z7400,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7656 u108 108),(R u1 Z42 1)⟩,⟨Z961,Z4809,Z961,Z961⟩,⟨(R u7 Z1981 7),(R (R Z5623 u96 96) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u22 Z2792 22) 62),Z6894,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4102 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R Z4959 u78 78),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨Z2162,Z5754,Z2162,Z2162⟩,⟨(R u121 Z2963 121),Z7053,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4440 u96 96),Z519,Z519⟩,⟨Z1558,(R Z5048 u78 78),Z1558,Z1558⟩,⟨(R u62 Z2367 62),Z5834,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z7227,Z3422,Z3422⟩⟩,⟨⟨Z705,Z4650,Z705,Z705⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨(R u121 Z2550 121),Z6713,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,(R Z7447 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R Z7729 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4849,Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5641 u96 96) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2853,Z6919,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z344 7),Z4328,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4981 u78 78) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2228,Z5773,Z2228,Z2228⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7075,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z548,(R (R Z4462 u96 96) u124 124),Z548,Z548⟩,⟨(R Z1605 u93 93),(R Z5433 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2429,Z5854,Z2429,Z2429⟩,⟨Z3455,(R Z7279 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z745 71),Z4684,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5550 u93 93),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u52 Z2623 52),Z6751,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3715,(R Z7497 u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7579,(R u1 Z13 1)⟩,⟨(R (R Z807 u78 78) u96 96),Z4718,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1921,(R (R Z5579 u93 93) u124 124),Z1921,Z1921⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6808 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4024,(R Z7837 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4874 u124 124),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2070,Z5719,Z2070,Z2070⟩,⟨Z2877,Z6960,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4372 u93 93) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5013 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2266 u36 36),Z5799,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3326,Z7142,Z3326,Z3326⟩⟩,⟨⟨Z593,Z4560,Z593,Z593⟩,⟨Z1706,(R Z5471 u124 124),Z1706,Z1706⟩,⟨Z2453,Z6039,Z2453,Z2453⟩,⟨Z3579,(R Z7349 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7627 u108 108),(R u65 Z29 65)⟩,⟨Z864,(R Z4742 u78 78),Z864,Z864⟩,⟨Z1949,(R Z5610 u96 96),Z1949,Z1949⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6844 u28 28) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4070 u78 78) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z4896 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z5741 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2937 57),Z7006,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4416 u93 93) u124 124),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1423 90),(R (R Z5034 u78 78) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5821 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3380,Z7195,Z3380,Z3380⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4614 u124 124),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1753 100),(R Z5492 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,Z6457,Z2507,Z2507⟩,⟨Z3633,(R Z7413 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R (R Z7693 u28 28) u108 108),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z4813 u93 93) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5628 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z6898,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),(R Z4110 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u22 Z1197 22),(R (R Z4964 u78 78) u124 124),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5759 u124 124),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z526,(R Z4444 u96 96),Z526,Z526⟩,⟨Z1566,(R (R Z5052 u78 78) u124 124),Z1566,Z1566⟩,⟨Z2404,Z5838,Z2404,Z2404⟩,⟨Z3428,Z7245,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4656,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1797 100),(R (R Z5513 u93 93) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u52 Z2576 52),Z6718,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3677,(R Z7457 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3922 u96 96),(R (R Z7737 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4858,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2030,(R Z5646 u96 96),Z2030,Z2030⟩,⟨Z2857,Z6925,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z364 71),Z4338,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R (R Z4985 u78 78) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u108 108),(R Z5777 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z3182 62),Z7084,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z555,(R Z4467 u96 96),Z555,Z555⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5437 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2433,(R Z5858 u124 124),Z2433,Z2433⟩,⟨Z3470,Z7294,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z4692,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1874,(R Z5558 u93 93),Z1874,Z1874⟩,⟨Z2655,Z6764,Z2655,Z2655⟩,⟨Z3729,Z7503,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7585,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4724 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,(R (R Z5584 u93 93) u124 124),Z1925,Z1925⟩,⟨Z2729,Z6815,Z2729,Z2729⟩⟩,⟨⟨(R u22 Z267 22),Z4031,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1135 7),Z4882,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z5727,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2888,Z6971,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),(R Z4386 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5017 u78 78),Z1372,Z1372⟩,⟨Z2304,Z5804,Z2304,Z2304⟩,⟨Z3337,(R Z7163 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z597 u108 108),Z4572,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1733 u36 36),Z5477,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2463,Z6059,Z2463,Z2463⟩,⟨Z3594,(R Z7361 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7637,(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R Z4746 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1957,(R Z5614 u96 96),Z1957,Z1957⟩,⟨(R u62 Z2777 62),Z6886,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4080 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z4900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5745 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2941 57),Z7037,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4426 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1469 u30 30),(R Z5039 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z5825,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z7199,Z3386,Z3386⟩⟩,⟨⟨Z657,Z4631,Z657,Z657⟩,⟨Z1757,(R Z5497 u124 124),Z1757,Z1757⟩,⟨(R u57 Z2518 57),(R Z6517 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7429,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7701 u108 108),(R u65 Z66 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4823 u93 93),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1996 7),(R Z5633 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6903,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4116 u78 78) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z4969 u78 78) u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2194,Z5765,Z2194,Z2194⟩,⟨(R u57 Z3022 57),Z7063,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z538,(R Z4450 u96 96),Z538,Z538⟩,⟨Z1579,(R Z5422 u93 93),Z1579,Z1579⟩,⟨Z2413,Z5844,Z2413,Z2413⟩,⟨Z3443,(R (R Z7253 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4666 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1845 100),(R (R (R Z5519 u93 93) u96 96) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6732,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3692,Z7474,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3990,(R (R Z7759 u28 28) u108 108),(R Z163 u36 36)⟩,⟨(R Z1075 u93 93),Z4862,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2053 u36 36),(R Z5651 u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2862,Z6932,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z4989 u78 78) u96 96) u124 124),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2241 u123 123),Z5782,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3231,(R Z7103 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z564,Z4524,Z564,Z564⟩,⟨(R u1 Z1663 1),(R Z5442 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,(R Z5862 u124 124),Z2438,Z2438⟩,⟨Z3501,Z7300,Z3501,Z3501⟩⟩,⟨⟨Z771,Z4698,Z771,Z771⟩,⟨Z1894,(R Z5565 u93 93),Z1894,Z1894⟩,⟨(R (R Z2663 u116 116) u123 123),Z6780,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z7591 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4730 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5600 u96 96),Z1937,Z1937⟩,⟨Z2743,Z6822,Z2743,Z2743⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4038,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1143 7),(R Z4887 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6978 u108 108),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z453,(R Z4400 u93 93),Z453,Z453⟩,⟨Z1379,(R Z5022 u78 78),Z1379,Z1379⟩,⟨Z2319,(R Z5809 u124 124),Z2319,Z2319⟩,⟨Z3352,Z7177,Z3352,Z3352⟩⟩,⟨⟨Z609,(R Z4582 u124 124),Z609,Z609⟩,⟨(R Z1738 u36 36),Z5482,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2478 u64 64),Z6173,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,Z7385,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R Z7646 u28 28),(R u1 Z38 1)⟩,⟨(R u20 Z924 20),(R Z4750 u78 78),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5618 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),Z6890,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4092 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R (R Z4953 u78 78) u96 96),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨Z2154,Z5749,Z2154,Z2154⟩,⟨(R u57 Z2947 57),Z7044,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4432 u96 96),Z514,Z514⟩,⟨Z1553,(R Z5043 u78 78),Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R Z5830 u124 124),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,Z7216,Z3413,Z3413⟩⟩,⟨⟨(R Z675 u30 30),(R Z4642 u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1787 u36 36),Z5502,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2542 121),(R (R Z6555 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7440 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7715,(R u65 Z70 65)⟩,⟨(R u20 Z982 20),(R Z4829 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2012 71),(R Z5637 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z6908,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z340 7),(R Z4315 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z4976 u78 78) u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2210,Z5769,Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z7070,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z544,(R Z4456 u96 96),Z544,Z544⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5426 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2425,(R Z5848 u124 124),Z2425,Z2425⟩,⟨Z3449,Z7260,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),Z4676,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5541 u93 93),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6738 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3708,(R Z7483 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3997 u96 96),(R Z7787 u108 108),(R Z188 u84 84)⟩,⟨(R u22 Z1082 22),(R Z4866 u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2058,Z5710,Z2058,Z2058⟩,⟨Z2866,Z6937,Z2866,Z2866⟩⟩,⟨⟨Z387,Z4359,Z387,Z387⟩,⟨(R u90 Z1328 90),(R Z5004 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2248,Z5787,Z2248,Z2248⟩,⟨(R Z3235 u64 64),Z7119,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z575,Z4536,Z575,Z575⟩,⟨(R u65 Z1692 65),Z5459,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z5867,Z2443,Z2443⟩,⟨Z3522,Z7304,Z3522,Z3522⟩⟩,⟨⟨Z779,(R Z4703 u124 124),Z779,Z779⟩,⟨Z1900,(R (R Z5570 u93 93) u124 124),Z1900,Z1900⟩,⟨(R u52 Z2668 52),Z6793,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3750,(R Z7518 u108 108),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R Z7568 u28 28),(R u1 Z7 1)⟩,⟨Z802,Z4710,Z802,Z802⟩,⟨Z1914,(R Z5576 u93 93),Z1914,Z1914⟩,⟨(R u52 Z2677 52),Z6805,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4018,Z7822,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u22 Z1097 22) u30 30),Z4871,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u100 Z2067 100),(R Z5715 u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2874,Z6950,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),Z4367,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R (R Z5010 u78 78) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2258,Z5795,Z2258,Z2258⟩,⟨(R (R Z3261 u125 125) u128 128),Z7137,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z584,Z4552,Z584,Z584⟩,⟨(R u65 Z1701 65),Z5468,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2450,(R Z5872 u124 124),Z2450,Z2450⟩,⟨Z3572,Z7334,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,Z7612,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z4738 u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1945,(R (R Z5606 u96 96) u124 124),Z1945,Z1945⟩,⟨Z2764,Z6836,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),(R Z4064 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z4892 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5738,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2933 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4412 u93 93),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1391 u123 123),(R Z5030 u78 78),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2336,Z5815,Z2336,Z2336⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4600,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u100 Z1749 100),Z5488,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6367,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3619,(R Z7401 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,Z7659,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z4810,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5624 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z6895,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4103 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u22 (R u20 Z1194 20) 22),(R Z4960 u78 78),(R u22 (R u20 Z1194 20) 22),(R u22 (R u20 Z1194 20) 22)⟩,⟨Z2171,Z5755,Z2171,Z2171⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7054,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z522,(R Z4441 u96 96),Z522,Z522⟩,⟨Z1559,(R (R Z5049 u78 78) u124 124),Z1559,Z1559⟩,⟨(R u62 Z2368 62),(R Z5835 u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,Z7242,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4652,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1793 100),(R Z5508 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2551 121),Z6715,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,(R (R Z7449 u28 28) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R Z7733 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1032 22),Z4850,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u71 Z2021 71),(R Z5642 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,Z6920,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z361 71),Z4330,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4982 u78 78) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2230,Z5774,Z2230,Z2230⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7076,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z550,(R (R Z4463 u96 96) u124 124),Z550,Z550⟩,⟨Z1614,(R Z5434 u96 96),Z1614,Z1614⟩,⟨Z2430,(R Z5855 u124 124),Z2430,Z2430⟩,⟨Z3456,(R Z7283 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z4686 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5553 u93 93),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2632,Z6753,Z2632,Z2632⟩,⟨Z3716,Z7500,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z7581,(R u1 Z14 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z4720,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1922,(R Z5580 u93 93),Z1922,Z1922⟩,⟨Z2719,Z6809,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4026,(R Z7845 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u22 Z1102 22) u30 30),Z4875,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2071,(R Z5723 u124 124),Z2071,Z2071⟩,⟨Z2878,(R Z6961 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4380 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R Z5014 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2267 u36 36),(R Z5800 u124 124),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3328,Z7152,Z3328,Z3328⟩⟩,⟨⟨(R Z594 u108 108),Z4564,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨Z2454,Z6041,Z2454,Z2454⟩,⟨Z3589,(R Z7353 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7633 u28 28),(R u65 Z30 65)⟩,⟨(R u22 (R u20 Z865 20) 22),(R Z4743 u78 78),(R u22 (R u20 Z865 20) 22),(R u22 (R u20 Z865 20) 22)⟩,⟨Z1950,(R Z5611 u96 96),Z1950,Z1950⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6878 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4071 u78 78) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z4897,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2938 57),Z7016,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4418 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5036 u78 78),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5822,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3382,Z7196,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),(R Z4616 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1754 100),Z5494,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2509 57),(R Z6493 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R Z7419 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R Z7696 u28 28),(R u65 Z63 65)⟩,⟨Z969,(R Z4817 u93 93),Z969,Z969⟩,⟨(R u7 Z1992 7),(R (R Z5630 u96 96) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,Z6900,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z333 71),(R Z4112 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1199 20),(R Z4965 u78 78),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5760,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z7059,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z529,(R Z4446 u96 96),Z529,Z529⟩,⟨Z1571,(R (R Z5054 u78 78) u124 124),Z1571,Z1571⟩,⟨Z2406,Z5840,Z2406,Z2406⟩,⟨Z3430,(R Z7248 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4660,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1799 100),(R (R Z5514 u93 93) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2579,Z6719,Z2579,Z2579⟩,⟨Z3689,Z7458,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R Z7740 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u86 86),Z4859,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2032,(R Z5647 u96 96),Z2032,Z2032⟩,⟨Z2858,Z6926,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z365 71),Z4340,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1316 90),(R (R Z4986 u78 78) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5778,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u62 Z3191 62),Z7086,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z557,(R Z4468 u96 96),Z557,Z557⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5438 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2434,Z5859,Z2434,Z2434⟩,⟨Z3471,Z7295,Z3471,Z3471⟩⟩,⟨⟨Z758,Z4694,Z758,Z758⟩,⟨Z1877,(R Z5560 u93 93),Z1877,Z1877⟩,⟨Z2658,(R Z6769 u28 28),Z2658,Z2658⟩,⟨Z3732,Z7504,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R Z7588 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4726,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R (R Z5586 u93 93) u124 124),Z1928,Z1928⟩,⟨Z2735,Z6817,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4032,Z269,Z269⟩,⟨(R u7 Z1137 7),Z4883,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z5729,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u52 Z2897 52),(R Z6972 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z436,(R Z4392 u93 93),Z436,Z436⟩,⟨Z1373,(R Z5018 u78 78),Z1373,Z1373⟩,⟨Z2310,(R Z5805 u124 124),Z2310,Z2310⟩,⟨Z3339,(R Z7167 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z598 u108 108),Z4576,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1734 u36 36),Z5478,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2472,(R Z6063 u28 28),Z2472,Z2472⟩,⟨Z3595,Z7364,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,Z7638,(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4747 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1963,(R (R Z5615 u96 96) u124 124),Z1963,Z1963⟩,⟨(R u62 Z2780 62),Z6887,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4082 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z4901 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z5746,Z2131,Z2131⟩,⟨(R u57 Z2943 57),Z7038,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4427 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),(R (R Z5040 u78 78) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2354 62),(R Z5826 u124 124),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z7203,Z3388,Z3388⟩⟩,⟨⟨Z663,Z4632,Z663,Z663⟩,⟨Z1758,Z5498,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z6533 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7430 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,Z7704,(R u65 Z67 65)⟩,⟨(R u20 Z976 20),(R (R Z4824 u93 93) u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1997 7),(R Z5634 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z6905,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z337 7),(R Z4118 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4971 u78 78) u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2196,(R Z5766 u124 124),Z2196,Z2196⟩,⟨(R u57 Z3029 57),(R Z7064 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z540,(R Z4451 u96 96),Z540,Z540⟩,⟨Z1597,(R Z5423 u93 93),Z1597,Z1597⟩,⟨Z2417,(R Z5845 u124 124),Z2417,Z2417⟩,⟨Z3445,(R Z7254 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4667 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1848 100),(R Z5534 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6733,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3694,(R Z7475 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3992,(R (R Z7763 u28 28) u108 108),(R u100 Z180 100)⟩,⟨(R u22 Z1077 22),Z4863,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2055 u36 36),(R (R Z5652 u96 96) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2863,Z6933,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),Z4354,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1322 90),(R (R Z4990 u78 78) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2243,Z5783,Z2243,Z2243⟩,⟨(R Z3232 u64 64),Z7107,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4528,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),Z5454,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,Z5863,Z2439,Z2439⟩,⟨Z3503,Z7301,Z3503,Z3503⟩⟩,⟨⟨Z772,Z4699,Z772,Z772⟩,⟨Z1897,(R Z5566 u93 93),Z1897,Z1897⟩,⟨(R (R Z2664 u116 116) u123 123),Z6782,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3738,Z7513,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,(R Z7592 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4731 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1939,(R Z5602 u96 96),Z1939,Z1939⟩,⟨Z2744,Z6823,Z2744,Z2744⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4042 u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1145 7),Z4888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6982 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z458,(R Z4403 u93 93),Z458,Z458⟩,⟨Z1381,(R Z5023 u78 78),Z1381,Z1381⟩,⟨Z2320,Z5810,Z2320,Z2320⟩,⟨Z3353,(R Z7178 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z620,(R Z4584 u124 124),Z620,Z620⟩,⟨(R u100 Z1740 100),Z5483,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2480 u64 64),(R Z6217 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3614,Z7389,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z7648 u28 28) u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),(R Z4799 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5619 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z6891 u28 28),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4096 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u22 Z1184 22),(R Z4955 u78 78),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2157,(R Z5750 u124 124),Z2157,Z2157⟩,⟨(R u57 Z2948 57),Z7048,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z515,(R Z4434 u96 96),Z515,Z515⟩,⟨Z1554,(R Z5044 u78 78),Z1554,Z1554⟩,⟨(R u62 Z2362 62),Z5831,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3415,(R Z7217 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z676 u30 30),(R Z4644 u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1788 u36 36),Z5503,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2544 121),Z6589,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,Z7441,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z7719 u108 108),(R u65 Z71 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4832 u96 96),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u71 Z2013 71),(R Z5638 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2850,Z6912,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R (R Z4977 u78 78) u93 93) u124 124),Z1235,Z1235⟩,⟨Z2212,Z5770,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z7071,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z545,(R Z4458 u96 96),Z545,Z545⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5427 u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2426,(R Z5850 u124 124),Z2426,Z2426⟩,⟨Z3451,(R Z7261 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),Z4680,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5544 u93 93),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2613,(R Z6744 u108 108),Z2613,Z2613⟩,⟨Z3710,Z7490,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,(R Z3998 u96 96),Z7788,Z194⟩,⟨(R u22 Z1083 22),Z4867,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2059,Z5711,Z2059,Z2059⟩,⟨Z2868,Z6939,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),Z4360,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5005 u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2249,(R Z5788 u124 124),Z2249,Z2249⟩,⟨Z3257,(R Z7124 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z577,Z4540,Z577,Z577⟩,⟨(R u65 Z1694 65),Z5460,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,(R Z5868 u124 124),Z2444,Z2444⟩,⟨Z3527,(R Z7322 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z780,(R Z4704 u124 124),Z780,Z780⟩,⟨Z1902,(R Z5572 u93 93),Z1902,Z1902⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6794,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3752,Z7521,Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40209 ok40209)
