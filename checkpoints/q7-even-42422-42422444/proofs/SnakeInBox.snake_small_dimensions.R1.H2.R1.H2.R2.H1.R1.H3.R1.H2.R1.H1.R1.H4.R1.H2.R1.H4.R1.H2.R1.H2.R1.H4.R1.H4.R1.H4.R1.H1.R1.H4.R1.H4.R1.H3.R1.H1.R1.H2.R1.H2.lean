import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31472 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126454038577163) (lf 90117) (lf 90117)) (node (lf 101166211170440) (lf 1116978477951549468) (lf 101166211170440) (lf 101166211170440)) (node (lf 182524098150412) (lf 9150612001129799385178) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007251) (lf 8191246156226359771144) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 1117009264881107028) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 7822338320538517733428) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 1103489670241091596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 211114689232992) (lf 8560172032700990390284) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 117108525703317) (lf 1008905282778824756) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 1008906380545622070) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 8560172037099036901396) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 125354527146084) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715013) (lf 126452293746760) (lf 55530236715013) (lf 55530236715013)) (node (lf 66527500755017) (lf 666607513789169672) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506533) (lf 1044946171204288544) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 1026915282100977708) (lf 1335431) (lf 1335431)) (node (lf 1053944579064430763) (lf 963864884029227052) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731143) (lf 1117015861346893920) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 7453151215494289850380) (lf 2007221) (lf 2007221))) (node (node (lf 647185) (lf 1035951066443415563) (lf 647185) (lf 647185)) (node (lf 103915996881045) (lf 9150566944242804670516) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868569) (lf 1103509461987557396) (lf 16711868569) (lf 16711868569)) (node (lf 3326217) (lf 7453160227091591118868) (lf 3326217) (lf 3326217))) (node (node (lf 100615582834835) (lf 102264782520378) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107357) (lf 918836587021303866) (lf 12685107357) (lf 12685107357)) (node (lf 8634112179769926238370) (lf 1130531061228175402) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162431) (lf 891795194289324054) (lf 3162431) (lf 3162431))) (node (node (lf 3422871587) (lf 8264952078723155656732) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 8486511192379956658252) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 6272568599774962565128) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3244399) (lf 7010591501604692099110) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9463472261) (lf 1008906381149601846) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 963864886713696300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101173905) (lf 137997836353544) (lf 15101173905) (lf 15101173905)) (node (lf 16577781943) (lf 909804095509102604) (lf 16577781943) (lf 16577781943))) (node (node (lf 927837191354318982) (lf 136347898544139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 135802102669479) (lf 8264979114614571089974) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853195) (lf 1130525562327777302) (lf 14832853195) (lf 14832853195)) (node (lf 3227927) (lf 6789149498030877360148) (lf 3227927) (lf 3227927))) (node (node (lf 12416393353) (lf 136349643374664) (lf 12416393353) (lf 12416393353)) (node (lf 12819292335) (lf 9150611983537613340730) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 1103489673596534846) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 7231979443291280621590) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 918820090991411228) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575865442438) (lf 981901275455766612) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726061) (lf 738665108900970504) (lf 15906726061) (lf 15906726061)) (node (lf 3187075) (lf 8560118005998136262698) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 128649974579211) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 819754093060210740) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 8781415867995595816972) (lf 2056381) (lf 2056381))) (node (node (lf 1220755) (lf 918828892184739884) (lf 1220755) (lf 1220755)) (node (lf 171527639580724) (lf 918834387998048310) (lf 171527639580724) (lf 171527639580724)) (node (lf 53332690034775) (lf 134706147213344) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 891794094777827348) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 116558434123860) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1026938369496236104) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1103509466953613406) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 891806189405683744) (lf 3359063) (lf 3359063))) (node (node (lf 12282290339) (lf 963856090620674076) (lf 12282290339) (lf 12282290339)) (node (lf 120410416455883) (lf 8486484176279750525014) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 828737101985349640) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 98966248153140) (lf 8191237175415384080440) (lf 98966248153140) (lf 98966248153140))))) (node (node (node (node (lf 155659) (lf 819740903148535836) (lf 155659) (lf 155659)) (node (lf 127555698196616) (lf 8264952087519248678956) (lf 127555698196616) (lf 127555698196616)) (node (lf 112713566560397) (lf 9150639022727563657306) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 8560199052099731406856) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 1008923970718318603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6863008549520194945170) (lf 9150503893848021368884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967038103) (lf 1103512759985618956) (lf 14967038103) (lf 14967038103)) (node (lf 3227907) (lf 8781541968785162420236) (lf 3227907) (lf 3227907))) (node (node (lf 6641530511650192507012) (lf 1116991673835913268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 172627285393450) (lf 9150620988537844842550) (lf 172627285393450) (lf 172627285393450)) (node (lf 1859683) (lf 1103483074916057126) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 8560181044298291658772) (lf 3506485) (lf 3506485))) (node (node (lf 1826975) (lf 1117021360649863274) (lf 1826975) (lf 1826975)) (node (lf 125907840311491) (lf 8265096220299510841420) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621361843598295112) (lf 666607514862911496) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3424615) (lf 7305676355290286866468) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 1116987273641295883) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 94566456295468) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 1053967665586847844) (lf 1827023) (lf 1827023)) (node (lf 8121147479) (lf 675616912067182604) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 123154363039840) (lf 647215) (lf 647215)) (node (lf 34638441930791) (lf 8634085131775761973300) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711950489) (lf 134700240994326) (lf 16711950489) (lf 16711950489)) (node (lf 3260685) (lf 765693303332274196) (lf 3260685) (lf 3260685))) (node (node (lf 6715326495144419672198) (lf 1026922979823222842) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058221) (lf 8265105217603160948794) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339076) (lf 134703462531120) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3350935) (lf 738672805482364950) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 810733703289798684) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 8486529206778466173004) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355938164155175485482) (lf 7305586267904576503816) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359091) (lf 8191183122324250886182) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 102259413696523) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 8121147449) (lf 7305649320498383061004) (lf 8121147449) (lf 8121147449))) (node (node (lf 3288473613) (lf 918820096091717660) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 918834384642572342) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 134701180551200) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 7453232284685629177876) (lf 3375389) (lf 3375389))) (node (node (lf 12550643859) (lf 981896879154085964) (lf 12550643859) (lf 12550643859)) (node (lf 12819341497) (lf 9150639005135377612858) (lf 12819341497) (lf 12819341497)) (node (lf 56631493189671) (lf 1103503967650562116) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 8191237156723686408214) (lf 3342667) (lf 3342667))) (node (node (lf 15369412773) (lf 7896125283639350624284) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 9150593983432754987092) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 8781388844198808289288) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 8560181056392919564330) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188959098322862084) (lf 954875280248963148) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1369121227842879504) (lf 837768491569725492) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681647124) (lf 1130531058946473992) (lf 186922681647124) (lf 186922681647124)) (node (lf 1941725) (lf 999876089398820876) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 1008900884732313644) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 8486457137089800208438) (lf 1515703) (lf 1515703)) (node (lf 69825364451407) (lf 1103475378200330276) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 1071938082557001748) (lf 3195179) (lf 3195179))) (node (node (lf 12684861589) (lf 1117010365533585494) (lf 12684861589) (lf 12684861589)) (node (lf 14161600707) (lf 1117012562409111624) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 5534653800828964536328) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 108856349163552) (lf 3440987) (lf 3440987))) (node (node (lf 127005875298467) (lf 8412724189696705167388) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 1008923972731666518) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941737) (lf 7231952413996934955016) (lf 1941737) (lf 1941737)) (node (lf 10201653320) (lf 8560181064089500958776) (lf 10201653320) (lf 10201653320))))) (node (node (node (node (lf 548883) (lf 1026906486007955484) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 810742499382820908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 8634103170363527299168) (lf 14832738445) (lf 14832738445)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371))) (node (node (lf 112711552966797) (lf 117656200593419) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112869908) (lf 8634031088580233429044) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804653068487) (lf 1103473178103300116) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 8560289126291302236172) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 954863186761908278) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107371) (lf 1116992771602710582) (lf 12685107371) (lf 12685107371)) (node (lf 15504023779) (lf 1103490771497566246) (lf 15504023779) (lf 15504023779)) (node (lf 3178809) (lf 8781559987581718446100) (lf 3178809) (lf 3178809))) (node (node (lf 1297054836638056464) (lf 8264916049926136627228) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840311429) (lf 954875279644983372) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908967) (lf 7305577260705321746440) (lf 1908967) (lf 1908967)) (node (lf 3342697) (lf 7231952429390097743908) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 954862082686615563) (lf 1409359877) (lf 1409359877)) (node (lf 1351104630041640972) (lf 8486421102795223040044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1117021358905032810) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 6789077436038792790028) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 9150611980239078457396) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475983000) (lf 1130494776001740822) (lf 136354475983000) (lf 136354475983000)) (node (lf 3244303) (lf 1044916484389994516) (lf 3244303) (lf 3244303))) (node (node (lf 7896026205551422750854) (lf 112160387203144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 9150566947541339553850) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 134705073340464) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 7231871356900223533078) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 8264961085922410414108) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 9150621000632472748108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234498250) (lf 8781325793804024987656) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539315) (lf 8191237165519779430438) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221666949) (lf 1116994970222805003) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 8486529189186280128556) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 137997836484616) (lf 5839151171) (lf 5839151171)) (node (lf 16712130745) (lf 6789149493632830849036) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 1008892088639291420) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1116992771199664182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 138000118136864) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 765693303735009300) (lf 3178785) (lf 3178785))) (node (node (lf 14698373279) (lf 1117004867975446604) (lf 14698373279) (lf 14698373279)) (node (lf 1556664) (lf 1117004865827602504) (lf 1556664) (lf 1556664)) (node (lf 108203214782563847118798886) (lf 1130514570432561222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 8191246163922941165590) (lf 3490125) (lf 3490125))) (node (node (lf 30239724199971) (lf 918820094346887196) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101532526851584983048) (lf 9150611997831264501844) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69826438324327) (lf 7305658325498614562824) (lf 69826438324327) (lf 69826438324327)) (node (lf 117656804573195) (lf 891813885987192880) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1188989885118226438) (lf 1026932874287022156) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3691421747) (lf 918833285130944564) (lf 3691421747) (lf 3691421747)) (node (lf 14832804037) (lf 1103464381473275916) (lf 14832804037) (lf 14832804037)) (node (lf 8523735135) (lf 8191183108030599725068) (lf 8523735135) (lf 8523735135))) (node (node (lf 1220629) (lf 1116987275789402156) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 8265105215404137693238) (lf 1515701) (lf 1515701)) (node (lf 122610245099727) (lf 1103489671851704356) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457325) (lf 8560117993903508357140) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 1035947771264024666) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1117015860944044104) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 630578717843881992) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162463) (lf 1044936275599491104) (lf 3162463) (lf 3162463))) (node (node (lf 15637733541) (lf 1008892086894460956) (lf 15637733541) (lf 15637733541)) (node (lf 1053962173398221003) (lf 9150621006130030886998) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 974899) (lf 8560117987306438590472) (lf 974899) (lf 974899)) (node (lf 116558433779723) (lf 8191246189211708604484) (lf 116558433779723) (lf 116558433779723))))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 9150422824656682041388) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 9150621011627589025888) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 6789068428839538032652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828892453732493) (lf 119855223881739) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 99517816152213) (lf 8265105214304626065460) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711868629) (lf 1103486372243030036) (lf 16711868629) (lf 16711868629)) (node (lf 3211529) (lf 6789077440436839301140) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 1026920780799967286) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150620029098) (lf 102263037689914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772475619) (lf 1130534359494672422) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 82466593570838) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 774704906270769180) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 963882478899740748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016101) (lf 8781316786604770230280) (lf 16712016101) (lf 16712016101)) (node (lf 3457387) (lf 8560289139485441769508) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 1116991672695062580) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 8634031084182186917932) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101190349) (lf 1130484879457419272) (lf 15101190349) (lf 15101190349)) (node (lf 16712130791) (lf 8191029985643268849676) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 1117019159478976523) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 9150639001836842729524) (lf 101717107957911) (lf 101717107957911)) (node (lf 190221820584018) (lf 1103486372377247766) (lf 190221820584018) (lf 190221820584018)) (node (lf 3195157) (lf 8191093040436098662420) (lf 3195157) (lf 3195157))) (node (node (lf 12416393367) (lf 123155503644744) (lf 12416393367) (lf 12416393367)) (node (lf 11732696719070564040734) (lf 8634085135074296856634) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9003074085041039229092) (lf 1103489673193881656) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 7231952421693516349462) (lf 3342663) (lf 3342663))) (node (node (lf 10773348927598900822020) (lf 8264979100320919928860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023109831) (lf 1117004866230616140) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444022773874507946) (lf 891787497707929608) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3449251) (lf 891806189405732906) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 123154362794056) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1035922480751755308) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1103489669972656136) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 7305676342096147333132) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 1116978479696379932) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8412634131997808754742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 134703462531104) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 8560054943508725055508) (lf 3195173) (lf 3195173))) (node (node (lf 119859250970780) (lf 1026937273474383956) (lf 119859250970780) (lf 119859250970780)) (node (lf 5033730115) (lf 1117009263874179144) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 1130534361642156102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 891802890870751264) (lf 3424597) (lf 3424597))) (node (node (lf 10846928735012479320070) (lf 954848891365916700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 9150639019429028773972) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 6789167505832317108232) (lf 16040943823) (lf 16040943823)) (node (lf 85772108619804) (lf 1044942872669356080) (lf 85772108619804) (lf 85772108619804)))) (node (node (node (lf 684626317392527492) (lf 963886877550231636) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550840499) (lf 1026919677798449204) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1103473177566429196) (lf 1761367) (lf 1761367)) (node (lf 14093884494345342271550) (lf 8560145011103226118156) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 86321931657363) (lf 918833290231250996) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515673) (lf 9150566945342316298294) (lf 1515673) (lf 1515673)) (node (lf 1008928926708973726) (lf 1103492970386636836) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211569) (lf 8560145015501272629268) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 1053965468308422752) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 1117018059967332424) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 7453115184498247565320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 1044942872669356064) (lf 3375461) (lf 3375461))) (node (node (lf 12416491657) (lf 9150620974244193681436) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 8412724223781565628506) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 7453367386077380771848) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123155503964256) (lf 8560289158177139441734) (lf 123155503964256) (lf 123155503964256)))))) (node (node (node (node (node (lf 155653) (lf 136349643497592) (lf 155653) (lf 155653)) (node (lf 127555698213028) (lf 810742495758942252) (lf 127555698213028) (lf 127555698213028)) (node (lf 13758980293) (lf 1026940570264436826) (lf 13758980293) (lf 13758980293)) (node (lf 2007219) (lf 8560181037701221892104) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 1117009263874179083) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 1103490769752735756) (lf 14430134471) (lf 14430134471)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190661) (lf 1026919681288339508) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414164371814629418) (lf 8486529194683838267446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338081) (lf 1130496976098770982) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 8781532965983954173972) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 1053968766843306086) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1117021358502264904) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 6051198663690790535176) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 1044957166320730144) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 1053936879865249836) (lf 1597575) (lf 1597575)) (node (lf 1053944578930204834) (lf 1008900880974020652) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 8191020978444014092300) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 1053965465221333003) (lf 253963) (lf 253963)) (node (lf 9002857885867424759972) (lf 981883683269722164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 1130531059751780372) (lf 16711950549) (lf 16711950549)) (node (lf 3178765) (lf 8191029990041315360788) (lf 3178765) (lf 3178765))) (node (node (lf 100615985504407) (lf 954865385785163834) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548469) (lf 8265096210403906191418) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 999881586956828694) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 8412526031313100505116) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 8634085144969901506636) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098538) (lf 675614714117668872) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3285391) (lf 7231952430489609371686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 1008906378532012043) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679505) (lf 1103472077786349576) (lf 1679505) (lf 1679505)) (node (lf 16577650871) (lf 999876089398689804) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 774704908015599644) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 8486340043499488362550) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070923) (lf 1103509462121775126) (lf 14967070923) (lf 14967070923)) (node (lf 3277079) (lf 7010510426915794632724) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 10201579592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 1026922978078392378) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616135) (lf 1103490773108179006) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 7305766419586253045782) (lf 3195211) (lf 3195211))) (node (node (lf 11611185285) (lf 1008892084880998428) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 8412724220483030745172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 6789140484234552836104) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 7305766430581369323562) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 136348502523976) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 8264961099116549947444) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1103503963624030216) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 882782497342357516) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 954857689203769388) (lf 12013707411) (lf 12013707411)) (node (lf 171531867463734) (lf 7896161326730020814902) (lf 171531867463734) (lf 171531867463734)) (node (lf 69825498701915) (lf 138004682096672) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 909808493555744788) (lf 3309863) (lf 3309863))) (node (node (lf 156132798865428) (lf 981902376712224854) (lf 156132798865428) (lf 156132798865428)) (node (lf 14161584323) (lf 1117010363385823304) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1103512765488545886) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 909820588183601184) (lf 3424599) (lf 3424599))) (node (node (lf 12282355879) (lf 8265123215508996046876) (lf 12282355879) (lf 12282355879)) (node (lf 129206509478091) (lf 9150566962934502342742) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040960233) (lf 882780298319101960) (lf 16040960233) (lf 16040960233)) (node (lf 100065759780918) (lf 8560172056890246201400) (lf 100065759780918) (lf 100065759780918))))) (node (node (node (node (lf 286731) (lf 963856087935844363) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 8412526040109193527340) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 1053962168028708954) (lf 14832738501) (lf 14832738501)) (node (lf 2023603) (lf 8560289124092278980616) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 1026938371845161046) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 918833288486420532) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 1130534357749841932) (lf 16577650887) (lf 16577650887)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619))) (node (node (lf 7822122132367603810436) (lf 98966248079412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105016045559979) (lf 1035927978309894198) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 1130504672680280102) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8781541973183208931348) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 128653062029418) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 8486457149184428113996) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 6789068426640514777096) (lf 15638257893) (lf 15638257893)) (node (lf 3457383) (lf 8560054952304818077732) (lf 3457383) (lf 3457383)))) (node (node (node (lf 873787397950718084) (lf 94566456066059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1117018060370149476) (lf 1958095) (lf 1958095)) (node (lf 8121147447) (lf 6051207673089068548108) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 123153758814219) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638441930775) (lf 9150593965840568942644) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354475983060) (lf 137998775877654) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293453) (lf 891794094777696276) (lf 3293453) (lf 3293453))) (node (node (lf 7895918115861830975622) (lf 1035930179077980218) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058205) (lf 9150548933142830039098) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727339044) (lf 138001997414448) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3547567) (lf 7231862349700968775702) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 7527091322972686172188) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8634103159368411021388) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 7453160220494521352200) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391859) (lf 8560118003799113007142) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 954865381221548043) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1103475376321282056) (lf 5839167571) (lf 5839167571)) (node (lf 8121032761) (lf 8191093036038052151308) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214731785) (lf 954848893110747164) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 963870381587365942) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853205) (lf 137999715434528) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 8191102047635353419796) (lf 3440925) (lf 3440925))) (node (node (lf 14698127507) (lf 1026932875427872844) (lf 14698127507) (lf 14698127507)) (node (lf 12752224440) (lf 1053944575842664506) (lf 12752224440) (lf 12752224440)) (node (lf 61029808136231) (lf 1103509465208782916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 8560172038198548529174) (lf 3375437) (lf 3375437))) (node (node (lf 15369281669) (lf 8265060165114212745244) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 1008922873220038740) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 747672308155727880) (lf 15906676909) (lf 15906676909)) (node (lf 3178881) (lf 8191264189316566958122) (lf 3178881) (lf 3178881)))) (node (node (node (lf 9740205138888510980100) (lf 963882479503720524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369121227842879504) (lf 8264979113515059462196) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531270608053633044) (lf 1103512759717183496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 1044912086343614476) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 1026915283241828396) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 8634031089679745056822) (lf 12416639129) (lf 12416639129)) (node (lf 105784551419033653416149022) (lf 1130496975964553252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7231952420594004721684) (lf 3309867) (lf 3309867))) (node (node (lf 14832345237) (lf 117657945751638) (lf 14832345237) (lf 14832345237)) (node (lf 15235342531) (lf 119855223881800) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 630578716770140168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 882806686598234144) (lf 3473755) (lf 3473755))) (node (node (lf 8486322024707295297670) (lf 8486511165991677591580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 9150611998930776129622) (lf 129207314768067) (lf 129207314768067)) (node (lf 15973843176) (lf 7305739390291907379208) (lf 15973843176) (lf 15973843176)) (node (lf 112160387686476) (lf 8781541992974418231352) (lf 112160387686476) (lf 112160387686476))))) (node (node (node (node (lf 548899) (lf 1116978478555529244) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 7527091331768779194412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 9150612004428334268512) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 774704907479523460) (lf 1008926169741606923) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976533143) (lf 1103475377126588436) (lf 122609976533143) (lf 122609976533143)) (node (lf 3350935) (lf 8781695091172493295628) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957885309060) (lf 963870386016665654) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819325107) (lf 963872580610621498) (lf 12819325107) (lf 12819325107)) (node (lf 15772459235) (lf 1130512369261789222) (lf 15772459235) (lf 15772459235)) (node (lf 3277113) (lf 8560289130689348747284) (lf 3277113) (lf 3277113))) (node (node (lf 10625756950164884652048) (lf 8412490002516081475612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 8412679180088710447180) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 7453151213295266594824) (lf 16712016103) (lf 16712016103)) (node (lf 3359083) (lf 8560118002699601379364) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 963869282075574283) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 9150503889449974857772) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 1103458883646619656) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 1117018059967332363) (lf 1695889) (lf 1695889)) (node (lf 93696104730989123407855654) (lf 1026919679543509044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354475966616) (lf 1130496975025029142) (lf 136354475966616) (lf 136354475966616)) (node (lf 3260687) (lf 1071938082556870676) (lf 3260687) (lf 3260687))) (node (node (lf 10268893333) (lf 116558433779784) (lf 10268893333) (lf 10268893333)) (node (lf 11732412989545260630046) (lf 981886981804605498) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307766132933) (lf 138004279394352) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 7305658333195195957270) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 8486322014807327686684) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1035940072937799756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234498218) (lf 74770012176392) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3252619) (lf 8560172046994641551398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 102263037575179) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 1103483072902791176) (lf 14430150867) (lf 14430150867)) (node (lf 16712016057) (lf 7305658327697637818380) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187981) (lf 1026906487148806172) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 100064014434358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 16442064928) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 6789167512429386874900) (lf 3211553) (lf 3211553))) (node (node (lf 14698373267) (lf 112160387612748) (lf 14698373267) (lf 14698373267)) (node (lf 1540280) (lf 112158642372680) (lf 1540280) (lf 1540280)) (node (lf 108203214755541699262988326) (lf 1103503967784779846) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539277) (lf 8560181045397803286550) (lf 3539277) (lf 3539277))) (node (node (lf 56628003266595) (lf 8265096193911231774748) (lf 56628003266595) (lf 56628003266595)) (node (lf 1477237857281687560) (lf 1026937271729553492) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 61030076833839) (lf 7453232278088559411208) (lf 61030076833839) (lf 61030076833839)) (node (lf 123154362793995) (lf 1044936275599491120) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 9731907717) (lf 1026932871938015243) (lf 9731907717) (lf 9731907717)) (node (lf 3959857203) (lf 954862082686779444) (lf 3959857203) (lf 3959857203)) (node (lf 14832803989) (lf 134699569905676) (lf 14832803989) (lf 14832803989)) (node (lf 8523735103) (lf 8560117989505461846028) (lf 8523735103) (lf 8523735103))) (node (node (lf 46732801187861) (lf 94568201568300) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 9150548930943806783542) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 1130511269615927332) (lf 122610245099679) (lf 122610245099679)) (node (lf 3506477) (lf 8781478922788425629716) (lf 3506477) (lf 3506477))) (node (node (lf 121506572181645) (lf 1117012564556841050) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 123153758814280) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 6789032397843495747592) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3318163) (lf 891817184522125344) (lf 3318163) (lf 3318163))) (node (node (lf 12416508041) (lf 8486529180390187106332) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173263995074) (lf 1035945570495938646) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811091) (lf 8781478916191355863048) (lf 811091) (lf 811091)) (node (lf 117657945825366) (lf 8560181070686570725444) (lf 117657945825366) (lf 117657945825366))))) (node (node (node (node (lf 1335429) (lf 918828887084204043) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 837764097147093036) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 1035951068054077536) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7010429357724455305228) (lf 2040053) (lf 2040053))) (node (node (lf 918828892453707908) (lf 1026943869403299936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447589) (lf 9150548929844295155764) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150809) (lf 1103489670777962516) (lf 14430150809) (lf 14430150809)) (node (lf 3227913) (lf 7010438369321756573716) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044682629126) (lf 1035927980054724662) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548475) (lf 8265060181606887161914) (lf 1548475) (lf 1548475)) (node (lf 15504007363) (lf 134701583302698) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 828744798566613014) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 7527082315773431414812) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 8486484170782192386124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040041) (lf 675614713043927048) (lf 2040041) (lf 2040041)) (node (lf 3506539) (lf 6789167522324991524902) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 1116991671687872523) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695949) (lf 1103464381204840456) (lf 1695949) (lf 1695949)) (node (lf 16712130775) (lf 8559964867118130970636) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433759) (lf 126452897923174) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 1053941277307781172) (lf 105015777091751) (lf 105015777091751)) (node (lf 190221820584010) (lf 1103489670912180246) (lf 190221820584010) (lf 190221820584010)) (node (lf 3227925) (lf 8560027921910960783380) (lf 3227925) (lf 3227925))) (node (node (lf 101715094446217) (lf 125354526933064) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 9150593969139103825978) (lf 12819325111) (lf 12819325111)) (node (lf 9003056068993060733092) (lf 1103490772705525816) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408201) (lf 7305739397988488773654) (lf 3408201) (lf 3408201))) (node (node (lf 11611185315) (lf 8486340029205837201436) (lf 11611185315) (lf 11611185315)) (node (lf 963883583311200390) (lf 9150548947436481200212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941739) (lf 909801896485847048) (lf 1941739) (lf 1941739)) (node (lf 3473785) (lf 1044928579018031146) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 123151745351691) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 9150638997438796218412) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1103490769484300296) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 7453250294686092181516) (lf 2056379) (lf 2056379))) (node (node (lf 3422740499) (lf 85772108546076) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 8486421108292781178934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 134705073340448) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 828743699055116308) (lf 3162407) (lf 3162407))) (node (node (lf 119859250954386) (lf 1035944472729141332) (lf 119859250954386) (lf 119859250954386)) (node (lf 5033746499) (lf 116556688949320) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 1103503968053215306) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473749) (lf 828753594659684384) (lf 3473749) (lf 3473749))) (node (node (lf 10847144907794593103878) (lf 8043744272225569259548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1053958869493825620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 7305676339897124077576) (lf 16040943791) (lf 16040943791)) (node (lf 85772107743243) (lf 999907975236206640) (lf 85772107743243) (lf 85772107743243)))) (node (node (node (lf 106507) (lf 963886874261880843) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 1035926877187407924) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 1103475376589717516) (lf 52232641470487) (lf 52232641470487)) (node (lf 1040505) (lf 7305793435686459179020) (lf 1040505) (lf 1040505))) (node (node (lf 117108257235091) (lf 954862087250280500) (lf 117108257235091) (lf 117108257235091)) (node (lf 2039993) (lf 981884782781349942) (lf 2039993) (lf 2039993)) (node (lf 1008928926708908190) (lf 1130514568150859812) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 1117015863091724384) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 125352782102600) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 8190984947447971807240) (lf 1908841) (lf 1908841)) (node (lf 3391845) (lf 909835981346619424) (lf 3391845) (lf 3391845))) (node (node (lf 15637880997) (lf 1035913684658733084) (lf 15637880997) (lf 15637880997)) (node (lf 182524098199620) (lf 8486511200076538052698) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023669) (lf 8191237149027105013768) (lf 2023669) (lf 2023669)) (node (lf 123155503644683) (lf 8560289160376162697290) (lf 123155503644683) (lf 123155503644683)))))) (node (node (node (node (node (lf 286725) (lf 10201653374) (lf 286725) (lf 286725)) (node (lf 127554490237064) (lf 7527082324569524437036) (lf 127554490237064) (lf 127554490237064)) (node (lf 14832738507) (lf 9150621008329054142554) (lf 14832738507) (lf 14832738507)) (node (lf 2056439) (lf 8781541966586139164680) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 116556688949259) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 8412634130898297126964) (lf 12550824099) (lf 12550824099)) (node (lf 14967038151) (lf 1103492968776024076) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 8191246158425383026700) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 1035926880543096884) (lf 117108257235077) (lf 117108257235077)) (node (lf 172627486793778) (lf 9150611981338590085174) (lf 172627486793778) (lf 172627486793778)) (node (lf 1843423) (lf 134701314867238) (lf 1843423) (lf 1843423)) (node (lf 3424565) (lf 7453376399873705295892) (lf 3424565) (lf 3424565))) (node (node (lf 1302679) (lf 1117019161626607718) (lf 1302679) (lf 1302679)) (node (lf 97926090784102505085681668) (lf 128651317035080) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757368004680) (lf 6124985639985762959368) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359079) (lf 6789149506826970382372) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 1053936877918584843) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 1026915279751938092) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695947) (lf 1035953267077333092) (lf 1695947) (lf 1695947)) (node (lf 8523817079) (lf 8559955859918876213260) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 1117015861950873696) (lf 385035) (lf 385035)) (node (lf 9002857885867424759956) (lf 8412724202890844700724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239449) (lf 1103512760522489876) (lf 15101239449) (lf 15101239449)) (node (lf 3195149) (lf 8559964871516177481748) (lf 3195149) (lf 3195149))) (node (node (lf 118209782161559) (lf 963872585039921210) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548461) (lf 9150539925943575281722) (lf 1548461) (lf 1548461)) (node (lf 57731139264581) (lf 138001057775664) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277119) (lf 1044917583901622294) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 8486313007608072929308) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 9150593979034708475980) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545428901930) (lf 6789077433839769534472) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3309935) (lf 7305739406784581795878) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 1116992771199516683) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 981879285223211052) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843345) (lf 1130493675550572552) (lf 1843345) (lf 1843345)) (node (lf 1117028512710705334) (lf 6789140486433576091660) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1140957193) (lf 819740904289386524) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569931) (lf 1103512760656707606) (lf 14698569931) (lf 14698569931)) (node (lf 3293463) (lf 7231871355800711905300) (lf 3293463) (lf 3293463))) (node (node (lf 10671595667) (lf 954875281389813836) (lf 10671595667) (lf 10671595667)) (node (lf 105015911309487) (lf 9150620990736868098106) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616103) (lf 1103490773510832196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 8191210135125922136086) (lf 3244363) (lf 3244363))) (node (node (lf 15369347237) (lf 1116978477548503068) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 8486511196778003169364) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941709) (lf 7231862342004387381256) (lf 1941709) (lf 1941709)) (node (lf 3416479) (lf 8560145027595900534826) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 9060728904) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 9150404814656219037748) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 891789696731316236) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 963864888458526764) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 8043735279319965663286) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 1103473179177041956) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 999880487445331988) (lf 3326247) (lf 3326247))) (node (node (lf 156132597465100) (lf 1035945572240769110) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235326147) (lf 117656200593480) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 1130534363252768862) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 101158828245024) (lf 3490135) (lf 3490135))) (node (node (lf 15503581351) (lf 9150566931048665137180) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 981902374967394390) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958125) (lf 891787497708060680) (lf 1958125) (lf 1958125)) (node (lf 102264783036474) (lf 8781532985775163473976) (lf 102264783036474) (lf 102264783036474))))) (node (node (node (node (lf 548875) (lf 981870489734168604) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 8486313016404165951532) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480325) (lf 1117012562812010586) (lf 15906480325) (lf 15906480325)) (node (lf 2056419) (lf 5534689831825006821388) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 1035945571099918422) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 8265096207105371308084) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 134700106776596) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 8560199054298754662412) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957885309074) (lf 100065759264822) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819341499) (lf 9150639002936354357302) (lf 12819341499) (lf 12819341499)) (node (lf 7181475939) (lf 1103486373450989606) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8191264177221939052564) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 136349643423864) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 8634031101774372962380) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 7010429355525432049672) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506535) (lf 891802890870849572) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1089541) (lf 98960878764043) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 9150639029324633423974) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 6124994649384040972300) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 1035953267681312868) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 1008905281033994292) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159665344664) (lf 1130493676490096662) (lf 123159665344664) (lf 123159665344664)) (node (lf 3162383) (lf 909808493555613716) (lf 3162383) (lf 3162383))) (node (node (lf 7896026202252887867526) (lf 1116994972370796602) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12684992669) (lf 963872583295090746) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 134703730999344) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 8560027923010472411158) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 7822239228152575868956) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9150611993433217990732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 8191029983444245594120) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424627) (lf 8781478932684030279718) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 963872580610506763) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1130496974085505032) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264484920) (lf 8560027917512914272268) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3288473609) (lf 963856092365504540) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 1008906378532159542) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853197) (lf 134701314785312) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 8560036929110215540756) (lf 3490077) (lf 3490077))) (node (node (lf 14698373277) (lf 1035940074682630220) (lf 14698373277) (lf 14698373277)) (node (lf 12752224440) (lf 1116994970625966138) (lf 12752224440) (lf 12752224440)) (node (lf 65427854647335) (lf 1103512763743715396) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440973) (lf 8781532967083465801750) (lf 3440973) (lf 3440973))) (node (node (lf 8412526040113556504708) (lf 8412634117704157593628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477237857281687620) (lf 8486529211176512684116) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906480301) (lf 6789149491433807593480) (lf 15906480301) (lf 15906480301)) (node (lf 10201653259) (lf 8560199070791429079082) (lf 10201653259) (lf 10201653259)))) (node (node (node (lf 9740205138888510980100) (lf 963882476215304203) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 167129056133136) (lf 9150422829054728552500) (lf 167129056133136) (lf 167129056133136)) (node (lf 186922681532436) (lf 1103463281961631756) (lf 186922681532436) (lf 186922681532436)) (node (lf 1810621) (lf 7231952416195958210572) (lf 1810621) (lf 1810621))) (node (node (lf 1466515) (lf 1035922482496585772) (lf 1466515) (lf 1466515)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424395685918) (lf 134701180649508) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375405) (lf 7305739396888977145876) (lf 3375405) (lf 3375405))) (node (node (lf 12684861581) (lf 1008926173499752538) (lf 12684861581) (lf 12684861581)) (node (lf 14161633475) (lf 1026943867054456904) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 6051162634893771505672) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 891813885987192864) (lf 3490139) (lf 3490139))) (node (node (lf 12416508069) (lf 8634085118581622439964) (lf 12416508069) (lf 12416508069)) (node (lf 981897982156300482) (lf 1026938371241181270) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974947) (lf 7453313342881852227592) (lf 974947) (lf 974947)) (node (lf 112160387203083) (lf 8560199078488010473528) (lf 112160387203083) (lf 112160387203083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548142603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 9150404810258172526636) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 1026943868799320160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 918820095555379332) (lf 1117012563415990362) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1387139475112755220) (lf 954862085505450036) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798001593970114710) (lf 134700106907668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 6272568606372032331796) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 981884784526180406) (lf 1237015) (lf 1237015)) (node (lf 12819325099) (lf 1008908577555415098) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 738672804677025814) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 8486276978811053899804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276964839618) (lf 8486466156383682871372) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712016101) (lf 8191020976244990836744) (lf 16712016101) (lf 16712016101)) (node (lf 3391851) (lf 8191246171619522560036) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 1026919677798285323) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 918828890439909420) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1130480481410842632) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 125352782102539) (lf 1302663) (lf 1302663)) (node (lf 93696104730989123407855638) (lf 9150620987438333214772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 134700241125398) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 6789140490831622602772) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462601) (lf 117657945423944) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732696719070832541726) (lf 8412724206189379584058) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 128108474179749) (lf 134706147213360) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 7231889371298733047830) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 9150639015030982262860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 828737101985218568) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375481) (lf 8191246172719034187814) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 112159246352456) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 1026915281496997932) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 1130504670667014152) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933496) (lf 7453232280287582666764) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187977) (lf 1035913686403563548) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 7822338321638029361206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 16844718112) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 7231889370199221420052) (lf 3244321) (lf 3244321))) (node (node (lf 102265185861778) (lf 963886878691082324) (lf 102265185861778) (lf 102265185861778)) (node (lf 1597507) (lf 1008922871206674504) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 1103509465343000646) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375445) (lf 8560199059796312801302) (lf 3375445) (lf 3375445))) (node (node (lf 56628540137507) (lf 8634031075386093895708) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477237857281671176) (lf 9150621005030519259220) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13503516619794991923246) (lf 8560036922513145774088) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 136348502523915) (lf 1044939574134423600) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 10268778629) (lf 1053954470104891403) (lf 10268778629) (lf 10268778629)) (node (lf 3959873587) (lf 963869282075738164) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 1103472078054785036) (lf 14295802005) (lf 14295802005)) (node (lf 8523604031) (lf 7231979437793722482700) (lf 8523604031) (lf 8523604031))) (node (node (lf 10182836931262867980292) (lf 819754098428919860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 963870384271835190) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708973774) (lf 1103490771363348516) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522861) (lf 7305766418486741418004) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651824268) (lf 119856969007194) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 46734143692867) (lf 1035953265466703944) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 7231754255613330292744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342687) (lf 891820483057057824) (lf 3342687) (lf 3342687))) (node (node (lf 15637880999) (lf 9150611967044938924060) (lf 15637880999) (lf 15637880999)) (node (lf 1053962173398212802) (lf 9150639020528540401750) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 811059) (lf 7305766411889671651336) (lf 811059) (lf 811059)) (node (lf 117657945423883) (lf 8560289157077627813956) (lf 117657945423883) (lf 117657945423883))))) (node (node (node (node (lf 1597573) (lf 954857688062918700) (lf 1597573) (lf 1597573)) (node (lf 837765199746654370) (lf 918828887084433452) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449731147) (lf 9150639026026098540640) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 7231790286609372577804) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 1026943867054456843) (lf 139275) (lf 139275)) (node (lf 103916265447573) (lf 963869284760207412) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950551) (lf 1103490770289606676) (lf 16711950551) (lf 16711950551)) (node (lf 3260681) (lf 7231799298206673846292) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044239291965446) (lf 1116992773347541046) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107381) (lf 8486421110491804434490) (lf 12685107381) (lf 12685107381)) (node (lf 15504007331) (lf 138000118186026) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 855766396733489174) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 7822230220953321111580) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 6051207670890045292552) (lf 1925227) (lf 1925227)) (node (lf 3539307) (lf 828753594659766310) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630683653) (lf 98965107228724) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 954857687458938924) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843407) (lf 1130485978969063432) (lf 1843407) (lf 1843407)) (node (lf 16712130743) (lf 8781325796003048243212) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 126452293746699) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 1116991672091082804) (lf 105015777091735) (lf 105015777091735)) (node (lf 190221619183690) (lf 1103490770423824406) (lf 190221619183690) (lf 190221619183690)) (node (lf 3162391) (lf 6272640663966070390804) (lf 3162391) (lf 3162391))) (node (node (lf 10268876937) (lf 126454038577224) (lf 10268876937) (lf 10268876937)) (node (lf 12819325103) (lf 1008908579568877626) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1130512370469748792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 8191183113528157863958) (lf 3457353) (lf 3457353))) (node (node (lf 12148056227) (lf 9150422815860589019164) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177349128326) (lf 963886876946251860) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726117) (lf 1044909887320227848) (lf 15906726117) (lf 15906726117)) (node (lf 3506553) (lf 7231952432688632627242) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 125353386082376) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1053936879261270060) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1130512367248523272) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 8191120057635816423436) (lf 2056429) (lf 2056429))) (node (node (lf 5570224147) (lf 810742501127651372) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 8633995060882726027318) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 138003608223776) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211559) (lf 855765297221992468) (lf 3211559) (lf 3211559))) (node (node (lf 119859250970770) (lf 1053958871238656084) (lf 119859250970770) (lf 119859250970770)) (node (lf 6644392003) (lf 981902372551442504) (lf 6644392003) (lf 6644392003)) (node (lf 135805324288199) (lf 1103512764146368586) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 882796790993436704) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912193109417990) (lf 8265105201110486532124) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 1117009264277127252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 7453250292487068925960) (lf 16040911055) (lf 16040911055)) (node (lf 94568201642028) (lf 1044946171204288560) (lf 94568201642028) (lf 94568201642028)))) (node (node (node (lf 352267) (lf 1008922873824018516) (lf 352267) (lf 352267)) (node (lf 12148170899) (lf 1116991671688036404) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 134699570036748) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040481) (lf 7453367388276404027404) (lf 1040481) (lf 1040481))) (node (node (lf 117108525670547) (lf 963869286505037876) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622809) (lf 8486511180285328752694) (lf 16711622809) (lf 16711622809)) (node (lf 1008928926440472734) (lf 1103503965503078436) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260721) (lf 7453367392674450538516) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 123155503890528) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1053968763756265544) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 8559919828922833928200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 999907975236206624) (lf 3424613) (lf 3424613))) (node (node (lf 15637717129) (lf 9150638988642703196188) (lf 15637717129) (lf 15637717129)) (node (lf 182524098199564) (lf 9150593986731289870426) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056437) (lf 8560172030501967134728) (lf 2056437) (lf 2056437)) (lf 125354527219812))))) (node (node (node (node (node (lf 548869) (lf 10201579531) (lf 548869) (lf 548869)) (node (lf 127555698213000) (lf 7822230229749414133804) (lf 127555698213000) (lf 127555698213000)) (node (lf 13758980237) (lf 1035947769519194202) (lf 13758980237) (lf 13758980237)) (node (lf 2023651) (lf 8191264170624869285896) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 1008923973335646294) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 8486421107193269551156) (lf 12550824083) (lf 12550824083)) (node (lf 16577716439) (lf 1103503963892465676) (lf 16577716439) (lf 16577716439)) (node (lf 3195139) (lf 8560181039900245147660) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 1053941279052611636) (lf 117110136348821) (lf 117110136348821)) (node (lf 172627486793770) (lf 1026920779055136822) (lf 172627486793770) (lf 172627486793770)) (node (lf 1843421) (lf 137999849750566) (lf 1843421) (lf 1843421)) (node (lf 3473717) (lf 8191246162823429537812) (lf 3473717) (lf 3473717))) (node (node (lf 1564831) (lf 126454038773862) (lf 1564831) (lf 1564831)) (node (lf 117111747289283) (lf 136347898544200) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361843598311524) (lf 6272559592575707807752) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408231) (lf 7305658340891777351716) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 1116987274648551468) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1116987273641525292) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 9150639028225121796196) (lf 1695943) (lf 1695943)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 1117015860944044043) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 8486511179185817124916) (lf 1499191) (lf 1499191)) (node (lf 16711852185) (lf 1130534358286712852) (lf 16711852185) (lf 16711852185)) (node (lf 3244301) (lf 8781325800401094754324) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 1008908581313708090) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548445) (lf 954865384040333370) (lf 1548445) (lf 1548445)) (node (lf 57731139018789) (lf 134703328297008) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 6125057705276382412822) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 9150395794262824747036) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 1008918475173527628) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630361895557480490) (lf 7231799291609604079624) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 7453313359374526644262) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 100064618856502) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763625100) (lf 8412724198492798189612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159128408208) (lf 1103473177297993736) (lf 123159128408208) (lf 123159128408208)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 85772108103708) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 837769594705231926) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1130534358420930582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 7305658332095684329492) (lf 3326231) (lf 3326231))) (node (node (lf 12550660253) (lf 963882480644571212) (lf 12550660253) (lf 12550660253)) (node (lf 860289795624386718) (lf 1035930177333149754) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731273252903) (lf 1103492972534120516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293515) (lf 7305793441184017317910) (lf 3293515) (lf 3293515))) (node (node (lf 12148056197) (lf 85770363273244) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 8634085149367948017748) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 7305649318299359805448) (lf 1941677) (lf 1941677)) (node (lf 3359103) (lf 8191246174918057443370) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 8456306699) (lf 1122313) (lf 1122313)) (node (lf 1369121227842879504) (lf 819754096684089396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681647172) (lf 1103509461182251016) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007229) (lf 909804095509233676) (lf 2007229) (lf 2007229))) (node (node (lf 1237139) (lf 981879286968041516) (lf 1237139) (lf 1237139)) (node (lf 12416639157) (lf 8265096208204882935862) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 1130494776941264932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 1044916484390125588) (lf 3162411) (lf 3162411))) (node (node (lf 10537312397) (lf 1053959970750283862) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 1008926169741606984) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 5460866824533992112136) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 107756703318048) (lf 3359067) (lf 3359067))) (node (node (lf 15503646887) (lf 981870489130188828) (lf 15503646887) (lf 15503646887)) (node (lf 129206375243971) (lf 9150593984532266614870) (lf 129206375243971) (lf 129206375243971)) (node (lf 1958121) (lf 1044909887320358920) (lf 1958121) (lf 1958121)) (node (lf 102264782405643) (lf 8191246182614638837816) (lf 102264782405643) (lf 102264782405643))))) (node (node (node (node (lf 286739) (lf 1008892084880637963) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 9150395803058917769260) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758931085) (lf 8486529217773582450784) (lf 13758931085) (lf 13758931085)) (node (lf 2056403) (lf 666609712812425228) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 117656804900950) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387139475112869924) (lf 8412670159695316156468) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 118211661586583) (lf 1103472078591655956) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 8781559983183671934988) (lf 3285391) (lf 3285391))) (node (node (lf 7822230218758660702340) (lf 918834389742878774) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107379) (lf 1053942376819408950) (lf 12685107379) (lf 12685107379)) (node (lf 7181492323) (lf 1103489671985922086) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 8560199058696801173524) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 774704902646890524) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 9150539935839179931724) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 7231790284410349322248) (lf 16712016103) (lf 16712016103)) (node (lf 3309929) (lf 1044925280483147812) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 918833285130780683) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 8412634126500250615852) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1117019159881777254) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 675616913140924428) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302673) (lf 1053967664244621323) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 8486529193584326639668) (lf 30239992635415) (lf 30239992635415)) (node (lf 136353804877976) (lf 1103473178237517846) (lf 136353804877976) (lf 136353804877976)) (node (lf 3211535) (lf 999880487445200916) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551489900678) (lf 102264782962746) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 8265123232001670463546) (lf 1564735) (lf 1564735)) (node (lf 1603338648727093284) (lf 138002265882672) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162439) (lf 6789149499130388987926) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 7896026204447548293148) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1026932873683042380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 8559964864919107715080) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506547) (lf 7305793449980110340134) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 1026922976333217803) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 1008900882987483180) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 134699301601288) (lf 6107619411) (lf 6107619411)) (node (lf 16712130793) (lf 6272640659568023879692) (lf 16712130793) (lf 16712130793))) (node (node (lf 3288604689) (lf 981870490875019292) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 1026920777310076982) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 137999849668640) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 8781397857995132813332) (lf 3522845) (lf 3522845))) (node (node (lf 14698143891) (lf 1053954473192144972) (lf 14698143891) (lf 14698143891)) (node (lf 1556668) (lf 1035940071326974024) (lf 1556668) (lf 1556668)) (node (lf 108203214782563847118798918) (lf 1103492972668338246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 7453376400973216923670) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 1477220814650114056) (lf 8634103163766457532500) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999)) (node (lf 112159246352395) (lf 882806686598234160) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1188989884648439812) (lf 1008918473160097803) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 837768495193604148) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1130484879725854732) (lf 14295916741) (lf 14295916741)) (node (lf 1126034063100707004) (lf 7305739392490930634764) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1728659) (lf 1053936881006100524) (lf 1728659) (lf 1728659)) (node (lf 12416639129) (lf 954863185017077814) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 137999715532836) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440941) (lf 7453313349478921994260) (lf 3440941) (lf 3440941))) (node (node (lf 14832345229) (lf 1026940572009267290) (lf 14832345229) (lf 14832345229)) (node (lf 15235375299) (lf 1035951066443415624) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 6272523563778688778248) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 999900278654697504) (lf 3539291) (lf 3539291))) (node (node (lf 11208532105) (lf 9150593952646429409308) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576194228418) (lf 8634112172065223917654) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 974931) (lf 8191183105831576469512) (lf 974931) (lf 974931)) (node (lf 116558434197588) (lf 8560289150480558047288) (lf 116558434197588) (lf 116558434197588))))) (node (node (node (node (lf 1106053) (lf 85770362912779) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 819749698637578284) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 8634112177562782056544) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 666609713886167052) (lf 1728691) (lf 1728691))) (node (node (lf 918828891648401540) (lf 1117012562409111563) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996995733) (lf 8043744285419708792884) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101255893) (lf 1103483073708097556) (lf 15101255893) (lf 15101255893)) (node (lf 3178761) (lf 675621311187435540) (lf 3178761) (lf 3178761))) (node (node (lf 47832446984211) (lf 1008906382290452534) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824107) (lf 1116994970222919738) (lf 12550824107) (lf 12550824107)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 747680004065984534) (lf 3391803) (lf 3391803))) (node (node (lf 1297089471455674384) (lf 9150359765465805717532) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 954875284410613892) (lf 9150548943038434689100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908965) (lf 8559955857719852957704) (lf 1908965) (lf 1908965)) (node (lf 3441003) (lf 8560181053094384680996) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 1053941275965161483) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 8265096202707324796972) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 1103463281693196296) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 7453160222693544607756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 1117019160485757030) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 1035926878798266420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 137998776008726) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 7305649324896429572116) (lf 3326223) (lf 3326223))) (node (node (lf 10268893321) (lf 119856968712264) (lf 10268893321) (lf 10268893321)) (node (lf 11732696719070832476190) (lf 8486511182484352008250) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9003074085041039229124) (lf 138004682096688) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 882787994900496406) (lf 3293511) (lf 3293511))) (node (node (lf 10773132750418740527108) (lf 819740902544556060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044291) (lf 1053954471447314508) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224435015574619766954) (lf 882780298318970888) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3408249) (lf 8560181054193896308774) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 117656804573256) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1103486371437723656) (lf 14295916739) (lf 14295916739)) (node (lf 2056427) (lf 8560036924712169029644) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 1053928084913078300) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8265060179407863906358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 134703328296992) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 7305676346494193844244) (lf 3277089) (lf 3277089))) (node (node (lf 119857371906194) (lf 981901277200597076) (lf 119857371906194) (lf 119857371906194)) (node (lf 4765294659) (lf 1053958868151468104) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 1103512763877933126) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 8560289131788860375062) (lf 3391829) (lf 3391829))) (node (node (lf 56628540203047) (lf 9150539909450900865052) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1035944470984310868) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 765686706665242632) (lf 16040943847) (lf 16040943847)) (node (lf 85772107743239) (lf 999906875724562480) (lf 85772107743239) (lf 85772107743239)))) (node (node (node (lf 10268844169) (lf 1117004865827602443) (lf 10268844169) (lf 10268844169)) (node (lf 12282405043) (lf 1008905279020531764) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1130493675819008012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 7305766414088694906892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182981046450943836164) (lf 98966247637044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622837) (lf 8265123229802647207990) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 1130512369127571492) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178801) (lf 8191210134026410508308) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1035951069798908000) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 1053967664244621384) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266164902) (lf 7305541231908302716936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 999906875724562464) (lf 3514795) (lf 3514795))) (node (node (lf 15637733513) (lf 1026906485403975708) (lf 15637733513) (lf 15637733513)) (node (lf 1679437) (lf 1117010363788755030) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 7305793433487435923464) (lf 679987) (lf 679987)) (node (lf 119856968712203) (lf 8560199086184591867974) (lf 119856968712203) (lf 119856968712203))))) (node (node (node (node (lf 1204359) (lf 963864887317676076) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438178) (lf 954857684640268332) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989319) (lf 1053965466563592288) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 1035951068658057312) (lf 385041) (lf 385041)) (node (lf 101716973625493) (lf 8265123228703135580212) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255833) (lf 1103503964429336596) (lf 15101255833) (lf 15101255833)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 100065759707190) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107373) (lf 9150503897146556252218) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 1130514568553513002) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 882787994900365334) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 7896017197248293535772) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 8412724216084984234060) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 6124994647185017716744) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162479) (lf 891803990382477350) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630814725) (lf 98964502642699) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 9150548925446248644652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843405) (lf 134699301470216) (lf 1843405) (lf 1843405)) (node (lf 16577781975) (lf 891789696731185164) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 1117021358502264843) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 7527109351664846848054) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 1103503964563554326) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 747678905225494548) (lf 3211543) (lf 3211543))) (node (node (lf 12416393365) (lf 128653061865544) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 8486529196882861523002) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041038983332) (lf 1130534360702631992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490121) (lf 8560117995003019984918) (lf 3490121) (lf 3490121))) (node (node (lf 15369281699) (lf 837755301054070812) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575395639430) (lf 9150566961834990714964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726093) (lf 6272631650169745866760) (lf 15906726093) (lf 15906726093)) (node (lf 3539321) (lf 7305739408983605051434) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122439) (lf 125351037042699) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 1116987274044571692) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 1103492968507588616) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 8560054939110678544396) (lf 2056413) (lf 2056413))) (node (node (lf 10134659219) (lf 94568201125932) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 9150503894947532996662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 134705744511008) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 882786895388868628) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 1117009266021957716) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1008923970718318664) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1130534361910591562) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 891803990382395424) (lf 3539285) (lf 3539285))) (node (node (lf 88859811120685952352403462) (lf 9150548916650155622428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 8265123247394833252438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 8560054936911655288840) (lf 16040911023) (lf 16040911023)) (node (lf 94568200896523) (lf 7305793459875714990136) (lf 94568200896523) (lf 94568200896523)))) (node (node (node (lf 614411) (lf 1026937272333533268) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 98964502806580) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1103486371706159116) (lf 52232641372183) (lf 52232641372183)) (node (lf 991329) (lf 8191237151226128269324) (lf 991329) (lf 991329))) (node (node (lf 99516339658901) (lf 981883685014552628) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622809) (lf 9150593966940080570422) (lf 16711622809) (lf 16711622809)) (node (lf 1004422578034032798) (lf 1103512761596231716) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309873) (lf 8191237155624174780436) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 1117018062114979940) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1117019159478976584) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 5534689829625983565832) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 1044943972181000224) (lf 3457381) (lf 3457381))) (node (node (lf 15637880969) (lf 1053928083168247836) (lf 15637880969) (lf 15637880969)) (node (lf 1495237412451287052) (lf 1008926171754922074) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 7453376393276635529224) (lf 2007267) (lf 2007267)) (lf 126454038847590))))))
set_option maxRecDepth 524288 in
private def p31472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e46ac822920ea07ec6654d59833e4362675c05b04a2433a663ccad2112435402d82e1083a01fc65b8251198e42348648cd102f202ac358868b0dbe356462681ff03f2348467585450336076a6acc05b02f202ac358868b0dbe1ab434286971ab233ac03481fb000a34842a281daa1b707ec2f550c9a11a4322663ccad2112435402d82e1083a01fc65b82510cc219741138cc7048207e462680cd20fe05e46684cc78cb6195c6634cada112435417090d3196e196c32b8cad198e32ca656c07f04a2167c0cf907503fe07ec61e8cad019a08a486cc2130dd242d413450d5a1aa422286bc03100d143566718ccf05c2338c65b90d31962107403f82510cba339e2f5817903fe07ec6248d5919cd354668b854b1aa1434e0c5908e8d4b1f0c35250d18a56329e2fc8ca70ef1433e05586ad219b1a14865c6f704d943260678cd0a18f1b74862c7c30dd142ae85586de9a3b016c68e50c38d5a1f0435150c1819242fe11782689a5f0104049472f805e1a4403681db0d2e004c342872f075d184621286108d271ce405586930d6d1a4636d86e30d0a1a4434b87371a5d427635880aa9a6702ac35686b10d0a1a2c34b87331a5f42740364d2b8f661cca692c6e30ee61cda68ec19f03b5184632c86570c2132de65b8d1d18a2032c66a4d1da11219740ff85ea99df0d6c23f83b4996f061c6718d0705c233bc8478d2f196d33be32d865700fa3474838825d004a089265bccb71a56096402d865b01561ac434586df217e0a9c15683471a4a097468e819f03b6151469981fb03fe33ba85fc05b0cb6195c0ec90870332347485ec25d044934be66a8179211e32da695c6590cae10742108d2f207234aa677ccd519de31446ac8cb6a17701a40018118a173099c85bc6a5216b1f0c37c50b3884a0302858d0ad015542a685480aaa15f1ecc36050ad8d8242ae3d986b0a1531acc2ae8118a14f09ac850c6910dfd427600383aea0fb07c42f54d658ba2283235ec7c10d79356602c8033019634de0348d23815641f434b4cf384a209b2671c6610cba0d4c0fa85ea8d1f33cc62283c719ed0b8634782e10cc2197432d86570482331e12e8225004a420a347c68f02ee427417082351a4601f469b824b031e35946ac818b198e016467180cf01561ab434290a0a14b089c133468f8d1e057c6454d3f9a7e1b6a850c2272141428e13082d68d1f338c84e82e1046a1a3c69150a18dee099a84fc7c10db5427617086610cba196c32b8245048e09740d38224a1371f0439750998da2064a84bc05b03b2064436d87c10da142160558d01a0fa1b42645c65b0cb20562347c68f1a6d0b8669b908d1a460b841148d010456322c025865b0cb2338c347815f012602bc0ac468f84961a3a841c18720e11a3e067908303221b5c34786fd04d91b0e36187a30dc141de08c80691abf1af469fc7c10d2d346636986b98f861ae2653c7c90f510b8684682e11a451c4623f8a4085c30b840c3908500fa1c4405f824904c2346469b805b1abd1c4632d8347057a4222308c40707e10b866638059030e421417080bf0492097469b8d2300fa357a170ccc7030e421483b865b0c2218141a382a705d20b5c0f082e08bfb016408c42e19a7e0164330865b0cb218442fe815d0032035c0708ca7054a073408c8d010d7a0a34342871105c1357e6af8ce2a12b1a443715093884a0fd23cac7c50f29424637180ab0d221ad2847c65b0cb24202846c65b0cae422e12e8220a10705dc32d865902f2420a844c66106a5421e0cf81d8a10b05dc32d865902ba039c663817919c5420e663908181ce057283fc26701561bdc83ec7c10d59357e32d8659019e099c37b86fd0d0a1a3c35686d7015635646b284fb0a0206540af81589ab3196432b841f0836356481c8d5ea0f7196c83cc0af01620d1a83bc59720eb19742f55073839240da838c65b0cb20572837c42b0bc141968328714a0db049416b47038f8a1c0a834c62120d141ae31983ab090141a613b82a4a0cf06a4015470d8f921c32832c7c90e01418e2268468a0c3133433747ad8f5a17e23b3c6cb0eb31ee43ac46c98ece1f24364505f8c36166c32a505d8b3617aa82dc76d0eee1c7282cc75520af1f243b350558cd60d3a829c4810eaa1d863e48760a0a30a4434ac7090d2a1d74234504f8636413617d83528e0b1ee4382504b86360d3a824c1b104be087a80bc60d0bfe405a823c3270cdd411612e821ca087096c10f50418896119a81fc019004e0e5a81ec1a70466087281dc29901c60422812c367204940e6216836707e940de31082f106460a8a81ac2690db61f0437b47218f821c82819c3250cdd40c603283bd0c7e0eea817c7350abb1e8c3614557877a155c2ae8618a05b0c7413c82a2835702e401541a9835206ac30c502b80ca10b41dd5029885e0fd2813c43701811dc63e087709697195c32d8b4aa04b10b41f6501d86c2407227cc42700ca0d7c1de44f589f202f427a5023885213ea810c05f084e0ef280fc05f01aa01e280ec403084a0fb280dc427077540663078601202f0c9c80ac4db0cdd404e12f8220a02306b410e45a587b21692807c7b70ef71f143bd500d8c1e18042e6900b89a619ba804c3d90979401e2b590008f8f1f243e3500581de055a801c45708b200aa800c1ad04b607aa7ffc4e1089e12da7fec3ab0799) (ReplayFast.packedGroup 6 0x1cac367476d8eee1db23b2c7770ec91d763bb875c8ea31ddc3a8473f8eee1cfa366c7770d991e4e3d387988f171e9c3c5474f8f4e1d3a39ec7a70e791dfe3d3877e8d1b1f2434647918f921e4a3c2c7c90f091ca639487908eeb1ca43ba47738ee61e923c7c7730f1d1c4e3d187128daf1e8c36b46878f861a1a396c7c30e591b663e186d88d031f2c34045f98f6217e23d4c7af0bf11a363d485f8802b1a3400a46898d120052343c68700291a0e3418014a223032c80fc057203d442602d9110a077013c81d501b80ca406a29cc61d0a71401e03190068b67195c2d941eb80c607aa2dbc6570b6d131e32c84c6877b01941de412980c204a2097c061025d04c60308130825b0184096412b80c204aa29bc61d0a6d14fe30e853e8a77187429d453d8c3a14f223bc61f08ed16d632b85b48b73195c2dc45b18cae16c2152c62105490a8e31082a28cab186c32a43198cb60c621dfc065077d0f0603283c0877701941dd502d8c4240b2815c36720554006031900098cb0aec6324c618576318262ec2bb18b9315615d8c5498a30aec6284c4d85763132624c2bb189130f615d8c3c98730aec61c4c35857630d2634c2bb18d143ae11d866ea1b301040688078a187099466750b580fa4362843c51506e1407e87580689a0716fc33746f18f4e1bc267bc24f04d91a2e066868a99bb0c941204ccb8b9219ba135c0cf04d51ba685a86e8998314d41cc43c380ca0f0a393c7730e4d1b7e36f87b30e451d2639487489967421c1069034995701ec064822f0072021208cc0d9023101e602f8078873b00a41ce4c8b8b2217aa620c047203d1b06114907e8d67097c2f041db80b6076a055c6b301551ac621380c08d5b10a4060465fa186022215dcd1705c2345c877865b04ca0d1c15382bb086e442215dc6590cb643bc0ae80d71916057c68182bb0cbe43740c08cdc8cbf32ac0be8cc08577345c32f90ef0cb609841a382bb2111197e6208d1721de196432b865b0cbe09241a382a71a06322c0ae815f004a035c1128ccb1965197e68b82e10d5a105c32c865b21de057400f8c8b1a2e32c4132865f01811ab668b8cf70cb2196c877815d01ae0094645815f1a06345c02b8657068e08941538cb300fa02ac35686b10f821ecc36886c103220464655511780ae34da32fc6610cbe034c0ba4cd180fa1842659ccb321ba334288ad09b0d2d444e17782d2a19f093c8674d0783f60d2a3d5c54f0f0f1eac3c34ccb9996094c68350f986b643e2855d0ab015544461299086a15b1cc43a1c7c30e851cce05590ad023501b605586ad0d621f043d986970e6601b41d6510f85920d1a884c65921de4422886c05700db001c036510b885213fa884c50509f541de1589076a20f0ac43085105805e0222699c0cd083234ca881c0cd083e151c69946ff8ee61bfc13651018886030235bc6b7015543fe05586ad0f821a5c03650fd88ea04cc25950fb80ae046a87cc59f07bd34ce1e480571a6543de1148266a1eb1ab4055469b8d361ecc37d826ca1e3062c68b5091a122076a3e2d0f101551eae3e287ab0bf11b8e0d382468d571aac37150f3849a09b2675c05719d501c602b80709a5f032c12690769883019c6204cd580ae34ba620c0cb1882335283bc05721761dcc37181d9001e001483b50bb80ae1a7c36290baa15742ac0ee50f18d661c963d187249a0302ac6808196a1df061c68b46eb8ee61baa876c061031a122409547398e521ce2861d0c301551abe35780aaa1d731140c850e980ae0314042806b21cf1cbc35350e58cfe2dca871c44f09c212e2108c07d0421437e2ee860d0c0a437a870d07101c205d286fc4270add1c5e3e28716a1bb015c06581790322046485786d48d571dcc35550db8cf62aea86bc90712bb257407988d69a27344c6185085a10a065286ac67d15511ad635a80aa8eaf1f143ab50d384e60a42866c2730609432612f85eaa11f09cc1474d518cae196c6a8508d8cf62ae2841c65b20eb33dc81cc187068d356616e83529aa3088c1108025017641c236dd0cd0db534be1e5803500d9347e174834a9a2f19841a74d138cfe307a681c185211d33ee040817499ef09941704ce784ea0cc41824ce39486139c51f4cad995a4222667c42b0181332e125824d1a0532de0688d2e996303848414cad85c209940c3865b0d090af6030818b057a04a238ac2730e291b9e3e086e698ef1ecc36f4c458daa1cbe3d9869a8d17016c86b461180b202ac856811e85c318446718cad1a2e0b8465b90d321121a2c681807d0cae196481c8d13084232c4128865d19ce333a308d0890cba436c3084715851e4194182468f8f921c52308c65d0c2217aa345c65b0cb2195c12e82250052332a342c2e9068d184665682e1196e094432c865703fe184481c8cfb18c20334019868504d2016c37d868b0d3601a2342c2270452423468f461183fe32b41708cb704a21a1467d8cf71ab210842a58c4519ee016c32c8611203a31dc347872e8d0b0b8465b8cad00b60944671819b20ea31846a880cd0066076c36d86850d2e01a283ac6590cae10941fa80272105356606680c90c2230d2675c03300d11e8636f868b0f421752665c3f505d2331e05e83469883033c0668c40995b32dc8448cad019e033483a81ff188132b61708cc70b3e32b484490d5083a01fc65b825119d6)) (q (ReplayFast.packedGroup 6 0x167c3d052678726013c29e526582d2044a931c7910e01479618d91e48a4b1c04385868d0f7e149432652619206234c92fc0f312b149763ec87ef01e61f8292dc50d0a1e2ea292cc65b063619ba92bc45324ab190c30c525386fe414628685288bdf17bc2f89050a4a3116c26391dd0929493e1be85830a51477e1bf91cea26b144c89a91df0b6149361fd924b8ea21e028ecc5390a6e014c8ec52498f221682923c32d0b9a02441225245809a026a921cfe51be60f1c7f552419b9a3e8c1e38fa4a47f3e6c7d3859f1f5948f6286852b23ab47543c1523b9f8239cc1158fd2a4731e4c2d252378c76417a91ac6390ca91a063bb8680a4670c9c1a947a98f5248c63ae8466a45f1d743d4522d8b8619ba915c5d70bd548a629592278efe1c1a8c1c2710521432e8c190caa44b143429552238a1a08342d144b787b212da910c7090eba465290fc70b0ebd48763c9871aa4371dfc29451bd8c4246f290cc19721d343a436a52178cda0d4a6afcd5f0bf906be0d781b10c3148568ed832d01290f7e20c835b076a42b41ef468380b6066c3415213883a0d6c2a583b4a42301fc20d87769ad703240678d6aa41f061c906c31502a9482e2ce821e90e310d41e04491834e08721b5c45d09220dac30c485d8a1a14b242ac85d10aa0dfc438485d87060dec42e5209a2de0eb2903c24d04a23b3a902c56b03d5480e87486a6a403439c04251ff84ba03028fec0cd00d147ee20985c7012d1cce02c8732a3f308ac0cf8210a3ef190430c51f5864a173404682448dd3092c13386e9042147ce125819d0452084a8f8c4210a860eba85cc22f217202228f7c18501ce04c28f6c48523d710cc1e051dd885a4772858c179216204728f4c3152089479e24b8396a3cb0cec13f8318a3c7136c0488174a3c3142c2955195889611a2868c7850ef122f628590d081ff03fc15248b989a219ba450c63d0b2a1952089c0e102a904360898019021920068ca88b9117a19f445084a91001477e12f903ca3bb0d9c1de51b38efa1e5a1cfd1b307fd0e561ca801d073d476e0698096a3b30d841cb51d78c0e14e28eac70b051d474e3b591d18e9e0ffa8e7c7570ef614a42f98466897f139c25f51cd88aa11da8e5c38d08ed472609291c78c8612528e2c64305a9470e3ac846ca3831d6423351bf8f26169a1b1c6130a7214dc0298363072d46f6191866e8ddb1e4437651bba0ca434a8dcc643024a0b528dbc5130b6146d626683e9098d46ce3c8874aa36301fc8c6844d0ed21d6423451af8a2e145401551ad88aa131a8d5c31f0cdd46a636691a781e605928d2c6f50461468e2ff85b0a34308642d9519f84320c628cec74f0ed5466e1398308a333069c10f519780fe01f48c851958cf622f28c9c4450181464628685a6a31f0bec32a518d889a12f28c5c25d062a40e28c4c05b0e6e34ac84a9187a13a461600581daa30701fc20e8776a3030d7c1dd47878f0e15428bfc04d012945f602c847f0f5a40bc08f517b849e0cca8bcc035019a0f2c03551778a3216c28bac24f0d6a1c9c199517389aa05d28b8c3af22df44540354e41a2de36ec0628e40a2df032c0638d78a2db010404a516b830a039c0aa5169855617f289dc0852276064a8b3c17b222145960bf82b10bf9458e22d84c909de131a8b0c489026144d62de9134a2bf05540ac80ef098d457626c866ea2b70dac1b48618a2b334fc0ed514b8562452a8abd091072d455621383bca247448c0495153a1ce021a8a8c5bf0b6d453e2dd866ea1331af484c514d8a2614da8a5c0d90bfa1b1484a9108a29303140178068a28f02fc2235145867e0302813c18f204d450e1ab83aca283176406047a18f423472861c18b00c2430a89fc12b004e0eea89ec193010e44ee35286d2a273006403c5137839a0b362cb8206858b0b341628618a04f099481351358a2616da35dc6bb0d4d44ce36181dc988b31140c9513186be44be2428433077544b61398302a2573a0c2a38e8ca253046c2ae8014a24f109c22351258bd219ba891c1710cdd05ce069817308220252890c35f072d447e0148398a23b186c3375035849a151481a81daa23711fc08f5119804a0732882c4d70cdd440e0d481cc84871a34380423f848619ac11f50fb8a6a0e6a87cc4810ecb1d943d450f58d521b5c0c850eb8d3601a2874c72f00d142d6069840f012d42ae1af839aa14b429c34f50979abe01a2848c36506c61862699c23d21d534be852809299df092c1364cb3849608a40ce90b485b3011403c42d185a2182c16c47cb80b632ca3e4c0cf212d197e03d865e8f87016c84847c180b642aa2abc0650aad1ee602180788f6701fc69947b1849a440a348c05d0d211ebe03f90f88f5b106c67747a780f643a208cc17902311e960bc90fa8f4705e4697479f80f64412034c05700d101be02b806e80d7015c03541d980b60762044c07b0111084e03e8212876301741d843af80ba0eba042c07b01090f7603f83dc875b01741d643b580ba0ed21d9c05d0765077e02d81de83bb016c0ee411f80b2047a08dc0590235047602c811c87b701fc1ed408780f6021a1efc07f07bd1e663dc87ac8f131ee43c447638f721d8a3bec7b90ef91a263d986888d771ecc35d47778f8243d2341c7c10d051d063e0879e8e571f043a0471f8e561c7a385c72b0e151bd639586f48d9f) (ReplayFast.packedGroup 6 0x3ed433747d5817202b400f8017088e223c3f2861f09ae3ac23b9c3d510820b34768806300c2017c6e68da51dc605e425984b11be211d423c85e71bd237cc6f083570842152c067928907690f5642082cd1da204fc02f80b91dc637c46f080cf00c637342f38df30a96108495780611b4a05e46f780b500aa1dcc33f87810faa1cfc1ea8357213a34ac1da847909f91dce42082cd1da23af4031806100be01546e68da502f23b8c33f8df10faa179c9578df31bc210842a580cf0d6a4ae43b9858b0baa48944584ee380be0b340318dcd1082008c00b83c50a8e37a423a84ab07364b5495c4ed180be4b4409f8db49d7b06cc031805f1d7a0812764c5110a7122b62c0858311593af695b88411d9e04fc259861f08e6449475e8ec89d9f06cc031805f04013b2600f801711753af60d9806300be0a7410047e5803e005c08787bd821618843f2454d8e7e1ef22a4c24d00aa1abc94386870a9a152406d80dd0d1a1ed432688029d67130c27d4eb19f6a4492756c7430db9208e12b9076859b208c1668841027e209e40188058cf62012411c0b9015a208c41383c707923c042238403081e3c3c712807f083200bc06280611d4a018c7668ea99dce0934758805502f234da64bc35b083202e405a854109fa13ec23c84b5215a0ed2413c823059a210405c80b5015a019401180171e0e3c2422383cb1df6209c95c84fd25aa0e6c24d88030b061ff2413c57f0b0222c41c6857785f212ca2b9c5770c0e15ca411c2cd256e210405c80ad1046111c44780651dc2325c0d9867f1d5219b42088e1f048e08bc4134ea980ca19fc64e91250b2e0c948de92b49d4f101c70f4c9780ca4b8a411d2b7078e1aac3a3c023002e187c30e839b19351aae05c80ad088e179c44788231e061aac3a38efd080a49623a3c0631d8a152c12c8421017202b422383f7111e02dc05a801f00420d6c3a3859d0b3e3b5410f831f0cde418426d81568d57018c7628f030a96096421083f7016e00843558efd06b61d1c2ce859f044a3b52355c0631d8a3b7c0668f0304b20fdc05b8021080a101c8928e1d064a087476a822b1a3a1aac3cf482387ee100c207840b224a0c6c4118325192d3a8670781791c19208e0318ebf1c260c940318ecf1d9202dc010821d0b6a3af4115859f1045325e0308055192e3a9c7748eb31e22389c066824d02f201fc20c8e95805e34da64bc06100be01542108e951c823ab47508ee31c4205e403d802f192d3a562a58259084202dc0308055004201fc1ad87470b3a167c10f8e951c2a3b44754802f018a05e464bc0690e5e49da166d2b7017202dc056806500c600841668eed192e3b0422383c707920fdc7758ef10806102c2f38eef224a3bcc20c835b04b2152c3a3859d0b3e3b4c112831f043d0b364208fe5059a4b427f2c84100ca12ac23a8fe51fc73f8c1e583c71fd13f8e7ef83c91fc53f9602f80650bce490c05c80b51f2213f47f04f9180ca018c1e380351f4a3db47e882591a73032c87542cd89364ba41e483c7256e02e40568447111e34e41664f6b8046005c87d42cd87920f1c23c806300be008c00b8f6b059a0e6a7b5c06300c201547d18fe31e723dac2f380cb02f23f947e78069084209642a5872f213a39b69448e45801a0ed269cc0ad002e00bc0198e451a7239b47c884111a66448a975c1710125391601180170736103c73985351c894ba695b888f017202b422380651a764b9c95e80651a764182973c0b5003e005c0b49265063a0442972c47909554b8e0fd8eb6a5c300bc90180868d77058435d52df908212c296ec61d24594b6e01880d9212e1e9296cc4cd25794b5e42092d0a397114c26b91caa5ab162c31f928ea5a70fa42d852d18cfe200a858c2b104ae42c2967c19b250d4b3601180170b8a170c1cc52cb827e11d425952c9817202d427e52c786b6484c856d0ad07b54b161a4866ea58702e401192b0a5830d6c1ed52bf82be064295ec0b5003e055c939815ca577165c1cd52b98cfe22da95bc0b9016a017c32c84fb18c94ad64138839036a22c2959c1b50a5d1aee04386bb01ed4ac62e285bb07dd4abe1268de0a2e3004c0029170a55b170c29b52ab8a1614a2954c44b20d54a9e19283528a67008c00b853307354a9631e92a385da19520ebcceb0d2e075c3bb424384860a3a950d1d523c14a7e00f801702160cac087529d816a007c94dc31b064e055294cc1df0d86047a830c659017202b4223888f20c13ed614e88bb864e0422447c0b9015a171422348598c76211e17d905e85eb0bd408748418b364a6417e929710b2210433e884690b302d405c84a109fa3ed432a8639111e21641d588ba911f223c33e8886917722ec33e889e90b3219433e88589f6b019403180611fce3d441568fb4a5331fe433e8804a52f18f432a51e3865a478a80ac31d0cdd1f9619590148fc31f8484787e4a52b133c3375293a43e434a948c7ff0fd20eac3f9528f80ca018c946c5110ae91d96319876520d54a2e2d685af0add45ee0bd917aa51309348c45287849a1f0a348c69103b54a160c2848d250704dc0955281833649fe12c81daa4fb10d41de510f84c2443a93dc0b30162178293cc36107d949de12880c921391d1e1ee85d50ee61d1a93ac093012e49ce1909014a4e301640c086b4a4df0dbc30c526d89864092935c54b24d3))) (q (q (ReplayFast.packedGroup 6 0x8c00b839708ea30e423883d5259a4a7433741a3913e068426f806500c2008c00f8017034611d443f813f0736043c14f87310a72194c25788b70c1e181424a48b7913e35ac0d147ad80c2017c0be81811b351cc609f860d192d068e21f805f1872068c1ea837303420184398847f1afe0f243558ea48e63017c61c81a103460f541b9873107921aac3d641d5876a003c0ea86108f5b1cc420f806300c23b347528403081e3c3c712807f116d1cc602f83f7083e02d4031806100aa007c6bf8d851db6102c201840f0302364c6b3835b1e1a365c2a387ad0e621d0c1ed84b51d3205d40ab4f0d80be018c6c280550bce36646c492131a5649da76dc07b00fe359c2048d929d9f066c0ec4df180c60194763824d1dc11f6603280610c26181c24a41a380ca017c62e889f1be21f6423a813f03451f66283806500be31741ea92cd0cde02d40568023003e005c21f9215072e387c25287eb064e1f640aa8083063e1f7274cc0b5003e057419081569be3068426f889f00ca018402f8c5d017202b42238d6b1d3e06042018f05083637c41ea92cd081611bc263806500be317495e4df180be019462e80b9015a111c6b5840f1c3e018420592cd07aa008c00b839b1be2194c328928f05fe12b492892bc9be3017c0328d9100f6018474f80631d8e015425584791e063b826b5c13f192d227e1ea806500be315478692cd1d3235ac44f8eec9b871d7c38582949ad73a640d08edb00be008c00b8397080637b42078d6b1be23dac7678dc29ad7017c0308da50302018c6e6841f00aa151c3d68de11ad64a2276dc1a1083e008c00b8e99072e100c031806100aa0f2476d8fed1e7e3eac03f818108fe3c0c7e94edb8046005c95d8e998342019403084751dda3a6420f818108fe018c76080611d32017c6c5805502861f347818eda9e231b1c3ba84ec9e1b008c00b847108160e5a3e8c41f00aa060423f87d11e07033412687770e661a5c00180689dff019477ec05f18ba19ba779c01f002e0ca419681089ddf152c9404ee9833e1f0a771d2270a5d3b461298d1c9d73033403280631f0e394c019822f24061e7a0d1c023002e068a758c4d3072d3abe18f81549d5302b400b921523b638062e3866e9baf02b400b92ea9b7f31dc0ed4c5180be31426b6c325048d229605b805f0042089c10e88a51ada08a46b748a5845608bc6df4887845a375a1eac023002e187c30e839a8343221c1ea806500be008c00b81a10a0a141c6328def1c0204fc7548e0b078a2292754c05f027e319463187738bd21dca64bc475192d22964528dfa992f1f9443fc47508f921a600f80170c42187c087485590aa21a41be887e859b11e427f41a1910e0f540d082cd094a128c41342cd878e0f2c15d80650a0a141c7fc8fe71aa6325a0d0c88707aa0b3428281a088fb008c00b839b0b920e5a0d0c2bb0046005c0d08f7708fa229623a81a38736068c1cb447d827e3dba0d1c5c90fc906860328061003e005c06581a11fe23f9c7a88475027e05e4087810b053e057c44d8f948343032c03180610792141c4528497094a128c23a87f30f9a200c7a48fb107560e9c314847d0c9a1ed40d081a3049a3f5a452c2bb114a3fd46a48fe1192f04fc454d29f2249229615d8023002e0e6c1cb861d0b92227e973866e913731146754887859a21043e9c7d3114921f66f883c51bd11f4e33d88a88a67194c41343d580ca0f547838505059a0f54299857b017202b422385970b22226c44f8841114a189c32687bb0f6a1cf43b083cd06e60dfc43e84d708ee1124229906b110d14ce0328f07017202d47848505108222942c08583113e226c96a84fc87ab0b3405c80ad00c601841ea83c7079214cc7808ecd1d4a3c4c28287d3088e100c2078f0f1c4a106445bc02f018a3aa2299c3d5078e14cc3a3805f18721aaa299c3d5078e1414299874700be30e477f85071d5e032c34983f7081a100c786841906b64af425a84c707b611bc3a28f6b0e5e33ac75c46938046005c1cb83990b16129494845338e8e017c61c8023002e125c2828eff23ce14cc201916325790f561ea8693093a2102349c3d500be018c6c28d95059a1a4c24f88a5116e365c2a38583113e4b5444d48b787aa11e402f87351b011a4e28287f8890f017c0318d85049a36220d1c1790f8506860d181a10d190f5602f8d950a0a017c9648d94859b02e405a80ad00ca018c030805f00aa1404166884107aa36446bf8d95088e0fdc3498d8102f2121c25584f709ae12d422a84770806103c1c68d931ace01fc20c835b116e0f6c06385e70e92362490386b6890f017c0318d851b2a01946c885011082008c00b84790936121c39a8d97078a151c6c7839b251e4ae239ac06100be35fc0bc80631b0a01946c880550bce36246cc9207019e10842a58735076a003400887328e6b1cd4695855d213a002408d4693817202b422383f700be018c6c280611afe01946c88055096612c426b91cb08f2114c23b8d810806103c0bc8d931ace01fc20c80c7116e179c6c48d99240e1a4c90948b780be018c6c280651b22365c64b8547115b22b445b43d58a024adc42082cd00ca017c1ea8deb00be019462d8501111e04fc25988bb88e61dce00f80170cde46f445d43d587aa3ac43b94ebd8b9e15ec2f54eb1908212cc23992b7111e187c00f80171163) (ReplayFast.packedGroup 6 0x181214ec66b0e8d075603d824d01921ada0b8c10b022e017c6da410b8542045c0d181a100ca017c0be810b18aa314c6c58deb1bd2107c43e83570a0e075414e8d73053e375c0b8832910fd0a7602f805500f6031c95786b683ab017c0328deb00c2369423f841f0e720ed42a585e71be5042e15081170342019402f82370a0e042c6c881d51c060a74032805f18ba449214fc29f0cdd08ee7798dd683ab017c0328c5d03aa0a7433741d5816e019402f80210b76171c2f292c31bca087c7028dff049a376c211854524d1042e0d181170a0e0684150806500c608ec1d2810b092e0754243857b0a8e11fc44685e50ae5075608b82370a0e0c741d281d5053f104c75441d5853e045c02f81d51af90a7e0d081a3022e141c18e823b046e4492085c1a3022e141c1d2805f0216363c1e28549082607546b3410b8542068c0d084df003e005c09f810f053e042c2bd854705ee12bc3ec853b115a1cc603280630c7e15d2085c13f022e0684030805f021611e423f84af0ca636ba085c13f0342068c08b8507074a0c7411d805f021612bc3b98dfd0e62104c0ea8d748ee7141c1d2843f0a93170c42a43a583420c740d18117047608dc337431d816a007c838423780be007c00b86210c3e30dc09f810e8217017c00f80170c36194c24e84a90946365c6fe8c6910f2042c1bf837b09aa222c665886a83ab045c02f801f002e075432984a909460bdc0878d9683ab031c03d81a3022e0a840d0817d0476121c20f805f03aa363c6fe813f03f637146f1819b00724a1c1d2854883ab031c03d81a10346045c150817d0476121c23f841f00be01541ab803b046e07ec6f38d97049a04fc35b85490e72075211bc06300be081411d848708fe017c18e8d89189e314409f823722490c761ab80c700f6107c0be84df00be015412686b70e720ed42a58747048e0c7411785e71b911d1e32e86630cd24492243c06100be30f461d8da7078a36bc28391248477018402f848704760a746bf448780be0f146c7829d853a0c9c43f423b88fe02dc02f8021090e0a6c11d81fb1b2e35f409f887f253e3bcc19084971bce087440f822b1bbd08ee02f823b1bae07ec6cb448788fe137c20f80ad002e1d1c90a84070ee6121c14e817110fd121e0be805f00aa121c6c48d93019e01fc83f47738cce198433580b7015a017c00b8021044e375c93a8d831b1208741148d868e8f1d1c33580b700be00846c48de31b8235c409f829d10fe3bcc190831d043a221a3a3c66d0cc219ac02f82f50c0a1f546c746058cd602d400f831d065a3aba18ec81f0fb2125c29e881d06fe208217ac05f114a0c74190887f1b0608bc6b342a1822e068c0d0806500c6018402f801f002e37446e68d9f1b0a373c23f813f078a375428382a1053a4a7c77981fb0212125c6eb8321103e22946e542a180be018c6238c492249045e03280630576181417a83cb022e3e947638d111f6e04fc3298237224a04fc03180651de607ec6eb87dd1f0e394c1178f9e822f0bd401a86050576068405a8065022e1d1c28085070ee605f43f18eed1a7619bc434887f054240b4932487f803e005c08884a5021121a6065815f05cd1f8e28382bb00ca01843f18c9d1d3e19bc1a48ee106ee3bd23f1c2bb0fab007c00b813f10d222c23b9c2bb00ca007c00b8eab1eda336409f88b08e8f0bd41e58605057601943a387731efe019475587d1827e1f523b9c60500ca3db23a3c11705ea00d41e586050346068403287471fc6179c7c88fea8e8f05f406580b9015a111c03280550e8e3c246f885e71e16108c034869724221ddc782807b1d4d1d1e05c80ad088e0aec00f8017027e21a4239c7e508e622c21bbc2b10f450b9e6228068846f007c00b847302161354259411785ea0f2c30282e706ee045c0cf819b0bd202dc032801700423f247cb8237053e087c2de81cc86ef01942f48f0885cf068c03285e91fc506e634b8068822f0bd401a83cb0c0a0684032806100aa007c00b813f0bd23d4c0c0888f0a023dfc06587cd00d21a6434e86d90dae064c0af810b0212125c145829f05ce1fcc7cb87e3022e06e41bb86868c1f08bc04442f580ca068c3028fdf1df604fc15d82f50faa01947f9813f0e8e200c328918e85eb01940d186051fbe3bec09f801f002e183c3a3880309460bd23a3c57b0b02160c3ff87fd0b861aae28885368c1f068c30280650a0e3f7c77d813f1a8a0aec3b98ff28c0b0f241e381a1083e068c032806300be015443f818108fe18147f18fa30bce490c7e7854b019a39b478146058342068c1e383c910fe018c302813f1d8a1aac24f87d11dbd18160d081a3078e0f24307887f08fe060420f843f0d561f3415d806300aa1f543028fb28d570aec3a386ab1e01227e27587750d8d21fe0308f391d3a3d2c09f806100c63cc42f38f4d0a9616443ff460f8c1e21fc44f85912521227e0d081a3078e183c44f813f1151227e0308e9d08fe227a454c87f078e068c0d0806300c23ce47d187d11f9d21fe30783c70346068405c80ad08f2227c43f849f088d227e20f82bb00c6018402a87471d3a3b1435581810a0e3aa476f8e1d00f63c0a43fc60f05761cc643480b9015a111c28384971151183e1e483c70342107c0d1806500c6018402a8fe31e023d2c7d9813f030211fc3e686059e063f620d1c1a300be)) (q (ReplayFast.packedGroup 6 0x42c078806102860f5434c86a5006202e405692cd06ea111c3fc83f7081e0e8c08c84df25ad0e8e78d80f51c610dd634e86d700be315408580610a02141c282866f02323c6c79e817d032605840ea8e308233017c08580f100c2050c3e686970d7a005406c81191ede0d760c0847f0235046608580d90d2e1af434c8031002a018c02a87a5023205e41d1847f074e1a1c7d481d10eed0c3600a83c700c63e8c34f90a10d2e1d0484f80b700ca017c01085e724863f3c210854b04a209a468e85d5044e482c7de42f7845e0212157c1810bf9045e1e58d44802b019408b8f690216019403081171e4203640318f5f1eda005405a801f0d16093434b86e70d7a45947b982af02be0bdc71f920f02aa3d8418091f885ef042c00a811700ca3db4157815f00c63d7c345869f2142093406680ad002e34ba157c06500c23c8406c80631ebe1a2c34b86990d721a94066803101ee11941578f7507960dec1ba8f7f010e38fc0fd8f590d0601fc3e784071ef50abe0328023002e0e5c1fb840f010e38fa150c0cb00d109ae345824d1a4508de0bc80cb05cd075605a80ad003e005c0b681d4822f0194030811702f205ec79d8f430692045c0bc806100ca05f47a88015021614140308065197a032c018805f18ba02e40568447111e0fdc11b8f5307963d1c034840f0d3238d435280f4846f4b648924117802a042c0658031017202d4056801f022e111c44783f7046e09ac15082af1dfe136c266815685eb03d4873868a855f03c403280610c3a19941ea8cbd1a8a320c0ba80d902c21aec1bf8810854302e4056888f088e01940308055081e101c2088eff0c3e186c65e8d451a9e0f2c03f8d550956179c23c8d291aae1074781426b817202b4223801500ca017c62e810b00c634441358e53081e10447d7912507963eda135c06100ca018c79980d91a2202e4056844707ee223c065803100be31740b080f50d761a9c3548465215e1b5c3d2819308f212ac42084e10cde418426d880c846f02e40568117088e0fdc00a810b00ca018c11b826b05423e947cf81fb1d710a86065803100ca01a434c869f0d4a428407a90f31cc909ae11b80b9015a045c22383f7002a042c065803100ca09ac1e5829f1d0d09ae11b80b9015a045c22383f7002a042c065803100ca018c1358e53053f480c07a426b846e02e40568117088e0fdc00a810b019600c403280690d321a9407a829f1cf6100c135429f862202dc031805f207a0812135c0cb00620194030805500d21a5c34c86bd213e1a9407a8e351d06396406c87a50232094c17b8d1d055e4844228835d0ec908de00a810b019600c411b901e822f005408580cb006243a428080150216032c05a806500c6018400f819302be058408b8e531c6a0554135830d062239dc8a58e5884d702d40af801f00ca042c00a811702ae13240b0826b259a39ec1e585e91d0d09ae0328c831df9045e0af80b5003e08dc0ab80ad002e025420384d300ca017c62e81170c0208ee28284c6822f02b400b809509a60a7a00ac06500be317408580ad00c2005c62d8deb1b52036408b8db902f2046c85786d5002a141c11d80c71aee0a7c21f92148477141c280805f00ca01846d4817918b631740c9823b02c20a7c6bb401580be01940308da90216045c6dc817901b2046c36290a10aba1afc02f80651b7202e40568447111e00541358037007a35dc2078df684d70fdc352805f00ca03d46bb80ad002e024c113806300ca017c6e88de5049a09aa07ac161054100561fb86b90d4a017c03280611b5236e406c80631ba2316c62e80f1016e015400b802102be478c26d82f51aee103c2038df71bfe00f41ac80f505ee01fc00a828b1bb6066c10e821f1b8e0c840e6912522990bde03e819f0d0d0bd601b82a1818e021a14ec023002e1344758423b80be01940308da902f203640318dd10476064c36a90af22ca0d246fa423b80ca017c0b08d77046f02d4056801f002e057c0eaceaf012506860b0913c822f045c280805f00ca01846d48c5b18ba042c05c8023002e36e40bc81a10a0e0754252843f072e3aa46fb8d77007a152442a8161018e14dc0c985130da60fbc3528dff07f2021a0eac8051006128c21f87ef00ca017c01180170fd60e5c1bd8df6834700dc06386ba8343042c02f806500c236a408b8db90a02018c6e88deb18b6317421f8de503420ac46fa8507069244920d0c05f00ca01846d480ad00aa005c0bc80cf023242bc36a819302be058404a8d7682e314dc3098476822f017c0328deb022e019402f82f91bd5045e23c82fb0961042e05c80ad00ca017c0d081a3022e042c223888f02e208dc0ea8d9100be019462e813f11761f920eac06300c2017c20f81d50476373c6d38dfd030211fc6db8de30a8e09340679189076a003400992868477075418e8237017202b4223888f00be007c00b83c51b2e04fc23941d5863a018402f87d11afe360423f873482e7135c229847682e302e408580ad088e045c0d181a100ca018c030805f00aa005c62a8c531b1637ac6e68da51bd2107c43e818108fe0d5c2f392af248637842a583b50e7207546b98173080e44946f68dd724d608e46ec410b822e068c0d0806500be042c0b88db900be36dc02f8db300be01846cd847f1b0204fc1e28dbd063a141c11b84df053a19bc0fd823b05ea) (ReplayFast.packedGroup 6 0x399c3e881a70bc6073410f8e8d008a014c12f8d791cfa3a3c8bc854522b11f460c4866b0bc6081402f842923fe0d3a21bc4370f9f097c06045e380f601fc2e1807d0b22178c4008e8f0a1e17442d3879d0dea1d1a3e6c6ed07ee19ac04b801b043e09741a747ad8d761bb41fb842f09860fc23b9c5c710491d1e03d807d105622d43a0c1b504611bb62e186ed0b8a21ca376c5c50dd91cd68cb81b50e6346943ce46ed8b8e01ec03e881b0b7606d443a82310dda465a369c27f05a51aee2dd88370b8620d48cb879b0ea201fc03d85c5105e0ffc2e3881900fa1e7437a86bb0a4e08c235dc5c3106a16ec41b91970f2e1df428685c5105e14a41be882c80db01b4000800d24111ae63bb800d07591aa628985bd0a711a4e06686888d23077469f80688d17034c04c4689a2e21a42343c18f09f51a0e02781108c0b0e0c42e45e98c6618a43178c2e8a672e041be8bb2890f2f541c18bb0853f00bc14f4449826e43621eac19b04ae07621d2c0d122d90d2628e802a863b3f4417bc35f20350bd648f890b05be2632173c55924f90af60d69042853f03149008068853b10bc759429b81ce0af2135c5bf0a3e0f9c2d841d589aa0cb470041d1806247f20b9c1a503d5046610c82408217011c03c40ab8a9649fa00ac0ab03a2046400a810b078e0b9c0b981d500c2017c61e888f0cdd0756173806100be30f433492d882e702e405684468217074405c80ad088e0464030805f187602ac0e88c3d111e4b6402f8061187630f433740ab83a204640558015021602e4056806100be09ac1b983c7007a0f146d784470bce36c421081d500be01846d18d9b019e05cc336866b1ad210540b0829b0f5a3a642618dac84d702ac0e8806100be046461e8015021602e4056826b1b36369c223829d07ee100c6b48dab006e10641ad80f50d461cac1ed84b51d3109ae1e4803100c2017c61e80b9015a018c22383f704d60a7414f8f171e4a38a40fd80c51e32181478a429f80c2017c61e829d017202b422383f7079200c406582f5053e38ea17ac06100be30f414e80b9015a111c1fb81fb0bce0bd4065803100c6018403486970d32427c35280f51c5a3bbc71e42f58062018c0308e2b1e4e0bd4794426b80c202dc0318f1f1e623d2c06585e71e6e3d34126868b0a961a5c34f909f214234749408cf71e6a3cac2098f4083a304640558015021607441e383c904d60b9c283806100be30f433792cd0bd23d2a173c06107aa32ea135c50500c209ac173817b02fa0d247a242e780c23c8c0c183491e3909ae1e380310a0a018402f8c3d00c601541358f1f1e2e3c8c14e841f1c523c6403d80c50577093469b426b87920f1c282806101960b9c15d826b03aa38ca135c06100be30f40318055053a100c7168e391c6e107c03f826b1c5d0aee05680610046005c90a8e3b057638ca173c0cb006214040b082e68577479c34941d180c2017c08c8c3d002a30ec0e8845103aa0e946b4806100be04642828dad0f5a366c280810b018e058402f811900c2018c6cf8015083e01546d1824d21090a6e02f806100c6367c02a8da3049a1abc35282f703f636720e8c66b259a121a0b9c0b700c2017c010807d00f636846b482390622087208cc1d10216112400a83c9078e0a6c05580f1017202b4031805505760c7422381730966194c7bc8fb302323f621d1c4d708ed0aee0e8810b08921f3400a83c700620a6c06c806300aa1404282853301961a0c7d8811905760e8a341c01503a211fc3f9849d104d14ce03180551eee3d740c0841f08fe3c0c7b3447d8c0217ec24a44498536074405580150216112418e85330966210423e84df0fb114ce07880b5003e114c23b84d90996055a23ec05f0ca6126439887ef111e1ffc29b87fd06fe15fc6fe431d863a12c2224c29b03a202ac00a805f0d06200c329849d0fe6141423f8dfb078a382a14dc1d1015614cc14d4375889a119a14dc1d1002a1a1c14d84a309320c761ba8840853702ac343865107aa0dcc0e8801500ca0184011801707360e5c23e87ef251e4a4424e884109be0c743ec84950a721124233875f0e160a6c205866e853706cc055810b0536497419087e08d0f0744401868383a220120d0c0370341181612690b88bab057c90745498bae15ca29dc4c302ad11ce24a84aa88a3141c3374413861640f21d3c179019e1cca1d2c07b00fa02dc05a805f003e00840ea8d6f062208741968154874705e406c83a3215e1b540c981611cc50aee06582bb053a425c1d1c35d1fad0a761ea829c861b01ec03f8e5483a30be4055411982f2032c06c868b049a1a5c39786bd213e1e941d583a7230d02ae02f80610232042c07881d1061a15740a18db50f9a017c0308da502f2005443e80631b9a019402a85e7255e490c6f08421019e02aa186c05f0232005408580611b4a036407881431b6a05e408d847908fe0c3496f41d18216017c03081191b4a018c6e68c5318aa005402a829d1ae60e8c1fb84031bda10641ad8db5006e01ec06c817901ea031c35386a3215e1a243bb81d10bf90e8e05c80ad0046005c2238397092e0c3602f80610232369400a810b01e2050c3f9847f0a0a37ba14ed2cd017202b400b840f088e485414e866e8233046406580cd1ec90466085803100d2019418681191fc50c3608c830c86eb11fc3f9411980be)))) (q (q (q (ReplayFast.packedGroup 6 0x327c636919100ba107c03d879d062a1b3c0b18c990a06031c0be867504ae1a026cdc31b0cb6447492c8a53175a363e0418c6c873f0e7c55d8ab9223a132486a439f87ae0e7c88e84c90e8e46443cd87510f8a0e0c1ff80831507284433e8a088f8b2a2c33e8a828e8f2acc33e8aa4873f283c558839f15110cd605282bd041632f41eb8d8f01e60cd433f867b14ba2edc6cd8c1e866b03cc105867f0cf636748c887970f3a1c143be86cf0dea204c3a383350992293c5d381b50c090cd61809259193a324464f8c6d00ba107c18a8163193205f4063833504ae1f126ceca55182a2ebc6cdc4c9010631b492c4d8fa1b6363c33d8a8b15660e7e0418383073e46426c7ca0b140a0e0c8c8879b0ea20fea6c5c50d070646440da91b30a591cc60da80830e6246423d6c7ad0cb6109422384c9062244723f0c025004e1f826c0c7e31b02361e1b783611b07165c29b4d8187de06ac0d881a71afb0e5c29e4d6f8096025205bc055029a02dc6b74d73a44e0a4a6b7c31f1add35c63c087830e161d746b5cd6b052535be12082450096034c04a4d6b8bee11aa6b4c75d08d934fe3028d3ba4960ffa697c8551a4719f433f8bdc9a3b19f460e4d07940219f44f74cf7957a19f45554ccb8a22162c29c499f8b1e223a446c58f1119266e4cd899f19830e0c82048699336268c4cf838310d121ae4cd89a3070621aa65ec367085a0fba02ac055063e101c1224c97865e20e2364c6c92319322e07991b098ff196c8d54c558efa21723f2c02b02121f92452c01d06c22292628c7970efa4142452c477094e0384084405580aa229245dd05b0611229605b88bb11620c9421d84070886091c4528d06989300940138225017e0fd2458c0bb017a22c205cc027003a043a011c02301720fd245dc8bb0bd531162358c0f8eba1e0245dc43104be22c245bc36f06c214da458c22500520fd2457c18501ce055a456c7b70e061d5c14888a98bee11a2452c3f5004647fa355c58d0d55223e31c918e911b18e42b7488b8e0a0a52443c0f311b52206015828710ff117c30c487d889a463482c846690d71434435852890f3117c09391c690eb101488e46c98d92469a371d1bf0ed502de18f85e280ab01541f2814d01220cb40a586e3038602da439d19b20ca423a435d1b30b4d16a628785d10b51209e1bf9040816f089405b802a90270b7c8c148098e16460a02ac43f00a914ee3cc879687c3423455d405580aa0f8440488271071085e2c08c0e80ab133432c831f0cde085c0a9831f00aa101c1f2853b0c361f4a290cdc308d9125654a867b1525015602a840307c2101c26683e50cb212542fd9032892b196424a861d0cde08cc262c5970a7d1256409916b098a196443584950cce06bc290822504be322a24ac4ab092a091c0d382250fde4322435c61b035e1484112858f219114860d782250a4202dc30c80ed005520f60d6825b044920e6192834e9027006c00c822501760552404c0b1015e089401281548cbf038408843178b2e14e202ac407099a0f9432c8227063e054c18b8315042e19bc02a853b8056070e0e1824680ab17ec30d83f7002e0184031811105b6100c41c886b00ca018c02f80550c3620f432f80f31026202429d82df0029197e64f8c991936324464e8c37030600ec12b841f018a197a41ec06300c231fc6368c7118f203cc1588808907320f433d883890d719fc440453b80c6018402f853b1012315c62382b1187521a628685a710c3112c8e0879690ab2f2433d8bca906f19ec4f8482f8cf62ab2413c25d241e061c00f80c0904b19ec48548218c4a18ac533481f80a6330240ec0c72275206e0c691608343031c0d04819830245f2307c0d50f7104662e08118807300e430748118cd644d2406c61f24ad201606991fa900705fc8b444bf889e12fa3d7c0cf19ed1e9e20c87ae8a7700bc3d3429d83120a7207fc1890a7503d619580fe806f00dc07a47ff8316443a3fec0e725091fce13192048fb3034c90a479f818a1e7a3b9c6590cb643bc0ac46ed8b7a46da209c25d08251aee2d590488cbb096c80845e58b8e16ec2e285e50166026404b814d003a0fca2f2c5c70b7617141f883ef029a007404d40a58f5a1f8c04b409d8b76027432e807b00fe170c0528e8b0d761dcc37685e507fa1f6474747ef8b220ef23f5c3f107de11543f2c36108ed19762e1809d0d7602943b986ed00fe01ec03e865d1cba17941fe8e610fb31d2c3c891970ce222d232ec6bb0b8e1dcc37683f70cd619a4331865d00fe01ec03e82bd0bca449421283fd07de1d2c1b387d88fc7006c00e87e1843e02fc1f747d98ae61e44400850f0b4d1f562a58688813b1aec05287d501a6171c376866b0cd2198c32e83f7012e010404c815f013a0004051807f00fa1f647e58ddd1ec601a434e86d70fbb140c0c947d987ee025c0258041057a449410247d58d76034c37683f70b8e025c00e87d1884a0fba3b9c6ed00fe01ec03e87728f9b01f48cd47ad816202cc10f802907dd029635d86ed00fe01ec03e80a50ee71dcc2e188af036a08c4379875107fe0df443040a58d761eb4052807d00fe01ec72d86ed0b8e0fdc069807b00fa01fc72d80010146026404b815f00823d8c8888ddc814b171c05280b1044219ac2f1c315069d029635d85c7057a1eb42e1800b014a01fc03d87cd061a) (ReplayFast.packedGroup 6 0x1e5c3be85290afe280a6e2c50f1b8a0e0c29483ff0afa020c4d34dc58b8a3706545867b151129e61ff837b14f1363e2c7867b141d02de13886350d19029605b80a5099a10fc32d8d8f1a5d36de138828e816f029426680b71acb187492c453b8a761d1a05bc0a5099a02dc0a6843f1a7f362c683c39f1a0d02de05284cd016e34fc6c58c310cfa10fc60e4d3f8cf619fc21f8c1e91530af4369488b8e0a1d644548292816f02dc0528db7099a34fc6b2888b1b8206d421f84cd1b1603cc6e2867d15fe09c414987070efe21746e4c37f16e13716588827105261c1c3bf885d06fe2e1a6e0c43f1b7b362c434488b81e60f5c6de81b524b2479419d85fb04160af48c886d30f2e0b744454dbd950610fc4344d65899a362c21f8c989a7f03cc33d867f1b7a35940798dc10e0e1dfc69f843f16e53706409843f16013596286867f0cf637040da8d650e0a1df414a8dc38c9614aa6b2c3d70f2e35926e0c43f149d36f621f8c149b6f36b4266865b063636d688e843f19ed36b633d867f087e2ab26d3cab714fe36062bf92529acb464410591e49a7f160c9294a8d845a4642541c63d0b364a8a4e5cd6514211f161ff924b0a591bd61c180830ea515e63cb8705052502960a6865b0dea02944ec867b0cfa275c6d389d2814b1bd40528bdb0cb619ec33e8bd9063644742648bc6814b272c37a80a5197a02dc32d83d70af21f14541867d06362a342868d3f036a3604260911c9b03196c18d8d3f0cfa360404191e5029a2bb46978271099219bc6d685a10ce2321c67e8db18096026a6d6c7970e0a36966ac828e9b032e3c6d28b889a7f28ec6d2886a951b2f446d28bc295071bd41eb80b7197a02942bc87c5172228f45e98083036a2d6c1be8d3b10b91f1654a8a930cfa186c3e28a8c8af3196c3238d2f0cf6479418d84c9152a28f45e98aef0cde14340da82710c560b7c30185fb0bfe0a3c18c87070e020cbc3bf87930e1a0acc29585a1039e15142e7857917ad1bd60a686f5150627fc33d89fd0c3619f43e289ec9507272c05b80a5029a1bd4541865b07ae34fc6c0831b1b5a36c46d9c1b5070649343024db18fc636944fa4dad906e36944e74d818cb6265c4cc867d1b4e264269fc14d0cf647944cc89d113ee26dc0da827105be327e8ea8604982309c416f828e950726a432d867b134e19f46d389a08deb272c05b80a50dea34fc32d83d71b022a0c6d68083193e19f418d8c1107061d4a608cc271b4a304264fc0f3193d36b632d8a5d14b619f45258da786363696264911c950736845418bb49b470db49374d8181e619ec5db8c9f985247941c18c9e9a7f2aec33d867d15722aa4541c61b0f891bd64e586f490d3297c33e8a4c8e6306cc66546f5898202dc05286f51b022a0c1eb886901e6196c39880831a7e1d4c1bd831b223a2de2398c0a5197a196c1eb8da30a1a06d48f2831b24b244742fd85ff15be09c414987070efe1e4c29587470b4215ec3988bb09b47196c6c78bac9b0313046c043fd8e0e1d3c1fe4d9d86fe2d4a6c0ca8307ae02dc05286f510d236040418d3f1b37362c6154d819b162ee2541c4c1016e029437a83d710d23604079865b1b360e0c8f2831b223a28541388d5905232a0c1484d9b8cb6294c6c7c31b2239362e30d92588ea70ffc3a986cf234d360651a8a330cfa186c3e28a2c90d303cc33d8d8110d2020c6c58d3f836a0e0c69f4d8b81e64794583881323521c22434cbaf23ca14340da8d9b0e0e1dfc3c988690a55360633d80f314aa28d48f28383142e204c541cd690e111bd637a89cb9b0e1f423e2c4c924b11d1e28785d10b411bd605b83d70dea13243a387c50a1a0e0c4e58a828deb1bd405b865b07ae0c6c88e8ab11512283c28683831397020c1ff874d0e961df43c8852910d33af42d047e181060ffa3d6c67f105d1cc62e7856e8deb02dc1eb83350a1a19ec5088a8b01060e0c1ff874d0efa493c53f43358cf62aca052c0a5066a196c37a814d063627644eb867d223a13244e946f58cf605344ec4335814a02dc3f08d8104160f5c0b183350dea1eb45ec46f58416196c1eb873123221e7437a831b10d24474264886b036a08c40418b910cfa2e22435ca3d0cfa28da434ca3b171e06d404182308e631eb45e8433587ae02dc10587e11b0202940b187ad1525058e0b183350d7719ec5ed43358cf62e4451e873117a5058e33d8a94814b02dc3f08d810416196c1eb831b014a05340b1833513fa27fc88e84c90cfa27b219ac14d0636196c19a86bb223a13243f191910f361d446ce883793a219f44e547e393ee19f44f446bb939e27d46c58996866b0c6c32d89a713524474264867d1341058e0a680a5016e1f846c082bd197a058c33d89fe82c7082c1eb833502c50e7e33f8836866b053433d899913a2362c4fb41638416058c2678869134621ac2bd857d134a15cc31f86bb0ae9058e92c85fb0bfe05344d1886b0af615f42ba89a4814b0c6c05b87e11b021f8c05282bd041632f432d815f02220cd41cf80f302c613046c74c9f94ba327c04191d10e0d36865d1867d176d363e18d865b223a496452d8d8f1769327e52e8c9f161d367e385829282c703cc1eb84c102c536761c183fa9b3728d45708c9f836a09c41494c9d974a19f45dc4c99985619f46094681973e19f45d74163841649646cd8c9d1922)) (q (ReplayFast.packedGroup 6 0x170c2e28959132a06d4286861f099649642e283d7133a020c3e2867d06fa2dc44d1c4a51281267664e84a512a11e26382877d05261e2429649958996187c92c85c311af25fc2528c988ea31e743cd86cf0ea2235a4acc3d714be2ee461581b5010614343e2837d170d1f8e0a687e312b2264e33d89a892b31f8c02a84cb0c3e49642e183d7066a19ec28685c50b8e2a2c508808314fe0df469d924e8fc701543f1867b029a0e7c25288da8fc70154265861f24b217142e185c707ae19ec3f184a51302254c4ac88f292bb403c32649598a1a020c0da87c506fa250a3f1c4cb0c3e49642e285c30b8e0f5c3f1850d0cfe2e9c5278083036a1f144a7c37d16e5241e28b81bf0a7123be2e185110b1614da46bc08307fe05943c4c37301e211da1a2c27f068a0c622a8c7970f121542447c4cb08aa20de02983fd809e11da1f0c5c31b0d01561fe80550636196c41b40a58b360bec101405580aa02941f08d2e9117112c1bf925310eb48c43c0486b8706263a41bc5c510e9015602a80a50b8a058a404c74f0f26181454683fe8fc730ac1bcc67f1829015605283e100aa186c1bc865b07fa1a0469f866d10e91bd61bf84668d03196c9394055814a1a041bc80a500aa0f8432d8d07064216140b184db0cde109480e83f5005200740e686f510d232640da8cf106fe1e465c387538cfa2dc237ac67b0cfe30545b98a4f036a0dfc67845858f5a33da2bcc053073513761c191ce86f302943408378880b344c33d8d1c86f3057c052865b06360de41f0911d10ea13721f0c43f02c50de6052837900aa057c1f080f30af219ec33e8a5b184e307421f83f107e610145da457986f2029402a83e101e6057c6148a5d186219fc60f843f07e20fcc5db84058166009c00e83610706020c04c81111c390de6052868107fa015421f858506f2101418d865b10ea19f44348c99036a37244c7440587fa015421f858506f210142bc8dbc8b0b0de4052805502c610fc2c286819b0e424a2c2c67f0cf6305452781b5131e0dfc5b94055814a01540b145798636196c202911d1b362e1c0da837f131d0de632d837907fa0c6c2028db487fb02940b14379814a36b40b1c42507e102961bc80a50b8a170c2f285c7029a15e40b18a3917b62e344ea8bcf010619ec33e8bd9178e12a41ca8b57021a25741be8e1c82c705341bc816313b219ec33e89d713a612a446541638af202941bc83d702c60ff42868585036a1a0404187c506fa2d645ad867d16aa12a449946818b8a2e445c7867d171212a44a245858b8e21ac51d84a911c50ff62e18bd317a219f45e184a912b1058e2bc8379014a17142e185c707ae19ec5c88bd3147a020c0da816323ca2bbc13882df07fa0a3a0b1c20b02c515e605285c70b8a05341bc85c30bca0f5c5038a811522267454a8a8f010614341ca8a7306fa0ffc73f874b0ce249221bcc0a507ae05341bc857913fe19ec4fe867d13da12a446b45798b8a14ec2bc85850dea2edc6d0867b176a12a44a745858b8a170c5d580830ea60dec5bb45798b8e297433d867d14b6292c25488ee8a772aec33d867d15722aa4254890686f30f5c3c8888f0a7636cc052814d0b860de44fb87e30cf627d425488d286f314ec3c8888f014a171c2e2814d197a17941eb80f301061d4c1bc837b0af219ec33e8681134620242a0858f0c72195417e810d1c3e388c712841f075e16143c787369013170c4048b75159e143c316874704e21e5c24e879908962d82404c5c316d91a062e18b788af302943c8888f0a760f5c041875306f6170c5bd453b911e1e4405285c70b8a05342e1853b139a274428681b50cf620dc4e789a3138226ac1bf82710c6221743bc868d089612744e4453b8f22223c05285c70b8a170c1eb80f3132614ec0da898f06fe15e44cf867b16a115e62e285c70d02268c5648b4f04e215e43a346818cf617145d8874711161e5a29dc0f307ae1a0433d8bad13462b641388631132a14ec2c786390caa11a416e88090ebd14ee92d853b17512656225849d1725264e2e285c3175e06d46ce898f81e635c442e488f8f2202942e3814d111e263c4cc867b133e265a4c7c98f13260e0c3c883d701e626924c9c0a50b8e17140a68791111e28d433d899f1465263e05285c70b86295433d867d14a6291c25488ea911f171c1eb888f0a1a264c1c18a0b132a26643a387970efa14a42bf898e94170f5c0798383134b470c3a683fa934709fc8f2833b0c7a0bb415e82d2933735a43c049938b8a171c5188a350e8e1e5c3be8d811439223e2e285c30b8e28bc52a899314a203cc3a387970eb228941bd846c8f2302940a685e507ae223c4cd8791135219ec4cf89a68f230f5c05285e50b860534447899b134626941c1850d01060ffc3a6874b0efa1e4430291910b4208a4502866b1216272e17c8352934b0f5c2f2899b0b8a2a2c33d899f1511268e559867b133e2ac24cdc5c5134614344e58383141626a44d287470f2e1e6c3be87590ea214a46e2857b231e18ec4cd4a0b8706143404183ff0e9a1d2c3be87910c0a46442d082291b4e28163388e689397268c2e28a8b150e1d1c3cb877d1b0229c24d1c5c50b862a145598aaf13461d1c041879b0ea229e2447c0a50b8e17142e183d71416281450883831396363c33d888f141d272e2e385c3141614344e58a0d0b42) (ReplayFast.packedGroup 6 0xd361908b9d172e2a2421c84e709722b7c19d834d05d6254207ac0f512a22f3c1c18be30896119c3ad877f1b6a181243acdbd18191dae3988b7517762f645c7850d029a2efc21c83d920121da43b587932322082c8f28aed1b02257c07a8a929013112c0da88748e6310fc0a444b99b021da425c46e3816613fa30bc37f16a11106138837d0f2d10e6226844f1775071e2208439018105260a48731038e2dd4609867b18290a1e4ac8902838f19fc0a48b750e6232620a4cb75080a1b8c30b81c7029209fc13782870cf6293c58087e3036a0b7c5d3894f0f2f366c14746e3838e229230bc2871012071c0a4827f0c0609bc5ba867b1a5e293c5808da7036a0b7c64f8ba6850f052413c8b750b09071e14381c6854b06d46b9885c850f19fc5ba880915b214340a4827f04de2dd40a682a5142a28fc5218637089e1e643b48286854b2dd40a4826f04f209fc28688090c2e053415284d9036a1e243b4867d139a2fdc7ff87e307b23272152ca65153618dc550844f0f321da487141498292071e5ba8404829305241528ba50cf6071c24d897c838f2e9433d850d054a05240a686e3038e293a371cb7523ca082c5f48b8d0fc6113c5d383d90dc640220e3c1c7036a2e9428682a5029a2dd451c867b17d22e34580844f048519c63b487970b4219c425d4ba5854a22965ba8321139625ea369c63f0c320d2628d834882932dd4202850d1012071c152814916ea053433d8d2f171a307c5278da7089a06d42fd86d3114a2c043dac62b0f691b4e4048be90c52090c58091e5057a1b4a0e3cba50cf6371415281c7155937161528aad0c42369c0a68c1e9b6b06cc81b4bab870e11da5d2c2a516ea0c84404810715550a9633f82a48da7051c36942a596ea20241528ad98cfa126c4c642a586420a9453cc33b1a3d0a9633e8a7916ea0a9455e8bf721c61da4618844f0a1a36045884a798cfa2dd40a68c0c854b29e40e3c321020f041c17882a4837b06f40e3802a94f319fc404cb750e6232645ba8ad9149a202455581b5183a14346108db5064205240a68a791b8a2bfc0a38bab23ca0af45d24dc584e218c42fc8da58e1636925d2c5fb114a1b4a56ccb750cfa0c844e5898c90132dd46da8621080a21a46e28da7174a0e0c0a68b8d07b2202456c4dc596ea10143108db50cfa05346068da71b7b2f3c5dc4bab9b4e2e9456c8bab0c0936d65ba8d2e90131da43b5877d101136ce39586a298a3314469d47b584e20b7c34687a90a4a1ed414785270c99090e13882df048536b60da8a3e9b4f17143404da1a43e11aa6ceca810e01366e913885c9b071d741ba4c1f9b06307a6c7cc0f10b90fee8ce83fa90eb21d43024d87a45e11aa6c1cbff174e2f3c5e54d8184e218dc3cc4d3f89b634fa6b4c37f172134fe2e2911c9a7714342d14d23836a48f268ec42f09ed34662188da307e9344e2358c0f20a133de2bf91e0985306d46db4bcf87b20e0c43e4baba0ae1de25c9cc0f0a5d1cc65ba873104f241ca5c6cbff0cf627325bbc37b05212dd6190904c96af0bfc2564acf8c66112c3d44aa9816613f2179c0bd088d03d617980f4951b117430c4a81a0ae12e2505c6550c7612b2398c731099e282a506c37b208128162e18cca9153170c29f47318b0a22a454687310cfe2734506844d0cfa19fc2028b8706f628145648466941b19fc64e4731951a22a45548a0d0e6229e45fe8c1d174a2dc41bd83d9159e119a398c67b17fe113433d840516022a04138862b05be0dd42e187550ebe1a34385850f051e1cc460d4af18f6e1932567c3fb15931d3c3ad4aa991522b245068acf080a273464e8aa907b20bac43e837b12812b665d28a7917fa402460e4acf9a462f22564c8a9151a19ec202867f17fe2a045d383d910f92aa619d8a9186420d32547c44d20112a365068d2e950f187428891f6950b165c0e5853e95032e9c1bd8b728dbf145c0df853c86671b7c1994a7997fa11345e44a738a964a1a3f4c0150fd129c6312862b0c4e2c2a4e4c9c908ed29465288aa309c22a72528c4e509c62a5a143ca4321c628fa142c285050e00aa525c96707b2251a523d093082928e6314862b15e103de07b8d19032528c62e18d82945f0e34512c36107dd287616f8916941b1364505c321140f187432d922c940b2ee44eac3d907f526562c692348da70cec13f82db0da60bac095498b8aea15c421a83ba915318742e48680914b0cec8f2864305d222a22c9c59324690dbe1b7853687e70d841f947e58c4a18ac58747518092024a02ac6470809008e02a8751094601543a88023094a262c33d89888ea301540118751094e25e433e898a8ea3008c20245e58b8e31fa0b1c65b0ea1008e2f28055114a058c011861f0b8a135c340842507ea00a4013801d06da129c3f248a580aa132c0a685e508aa22944ca87d0939f177c2f545e58bca26540b149cd97fa19f460649c9820212c24e0c6410a3a18624d2c4e709c62f9a4cec63f096126563f1805492b30b7c48c47e38c3e171426b92588ea309fc40645e580aa187c1eb84550996053492c85c70bca170c2e287e312b22ac44d38a89141e2af428680830ea246442d0899506fa29f24cac7c5045228124acc7e300aa05344ac8d07029a129446c49598fc601544ac861f099649642e38869094a23c24acc0550fc6132c30f92590b8e))) (q (q (ReplayFast.packedGroup 6 0xfba42bc2f902852106420885709ca21926fbc4d9208d1fe6335834a8fa71fe43e94df59f4a37ce23f8fa89be309cc3464def84ee40da3fcc7f90b36018c02f82ff040d37b669d81b3041609026f3c5c70bd536f604a82469a4b0c7c8cf4cb18b82468232ec5bb0cb91dae191876a82330c7c08c4039819200e20e0c5cb0381075e02d81d6982b016c8584bfd80b242a23e5c17b22e9083e10787ca8f9309343e4489b8196226a5f1c54b242634940ee487f82f233ea336c6e10d3a01a400281da865303cc8694317865219ba178c051072d0a8e2e1831681f3170c2cb80f90656072417882a285b719040f3812705ad0b5616a81ed05b5052e5d2887e8243048416b40f981f2136c2cb85c30c3a0c9c80b866f0a6e103c65840f98b86165c30e80f9038a332c29c860d0a26379a0a2c64103ce262a068c0d1012d041e28a838b0a6d03e62e18597120e2ff407c8a851b7a23bc083838b0cda17ac2ee85df088a30546da84d908de11d4282814b02ea2f8c74c81449b7b18742e1859701f213646de4a858b860e4c5424dbd864e17ac6de866f087a195c605834e97c714145f18e99005537a630a860705a903e65fe85970b8618746b980f911de14dc3068de7864e1ed46d34de5864e1ed26f1c13705a103e63368bb9207e03e455d8de08ad315a430c4de1864e45ca6efc44d08d503e630e85c30cda2ee45fe832701f135ce2e1851323b235ca6eec5970b86332c28881e70d0a072c890466d8cda170c2cb861d1b7b0c9c56f80af01a636f26ecc425088d1a1632085748cdb170c2cb8bfd0cda2b7c05880af06a61a141a74bfd8b86187432d832122ba18742e18dd50292144c2cb91d90b6e178e19085e288b3115422c815c8383145c0e08538957701440874a8d934a2aec5fe40f98f6a45cc32c80f91b02345a3f2c643151917a62f487e49baf3e4c739822d1f81375632d83210f6937461d58bf68f7f1c2c3df864c8cbb175c2d941078a26170c665858b0bae06ac2d9865d020d35ce0d58d729b9f19645d28dc4995b32b468b4dcb885213f26e4c3ef0a2a4762083c573020e40aa6e2c45b24a936f6870866e9b6b0f841f74daf841a0c0a179c0af05e5369e56f927b0bd536960c2812a9b37014c29b4d8f8b86162c9154d83834e088a6c0c18702b932c60ba8cb11a2d35f61b0802a9ae71bb42e1851304fa006c0148d7c99f7036408d4c9f848242f41a7436d86da0fb260fc2d705a6062c09546e3815e1b8a60ac43f23b5302e13285e0979f10cc1de4863979e297a0d5c5130b861bb42db81a704f9052e43183ef029606aa5fac641174a18625f9c5c3044609f43764be388aa218a075c0eb0c312ae6536820d15712f3e618820d169921fe321887e854714e430a82a284fb16dc2ed821c84f709ec13e802a974b0a045d24bb9809a42d25d2c28300552e76214844696eb36bc23f8e0295bf111c21585ea95b3016c7814abb89ca2f8a540cb490ba22d120a2c145018128e6321845f050618624acc44f09ce41aa4a7c64320d923fe09282d0914b23fc27388fc80db0174036434d869a005433d8864912b135488e40e581c6039430c487585060b4a431c4cf098d2026139827115811f963138bf28f6b135433746bb867a4512220c5c10cae13548194147865a022c12241078c7e15c207ac32101ea041c22087e50d7629e40a346bb892e05220a3c14d10120c846ac867b028e2edc5878a5d170a0df413881b50b06090e771828e828f14340a38ae115ea1ed456941478a1a18ac1388243148a1aec52081470ef1090e138862b0a1a06d469182430b062d942278b6a9013052425288248fcb1f9407a46718cf6247a220c32114f203d440487e502920c8425184a51ab205344c4850d10c611044a088f1036a21d41388adf07b20df4296877d0ce121d60da879706fa2542220ca5f16222e1c2208bb890c72e745218af916d211060da84409013052407a81070946129448447e58c3e369a3dac6290b06257492747318a1a493a35dca35249e28a214fc22f053d149652b81b5156912e61af83be887310f48c94375840e0b64101410781ea0c8413c8106869b005443140f586ea12e40a6843901ea1aec3f2867b157629745878c0b036a09c416f844d069910e607a867b06ea12e40a685250e62285c57d8a67036a10e41bf8ad28e6305243988bcf089a09bc21f8a8a8e63291455181b505be09c43cb837f16d5149654a8aef147a0b7c1388d230b062d6a25cc3210ed50dd61908a78869b0a3c38485251b0509be28687b481eb0c8407a826f0c0609e413f8b751b4e0d340a684b90e62296c5da8c09036a0e0c1ba8da50ebd1cc62868731089a185c21c87a9036a297c3188a148c2f0e0c30b473194862e740da83830c0b35643cb44b995122ae45328aa1157a0e0c286844d0c621ea21a6c14909aa0c8451d8bd9171e2a4c0da850d029a2efc1ec8b5906fa0a943e280f119f5051e227868c81eb03d41a684b90c0a03d4398834d028e2f3c5198b5106fe10e40d981b5206e2a220a3c32101ea0d340a4814d112a10f4222814701820cf41a7476b85e20d4a302c0f5069a052424f895e8973052424f89888873363c1ba434d893a052207ac73116ea1dac0a680f517ea2ed46188c0908960e0c273846715021d5207ac50d10ea03d41a68bcf0706290c5f188091541) (ReplayFast.packedGroup 6 0xcb4822408b865a022c0ba41018202044a7b2c0d504113d8e2c280f31a0d3d860b982089ebb23cc33d88f09ea7032c0c84f4d90d219ec7a5c67f149d3d2618f8f40910f221c4b048dd974a4712461c8e3118603cc46e4f47809204427a2c05102213bbe0268eee8e1b175c3864f4380220eb27a0c18706313cf61e48f1e910f221c4854f359e6a463a79cc0ed02a93cd62828f349e6f16ec2ed85ea9e6b18ec799c4291e63062427e4f2ba3b20e52794c02907351a5634a82929e4f0dcc78a4f2383ce081a78fc02f0b123a3c394c7290d413c7604184009e37302c2f5431d8b860c7278cc1ed06a53c5e18d89ca8aeb38442938e1c85a7079c2ba861505a50a26014802705113c562e485368ca7194c78d4e61804e118473084c69e2719ec53f4f0d8cce0d4a3cfd0e70f3d3c2e0e7820091eb23d448880f3118932e606c8181023532be6578d0d055a32e2657c2ab055232ba784c67b17a53c0e200924b0a5d3bfe2fa828e93e3445411040a5814a27c277ec19b049a076a77dc6a5006d3be688a806e9def103c8bf4ef381e627125e4c9ef01e62f22777c61d0c3e42aa772c97b1dc719f44c64ee1921206d44bf4edd83c6081a76dc8fd119a03cc4aa433384ae0ac419981dc9d9709cc763c20d06113b1618d834a9d87187c196915c9d7f12148154ebd865e0c0a75cc01b223d3ace024809a9d6307142e585388297052c015436d88b60db2757d0a519d53aa630f8659099619ba07bc0d902f203da068c04101a13a9e02591da9d47410422590529d3b0cc413a8302896f113c25b465d8a32197274dc5c90a7d3a6626c84769d2f175c8bb47d588421f52747c0c500d539fe12f82249cef109c1e04e398b2e1aa26d2c2e903ce080a6c6c37d0a510dde23a83768dfb1b5c37e4d8980ba0ea43bb4085805e0212680c67b130106be0d7821c98730ba41a8437786ee12940408de1094638e446c437786ee11d424b84a50a02141461c44eb82fa13aa61cc161145a13ac0be81791d451dc6789847f1e1113ae01780c724310dde23a849705ee031c6d284a506ee057c0b085011b2228b40c38d7f02f214146ca841f08fe065c36a86d1215e1dc408d84eb01ae12d40ab4c158456092c133437786a2141424b8501018e369461c847505ee05841bb8c1502f634046c8802f24313406063807b1a0236546c4841f049e39fa680c05d02f6031c03d83c91e263b9c20f824f1a0130566c68ef507923be21bbc4a5092e28b417b847500f614040fa83771dee3b746c68ef51d363b0c0be841f08fe2b621bbc0c700f639dc60a8e8f083e365475183771d953a3e12780c700f639fe02e817b1a01305674b8ebf1dca11fc20f8c149cef364474f8ee106ee3b1a61cc47502c23694268861f1872128c7479033087e39dc73f4e8f9d1e10342e38e778cf639da747c4a31d1528962128a249d17171c2e28e7f944e020c5a84e7d810623c273bca2901062d4a736c1551c6f006471b4e6784ea0c12730c18902a9397616482bf06a1369606a8da48dd3067411486e89c7b385c7088cb31c2938e633d88da9c6f009c1cc4e338052009c14490909baf01f412586c09b4b12940854cdd865a170444a4bb9831a408a519c5110b1a14e2516c0e71b49010e021810e825f04bc09680af22710f0e2168367078527b600680130f850f3e2e183ce804316f401049e9864a0d2a4eed0d90401274e2e38cdc8f8f03cc8c1468d8f8e1a3451949b9819a4294035439d80a60e740e649a1864e272a4c8c47b174a253a470c053039923462ee85708f8f1f1c51684a911c11f1e33e8a348f5716ec2f5478d83922812346c67b146911ee28d83b70ae90296052866b0cf641344f742b58cd60d4a052c0a513420c8c71c40a5814a0ad416e868d137209cc33d89ef133e166c54189eb0caa17ac4d8862d0c0e18ec21585cf0662277446884a7138621c44e983ab089611ec4f481c5037e264439e89ed1816088c1068fc28e7b14dc13e84031ae511ee285847b0f551c3628c85708d1b0b7433cc31b06a5029615a80a51a0d176621285d90b6116662ec85b28aab0d0c1a840a585ba02944f4859923ae1952052c99f13d618b416e850b0b36029432a82090f1a18ec03389c30e7e277423d83ab07a502964cf89eb05f6166c05285eb0caa073c2e7863b0aaa270c1d589dc879f165c2f542b5856a166c71b42b5856a0c744f48e3d079e270c23dc57f0b0627ac4cf89ee879f264433d89ef05f638cc1048cb71bad0c7650285970bd614e429f842b0a26178493d82630406081417c810a856b38f472e8d0713d606cc4c882fb0b362a0c32a85eb1362181c31d85cf13ba0ad44f481c90a6e26841b98bb909f209c44e1828f07561c1c18e8e6f0e7a08ac1e78fbf00ce400410342b58c5a142c826831b064626e44d082730662423c38087c70e1a1a3433c847b056939764cf8e369c7b0c9471cd04d1a0d38ce17d899f1c6538de33d89ee9c674a9480082029c630b948344ded8a1a1dfc3c98ded0a5538be0298d7c8d2709343494e2d80ae43fa715c0d500be063c3564e0584b60302110c41906b60eb20d8c221043a06c42d84e0381ce03fa700c181223537f606a850517391d5e0698425080e025400e83ec8043144c2d9401780c6017c00b8021226e080239dc7570e7537ee066806a8ca7194c79248658b5a)) (q (ReplayFast.packedGroup 6 0x152c713845f00fa01fc70a8e2104be0fd621885ad044a054c1fa445f81ce383414281810142387c23f80d70e6506668c489ed076902866378c6d08be028470980ed01de1592050c0e71c1a028408fc1791c1d028670b82850142117c2a080e71c1a047c1588e1b1f3e0664136800b1b7e1bea050c0a11ace047c0738e0d1fd6386c15882ab203e384a7f5c0a11ace105c013801f0152035406082652022406a050c0a1014e105c22f854101ce383414280d7004e0eec23c811b0aba19b4709856b0ad33dd4713445f804e45520efc2852002385403e8e2c823f109c0738e0d050a009c05483bb077a11e42a0811f1ace15a4707817903ca077c709411f9c2e009c1dd845f08f20ef40738e0d01ae12147118181023e15747cf8541050a31bc636866d1c2603b42b24fcb80d600140ec4fbd8562076242fcf9f19e5208e0028d368adb383c0678e168acb15942b686188db34284679428584920a148228e27004a412436c85d703d51b6e06a8d67079201c236cc283208a389c142904918de31b470b824b049e385470d85ab059603bc30c46c39c2201c40f886d88ad3007c06a86b0850b0a148228e26850b10ac1248025050a089481b42858492007c8248027003231bc636828501de17842b1c5630ad11b060bc80d700063fb4888457586023fb40c8406f8dca427c39c8697075e001c037419d831e387c02e8e0f00be02a421480d51f9606740fe85e71c22389c70b842104a2033c2ba854b0d8115d67078e17019e179c7138251084207f470880d500ba017c05485750d83384c7028e1500fa1b022bace0f1c2e033c2f38e27084207f47088feb259d0676712819d1bfa17142f5419d80be10a406a80a9018209242828e0f1f96063c70f826304be384c70a84fd0a8e3b4423c8489033a38320c7d12f06ce0d7c0548433090a14146fe84f70b8a133420a418b803a01e2054ce17031e359c70780cf208e384c126818b1c4a016c0bb80af0db63844361819b1046310403c85751152007442f90650df61bdc63b877703b602a42a090211c3d208e823818f1ace062c36d814104051b6e70780cf208e384c1268177015e07e416c8e1904da1bec8578c77026e38341568fbd0bf91b0e0c5818f1ace411c10186c302823102361d0471c2638440cd818b0406063c6b38e0f019e093471280af1c3a0f1470f814100f2007481085410db5062e70790471c26385c12680cf208e384c0c48e231046062c0048185030e383470d907705621b0c8304823883e208c70f50619c36411c709818f1ace07f41ea8e108317063c6b381fd1c22411c709805b02ee1ad484a818b20c238320c5d0471c26062c70d81ff1c320aa47675061831e359c0fe8e11208e384c02d8177030e386c12b9060a0ef063c6b390471c2605dc2fe82ad20c307fc70c418f831e4182411c4230836389c4118e20a0933f64709482386ce0b9a0c7c18f030a38320c7d0471c2605dc8248822815302a48238e130a8e107c0ee8e23031a063c70682b11c35411e83b8e1903e6061c823507785ba41ce0c38350a0db00a41de506999e6389a832ce0f0f5e41860c38e1aa0b707c4708505389a211da828ce1f0a820f027bac4210846107470f8f751c45411e8238e0ea093033470b46ff8846385c12880cf0dfe49c2823cd670196386c70b87af0df6411c3978ceb1c21411e0f68350a08b094470b5043831e3da281bd0371c2940f60c58130a06f092c70b42578556066c12b81d90dc231dc2ae909d001217f2816c2dd06a1408e2e18538a03f07cc70c41dfa2660472007c17f00b20ac480f909d0c2231dc00781dea03f00240059298a02f01f40cf9286a023389c21084231c3e1214711500f82f205ec7face0d0592386a075c24b21ed03a6164813101d203aa757c24b04523aba1d9d0072002387c2a0855b07661b661e48e24833b017c36e86e1218a1b642ae811d02360ab415880031c32386c0fc818723fe384470a819d1c2d3fce00781da9fe30c047f6c15f02a93fae2c88800934b19ec4d24fe582f6093c3bb4fb59c2e030c1508ceb000a38447b7928703e2384a68cc263035a16b468c821f1f6a39fa7f1c07d04aa42727f0d1091c293f5e09b8d67014202a420b812502461a447eb8e1e8d230a9c6378c6d230239dc1dd8e1d0a8219048ad8035058e1a447094fd9849a385a7b4c42b1ed13f5e20f8f691c453f462108fbf9f7e09947134fcf80c631bc6368ceb00d2384401681a5006a00ac8488e1c9f9705dc0bc8e0d026e1224073812a9f9305f40bc8e231c1a3f0e073813721d93ede1268fb69f7f107c7158e229f7b003c0ec4737836e152c39b909525013ede0fb8e1287e3097c21885ad07de0fc401484c1044a179410f4fb5898217927d9c13718813ba603e8ee89edf05dc0be81791c463dbc7064fb180fa01fc70a8e21084a47fa0dcc1dd0f82427c00081b89f5f09642a584210b9e073c1d0804503fa03542b9880100f207e470c81371c1e38340678179055a1f027cfc0cf1c1d3e560fe8d66944b100c5124f918bce389236dc6db03b50666126805b0f8641fc0cc819f044e47a470a4f878306130c7114f799c463dde0be8e0e9eeb3afc7104f738e6e1a7c88691f09edf12247b5c4291ed3141427e42118912388a0dbc54b06ae10841da419d833a08a40db82111ecf46ec866430b8616) (ReplayFast.packedGroup 6 0x3e7c02d8d6700ae432a0c1c41900fe018c70b8f9f00b6359c0ca8e251f22389c12881831c5a00cc82d418380b6359c0c18e1b03be1a5c03841959c2e3e7c02d8d67015203042158e270db23dca0c7c48d1c1904d61e4868881d303a470d405f84a2427202dce1703ee389402f80a91f3e03540ca84270182092409a8e2703b207bc709805b0a8a0f7c0c78cf31c461bec850842318ee461435a41d9826a389c02f80d50152065421380c11c22076470981f304c20d420ecc1f71c4a09247cf8e0f0a8a066c0ed903518ee08a437d8e150f5e097470d413583ee017c06a80a9032a109c0608f9f003e098c12f82651c26385470d81d91c22080c71e86e9041e0a9c1588e0d026a04a20ecce0f00be03540548195084e03041328e1b02f6098c709825f1c2a067c124801f03f2386415481d90f921b840af8725033b0afc0aa419581aa3e7c707805f003e02a470f830b04da0674713842b0182098c12f82651c26385470d807d033e3b440bd92870dc2106420f86d71c42388c0ca815f01fd06761368e0f04a20674711817d04ae1bf41fa426d9c3e0c2c280826c861703540fb8e2500be02a42a385431c26389c1318cce84db387c1368e0d01aa07dc02f80a906660c2c03e807f1002385471084250182381412f85728667107c0ce8e228617383c1858e1b049e01747cf8fe50dee095a185c05d01aa3e7c707805f01523ec48618e2704a2108412b86f90dee1d0c3bb817d1c462ee4214829d096a47fc71087a71c2909b606a8f9f03ee3894707805f015205e413681f903e63844709819b1fb2151c0ed86e10dae0c2c70d8fb11fa24a1a185c1791f3e007c0548575066509b61a88e191c1e05e406a8f9f03ee389402f80a91f6209b470982031fb2151c1568faf1f7e1f02136c0a900be03547d88e0f04c238ac0608e2308561bfc71342579f3e09b20fbce170af63e44713830b1c1a383c06a819d1c46108c0fe8e1102f2016402f80a91f3e3edc0fb81ff1c2638641568ecf04ae31dc70d8fb121390c2e2bd830b08f207f47c88e111c4e04dc2468c411c3e07dc70e87371c250fd67cf819687bf3f24707430b803e02a494142cd8302060c7fa42bf860245ea15bd00f054e385c7cf801f01520b3470d830b07be0afc16082b71c1a3f3c3608d5e87bf385c166835087ab0bbc1a8430ba01e0a9c7cf801f060209fc8bd87230e4e1cbc85d8fcf059e3832166d00f054e3e7c00f82c905960b0c70690bb21420b3470a8fcf0d3a1b5c2ea8f52859b3e7c67742ab9d5e3852142c5130a7908961af82e683bf1b9c11281df1c2908960d68261003e07c4907831523d20c2c11285c1048d077e2cf8e1723e6416a0dbc0a900c61a7c85080c104c6385c42f8e2681df05f490840a1882e02a428284fd053a388420c84851c3d007e0508e1f003e01b620f84191c463884282829c803f01b400f81df1c26028470f80e71c1a0a14077856d0556389c2a5800f1c36097470a8ed10dca1ce490981b71c42407470e42ab803e077c70980e71c1a0a1406b826504be386c70a817f05623342077c01f03be384c0778e2301ce383414280d70986388403f856d0556389c1328e1b02fe441a155c56d01de388c2618e21096a007c0ef8e130142387c0738e0d050a152c00783df1c36167c12e8e14803f15b40738e0d023e077c70980a11c3e0aac70d801f04ba099470b8e151c4e01f40cf8a72803f11e400f81df1c260aac70d80a11c3e03bc71182cd03be384c0738e0d00b20a140128ee91c2a47a4113907f1c2d0b3623c80a90a963da471342ab8142387c0738e0d08f2077c7098059050a0ac415582cd1c4e0fd484e872f18ee10bc2a383ab1c4a0f547e58f951c2110be14281df0f82384a166c2ab03be384c0508e1f050a152c3e0801f81de388c00f80a900fe388421784c30dc60302155c0ef1c4602a405f82ab00fe388426184fe8557077c70980e71c1a0164142909d18ee0aac713825f1fc10aae0508e1f050a152c0ee41df81de388c036825b1c2a098c713807d050a385c7cf80e71c1a01641308e1b02fe1adc3a481df017e035c05482cd0e65077e0508e1f096a130c3d38e2080db03bc71181df0142387c0738e0d00b20a14013801f015210a470780c102f203546b3806d08f2141427b84b50986388403f835b0d5e1ddc88b87430d2e00d401983db0db6387470883f7103e3892036c0ef1c46028470f80e71c1a0a1406b873300da01fc1e38e211c3a130c80e41df803e02a406186ac81df15b40ef80ef054e462c70a807d08bd03be2b28e1303be09840738e0d0302028470f847f01de03b414280d7004a31bc6368e010d8e1ce42b6861100fa01fc0068e151c420ed418a8541107a07ac2d782cb0c31077e2b68e1b0556028470f80d701ce38340ef8e010d8e1ce485785651c26060423f80ed00b20a1401286111fc6003470a83b504b615041fa81eb1c4e471433b88908557077c0508e1f01ae039c7068e010d8e1ce42b28e13030211fc1428dbf1c2e0eb47cf800d0c21077e2b28e1301ce38340c080a11c3e11fc14282a70556385c70c8f9f03e607b46df8d671c2200cc03586a103be38b439c85411c8936fe0fa81f31c4a0f246b345658aca385a1fac027004a01f403f8e1507ea38824f6c54b033115967cf80e71c1a06040508e1f08fe0a1401380250332))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc34b86bd213e40ac8ee84790a823fcc3d2400b88360652001ce0f0012384c0068e0d00b6359c003800100da387c06180690016000c70e84f905ee150423c866d0aba1e92004c009000201b470f800f1c2206943f98568801f016c6b38e17000e030c67582ab0d3e428470b8009000201b470f80070186401c8344009854e0024709800d1c1a016c6b38e0f0f46385a004c05b1ace0adc7074001801a383408f80090002384c0078e17001a383400380c300b6359c02b8d37005a000c01a803317fa387470882a70141003e003801f015201f403f8e151c4206b418a920f23d20574260808a8003001c0618e170d36001c061805b1ace01a40ec80011c2e00347068007018602cc02d8d6700ae1ddc84e8d3715b21a5c63b800508f201c40ed83ab20a1002670b80070186016c6b38057001a383470d817f00121ddc36880611c260ac4007406180c200347068e1b02fe016c6b38057000e030c00487770d2e002c70e8065005a00cc70880a1834a001c05880ad00b6359c00f81eb0a8200ac6be835f1c4207c470f87b31c4901960068e0d1c3605fc02d8d6700ae001c06180091a6d002e02d8d67006a0282004ce1b001a383400080090016019470880a10d2e1af484f8fbd1c2607b44018e188143001c061805b00d2359a032ce1b1c1e016c6b3807f1c420024000800d1c1a05fc00380c3003e02a48b38ceb02be1a5c34e815501fe1c8435e86d70602388c3d2819709ca0cda030ce1b1c2e018400482a7001a38340bf805b1ace007c0548e0f0bfa4374362815f0e4e0672030c2a7001a38340bf80070186016c6b380570eee1b44007c00d1c1a05fc00380c300b6359c02b801f0152383c70b87cb1fe23d4a006c061001e385c0068e1300c211e4108824d083e3ddc00380c30331003603080070186016c6b3801f015200340948643058e019434b8fce80cb019470f805b1ace385c054801f001a04a41648e1b049e018423c80070186015c84d80a11c4a0f248768e23083e0b3435c40a18e42016c6b380a9003e04a41648e1b049e0b1c0308643054e001c061805718de31b40f88e1121da388c20f82cd1bae484419c8e151c4219dc68c8e2680cb1234030400d80c2003c00380c300b6359c006869719d61b0a006c139213601840928e1708f2016c6b380651c46107c00682510496389c1d98e14801b016c6b38e17000e030c058800d0a823d840f8900105563842006c41f2136001c061805b1ace015c1da800d1eee1dda032c01f1035018600380c300b6359c00f80a90262385c0308e1305920b3c1638e1b049e1a6c7e7406180ca387c0308e17049a016c6b380651c3e007c054813102563f5c1538007018607740dc8135213e028c71286971f6a383a032c01f015204c400380c30166016c6b38c6f18da1a4470b901b1cee3f64127851b0c8203a4709400f891a387a003c0a1000e387c0328e1701d6384c126805b1ace3e7c02b80a9084e003c7c880c104be385403e80a7213a3ba4397854122f213e470e40a7801e001c70f8065084e02a40608265014d003e0038e1f001e150473b81831ef2124c750400f801e388471380071c3e109c05480650306029c8ff8e150b3e03ac70980a11c2e09343d041839c2e03ac709824d1f3e003c710805b1ace015c8658e26814f386c0bd8e0e801f001c70f91dd0a8203ac0038e1f1c2e029c70d80a11c2609347cf902b08f2003c0c740a7800e387c1b384270142019470b80eb1c263e7c05491ff1c2a406c8ee8541202e123475f8e0d0302388a050c0071c3e01940548f751c4e0284711841b1c4242cc2ef91dc800f007c0548183014e06dc003847902563f5c0984183830607667b78e0e830703ac70980611c2e093402d8d671f3e007c05481b7000e11e409882a7037101862a58182800f06dc03081d90832107c71080071c45076670b80eb1c2609347cf8199833227b40c1c5471f22389a003c42900b6359c05490b3000e0f1c2828182800f385c0758e13049a016c6b38f9f0faa389c7c8825f0a8e385476886e5213e1ce434b83b1000e37ea0dbce1701d6384c126805b1ace3e7c0db854103b2389c7c8806d0269076670b80eb1c2638341268f9f015210844f6847908fe3dac71141b79c2e03ac709824d00b6359c7cf8057036e389c2a584211002208c3e141b79c2e03ac709805b1ace3e442a383c910021a4c3d881958142388a0c1ce1d0806111a075c18304b638541318e271c2e3e7c02d8d67032a38940db8e11196603ac2ce859f0df638843978a2522f238720dbce170306065471281b700b6359c1318e271f3e07948ee8e1f19e60f248508f72836f069470b805b1ace060c12d8e1504c6389c05f8063003e38842cf81b722f23874029802b06be0d9470f85b90792150c0f28b7c832b060c12d8e1504c6389c70b81951c3e157c8ee81d91c4106560c1825b1c2a01f41308e1b04c6389c1248e171f3e016c6b38057084206540ef8e21144a0d84201901d0b3a00841cc8f8700a61ad470886eb23e5077e0c1825b1c2a098c7138e1703b33e7c2cf81f11c7906560c1825b1c2a092470b805b1ace387401a83c71f3e016c6b381f100d6384434f8229214d060e03180a9216638840ca81831c3d065603180a90d61060e03180a903061ab471141839c2e016c6b3818307923e447138f7704a2) (ReplayFast.packedGroup 6 0x2b4a64fc67b16f531be019823698db09cc45dc20d1175155e8ad85568b4f143438c871b0efa1bc43c9852d0e820fe42d34c5585f24a9a60ac61f1bed2ffe17c835091770f6422788bb09790c8625b861f09b20c821a6c67f16dd0c86190834c97fb14242d14bf59b0200225f1c1e708f62df25dccc550e312eae5d58a7c832b184c0ca4bab836a289a54fca9f118d17d618d89cb095d10de29685f50d71005600a84368f9300543e4414b802a052a27fc01509fd03ee00a80fa8dc30054370451b802a146a267c015099d0d2600a83488da700543694991802a264209ac01502692e9600a90b2971700547174b7d802a2fd25bac015235d220600a888096cf00546e746bb802a1aea0e3c015038d10e600a843896bb00545d241bd802a06f25a7c015204d030600a80c0805700540154ad9802a400a54fc0f311ed29ce1c1893094a30e0c35c4a47889618cc28587a88ee31dc475244dd89ba2bc24f6c0f305be1b624e4c1b501e6418c3ad875f0efe1c2c14982950bea370a4e0c3d70b5d23fe1978304900719fc5b6421b802a05441f485bb0886200c09a821b0b6923761c9926708ed22e604d924500960a1244fcb590c2e2de2448c3d70fc121067798b588fd3133468144638b7e46d480c846302a904ae06f812a8fa70d5c1c244178b8a1e821a6c1830291005e1bf850b082d005600a82dd254e1dac00b4015869a21643f484a9002a21043e9486589964732277c4ef24a1217e2e68246904705f40c9406d8b8e01b2391c50b0e45207e3bc868f1d95206e22a900484bf0be490b41af8b6216dc12f81ae900710ec88041718b920e3426b817086f319ec1bc47e5907a09023d3ca510f4e2a7a3ead0550bd50db6216836d20551f3e1cd83970b923b2235cc33901e61ae23e5c67b16c90c6618f83188c4b18a4312414b8fca052a3e4c46308c200aa29ec4e7014110c63418f450a790ade6cf82b684a7016c2188cb08427071471c419f833e094c10947c396ea382a3e0c06b0bfa00c400047b388622192189c18706263ce23d8cb4f17160dfc5d447a7955a139c54c47a389c613845b247a18c3e44123a3c31b06311ab601185d484f705f40c08f24816b3ce435680b5099a1a4c13d42a180620a8239dc07d04964272393c07d00f63962392c0cb018a38fa391c383133604a2390c60b0c2a15c21e6d0410e760f320e0c66b03811bfe37e850b194d1bf62bf850b1b1908fe2bf87810e7e3ff20e0c1c50b2e38e42f5832d0cd607142cb84c5038208fa375c59124551ba601c90b721811b9e0e288a90bd60704354823f8aea08fa372c027003a0442370cba50dc11b8e53789bf01e62c9a133c0cf04ce1bf40cb46e18c86428c46e46db938e160c4fb46d9a526418a368c32f1ecd1b0e4af88d901e62422010d00103d6098c01044c5838a1312360c46d243e0b3a35cd21f05251ac61bd80708d5b03b40ad46a1889e139c24046258c56189457a469b8cfa2fda249ca8d181903ee07d810500550b3616684928d270f947304691819230522ecc5bb0bb11a2620c92c083b717fc0ed466d827a1ee2308c4d71755183e32b8cdc8bfb00bc747447b8c7e11ea031c0631c0917e617585548abf191c2af45e98b8e35b22eac4cb235916e62de914c8b5f16ec74b459f830a42022bac0d31ded15b62e38c9e84fb16ec13e45698b8e091a12cc25917c5159632c8dc48abf18942f4455185022702294c35f06d211da272cb5d16d613945b34521913e33ea28dc5b10b6e10d43e740a9898602a227fc04f20cd13de39c86a100d102161158084899f061c8ff44c1898640a20edc6070c2a18340ed43658a1615f41b244b78b8e3b0a249c1490b9a1a0222fc639251a07b4764436586ca4102217c4a90255105e1b2882687f7173463f43f58b8e40ca1efc32720990ece6ee88ee8763187c45c438f871a23ba1b2d21b0eb50ce6079846c866f014c79481cc866714ac91382ce862f01ec02b80c51d2908fe123823f063e39fa185c5971d61043e0288475207e043a172c59520450b3e1398292859b16fc34042c7867609fc8dc42858b7a0a1215fc1b50ef61c0c77f852a857705e40c942b78a1618cc2fc424384e6090a158c57d25410aae0aa815b0312131a154c8d512b603cc482426d81e6148212dc3c722de088212bc0570575084617781e3068223fa107c5a3243a0c0a0fbc6b318160c620f2c537229a145452341df864a171c7544049809202520eec5952549076e8ad83be83b319fc5d341c3951a30820dcc5bf25a506de2089124835b04f430740eb8cfe03ac326419d8b8a402a0ccc5c70385065622984570289063e2dd8e970cba409494541838cae453a09ac5db228104a61c18528823f0e3c1d140eb8c5218945ff8be5093e25d2074c2e5069502b6013801d0211001e0038e6b1c9a08a472f40a983123472053c7470a1e1542051c07b049608ac83f40a187b20fec25b407181e64a4c236406d8c420c5a032c4d9139101868f7814280bf160c297405b8b8208642db401f87d24542007c0d3012500362e581c51995002e067805e80130c9c1a74007800e3eec1168f8e800f08bc1158f8a80070c8c71840018006384c0008007003e02a470b824b049e385470d81ad062a483c8f4815d099e022a001cfd90003000402d800b1c42383c0368e1f001a38346b380091c26)) (q (ReplayFast.packedGroup 6 0x7262e687a0801b0724006846683930724233878d140a063c30f85c309a249646c188ef01f215ec28884fd248a06cc24b85eb0b9e17742ef8a2f094a14f42fa867b0c9610044ff89d1135226644df89e71b6e083491c87068803100429d8aa314de2a2c50883d9041a020c72d440186e636dc38387010e9e1a3c3468401010623ca346c68d176e3b2c59045f58af6144427e80030cf62bd45338afb158e2b8450b8c6d161d14f626884551d52131c0c482d28393072433d83b98cfe25f20e4c4671e2e14f4323857b031e144427e867b140a072447785c3093617ac2ee8a2f077219fc2028b8d0b0a2e9c5278b3d0e422fa229ec0030e1d0ee622a84cb098e06241dc44678cf6063c23384a50da5119e2c1837887130434000426d86f609b20c7c6db001a1b6c50288ef00a6191c2e1861d0af6063c18d925908160e5c4e5835303da11ec257418f8db623bc0018a05031e28940e4837308ce0e242fa843f0a7a19ec54a8bbd17b628f45938bc117221c8613888ba8a7b2b9456a8aef15d614f457145f58c8e34ba1c4c3cf0bbe28142bd85c3120e23bc029864701f21f241c4903f13b612aa233c6db0c8e000c3908d2e831f1b6c00688810c8e17d444086db140a06cc477837301f2170c001857b039228944c8843f207e0d8c4ed8c3d0cf6192c0c784670eb61d7c3a7870b1b6e2a2c4d48f1d142130f633d8af514ce2b1c5bec9b7152f09cc19149db89920aaa4c8c6db11de28140e4837301f226421c4c57b0b86241c1c4814f03d122062bd86db0a2218fc50288ef00a6170c30e89db0cb60c6c48388811e3211ea4edc6db140a23bc1b980f90006072439089918c8e19ec33f864b0b0a0e7c0388b3c8e4318fc50288ef00a6187421f8397195a38ca387c67b0cfe2c02370c32901e6488236dc613193e1dac3708f170c2626841bc867b0c9610fc38786db0e422ebc3588b428c27184c37048198cd6272a370c67b0da5184e00186470b063c5c13745f78096013c0ba45658a224a341af898a89fb0e3478a4065894a019221ac1cb037e00aa1c8c01907260e442bd81070c3a14dc309860d0c0e10d2092c2b922ad000e092800305d20f3c61c82650686123e16983528587187432b85131471063e226844b031e2a5a091c2eb0686048c168418f8bee113422586b913b50496001818f024a170c2bd82e9079e4a9c18e8adf0856035461c927b06a60a0c10385130b7220446b982c305961a1493c446f88de18621dcc4fd1b6a17521dbcd6f04890e462bd853f0a720e4c5ba43898af600ac5ba82c987124ab2092c125031e191c00180f90b8615ec25984b1020e0e340b88e9b0a6e16e48aa804f20762dd443c81270c860b541e7927b169d04963238003024a170c255857b020e0e340b885370a2e03ea0f4c44308760302092c003031e15ec0928391071210ec370412585d604942e185370b7237a41a0906f079d063e001864711de281402985110c8215042e182a70af60edc1dc8565020e262c5ae81e903de1a14247802b031e13d41f990df1a2e318406b8c6507760b2462e8819187915961d983b991de14442bd838902890ede4778a0500a614442e1861d0af633bc1db84b3020e114c6568b7c876f126c50282eb0c8223bc029857b132214441dc85c30c3a0e5c1b183b723920bcc1a884fb05861592677c57b0c8214441dc88ef140a014c1c6838909661b865ae82eb024a46e437083430886030210bc583042d33ae264866e999f0c6c53c400380061fe63fc867b15a10b4e2bd866b0bd610ac1694ca78032025a5d5c67b16d319fc60d4ad196f6160461247f98afa160c33d8b808b6b1fe42f541b1836216d2554ce6d10c9273e22a84cb0adf038415543b98bba0ee42b749c18af6273c06049a393ee29540418bae91a302bc05984fa908302bc55446858c3e196422a8618891f187c56c8b7c85af19ac2f542d3888a0302001c6410af6079c169847b05d2000c95382031e4601145ae82d7091e42247869102891f184c2478684886b13fc23b42d383ce19042bd82e9254e3694791804505a610d43a9c76b03990b4e174857b1e46369402281e70c82048416985f900ee0d241a088d101811c8653f858315651c3e5ad858317a51b4e4c08583128510d60128281183d0b4e17781e70c8215ec88982d305a21c8421a81230bbe030403b8f228ae33674869428386763b1213bc6130ae104861418120837b19ec4fb400384ee000c0de80df05ad1a561a180c08647112c0798694837b06f46f7419d88ba1b4a036c26f170e2b443878753162e2e1c5bc89a3138a09d45ac806d14fa21041918bab033a0a4a191c3230f330b74953432380da29f43e3819d8e021a3c673406d8f322da426486590c420c8c8de819d00da060c745861716a2289c5c1820d1d3a1c6c3a784008f3309d4318844d19ce1c6438e87990eda142c286918d16fe27045c14b858d1e44b2387c26f064e272c4a042b3889a3684869426f84de329c16f867b056509be33d8ca7163209bc66790e485671dac53f426fa1ca2dec137832f17fe250a137c2750c5633ac38787b7056619340e7857b0afa2e04137849f128509be5ad8b65095e112c4e582f906a21dac101841314fe19741378b8499d71c5c7334cdd8cf64392668c67b199f12944a14cb3865e0022658c4e509c6139c5af4ca78cf6) (ReplayFast.packedGroup 6 0x422a5e6ca59179a28a2501c4a50cf6280c5c791df057e28f25e6c6fd14692e3e3b58b3f967e2ada501c67b14062f4a237c76b063a11ba59fc76b15161bf453f49ed8cfe27b2371c67b151516d633d888687db0a2c1c1852f0f061c2c6db86e3167e0a5202dc05b04a60fb2056c4d108aa02b42da8b8e9787187c32b85c113351b8e8478295110e1b8c141c2eb05052ede4fb8ab300061ac45e944dd942e28d426e8a3c97570e0c1be8b5a9753035456f4a0393ee1ac455949ed93da280a0aec6bb02b92e861448da288df29c4323864d0f6e1c0c33d867f0e1e16142e58c29149d0e4e1c9838b16ba11ba5cfc28505861f225cdc86501f612c25cbc44b1be113be321916b09dd2e4e17489e88f930e4c1c587c882bb3604653815c971f02b44324b898cf623ca29ecf6515bd057629e815c89df13242774b7785d60d4a5bac2e9040239740a14ad785d6378a456c3270f41018656b80608d6303cc2f7c5ef115a1932056c0ad0d612cfe07989b695932b243f04b01955a0b7c5804b278c8e0bd23cfc79f229111ce09c84728a4306042904ae98136026400c8ae8833f4424863819e964325cc1ec895095e719fc5d046378c6e2bcc3198b088c6f18d431b8bf0963b28fc0418b96962318cc44f49db9ba22e1a346cc41040915be346856e913f0eac29545b58b6a38dc4ed459994f6227a13ec59904f92c0e0418f0295ff15fc60c49d794762e3c04189d695fb14b442e850b18592bae285812895d302bc0aa4ae58c8e12ca2d9c1350b65137631584dc86d747742ea8bcf06d647aa571c0bb043e3d02094c383188a04a21ded1dd077a2b460148ad0951b36c47b2809894e724cc539893a880329ec546858108012a063dc82088fd7111416c45b587e616d43f5454f95022d32295c50b0a9e4344295480397b2200c5924ad781a205d2568c51f04f92b0e2d68222955f2e045c3857d16f52a362c085831799156e2ad820894f729ec5e8837b06fe2eb253dc37d06fe2e3a0fec1fd00ee2b7a534cfc51faa08ac73c4a618cb233aa4cec63913392926256923709650ef61de927d23ba02fc0d8427d8b7609f42d84a2f804e132c1f582aa8d271a4c0154a2b993a19ec0ec44938cfa30620e1ca8d0386124c2708bf694072f0c1bd8b9e93e70df41bf8a2a93db0df41bf8b888cbb32f432e91dc93d719fc56b44e3926e250c271893893bb17ac221843b13a309944e7c187018126fe013839a93772c4433e8afe9373327c5bc455b8ab608022ccc59907d926ce6718a5e936319f44a149a989ae10524cdc4d120652646028839a8ce319c448e48bb99ba1e42440c0cd21d51e8e438837089cb32c427287a316e5204e018802f0001065e0658196901b0dfc4cd92529007083451d47e9817e331a3f2c37f1726209a3e4cb7516ba2032118c1b304611ec61bf83648be717cc23547a18cb24a523c6c43519951cf61058e9c8be30a3c2f8864c8483171c120824720022772390c0671e150d362cb834c84df191c13746e78cb21fa2350c62f0d41021606280848b970de464c44c58b961312370c5c720b91a4e266869285931454164461188ae184236dc5c30e790bb6176834a814703240514257819a095a053c5d1014d15b6192856c88bf163422f425b806a096a0f2c5c903c91b4e0678fe48d67171c1d846b1939e1a361f780bd022517d61bf837d128916d605e8aa88a7b03846f0406185f20182233c2751d8d0c8632d8320865b09344dc4199865a023c0cc43b78fca08120ddc01b037636f2148cf61040d09de104820702e6098c13085b4842f15cc65e84c70c1209da0fbc0b1015e0d1c00441c18be614b2038c67f136100363b581c100e2003466841c199ba003610b858100e21294006818f8cf6261a038c18f00e2070466e832d0b8e003400186470af603e41378dd50c0617ac21e81f68383063c038857b03820a441a6c5c70dcd0a462e3800d0006191c2bd826f063e10fc2f5927b087a1acc1db8240838301c42e3818f001a15ec1a6857d0dce200a0c7c071001a063c0e085c7001a15ec2f5843d181600220e0c5c70b02160c233829103822f32233c5c70b02160c0e08aae8523171c14881c1838213140e28575048d0a462c0858300062c0c16f82710521063e23380f9001a063a233c00d031e01c42e3857b0dcd01c6038846719ba085c03884678636111421e86bb069d0a462c0858313e603cc148843f08030dec3d842178b0200345d5407180e2000c323826f001a15ec10b853b14f6280c5308a69041a143c2e182750bd6173c107833114fd085e10b80030c8e01c407c826e842f01c410b867b16b5085e03880030c8e09bc10b800d079e10fc21e868b0cf628a460589c716a62ffc0798083071101c60388581001a19ec55b407180e2003433d80f90b062b42038c00d042e10042c085830af601c433d8bd680e319ec13882df087e119c2e1843d1b9214f44fd82df00e21b844f6837b1736458c5ca453d93762c740798b7688cf27cc59f86b1175110062c0800315862ba44d9827301e610fc56d837b0c960a4210bccdd001a085c07c818e842f160400682170cfe2a9a10bc00d031e1604001857b042e0b7c1e785cf0cfe2f1460b8b37149227ac106807101e6204c1b98707255a1e4c5fe42178cfe2bf20c7c67f042d0036006840119a2063a200c00d19b9))) (q (q (ReplayFast.packedGroup 6 0x26643588a3c856319ec15f87b705620c143588aee85630afc3db8305136d09e633d8821152a19343db91df14fd094e33d8f4b036a0fb20cec2191a4a094c8fa86ba80bf148c3b5805e80b709e410c805b1e92009c0ab4177804e067202fc17700be0ac42be800d03b22bca158c1770762017c00381b307a209c416f82b115e6076433f923d17450f460bb805f13d505de30983b100be001c0d983d109ba0b740bb82df254e3c5c56e8a13157e13be40f922489bb0ec402f8007036613bc33d8ae087a307641d8805f000e06cc26e817705be3c5c56d8abf0a160ccc25283d089bb0ec402f8007036613bc56d862709b90ec602f86e2860b18ac326405f8c26017a038c1d90cf62aba02fc67b00e20ec418282df164e1c3c00381b305be191c78b806d06fa017c3c0875d06721294577455b809e44640844305800e06cc5338b271e2e2ffc537832f04ea29fc1be805f0ef21a3c18243b18cf601c4003855b076206cc1f6c67f0c8e1c3c13882b1247a306c0ec840487630ec41f645339d7223821d8c0070366169429985910b660c9462a85c70fd631a41d845b3800e06cc2d285330b2236c42778a17010639cc17c891e8a672c2c6db87070efe14cc29745a5856209cc1388ac71e2e247a1f6c00703660fb45778271056248f45eb81d917b5156e33d8a7f000e06cc1be805f0efe1eec410864c89bb25748f040718cf601c42be800d03b227ea038c9930cf613742ad82df118a1294038455b932619ec00381b3136e13be138862b0f7e0a3a26ec007036613bc16f89ad00e223141c1849f0a5e26bc26e878089df001c0d989b71b6e1c1c3bf8bab0a5d13763ae8cc088df0e0c23543d1935603cc56a425d8b7602ec12e85b282ef0b7c4874007800e0c741bc81770afa19ec00680070b761bac5b442d78ed62adc0ecc5bb0dd505de0bb83250cf6001c4e583b882ef001c33d81d90cf6001c0bb86470cfe341c52781b501062dcc1be8f02857b19fc55642678ed61eb20bbc6470ed61614003c177000e37bc62a8003063a06ec2528395093e099c16b82bd0cf62fb44fb8baf134630945bd8bd3075603cc1bd8e7b00021b941df42bd863a0e5433d82bd17222e645a987b117650af65d582bd076e2964520836514790ede0da80831c8d0b5e62a8eb3074a2dd215ec9e11332271c4fd823f2565099e133833482ef001c0bb82dd254e000c6f7831d03760af43458d0105ba0b5c33d894311e6236c4a9898712d60eac0da837d0106391c25c8e4885af157c33d8a7f15162a7459f8ab706fa0eac3bc87810a161e1439f85530e420f42133c67b04cd0af60038def063a08040dd8ccf092e340400184ef057a19ec16b43478bea29ca16bc8f311b625844e48974857b19ec4438a9515161c8c55b4177800e37bc18e8201037605dc25282bd0cf62eda15ec003093e157c5fe4177863a34040038def02ee125c0dd82010abe000c5fe42418f2a2bc20ddc5911b4905de18e8d01000e080417480031bde06ec0bb420185d24a9a0ddc31d072a043433d88871d6a3bac2f781b513e6287a0bbc0071bde2092003c1bb000e192c0bb41bb8f3205da003c2010482175c0bb82dd0ed60c742c88209040632dc15e80070bae191c0dd8f1700da127c252867b147a290452a888b14b90906100817705ba164416b835284030804252831d1e2e1dac0bb867b04822c1c16f8ab284831dac24f826705be090450b4267953a2a2c55b8a9517560d92120c2df036a2b1c5778b7d15e908063b58177037719ec5934177863a156c0dd859102ee171c19285e918aa379c86c8445087a175c2ef80c1069e0cfc1db41778376164428082410bae177c10082f91e2e2ffc7e98f71151a404c1a3923b1f8205dc1258266840309040dd85910402175c18e85cf0ed611bc24b868b0c4a19343db867b0b4a2602120c1bb0b2217ac16b85bb1396111421e868b04822f3c0038b8888df19ec26e4241837616443ea41bb84020c7423789d3064a17a462a82410376173c5388c55064a193464b87b70e2e1c0c3bd87bb0416171c3b5867b13022e3c6f6912d16960ec4443871104322c3c4ff87c717b51c468c18ac683770c942e38445087a1d5c0dd8507069e0b8435d92c5234642f2100c31d0402156e2bd800d0b7617ac2eb87f88403156c4e985e918aa436410085911bce0814222843d0bae20f435d88388ab711bc2c8873113960be478b8bff05ae156c7e98a8d04063e4c73987ff04ca38ac2b5822f1e7e19ec24f8fef0e223fa2398c31d08de16445cf85d70cf61dac26e84970d1602b4312831b0c9a0d3c3db83150ef6001c4c08a3514521cc452e44dd863a04344438981072a3aec78084dd036a2eac5454b9f88de16443b5831d0bd616ec3458b9f021a19ec44389811d763b9c000822f09b92e7e05685050d5928be32b8b9e9407115451740658936019205ac27901691b6e2f386da835f195c0d745a78ed6440a032c4a700c90cb60da85a6814f18b4053420188de274c80085e9074a080417c85c7064a089c3b5831d03be298408683950cf626044438c37192a326c6488035175635a419647958ef62f32237c46f063a280a2d2c8f30f2a0afc0038a8b154614ec10585a4940729c432687b70ef61dac61e8f17140609ba61ecd01182f29c45fec64d0f6e1dec33d8bcd967e0afc5e64bcf8d76) (ReplayFast.packedGroup 6 0x3ee2182c1db097214da176c42d0a3509fe2c68654829709fc0a542d788aa132c2de85130d0a280c46e8b5c829714dc29c805302950a0e0e688e107f908fe31e861b072508466b8852e82bb27f40798bd882272f5407989f8821328ec079899680eb270c5af8a77162a2a5c5aa404585ba4a9c16e8075050648cc541876b0212057436182d3205a084414688f102262a0c3b586c30a4601144c289410afe0b8c4c4415d85ba4a9c16e82832466333c54180750ed604240ae8a0f05a62ae41a8908b04220434549852314fa0dfc76a843f072908462aa83410ed62a0c5078ccf0a4629f40228ab503d215fc544837d0421057616e82832466333c541810902ba28644de81b505a62d240898b25131e0dfc58b4113999e2a0c24b8b2b1506333c5a6862f0a462c5c022854f02262d120aec2dd050615549198ccf150601d43b5810905ae0d44197834121160bb4086823f059e1c1c380877f0d1e44b440183050b2206ec21f8db1091e0572182cafd03d2185a176c341065e09cc17682cf0e021a3c86642eda466125c5418ccf0aaa1dac29181b3037607a405682ec847f2a0c0d981b50376289c11f8a3b101a296a176c1b50a4a289c51f89b31486142c227876485af0b7414182d3999e15541a88341088a07820d8c3e3085606c2141ca8305050af619d831b05d90116844861f0c824a9c2c881bb058e065402285a6850701d40848ee483c316ec0608135084a06c2089c57f113d01d603a84a90226042416e8c5505060c1424f89a1139619ac1ea85f906820b4c15e843f0ed6148c2cc81e114fa2d8c5bf8b51138a03cc2258aea83c30b5c95587810f061d7438590411536277c07981e0857b1dac5ac8a9314762c9417182bd17b2173c0d8844517490c16291849f02410b8e0da84ee85af2fc429287e4857b2f545498a3b05ae2eea11fca270afe295a0f0c46b1ad6112c6d640758212044c3b5852305ba2a0c4d08ccf057a078403a82e1254e1614683886901e606d411f867d170e0dfc171423f98322cec11f850b06650b8e33e86c116990b865418d2e80eb1dac95381bb058e01d40e641218ed6190495381e70376164409042d7836a2c42163c5911e450af608982b1950612aa135ca29036a29fa0a2c04b001d044e25289a1028a17e46678112828b042415382e30e261a744d082dd04d64a9c40c82b0824304841038075039a0d24014814484d717e413542b18a461dac2fc8ccf094e126c6e58aa9038621a42c28d07193a06d404182b1196e07f472542b196ea36c4734800103a235ea038c45700e10a062498c2e84df003c4d441b9a36a06e400f88410312005212ec9db185d08fe57f8b7084232af429d8ab5157209ba084c76b0f32084408481f7104a19ec479888712c206d4667892f12860dfc36041098cf6333c3cc821104ba23cc48581b50006148c16e892f04e61924919849712d60ac40848975089e22f44c386410376017c0e64109921606d44a184550cb2187c00185230502073401285510212261c43291e106e608fa158c01902b6223c140c43f000d097633d83b904231dac33d8211093e1e640fb84a50006097454a8a9d14fe0dfc445836505ae14ea12ec49f050609745208999143628f4314844b01e609cc23483230eaa06cc6f881bb0a16296212ec49f0506000c21f81b50a46001c6d8839d04ba0a0459689e1173209cc52842818fca2c6454b89c684bb2ef44ec8b5b1722020c5d58e81256608fc2c88bd6842319ec12e81f70f320844323867f171a1614697839f1392293a108c25d03ee1e64001864705ba0a0416381e10422087433f85851a5e0e7c5278b3d01e606d43608333070614242868ba7003e1012140c25d03ee1e64667867f0c8e1614697839f149e2fa459e81b5152d09be2e88c5084bb19ec66781f70f3209740fb81598bf20562135c351068207a212ec49b0c8e16147a580030a4619fc5f48ccf0bf205540898cdd004a006443281cd06e606ec959823f183507de1938d5883c30a040f0894e833308341968eca82bb0a9c7738ed900021a4437d872f18ee442476681ef2292365a05dc0bb017a1782038c38704d60f9c3d1405f804a0a040f08c1e80ab1dac038805505ba48cc02f405580be01540ae8055087e0ac20aec8392316491a0a3c1470d7501560fb805f02ba0c8402a84b720ea345a0aec05f134207dc30f832709b2060c004815d096e17940cc82e120f61fa403c8c0b0b2231a20fbc1f700be268457241f780be148c02a8009072a07dc120c33f067a10e20fbc05f001248cc28081991342148c0af826f03ee1fa403c824103f6379c63490c303aa330c66f8d4b18ce0e0411b42418012133c4e9421784ba273a02ac30500be05740a4867b057a3d2c1e8805482bb0c1402f84d5001219ec07a81f70fd2061c0ae80c104ca098412085910a0a085a120ca7104810c160ec8c1680bf1dac02f867b060a19fc5804279864a09e2129ce570a963a1a02fc05f00e300342c186470a4601c202fc76b00be0ec412985cd064a017c26b861f0ee619ba1d8c3050c8e0ec469786b1073d0f46691867f1011067632b85cd09a640cc30185ff033909e626683e90dce18042ff84c7037206242ed81e884a70ec41298279094a0ec433d84970c4a19343db82bf11e50ec63d68305887e017a158c2530f5909e613c867b0562)) (q (ReplayFast.packedGroup 6 0x2ad42928d3b24c6423a090c2e9087e04821d7c34310710e76616839d1726295a1cec5cf185e333c5a28045041a0e7484787010ce62e121cec1b5079e308a1a1c341068607a20b2c165010620e452b43938ed62ad2181c273041a32cc18142cb81964212157c2e9246509f629a8394842726d40798aec842303cc108406f818e1f72009c47515750016210854b00de02ac00980051df20eba093c4b509e901ce10981dd03da0ba4093807283db0ba4953827c8213042450741cb8a22163431c81ed1315063e0c7876b14e9063e0d2818f16c22d9418e81b303962b2c6db87010d1e0abc6738b128397063c5b08393073a0c740e5800f0b2e170c48383cf1442069466782e915060b2c5b1800324750e761c9818f069a2d821c9c18f01f22d82107c331041d06960228acb05be2d8c49a84a9034a2d92160c597043a38e20c7cb65031e41341c982c116262d941928a21036a423c380868f1506339c56543938582148c5b2804500da24d425481a4855f19ec15742d185f64a9a160c7cb055f413c5b1423f88be164a0d3c5190b5e40ac44641a58cfa2d7a0c7c67b16c5055653f908f1631053e06c82ae8043170c212836f0b721aa493c83610042111479b8ba5029e10d2010c5c306de16e4354805306c2109493c85130cae1874795844708aa03540d48155034a2e2c07080e7031e07b401081431339063e30e823f16ce0b040a184b082ab170c1b786a9084a16e493c85131e56055430e865708aa06a431e805306c22d9c25884cb05e64b740c78b8b01ce0bac168418f804a4a6a0aac5c306de16e41b084250c3a195c28986a924f23cac22a81a92062152422380d5058a05543228651052105562e1836f0b72109430e86570a261aa493c8f2b08aa06a430582f301f2063c01281a70e8e05520c7c61d0b860dbc32b85130b721aa421292791e5611540d4863b0c7e188c22380d501a60b140d98b8b0936054c3b5830b0522124416e8393031e19c41ce83b10b0219343db8703182216121d8c92b0662261a1cec98d066224b20c7cf5d14d2063c48487151259063e2c0818e835318640d480ed17150dbe3e88a2506dd0e4e66e8940870f017403f841921390e0606790be808705d40708042809f069c8f4836b03f60e0402782c5152212421c0c4db01f20d9419385f6809f0dac2cb8365009e012c6f0436b8bc608760d3821d1e6e360a1b2c1a70ea50b0e30e82c283930c940e443338ab221c2182c0c90e750b6e35e909b08fe107c7a1835c85ab00644df42d395c6055a162c0b1228d0b0e2e4900a83170f041df80b303150ac677088f0838730e40e18343068210e213ec2e905a509be0128019039907167d2841f1f51070e54184b08297132426340458ed60112082c1c5063901163cc814b008a0b7402fc445020901160a5805f05ba48cc2aa826f000e01142cb81c2808b0114680426f887e052a0f2ca0d06f62b22082c55507aa0d0408241e396ee0f5433082c4820b10f4060405f82960b7402f81050b2e0c742aa849f0387111416c81af887a3b7406041058296017c24e8045093e25fa02fc14b05ba155402f81710b2e0f3c21e8445026a0414060405f999e2a0c0228b4105ba052c91989f517d6294c558855516f2017c6118633035e2f4422580f308d21d6c3aa874f0ec237c4954850f09be309c615895918021324231915f175a166444841af950601140a584a512fd058e32b85bd1bc905665bf8bf117aa28345d8414b8296058c541804505ba04845b6414b8cfe2a0c0ac816316e1049e2e18597120e187432b85130296049a0b1ca8305ba058c090c12100e705c4039416382c601141bc41278b86165c4838e39058606ac5c585b882430c742cb81270396070a039c5970b86241c66783cf085601cc1a485e124f6041660581e31dba2b5c1ba407381f20c740e5800f199e04142e18597020e0f3c48382cb00e6369c289827c80e7135c0f2405f83ce164432081bb02420b1c1ba805f00e6073207dc0fb0a2e13f20b1c15902c606bc541804518260b74477858b140a014c0e1c1e708f62d7416d8434835f2a0c0228c13024f165c321861d0b86333c18e83cf0856049c1f0845d0a2a0b240d78da6824f072c321843516ba0b0c0938c0b05a9058e0ac8a83008a304c0b881631506011460982dd01f212ac082c10504dd05c632088ef0b160cca0b1c15915062f9c60c83ab09ea2a0c0e18045182603e42e18a4d0b2e0c142e18597120e333c18e83cf1fb6072c165800f1f8e08ac742415982b20b740b88163056203e42e18597120e116c321861d0cb2333c18e83cf039610ac1a483650a222f8a1b2cccf1b4e302c2f0869303c621d21a4c5130db50cce0f3856485af28ec51f8997152e2862165d0130b562b0c5f9416382b205c430e865905ba115416581630b2e170c5428107120e2d740158b67150e0dac09388791bd213c478d41638c86115430e85bd0a2628bc1618163035e0fac21a42cb950605640b8810505ba0b2a137c65908aa170c2cb8107150a2d74543826e8597196422a85c30b2e041c5428b5d150e03e4137cccf1b4e2b7c16b835101aa0b2c103410588aa17241c684b10dbe21940328b9b020a09ba0b8ca83066503ee16480fb02e105661a489a10692333c0ac434995063b8a0f2c38d03c90cce02285ca84df0f94137432d845a) (ReplayFast.packedGroup 6 0x424414b81690221064606d8f32823b021406e8dcd0022036c25681331e5e12ac08d8fa5072a02145ce80e78b2a3ea47d5847f0792063a06dc0e10022021406e80db072a03e40c840dd827a042a06dc47901c2046c7d280111a1610340e390fd1e5e3d6c6e6840f1ca2100c7d380e7079210641ad80c5061a0fdc0cb83b5229205e434b8d890d7a1cac3d2811d07ba036c06e86350a1e174c3c341c780a212843de8aba832f3734062802f09ed06463b58f448237004402890ab01c20d7c1cb85c90f1a4552008c085002211d408d9127173a3ea42ea81ad2482139424d84e28257292c4b1411b802202146ec40ff845e1e7a073c9f10bf9004626b83f708ca11d40738fa3035a37346848d0b1eb600441e592411f56109c89280ff016205a4189835081ff12c42c78e7681cf11d47d181ad1b9a119424d8f5b00220f2c9208fab0b2239da008c0cb006a01ac34b86990d7a1cb43e983851f4a0d540088427077611e424687a51e5d013e113822b045e3e6c0278f848027037c00980672482123451640e5849e3e72061c6d7032d02c624584830aad02be0b0909910fd02a67e18f2e811304dc797408581a603547288dcd229202147d680d51b9a3d6c0698e511f3a030c6848d0b0d2e1a6439786a5015202c40738ec1015e02240728fa3079603fa072c47509f20d7c17b822500a2159c2b087cf09060392044cdcd00ae00bc03d8fa5248207141e4847500a21b4c1828fab1f423e6c0448f85007232ac1fb815f207e483a044c27d0a6a0fdc1b28227011102be6e680af1f4a0f2407fc5e71f5502be89884851f460ccc1e58faa815302147d680d51eb6034c72880c30162039c76080a901fe3e9c0578fa9090a0ccc10340ff8186034c7288f5b01aa02147d680b101ce3b04054836705ce081a057cf5b010a3eb405880c31f3a034c72880d51b9a039c760869d0dae1a5c02b80af01de093c1258fa11f3606440af80e12419039e34e86d702c20642058c17d02f605e47d48fa11e5e122482140a99f4a1a7436b86970d7a02147d680d51b9a015c7ad80d31ca23e7406180af016210640e28fa7015211e42448f2f0236035c95f80fe8153141405440b18d2e426c397807b0da60c147d08f9b016211e48218fa905b63cbc099812a81630eb48a1822106aa3e8c7d384030f6502160588fa901aa37340698e51010a4522058cf9d04a203546e680d31ca200bc03d8f5b01860b02042c6990d4a1a5c1618fa31f3a094406a8dcd00ae034c728802f00f63d6c06180b10da61ddc7d081791e5e039c0e383f91f4e130c701859f02be021418a8f9a838f0224043822b02be483c7cd40b1815e02c4210841d1f4a3e9c93684c3038e2342072c0e509fd0b0e1618fa508423e7412880d51b9a034c728802f00f6030c1818343222d0d2e03d8dcd00ae1ddc37b8f9d07023e121a1cf5b02fa3ea4282884086073d6c181817d02f23ea42448f2e86070b0c7d284211f3a094406a8dcd01a63944017807b0186445a161cf9d04a203546e680d31ca200bc03d8f5b018644c47d482c1884605f488b42819946328433742799d5a1a22105c273036a4894106923d0ef20b743478ebd069505964cf8bc482b32a7c49941138cb622c483840618b2e16e200fc01f18aa261200fc2810ed6007c611852502ca2c2455a827100c210fc5d8827907ee2f540898487052635c4384852d0eba17ca00fc76b156a01844fc8a5702ca18741a185c302b230b432b8513003e0c6c92c82c309a22ec445c811301060004218864501c9007e5a2801f180a01844fc834317e20594584876b156a09c452b8985094a2f54089832320c61d543af868f0d9e0c2411691a682b3007c602816516121dac55a806114ae05645a284670e321d644c284a517aa044c831415994ae170c1a18bf100c227e400f8c050c3a196c18d9259058613445d88bd507b207945bf401f8686187426481590b7a4964289820b0582007a105cbb104f2082a0acc43f02b213243b58ab500c227e452b8bb1010609e4089820b22c6116c57483e10ade0002105cbd502ca2c243b58ab504e201844fc8bf10c6e112c5bf837b06461ea40d9850905450566264865906364b72030c393050210fc1408061130a12940ac406184160e745f88303075e2f541458c230a4a2ec40b28b0904e20a0426a832719821d7c3858293130a03c403043af85021354193861f03050c0e38c820b1846295c616830301ea2d121cec2810687127c4c2420b8502082c5ea8279894a2612105c28108ca082c0ac898484170a040b18c2d14ae135419387190606281c5a241638c3a058a0acc759093e05620b2c2af199e2d144fc820b17621dac55a8273068609e4380868f0e121b340b243438ed62ad40898985185e19f42528c1884f309e452b8ccf168a1dac55a8273008a0a3c0d981b5063a308a13cc32516ee26120b2c8ff02c9082e3b583430cae333c5a28045156a082c1928279180a105c5ea81130db109e610582790685082e6678b45156a0e7461180450a4a0ebc1058872875f0d0c6678b45008a0ebc602801f22d61c5419782e91bd10ebe6678b45008a423c3809057068616fc38a83af0b6e0f5c25d8675185d0ebe0228ccf168a1c54197898505d645ac6f4439d80e60d0e0228ccf168a30b43b58343156a0e741d783b10242308a1d8ca57041a)))) (q (q (q (ReplayFast.packedGroup 6 0x3647ce84ab08f20e9a028c0511b9a01bc042809f1f4a092421380c1030e039204fc049010d01460888fa3013e0f2c028409f8222019c0378479013e09240088ec11f4600f4043808500d61a7436b80df1f4a109c80d8369018206140a1811b01c2414c0af876b02b1046e22386110959037e0088ec1007a027c035869705b6037a028c0511f5501be03780df9e5e3e74042824f04a23e848618fac80df0044760887f01be37340378e511f3a092c7cd8051040608d41b58cb681bf157434e80de80a3179c028411182923cbc0088ec1010e046c43f90af0daa04440b5809f05761404042806f1ca2103c099844682d7021c0a48f2f0236004476080d9009e3e9c20d807f02d30e9c7ce411b88f211fc08d41499f6637340c280cb00223b04018804f1f4e021c20d817d00fe021488b8249018204ce215805082370bdc7d2411180223b040af81610aea3942085ce5101870fe40d140b59df61aba054c07f012f1ebc36986f6810f025c7d4804f1f4e021c7d2835b0832017403f80111d8202146848d0b0852141422383f7016a3e8c92083c501523eac2f38f9d1f5a033c12886af0d6a1d0c35290a107ba00dc2ce923f1ca201040db82390f5e024c0a4908b1f4102d67d484290a0a021422383f7012e013c7d380871f4a0d6c20c80111d82102c2078e5102c200dc351872b07ba02d4099810a816b013c6848d0b1b9a0f247d585e7224a046c91f80530a6a08cc1b240979f5200447608085012e030c6e68031019601ac34c86a50852141422383f7081e02d2061c085012e042c09b804f1f4e10a42828447081e030a04bc0970163033c7ce40978852013c7d380871f4a10641ad80971f461414058869900223b0401e805d00fe02140358dcd01521abc12481890181030e0818e50815305e405440b18e86013c7d380850852111c1fb812707b5025e0438fa5009e3e9c0088ec108f21224110816b1e5d021e0428011090a10cc2828447077647b427a84cd0a52164c255404f809e030c058404f82d239447ad80111d8205840888fa3007a013c1fb80971b9a490404340c39eb605f40b48e5100223b0421280c7010a40ac23c848d023a3cbc35f80af0d4a140406184468323016402b87d71e5e04dc6e64169880e05a2072c0e51f4105ae817887e82d33d6c0888fa300223b040428d09084a013c1b3902520564774893886511de4ac424f8a61068e1dac0b69260827b0d7423f86c70e72450a099c137020504760088ec108f2123465c8f2e81c303847ad411b9b9a3e1414f8f9c82230444201804f1eb5044675f8fa906c210b481891dd205602146848d0b022232f41b685190352111c502849707290446815847907ee10247288111091a3cba088c0111d82060467d86bf0d4a00dc7ad410380223b040b080c71e5e05e408183f721ea00da081cf2f00de05e40088ec102223e8c1fc81a10a02040a088c4791e5e0bdc7d28dfd1be5040e0429127173a37d2037c17900223b040b080c7010a21fc05786bf215e140435286d5006e0fdc5ce806f1f51025e0088ec1080e030c72886a70d4a01ec06390af012e1ff48158f2f08f221fa04bc0111d82025c0c484c3221611e424480e790fe3cba04bcfa500ba004476080851f5207140be80490d5e33ec1248f2f030a2e92027cfa5084a02146848d0b01ce37346fe84471f52013c7288041012e07541d240e79f4a10940088ec1010a019c06580df0d2e1a7484d86d701ce057c0b08e51012a1d5c2ba868b003a130c7d1924107de3ea40e2835705b60eb47978479030a45ac8f78ba504320c7c1a240e7884a021422380e18a0214140c9817d1f51037e00882a11d81030e0088ec107ee101c05ac0371ca1022606c847f1e220d72027c5011eb601ec20f805d00223b04042817d018e0584842819304921b545d290af030a3cbc23f8cfa809311e423f8049145a3cba024c47f0111004e09b913e80230214008866d1b9a004c72885010a0a3d6c2758fa88027021400880130cda37346848d0b0ea201242e6804f1f0a00cc282840708a23d6c7d48fa70472032c0be841b00fe3e747cd824b222d02c675f8fa8809f004404280130092134c3a88d091a1634ca01dc0c30d39004e00981671ca1004e0b480131f46004426a8d091a1611d4228840d25ba0e52009c013018a02c2009c01100263cbc01d815f0a023d6c0bc881d009e3e72009c01109aa057c28080851a12342c06f813321da3ea43368dcd1eb605f40c986d50e5e17f466a80131f560cac89240b1835a3732043c5fd018a454a028cfad04a23e72008cf5b0ed6021c042866d00a202c400886e5021a12840998f2f20363e94920818f08fe3ccc7d44087835a373406580511f4606b46e6803502be3424685816b02d2059c72880b5010e1a9c3978cd5224a3eaa05ac08507ee0fe417982c5174a3e9a058c8bb00223d6c25981331e5e05e409e8dcd095601447d180851a12342c1e592411f56109c24285e7224e02c47d48fad1f3a038c211825101ce038408180b481cf136c0b4912481c3373406586831e8e0d2c72840dd85321a0a06dc3f7224d014606d8f3300a2004406d84ad02663cbc04280dd1b9a12ac08d80e71f49014608d8fa5023a1034205801101b612b40998f2f010a03746e684ab01c201446848d0b132206447d4847f031e0f247d5864f0cde) (ReplayFast.packedGroup 6 0x1a9434480391909024e67f8cf919ea108496340058c020c5426684c7029a05440468cb7087e10ec221800f0aea018c00a801d005a372c23c85c50bd61fbc0028ce119ae332466c8737199900163f780931a4e34d46278d051a520f1c00240938126350c62d8d571a9e34440bd807f083a095a049c0cf013e024c621825b19f1027e62c8d4d1a8e3504687842100fe05ec12b4093819e024c6ae825b18d5024e02e8737084234540548d0c811b1714266831f0cb219bc0a880930c060c7c2e282450632023421d86ba812708540f440878c5e112c6c3406f802e01bc022897b143a1dac480406f802e01bc16e897d246a25dc043806b12f2143c95388e9003219e4493406b85ba19543039235002e011413b85d901aa01ac22340878b9e17443d58978810b011402a828680f30c6c83c406f808a005c48b867d123d00ae02280551239005e02282dd010e005c48e849d0946195431c891f1226243448886090c0e188c48d83ab00563a8c26f84e7122a01bc48c857f079901be26484c70b864ab420191d880570dcc1bf837b12323c544874017887e07dc00b82dd010e236446386550c72235424e88cd0756188c30386090946232c46d88c9141a0dec3ad8ea30efe137c27386fd119e01bc469401785ba00ac03c849d0946195431c86090c0e188c21f8931129a254c4a38945002e02141b992ac810b24c41d589451d46137c27385c3129247640a54017929615fc00b40798056021c21f895080571e641fb808705ba00ac478849d0946195431c88f311ca237c47186090c0e188c4768a0d07560dec3ad8ea30efe137c27386fd11ce23ac037c4c90b864764263402b87ee021c0fb82dd01061dac546806f010a00ac4bf876b1212020c1fb894106fa01e42228c4105b20eda03cc76b041214cc02784971d0235d41e4901b1cf500ae0fb876b0106021c16e83f7151a021430f80450b860f3c5428907020e111456c802b00f20dd461a827701da158a037c2dd03ee0fdc546876b0106128c086800100de23ec146809280df1dac16e80830caa18e43118609093a01bc0d982dd0caa181c0fb876b0946043431c849d07ee011400080f302b20aa447e837b04ee408c1d5818b072a39ea049c2dd0caa188c3048639094612743b5808307ee07dc022806f12aa24cc4ad83ab04ee1a2c097818b1c6a392415681ef1ca501be049806f11fa23dc482837b03ca0eac1eb8ea309be052c452409384e20c8c35c837b0349021e3b58647008a19ec17a40858d860e22037c76b1215010e86c804280d7164c423859b04ee182452480790f72047a029c67d1201014633e890a809f00a400e81cc809318e43558a3304fe117c0299120807b215401e82d1146d00f601e8d2f164601245e385bb0dd60b8411382fb0b3609dc79b80d520e60782024c2e115ce2f2c69781650083143c2e88018807b0c6c8268d2e806f05cc131907c8033083413a820e80270c5485e40119eb601440888fa3010e05f40278fa700223b0400c803d1ca2031c1fc8037016a1a9c35186a509c242bc077804910fe015c7d28f2f1b9a109c08e8185002500f60288111010e05f40278fa700223b040358fa501620e1c01e90af00824902035c051009e3e9c0088ec1010e106c03f80851a12342c0378479091a3cbc06c8168807b01440088ec102223e8c01e808702fa013c7d380b1070e34ac397806a80330064028804f1f4e04447d1835900223b0401e8087083605f40498e5101863e940588387009234ac397874307b60dec035c06b0442027c6e640c3809e3e9c20d80111d8202146848d0b00de11e4246811d1e5e1afc29087430a02036c1ed409386b20fe401b8db307b501be80d8369003a009c402806f082219bc0b682ab18fe024a037c805224e02543ec87b4809301440278fa7010e106c0be807f00ba02c4357401981620044760804f1f4e021c0be81111f46006428080b51ca20124797844900dd02d61fc81a080df141c280805100223b040888fa3007a013c7d38087083605f426f807f1b9a015c165909d02be1cbc457806b22c6131c92084612035012600c85070a0201440088ec102223e8c01e804f1f4e021c20d817d00fe021468480d901ee030c399815f1ca211e423f8fa52036009c00e8369055602541fd80928083112402480e6803300640c282f31e5e02c40088ec101b201641fb8051009e3e9c0888fa306b2021c20d817d00fe1ccc357847908fe1d0c7d283db2036138427386111795006602880111d8204447d1803d009e3e9c043841b02fa01fc0208019016201bc6e68057213a1cbc857806b19aa49047d58427023a0f042c784aa80df01bc7288051009e3e9c043841b02fa01fc2248cb71e5e089c02c907f1f3901be02881111f46013c7d38087083605f403f80111d82031c0b083f9032202d200ccfa3009e3e9c0088ec1010a219440d81570746006406b809502150106088801100de010474c832108b101be02880111d8204447d1803d009e3e9c043841b02fa01fc6e680cb222d01060888fa3010e013c7d3806f0856109c21d80411ca20fe40818137128901067d28fa3009e3e9c20d80111d823424685844900821f640b780d11e5e449437084c501b204f47d58573080101be0288111009e3e9c043841b00fe004476080851a16111c2e284db082a11240b68f2f1a7e)) (q (ReplayFast.packedGroup 6 0x170c00a80a9008e017c24e843f00420fcc30e8089014200ec018802d031e0f2409589650a8e374a044d03f093a10bc8788088814300c4016843f0042028c1f983730046017c023803b014e0f241d5898312e2253405083d908fe36aa053c023014600ec21f8031005a0dcc02f802101b624f4499893f0a1e150c43085a0806300b41d085c3002a02a421f802101460fcc1b98023093a017c00b80470a0a18742808c69007602ec251839706aa031c044803101ae036c0538ffa81af0eac4c18971129a02841ec80a788fe3d52018c031031d022681f849d025a4a5c31e812480630174095896512ce1fd47fd8f811c123d541d4817d0062032c06c87330112029c0e99128818f40fc63483f31e1e3bc43289157018e0ae409640c78ee204aa061c15905520eac76d403b887e170c01d402d8b86008c21f802d0077128c024402d804612742e18e77008e317430e8451004607742e18015015210fc30e8023008e127473b8c5d0176128c1b1803b014640fc06186510c321dac01683968187011c62e85c3002a02a421f8023093a017c00b861d0a0222847b68deb025a00c479d84510fb2038473740bb8146017c21f876b021d00ee0238023093a170c73b8c5d002a02a421f80a300be005c30e84a31dda0d8c1cb876b03ba19442288619005b0c3c7194015887e028c011849d00be128c81f801503ba04b200ac0bb0146008c251843f0c3a183430a860722ae013481f851505e2144424e81db0a62145c323805f002e011c28280210b8614040618015000200b40638d951afe11fc06b85470a86361401d8d9881af2fbc5f083d91729031e2918f3c805b00042808d911e0e3aac74f8eb7083605f418b8c6f02be056c0ab818708a23bd418882551dad005628085c3004210fc282804700be005c011849d0a2e1444051853103b6181c28a84a305e21874306861522ae00b402680bb0186191c29180148077098c95281ea802b04ac06d803b002a0eac4c1897107b2253200acd771b7236a46e3816102f22074113822d002a376a01dc0d7018e0f2401d80de81c3058411b403b82f200ec15040df9c6a0584150872f1ea21b5441140db926e24fc1ec8930818f035c06380df01b63cf479040df9e7a3df206dc07f083611fc0c08f59222e01a412486970d3e1af43c7814f0b0e0a9c0eb81eb1ebd031e72180c71c7d035e39280cb018a390c063c47f1c51030e09587c30ee2030c7c18e911eae031c7cc40c384f6030c23f8e871efe3e5c063c16118dd030e71d86531e5a058444d40bb80461274303876b0146128c21f861d0c1a18548ab804d005a1454178851103b600841f9864700be011c28285230a02390406380bb1e1e3fec7c08ff71d1a3d5413d80c2818f127451640bb9c82031c06b815f01760f247bd8f0502c23a0a06bc0d707921f04394858881af3dec11b8f4e818f39046dd8e071b2637fc6bc8dab02fa030e23f80ae817704340ac80011e3e364a051c5c3004614dc3038846812b0dec0c7402381f2008c02f843f004202c42e1843f00420dbc011876b00be011c05d8095092e04343618d92812b017c25780470b8610fc010836f017636ec63080a3088a008c30e84d1020e0e4480d80951bfe35e406183c506ee37e2061c9c516a2020c4cd8a268177008421f805f0ed6008c0518941131225444b988d9121226341e583c913aa1d343ac876306721a8405ac95f0157125c4b440a38b8610fc010836f016a3e040238e090156015c2828ffb02fa111401185c3120e0d3400a80991fba3f34746822b0146290c2748a5e816b008421f805f004602c2055c04718d202aa058cb211311008e058802314e20c740d9876b00be005c010800d0c9a19c43db870318222092011c0b1063a00843b5805f002e008c24b81b3001a189432687b70e0619ec48f8c111215008e2e18511015223bc058843f008e00840068c690ed6017c30e83970bd6177c2ee84450182008c1448177095d02c621f80b10b86008402385eb05d2111405d81ae816305c424b83b280bf10fc2e184a506c6127c023861d00be14e429b903f0ed603e434182f902862ffc0f1903c80bf170c30e860d1bca011c02f88af10ad017e2888047027e017c13b40a99b3614e2023c43f0b8618740548597016214e4454860d0c2a181c02384a522ad02c62cb85c30bd610f422281f913a20d42055c5c30c3a3792054c5970fd63104454409f8a76174455e409384262992046c62d0c662fda010c43f0b2e0082031c9c7064629fa010c5070b86144c354861d030600842db8311102100e64a88e7d11b100862e185eb088a04d40c3802080470cfc8254005829a086c0028659099a1714031808d0072013c01184c1011a00e40028659099a1714031804f0fc6024a011c005011a196426685c500c600e402780230d5a024e2e28579028a105201cc5c5099a3592002c5c5000a133492c81510c061d1c19e81e8800b13342e2800507d200e2031c621202900e632c8311098619bc3108022802b432410f40058b8a133432c8005062219ba002c5c5099a12d41fb860102a2131c0028415087e10ec22181e900c6005412485eb1b9611e42c884f9007233b469a8d2d1a0a34a40cd8279015500e60498d1518f2344467286891b6600e2049c093013e1ba4641409f8336027c36e86f901564304644409f8e86) (ReplayFast.packedGroup 6 0x12204ac829012a22fc024876b1076042c08dc0151165042e03d807d0e6902564148049064e01ec03e816311661dac0f6883b108a1d0437787051ab230a2044c76b107501260858049027a1dac044811b012a1fc424c87f5008e113c27090e30ed21d8c835899f10010256011807f231a1dbc38f887d2362186c07987cd0fce1f6c166809482371fdc044c0890cfa2262044c4a7013a0bf4250861b00fe01ec08d876f0d9e1c7c09987cd026e052c43d887d234e0224340880a8297138422782fd0942129c08d87690ec6164c400906b0cfa219a099c11b0ed21d8c3ac8833105a20c422784e10dea4aa40998834826f046c3b487630eb2212c4268849089a138437a92a9109e04ce4ca8800823701fc8c68fff10f5042e024807f114e224c08d8889089e042c3b580e5013a12f46c5876f01461c7c3e6410b82362224227807f0ed612f4072876f0e3e1f3405188ab057a210c0858889023712843fd410b8c6219a403f844f09ce12fc3b487fb0eb21d8c253848110b600f41d59041104e20041b986ab1139012603d81370c3601243b5810b01ca1fec25084a71112216c01e809d1b1622b4266880f10de469c3b38a0c821701243b5861b02160524456867d102d042e18d809d1b163aa4266814f021619f4442410b80f603cc8d386cb0eb211b48ca80898112128404ac11b0fd9022604a886c8093012430d85bb115a0b442cd92a51e6a04cc17d8593021620040528f3702a202240a5415182e614f2044c80100f601f404481511c9e462c1a840899002052c03d807d1cbe0fc4044415180f615142a38e890b5a1c9a0a5c07f00f644ac72a413387d246d42ea860908b62d5c32a410b82160262024c1330ed601fc03d807d0296039445580a31146203c3e6871b0e3a1e4c36685a9232e469c400889d007a1264024414b829619f4429414f8cfa20fa0a5c07b0cfa20fc40b87cd0e3a201c36684a7234e22120a4c76b013904f633e88c0826f230433e88a6826b0dcc03f807b00fa1d0445987e1071a21da099c61b0ed60c9c04e87a081af19fc3b580ed01ae06d402a8003057e1edc097c003008a19342f885ed245104b61a0869481fb142c043408f811e03f426c861f03be17945fa408f892e023c01381df06422fd2047c4531d3204b404780f90731023e22984d9064a023c41b8568825b0804923918b1a2e0722095c0550b95049614780ec823f423c051404d872a0e6c026885e823b19f4051411b86f6011a089c11b023a24a44cf81131256248c023857f06fe4aac3c0875d20822164492411d802a028c33e892e8227044c08dc92d0cf624ba089c92f0cfa128c05141118b36011c168850100de1274472899f11da39dc2bf83ab05f63fa2023c1111282011c16888de808f046c4a1876b004619f449c8103022225040da849d128604444a0867d1272128c089893f0222250408d8943008e24f40c7876b0046047448682710b76195c30d867d12723794081893302b2112c15b411d9286044c49f85bb0cae04444a0861b0cfa24e46f288c70ed6008c15e84a312421274499827301ed046e00a89b1127101ae2cd806a8227044c16888df1286044c4cf893d05f62a0c48680410cf22482089c941022319ec4a141078cb2044a071c61f1335037607180dc811b189c04640df88e612ca054c033222d02962dd83bc809316342e180df11de02a41c5804880c7018c00a8045159a19f4569406384e2170c00a82dd0516165c08384650222417c50586070c7614e40c781b3064600544d080a50cfa018a088c2df021f00543c841078b2e0b7c2e18015008a0b74083894116b219e407d8adf021741e41a841078b2e170c00a82dd20be26543038a31020e2924035838d1b4d041e00a84a716aa19f45ad410393722dec33e8b6d095224ea07bc323031d03be358803c81db03944178aaa81cf080402a40e585a2036a070c4710729037e31c858f0caa281416481ca81b71eb4555859b01b61eb455580e11e6e1aa42dc85bb01be4a940b9904f03560bec10380d5005a100c0fe40e18f5a2aac06d8f3514ee16ec06f8aa7154a15fc952904f108e0bec1de86090c0e18ec13b8a9901aa0eac56f8ff903721e9a06dc0db154e037e3d6899f1555036e3d68aab155a036c5418a6281b714ec2e8850f0f5a2aac5048019209e028a06bc04500a9031e0da820d10e502ee13981b5211e1c1c38087930d1e488c3398dae8117022c0788f66816f19ec58340a7864a29e2051c0a3014e2cea051c0a3124d02a64ca81cb1d91029e33d8b3c8147128417e80a30c9e417a051cb29094e00f43b58a6b162a0bf495292350caa2b0459b86090c0e028c3aa8827141a410459a8f271635028e59e8b29007a112c58a8761016e2564285850f165e2cd459c81b91d6235ca050c2d7141d02261298e9280bf2c744ef40539aaa0f1c6a54051852a0a4c022803b84e2247201bc3f7000d008e4858023087e014a011c03b11f6242c47c8051120600dc482802311fa23dc4138c0f0df9014600a8052808f175c0d3403b80a2240441284a3121100de412899f1211008e0298825093a2422010cccf00a900562cb80150992170c21f8023004208ea016cc4105b214fa010c5c3116e0082011c45506c5008621f80210fa100562cb80230946008c2e1801505ca00ec0168031a54a00da016c0230146))) (q (q (ReplayFast.packedGroup 6 0x19ec33f80a3002a2d0c00180450cf619340978627036606ec5a340978c521932010c021012d02a601080a88017008400540b98042445a05ac021219d02c601083a6815b008435b40ab80424272053c51d1315027600a859701f612c204ac4a50055018e0228a7d00c601b2047c67d0111014633f87b70e060142045cc55005502265b5808792ea021c606808b0112300a045c975010e303417f876b1546129c54184a10b262f0457d8be5180e0dfc1388a46811312845f282ff0ed62a8c2538a8320be2f0457d860704e20a8c0d983231342279a043c76b1546022c4ba80870111022e02282df15f5022607587b70e061dac55180891b6e423c57d8ccf166502263b58aa303660c7460181b518aa2912043c00d0b020764603407f845608bc7c4407d80fa08b41178d1a80fb33a41158cec80df199c1a7405b86ce1ecc32e405181da2024092403b8b22477201cc7c9096500ae77280150ed601fc21f802b0076014401c80b112a226244bf82b10a1a01f43e24051805601442e3877301c50146044803b12e6257c226802b0ed61b0c21f895111b2140403f8989004614341c1846f025201443af857b02261c2c03780a70f8e247201dc02b087e1dac32c84c9002a00ec15881df07ea1b0c08683950b32326a01dc01512fe13243b580230056236421f895100fe2624435895f0c3e02b418d9259008e0ad41a7837d05ba0cec01d87968057005421f895112fe01f4043805b01e20c9c3b5802300563aa40a68113056a002416e86d0805701fc043805b12fe00ac4c4876b02ce022c3b4877d10ba17a4158408b80fe10fc4b989511312402422780aa810f016c078897f087e254403f898912be0e0c04389731bbe4164547408792fe10fc4a8895f07061dac02d80b901e201fc4c4850d004605344c6811304e6021c4b487d122c5016e03f898912fe143421f89511bc2020402d8095011e257c1c1809d12e602c4045409d822610fc015807f131a02748b187d1005215b204ec95f0ed6008c1398969089618bc3d4408f9bc2020421f8951011e01f44b481df00fe26244a889730162113c1ff919d201102566f08081087e254403f89890cb605344b980b1011612dc4af408b8706474c547405b80fe26244bf843f12a21dac01188f10332016a044c01512fd01462268d1301160aca015c76b012a0144078809d0b9a02d4361802b0c3e022408940b581223782015c76b004609cc04a8325013a4034269805101e201fc4c4801512fe14340d986c307461e241b9898d0e321e5c673802a813b02540d9876b004602743bc87830d1e1c2c05a8113211e0b744f4832f219902d60288095064a1dac32d80b50d661b0a05ac65b013a1de482b895100a203c404a807f131237840a6823d12e63b0c547895e80a306cc3b58023087e02743c1870b00a1027600a897f00fe26240d980b510b9025604e811311e200544bf850100fe26243b58095004502763b5802311e2005403f898912fe06cc18d8ccf123a09c4063809d0d861f8c4a8807d0c09031e3b58023002a333c48e827100fe23c44bf8989054a10fc05ac07d12a1025604a82e2813b140419380f50226082c04ac0c7011715ec03740898cb61dac92c8de509a21b0a03fcee5087e00544bf876b12a226340ec801f03da011c48e86fd0ef21a3c03f81b3056204644e9873d022501fe00a897f12a201fc4b981d9003e011c37e87790d1e26340f6891d0afe0df42dd808919ce044a044c76b00460c6c754895f0422053446c407f83da263400a876b00462474318827103b2007c4a8897f008e1bfc226844f016901f61be894080b703d408940499512269c0418a0e8043016c024807d0116015401080450cf6214c439876b107d016e03f804900b606cc024867b1bde022c044883e8117012433d807f11690226024867b036a201c62a882a80ff0054024867b00fd016e02a805b009101fe33f88aa80f707b429d405b8cf622d2024c04900b612a4251876b00f60c9c26a8043011201fc03e860f0116196c32c8c4d18c23124083407b8092016c3b584a9012a008c03d876b09521f7c192861b013a29843ed8c8b0fed0256024805b0952128c3f8407b894612a43f884a9093a1dac03d822709461f6c19384d500860226044808b813a2252044c07d1aa2313203dc07b0d961d6401180f308d2112c3fa407b80f6469c011405b8092046c0a4805b117e01248cb879d0f361c7c0448829064a03a404a88511106196c07140898216022202dc0890116205402d882900f601f4145809d02660c6c42887cd0e361c74378874f0d9a1d048d388b3110604d411882848267016c41481330cae022c40a804900fe01ec3378a6109a2225c3648882826701ec03e86210cc6187c333861d1076220c45980950de61d0202dc08b102a012403d807d064a2f0c2e08883012a1c740748851033a086402d8a610c4231ec41d81531e8e03cc649405b90ee205403f807b112e46343b786cf234e20ec02d81190a12144c0d988b307061f12074c32500fa1f34183830910760cbc13a80e9108902560458815009201fc03d86cd0eda469c8c6883b112e1884530408b812a012409988bf088217fc3b5883b00120cbc26a92a705ba176409b88510116085a09bc5c10432051a099c76b1076002402481331166465c3ce871f0f9a09044284133802a) (ReplayFast.packedGroup 6 0x14144f6400f808e187430f839500a6002c6938505173a179c66b80d31a9a3204128802f1a710016023800500a6003c01a83c71a52179c6ab82511101003e02380530c3e002c30d8505095612cc2448d270bce3534128800f00662202007cd270bce353412880cd0016187c310801b1902012c0078227012209a432f86fb19361cbc0e8400f8096003c0b380d4803719943318081053a1052002c3f70c3a187c31080051a52103c641879f044e08bc19b8cf4800b10fc0058429003600140c484fa8037002c214866700361a1c1a7401b881e00fc201861b0c3e002c25584890c3a0b5433283f70c0212d427982ab03d2057c124801b25c2321200dc03f00ae106434487450e921cbc056914918e205e4639400b8c3e18740058f0d0c0217ec30d8395087e037c1af8579081e100c27c85af2156006c333803105aa19942638603259605d4169822300fa009c40984ab08f2019c01f83f7007600840be80690f3e1a5c63880010d7a33ea010c79f18e5002e786803b004e002c010861f0c3a186c023843f14f619ec17c83471301008602380271e1a00ec00583cb0bf6186c30f860101be12ac259806708f204fc010805719a6337c6548c8d019a179c0c08cfb19c242bc128842301550086786861b0c3e12cc09f8047004e00ec00583cb006a19943338663019605f40108c950502179c6528251084602e2010c03b02fa186c30f84ab08f23c3430085fb01be019c023802700160f2c02b82a10d2e1cbc35e8cfb196a330c2f3810b1989002e2fd861b0c3e18046938cd7019a002c21f80df095612cc0338479027e32ec96d8c9a8017335c0be8d27019a17ec30d861f0c02002c06f84ab0966019c8938479027e32ec0698c9b1902140c057400b8a02002c01084230836353402d8d468043335c21e84451a4e015c02c8d4d004227446a0405982fa349c06686630b9e09442f580a903f633c2005ccd702fa349c066804700ae014c6a285e7083e35340058251215e02b43ba80591976031423f813f19f6326a02cccd702fa186c30f8139095e11e427686770536350201dc0471e1a009c30e85fb0c36187c300803b197e019c06f80591aa500ee66d81791a62018c6b085e71ac60944066804700de352401a83c70172354c20e803b1ab501be69882510c3a187c1ca8403081e356c03a8c8680c734c4023861d0c3e0f241e58d531a923bbc1af8395190e15e41fb80ff19f901661e3843f072a3522013cc630206009c61d861b0c3e12ac02c8c5b08fe018c78640598c3e186c255843f0c3a0e5462c8599087a011c1d083c120563c3408385af05ba189400680cf0c99009e0818c630c3a17ec30d861f0cc611f41d08427008e016421f8445093e0e5406c8c5918a61664083806f0d76009c2f58c6701ee1004386800c804f11f433285fb03f616443f7800724a2009c5fa4107800600e4067c54d07a5016623c8c3b0c36187c2598f0d03020164627813f187e30dc0678cfb0d8a42bc8509095020e179c635810b8846002a083cc4f0cc617ac08385410bae177c2b58c47049a3bf476882691886312c1139198820f198c2f58c4f22aa47740148c5f05de1fcc20d8c47049a02aa081cc630c36187c7868103095e11e424684b300c7316c20f805d189e187430f843f008e0e5461f80eb18b205f463383570bce31ac0058d2b076a07d4031410382723c3207dc04518a501f603e8c7d18ea08a463d40f78ad641b43f940c58c36187c25984af0a0a11f2033c61b0c3e04e424684ae807f03340628c7c806700cc62c803f1885014e03380eb00a500ce01a803319e103ae075811718b503ae1e283c918b1036e2da86c281b3188430e861b010b02140154075883a0c5a031cc4718b6152c635404780c603ac031899f008e042c5c0404780c600b43b5806300ea03ac2a0810700c60bec2cd8a83008e2b7c03b827680eb018c08780d90cfa01d406d80eb8952011a03ac103021e036433e8063108e03ec21f863b008e0c9c18d8a23094e06d403a40d980c6040c53f826b01b20114569804704e2129c4d084a116b603dc4e340d994fe018c081850b108e413c31d8b1901b2011c0c78701094e03ac5ad410f85a2018a085c67d16dd041e33580fba09a018a06cc26b02a9018e06c810300c6015406c806301f619ec514832516ee011a07dc0390f6e000c3b5804502060afc789406d8a264ab481185bd0c3a06fc2f5840b24b20d22031c0631e2e2502031c063144e03ec082806c81f7018c1008a2680c72c5c3b58a7d00c6041c06c80fb0205041e087806c81f72e1c45d80bb03da2e0a07acf170055036600a88ba81ab07ec0a140b1934200aa028c0d901610136028864c806315e4026402d8b2a00542e1803101aa00b456f82ff13ba0d42018c0310b2a170c48385eb15061fcc17d82068063170c2ca823f05f6081c018820881d718cc5cb40e9823e03b2071c70f1375031e2e180151751025e22b90868073080404b80390ed6127c00a867b004623cc07489808073191c33f8003008a19ec1008a4f01ae172c30e8097199e031c32686271836162c28888ef140a363c10e8405041a34847e08a3905d600e204bc67f0006011433d80e3012e2fa2071c0450006038c33d864d0c52157c3b58a9d025e06cc0dd40e9836a04ba071c0150cf6025c5f640c78cf6031c3b58a6e818f)) (q (ReplayFast.packedGroup 6 0x148c1a340b5934200aa03fc0b500fe39641148e6480ff01fc19640b785c6006a02cc27304e2016205acf891c9208ac7c640b18756011a03ad2e5087e06d4285852304e6011c0458cf70afe2b3c3bc82430d1e011403a8ce700c102be00a8394815b19f404040ab98aa00aa001c67d00062f2200dc003003502a6001869a8093000c02440a18006275a049c003012500ae001802a80bf000c02f409f8006028204ac003013d02460018108803f000c00f408f80060972045c0030b310226001854e810f000c431408580062eea040c00317cd01f600189ee80f7000c53640798006299203ac00315d901be0018a3a80db000c52640698006297a033c00317ed018e0018c2080c3000c5ee405d80062c7a02dc003143101660018ac480af000c592405580062af2029c0031429012e00189bc8087000c50040398006283a017c003134d00a600189de801f000c0458003080a025400180111692296c3b5853b001e006c0da802f080a00e484787090eba1c1c3bf8bd902ba00a421f8bb48073000c007801b0ed600445a48a5b0a7606d40178405010a011c21f8bb506fa12945ec815d0d8100be001802f0ed614ec52d800f003606d40088b4903ee1c52017c003064e00441978d1f0085003e001800f002a3072008c00301e9003e001867d186100362bf8046800f11540054003801a000c003801106f1000e0068003094a125c0e1400380060a9c00640038006003c017801180721edc381876b002219fc667804b063900be387800f802a000e0038f09001e0abc007802f000e004400186b1037900be003802f04cd012e0d980e8805f005401740118ed6004416f804b002a1eb2025c01105be001c017c67b009500460228007016e0114017400781ce19ec003805500721edc00180450ed6004406b82bf00f500463b5805505d2333c00380390f761e2c3db87170e06000c0228a111436297447981d9134229644cc86270a160ca40088047147a073c24d855307562902003c67b000e035c7a5400780aa0ba400180390f6e1dec91281b3087e48cc0034011808a0a9c008819f23350136263800a80971dac559403d80120804841803c807f2ee46d7401b8162013402c8b41185627d446b8bd101e600fc005844d0036012c33a85708037172c026828b010a015c192801b093e2faa01fc5cb0992196401f801b00a62faa00dca5313ea013446b8bd101e6172c02c8b4104e60a2c615801b008a02145828bff232a41e41918755087e1a3c5d68599072a026474e80830452398a00dc9f5009a235c5e880f300b2006c5a040598636015e4e5897e804317140104053893e00aa028c9a1096101363b58ab0809703cc7b34043961a2d241988c30800b00145d0403f800a0fd201ec00503a900ee0029258806300148924021800a19ba006c0310ed6003c00a802101f200ec00686470cfe1614077839e8077003c289830b001e165c007803b000a16e435485c30806102c92c81aa8077003c2898647004200542e1831d007609f479586ed0b5e15dc2ed80c7052100ee030800e8043003c00a80310ed60c740d9803b00420e3c3f1800d14e2013201dc00f006e19fc00a867b12f900de17c85c3002a165c56f835100f2272a018c00f0ed600be00a87ad05be1c3a007c055001e3402013c0bf0361003e017843f1342003c023802f000e06cc02a867b094a009a017c6470255009e58389f717a62ebc16f826c801f1dac02a83348017002c1ef800e8017002c058800e80270df4023400f801e002c009401ba4420ca2007ca83001d004e0078013064a2ddc015401394861dac550800f008a333c0448b31139a005460081ed01763022007c00f0036004c013800b1802004c4f28bbf15f209c40178031148606d401ac21100670dfc02340318026022a017c9e5177e03cc023857f06fe007c0ec8c09054a022c52140298706070423740278016009c0098094804f004c4e6400f8016004c00740218a2604142cb84fd00d9006e3b5801300162a82009c76b002612a40118013093a12a44b180130952006c467891504e200b4191896f036a044200dc013094612a44ab4013811e004c25384a1008e1dac07289e315ee00f45ef827101e6267c5fd802d17f20dfc07e80868027022433e896c801f00544e6400b8cf60222002cf0d000a05040078f0d000a1994333861b0c3e18840fc90d900861b0c00581ff03e61a343318667048e199430e861b0502323c64a8c9b0002149c1178a52801f003c78680050cf6050400286650cce187c3108043110d003e78680050282001433286670c3e188486c81f9008600dc0058c950002323c0f98c91049a1ba2005c0050c3e188409d810c800b3c34002800b0c3e186c0078c5b008e004c28284ab091230ec0758c670bce31ac2108c4f04a212cc23c813f187e014461b4013800a002c30e861f05aa004c61d818d091243b4098813901f5004e30e861f072a103c00d8005022a187430f839507ee003c62d8c4f0bfe199c30d86630c4230cc2f38c6b087e100c12884ab18be16c43748479188615e40fd804f03e200a46298245188e004c65782588037001430f861d0cc60e540078c5b00ba313c00585eb0806103c2218c5f18662d3c20c80c918ae05fc05a4005800a003e005861b0c3e121428284aa800b011c005861d0c36187c002800f14f6) (ReplayFast.packedGroup 6 0x70006000425482fd000a166c03b82b515bd001e00085c500060bf42cd8a830bd641341a88265063640e2001c0070006005c256400790b20002001c0010006129c620800580022a0c000899f0b360312001c0010b360004001876b094e4a9417d918f0c12181c05d82b506a2485c6c5853708ee41e42ad8a8080070f7c000c01100061dac0008041015600141c784d7000e19042c881bb03ce065402780a70505001e00280030b2217142f585df00021f8c1c7801b03b2003c28685cf007a1dac05580570b0a06d402c828f05ba40e41a840058006076405a876b000a006c01e800f1456004c004867d00aa001c021400981da01f4003c1b51e3a492c42e40058002000c0208171006e12c2001c007000a000c00885c3079e165c93d8ade800f0044000804100a2000c008801b01561dac033806a800700040088041010200040558005008200b4033876b00361f8c008801f011a003c28780b10006011401c8f4d036a02dc044852a8007007c058802b05f20004020802d09ae39dc3f180110ed600140558d3d004200242fc8dcb1fce0124003800302024a6c1d1802504de1024111807f1e9900260008005008200b4033876b00361f8c008800f008e0172002c5bb00020274004800101561f8c0138041000a0efc00f800b0092049c00a804505d200347f340158ed61614000800901561f8c013800b002a113c00f80b100820124016801b0a16023402c90f8802b0004020808080170104798800b0005004604e8000801300040208009002e12c2004c00100221294004401180e600da004c0010156019c3b5801b0cae305403540058002010422b851f000a01c4004809706e203842dd80ab00762b42004c00100820f042dd8028800b0004020809d096202ac1b0800108ae019417c809d00820f9c05f812700920f0c00e8657003e1dac04d8009008a191400282f90b76485c01d400d811e02c40564009800201047f38e710162017a001c00700990006063876b0156008c0d980b5002a013c137868300560044001800906a62ffc2098579093e10fc0a2808b00023b5476f822b013d000e00880230ed602d4055801504de1a0c00d802f03660034022807b00061c1c018877f03b2007c03391e0801b038c15a80150036008c05581b3005e02d4008800d03b2003c286859100b217ac01985cf00c601b400c80a2801b007c0068d2f006a341a019c01100461dac0558015003602d401781b30b3a143401985eb0b9e015c149867d00c100ce011876b002a006c05a802f036615ec9128d2f1ec600cc6b840158b8600ac00a825f007500561e785cf0046170c2cb80150ed602ac05a802f0366012c0078053003e369c287812100b2015c149809100c200fc00c809280af003c38387930b46020c7a64053804600ac1e7842b0b2e00542e180b5005e014c022817103ce0b1c091894f000601dc4e080dd1de1014e01583cf0bbe00dc83981e88097170c2cb890706920f3a018cf4d001e360c0418ed2805f1dac0158585134200c2011c76b01560c74015801b012a008c24a806f010a06d401780091e2e2ffc02b832f04e60b3c380868f1b5e01d403c402f9a5e008e043802b063a006c01989a11e2e2ffc197805300121dac055843f005e02bc34586c11c8e008c025405380562ffc78b801b00662684004846d0eaa1a3c197876b015600bc222843d036a04b4034805319ce016a04ac02b012a127c69740958056127c043c02b063a006c01989a10ed63d8c3b58585008e341c6b884368107021c106811c80f7423c01f829480f3007c0ec800e80070a2c001806181320182035cf4d1456011c6838013160501762c280592479011e2c281b5007900e600780790072015403d80950031010624c80c8807f012c0798056807b02ac7a64029817a02cc1764017802e00aa011c05b0106017200bc49d0946267c17d876b001200549198a830b36043400b843f04ee3bc41ca818b1dd6011c77640098ed600a417d84a906a60c6c089802300121dac04e802909522a0c47a82fb254e230c443899f05521274180803d0082435c01f8015014a10fc05788d30186232c0198fde807f12a4035403d80522a0c004876b05f64a9c04e84a91186221c4cf82a901e6244402090d700d6002401484a9013a1dac17d92a71186267c154888701e62a0c488804121ae12740618301002a029421f80af24be02e47ef4029813a00243b580db005200c65ff832f005d00a6004876b006200f404e80db18aa0244079804b04e6005400d8bff006606d4197803f001e076400f8075093e00a204cc05501e6010a01ec76b013a002478b80da80631114004876b013a036c62a8091092a005400d81b517fe272c21f80a101320e540458e47030e09bc94d400989aa03c46f0803d087e0344753843d088a0c9c0048cad030e00c406082610409027625284a30055013604e804c810302a404040c9893600aa063c2f90055031617d827680cf007c006801a8093269403184e100cd00be00a801b015610fc0248dc100aa00e4017843d0d1611140098f1d0e961a3c06283951cea1aec096807b19ce01e2062c4a50055011e1e2804680170fa400540bf87d6002a04ec4cb0015009e2df802680e3147c038402d805a027204bc38b012d02ee16880aa8173))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31472 : (runProg 6 (evenMask 217) (s31472,get4 s31472 0) p31472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h77 h80 h84 h96 h100 h104 h108 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s31472 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4031 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5056 u127 127),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5826,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6866,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,Z4582,Z247,Z247⟩,⟨(R u121 Z1276 121),Z5363,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),Z6070,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7014,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z479,(R Z4792 u12 12),Z479,Z479⟩,⟨Z1447,(R Z5493 u127 127),Z1447,Z1447⟩,⟨Z2454,Z6400,Z2454,Z2454⟩,⟨Z3563,Z7150,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4893 u12 12) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1728,(R (R Z5701 u100 100) u127 127),Z1728,Z1728⟩,⟨Z2674,(R Z6733 u80 80),Z2674,Z2674⟩,⟨Z3782,(R Z7477 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4230,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1073 u69 69),(R Z5249 u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1996 7),(R Z5852 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6895,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4655,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1331,Z5395,Z1331,Z1331⟩,⟨(R u108 Z2278 108),Z6162,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3359,Z7047,Z3359,Z3359⟩⟩,⟨⟨Z522,(R (R Z4814 u12 12) u100 100),Z522,Z522⟩,⟨(R u126 Z1536 126),(R Z5541 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2556,Z6488,Z2556,Z2556⟩,⟨Z3606,(R Z7195 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z825 1),Z4945,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z6752,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3821,Z7588,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4342,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1124 u88 88),(R Z5284 u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u104 Z2071 104),(R Z5972 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3059 121),(R Z6940 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4731 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨(R u77 Z2330 77),Z6224,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3425,Z7097,Z3425,Z3425⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4847 u12 12) u100 100),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u96 Z1584 96),Z5575,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2613,Z6570,Z2613,Z2613⟩,⟨Z3661,Z7257,Z3661,Z3661⟩⟩,⟨⟨Z897,(R Z4991 u100 100),Z897,Z897⟩,⟨(R Z1816 u100 100),(R Z5767 u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2807 126),(R Z6795 u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3866,Z7650,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4499 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5315 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z6981,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4773 u12 12),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z5463 u127 127),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2402,(R Z6346 u80 80),Z2402,Z2402⟩,⟨Z3503,(R Z7121 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z663,(R (R Z4867 u12 12) u127 127),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5674 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6702,Z2651,Z2651⟩,⟨Z3716,(R Z7427 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z945 84),(R Z5028 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1899,Z5791,Z1899,Z1899⟩,⟨(R Z2877 u127 127),(R Z6829 u88 88),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z3986 u12 12),Z7745,(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4062,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1022 84) u88 88),Z5201,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1957,Z5833,Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6872,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,Z4595,Z270,Z270⟩,⟨Z1282,Z5371,Z1282,Z1282⟩,⟨(R u108 Z2222 108),Z6098,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3321,Z7021,Z3321,Z3321⟩⟩,⟨⟨Z487,(R Z4797 u12 12),Z487,Z487⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),Z5501,(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨Z2507,Z6410,Z2507,Z2507⟩,⟨Z3569,Z7156,Z3569,Z3569⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z4899 u12 12),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1744,Z5710,Z1744,Z1744⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6737 u88 88),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3787,Z7505,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5257 u100 100) u127 127),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5859 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3021 57),(R Z6902 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4670 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1346,Z5399,Z1346,Z1346⟩,⟨(R u108 Z2287 108),(R Z6174 u80 80),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3376,(R Z7070 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z540,(R Z4820 u12 12),Z540,Z540⟩,⟨(R u126 Z1544 126),Z5552,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6506 u88 88),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3613,(R Z7204 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z4951 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z5738,Z1771,Z1771⟩,⟨(R Z2745 u61 61),Z6757,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3833,Z7594,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4375 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5293,Z1129,Z1129⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u64 Z3078 64),Z6952,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4740 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5443 u100 100),Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R Z6294 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z7101,Z3451,Z3451⟩⟩,⟨⟨(R u77 Z631 77),(R Z4851 u12 12),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u96 Z1633 96),Z5582,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2629,Z6618,Z2629,Z2629⟩,⟨Z3670,Z7269,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z905 84),Z5003,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1828,Z5772,Z1828,Z1828⟩,⟨(R u126 Z2815 126),Z6805,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,Z7671,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4514,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5328 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6024,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z6989 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4777 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5468,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2415,Z6354,Z2415,Z2415⟩,⟨Z3519,(R Z7127 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z684 77),(R Z4874 u12 12),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨(R u65 Z1700 65),(R Z5685 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z6714,Z2657,Z2657⟩,⟨Z3737,(R (R Z7437 u80 80) u88 88),Z3737,Z3737⟩⟩,⟨⟨Z958,Z5036,Z958,Z958⟩,⟨Z1905,(R Z5801 u127 127),Z1905,Z1905⟩,⟨(R u120 (R u104 Z2916 104) 120),Z6840,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩,⟨(R (R Z4002 u12 12) u100 100),Z7752,(R (R Z4002 u12 12) u100 100),(R (R Z4002 u12 12) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4098,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R Z5207 u127 127),Z1044,Z1044⟩,⟨(R u104 Z1965 104),Z5839,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2960 121),Z6887,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z293,(R Z4619 u127 127),Z293,Z293⟩,⟨(R (R Z1311 u30 30) u58 58),Z5378,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2232,Z6118,Z2232,Z2232⟩,⟨Z3326,Z7034,Z3326,Z3326⟩⟩,⟨⟨Z491,(R Z4803 u12 12),Z491,Z491⟩,⟨(R u77 Z1481 77),(R Z5508 u127 127),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 Z2535 121),Z6422,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3581,Z7162,Z3581,Z3581⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4930,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1757,(R Z5716 u127 127),Z1757,Z1757⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6741,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,⟨Z3800,Z7523,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4275,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5263,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5871 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),Z6907,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,Z5406,Z1358,Z1358⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6184,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3385,(R Z7080 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z545,(R (R Z4838 u12 12) u100 100),Z545,Z545⟩,⟨Z1566,Z5564,Z1566,Z1566⟩,⟨Z2596,(R Z6522 u88 88),Z2596,Z2596⟩,⟨Z3644,Z7219,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),Z4959,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,Z5745,Z1789,Z1789⟩,⟨Z2766,Z6763,Z2766,Z2766⟩,⟨Z3841,Z7609,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4415,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z5988 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3107 108),Z6961,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4744 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R Z5452 u100 100),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z6304 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z7107 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u77 Z641 77),(R Z4857 u12 12),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R Z5661 u100 100),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2635,Z6632,Z2635,Z2635⟩,⟨Z3677,Z7275,Z3677,Z3677⟩⟩,⟨⟨Z928,(R Z5011 u127 127),Z928,Z928⟩,⟨(R Z1842 u44 44),Z5777,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2836,Z6811,Z2836,Z2836⟩,⟨Z3939,(R Z7690 u88 88),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4530,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u57 Z1239 57),(R Z5352 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2173 108),Z6034,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 Z3219 64),Z6998,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z440,(R Z4782 u12 12),Z440,Z440⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5474,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2438,Z6370,Z2438,Z2438⟩,⟨Z3531,Z7135,Z3531,Z3531⟩⟩,⟨⟨Z695,(R Z4878 u12 12),Z695,Z695⟩,⟨Z1706,(R Z5691 u100 100),Z1706,Z1706⟩,⟨Z2661,(R Z6720 u88 88),Z2661,Z2661⟩,⟨Z3750,(R Z7451 u80 80),Z3750,Z3750⟩⟩,⟨⟨(R u84 Z1000 84),(R Z5041 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1921 u69 69),Z5809,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2941 57),Z6846,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4011 u12 12),Z7800,(R Z4011 u12 12),(R Z4011 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,Z5233,Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z5845,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6891,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4647 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1322,Z5383,Z1322,Z1322⟩,⟨(R u108 Z2271 108),Z6134,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3352,Z7043,Z3352,Z3352⟩⟩,⟨⟨(R Z514 u12 12),(R Z4807 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1495,(R (R Z5531 u100 100) u127 127),Z1495,Z1495⟩,⟨(R u121 Z2544 121),Z6448,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,(R (R Z7191 u80 80) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z811,(R Z4936 u127 127),Z811,Z811⟩,⟨(R Z1761 u100 100),(R Z5724 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2707 84),Z6747,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3806,Z7564,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4306,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,Z5273,Z1110,Z1110⟩,⟨(R u104 Z2058 104),Z5960,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z3046 121),Z6914,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4703,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,Z5413,Z1370,Z1370⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),Z6198,(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨Z3413,Z7092,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4842 u12 12) u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1578 u32 32),Z5568,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2608,Z6538,Z2608,Z2608⟩,⟨Z3651,Z7249,Z3651,Z3651⟩⟩,⟨⟨(R Z888 u20 20),Z4972,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1808,(R Z5752 u127 127),Z1808,Z1808⟩,⟨Z2771,(R Z6786 u80 80),Z2771,Z2771⟩,⟨Z3861,(R Z7636 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5306 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6975,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4749 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5458,Z1392,Z1392⟩,⟨(R u126 Z2393 126),(R Z6322 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z7116,Z3489,Z3489⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z4862 u12 12),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u1 Z1666 1),(R Z5670 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6652,Z2645,Z2645⟩,⟨Z3710,(R Z7404 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R Z938 u20 20),(R Z5020 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,Z5784,Z1879,Z1879⟩,⟨(R u120 Z2854 120),Z6819,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3974 u12 12),(R Z7710 u88 88),(R Z3974 u12 12),(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4554,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 Z1268 121),(R Z5357 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R Z3237 u61 61),Z7007,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z467,(R Z4788 u12 12),Z467,Z467⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5486,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R Z2450 u127 127),Z6378,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3546,Z7143,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R Z4885 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,(R Z5696 u100 100),Z1717,Z1717⟩,⟨Z2665,Z6725,Z2665,Z2665⟩,⟨Z3775,(R Z7466 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u84 Z1010 84),Z5049,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,Z5817,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6857,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4022 u12 12),Z7830,(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z5196 u100 100),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u104 Z1951 104),(R Z5827 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2953 121),Z6867,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,Z4583,Z267,Z267⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),Z6074,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨Z480,(R Z4793 u12 12),Z480,Z480⟩,⟨(R (R Z1469 u30 30) u61 61),Z5494,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),Z6404,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3564,Z7151,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R Z4894 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5703 u100 100),Z1729,Z1729⟩,⟨Z2680,Z6734,Z2680,Z2680⟩,⟨Z3783,(R Z7486 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4238,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u69 69),(R Z5251 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),Z4659,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1336,(R Z5396 u127 127),Z1336,Z1336⟩,⟨(R u108 Z2280 108),Z6164,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3372,Z7050,Z3372,Z3372⟩⟩,⟨⟨Z525,(R Z4816 u12 12),Z525,Z525⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5544,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3609,(R Z7199 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),Z4946,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,Z5734,Z1767,Z1767⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6753 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3823,Z7589,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4343,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1125 u88 88),Z5290,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5974,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z3060 121),(R Z6943 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R Z4734 u12 12),Z334,Z334⟩,⟨Z1378,Z5426,Z1378,Z1378⟩,⟨(R u77 Z2336 77),Z6226,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3427,Z7098,Z3427,Z3427⟩⟩,⟨⟨(R Z593 u80 80),(R (R (R Z4848 u12 12) u100 100) u127 127),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u96 Z1585 96),(R Z5576 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2619,Z6574,Z2619,Z2619⟩,⟨Z3663,Z7258,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z902 84),(R Z4995 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1817,Z5768,Z1817,Z1817⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6796,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3868,Z7653,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5320,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6018,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z6984 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4774 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5464,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2404,(R Z6348 u80 80),Z2404,Z2404⟩,⟨Z3505,(R Z7122 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R Z4868 u12 12),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5678 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6706,Z2652,Z2652⟩,⟨Z3719,(R Z7428 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z948 84),Z5029,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1900,Z5794,Z1900,Z1900⟩,⟨(R u120 Z2905 120),(R Z6831 u88 88),(R u120 Z2905 120),(R u120 Z2905 120)⟩,⟨(R Z3990 u12 12),Z7746,(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4087,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨(R u104 Z1961 104),(R Z5834 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2957 121),Z6881,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,Z4598,Z287,Z287⟩,⟨Z1288,(R Z5372 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2223 108),Z6100,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3322,Z7024,Z3322,Z3322⟩⟩,⟨⟨Z488,(R (R Z4798 u12 12) u127 127),Z488,Z488⟩,⟨Z1475,(R Z5502 u127 127),Z1475,Z1475⟩,⟨(R u57 Z2509 57),Z6412,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7157,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4900 u12 12) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z5712,Z1746,Z1746⟩,⟨(R u120 Z2693 120),Z6738,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3789,Z7510,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4251 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5862 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3022 57),Z6903,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4671 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1347,Z5401,Z1347,Z1347⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6176 u80 80),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3378,(R Z7075 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z541,(R Z4821 u12 12),Z541,Z541⟩,⟨(R u126 Z1545 126),Z5557,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6508 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3620,Z7207,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),Z4955,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z5739,Z1773,Z1773⟩,⟨Z2758,Z6758,Z2758,Z2758⟩,⟨Z3835,Z7595,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4383,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5982,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3089 64),Z6956,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4741 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,(R Z5445 u100 100),Z1385,Z1385⟩,⟨(R u126 Z2380 126),(R Z6296 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7104,Z3454,Z3454⟩⟩,⟨⟨(R u77 Z632 77),(R Z4853 u12 12),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5583 u127 127),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2632,Z6622,Z2632,Z2632⟩,⟨Z3671,Z7270,Z3671,Z3671⟩⟩,⟨⟨(R u84 Z906 84),Z5005,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,(R Z5773 u127 127),Z1834,Z1834⟩,⟨(R u126 Z2816 126),(R Z6807 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3887,Z7675,Z3887,Z3887⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4518,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5333,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6026,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),(R Z6990 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4778 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1426 96),Z5469,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2423,Z6356,Z2423,Z2423⟩,⟨Z3524,Z7129,Z3524,Z3524⟩⟩,⟨⟨(R u77 Z685 77),(R (R Z4875 u12 12) u127 127),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R u65 Z1701 65),(R (R Z5686 u100 100) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6716 u80 80),Z2658,Z2658⟩,⟨Z3738,(R Z7445 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z969,Z5037,Z969,Z969⟩,⟨Z1914,Z5805,Z1914,Z1914⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),Z6841,(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩,⟨(R Z4006 u12 12),Z7753,(R Z4006 u12 12),(R Z4006 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,Z5211,Z1046,Z1046⟩,⟨(R u104 Z1966 104),Z5841,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4623,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5380,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2233,Z6122,Z2233,Z2233⟩,⟨Z3328,Z7036,Z3328,Z3328⟩⟩,⟨⟨Z492,(R Z4804 u12 12),Z492,Z492⟩,⟨(R u77 Z1485 77),(R Z5523 u100 100),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 Z2538 121),Z6424,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3585,Z7170,Z3585,Z3585⟩⟩,⟨⟨(R Z780 u12 12),Z4931,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1758,Z5719,Z1758,Z1758⟩,⟨(R u84 Z2701 84),Z6742,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3801,Z7529,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4279,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z5954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4687,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1363,(R Z5407 u127 127),Z1363,Z1363⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6188,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3386,(R Z7081 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4839 u12 12) u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1574 u32 32),(R Z5565 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2598,(R Z6528 u88 88),Z2598,Z2598⟩,⟨Z3645,Z7220,Z3645,Z3645⟩⟩,⟨⟨Z864,Z4961,Z864,Z864⟩,⟨Z1790,(R Z5746 u127 127),Z1790,Z1790⟩,⟨Z2767,(R (R Z6782 u80 80) u88 88),Z2767,Z2767⟩,⟨Z3854,Z7610,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4419 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z5990,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3117 108),Z6964,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4745 u12 12),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1389,(R (R Z5453 u100 100) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2388 126),(R (R Z6306 u80 80) u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7108,Z3470,Z3470⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4858 u12 12) u127 127),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R Z5662 u100 100) u127 127),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨Z2637,Z6642,Z2637,Z2637⟩,⟨Z3679,Z7276,Z3679,Z3679⟩⟩,⟨⟨Z930,Z5014,Z930,Z930⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5778 u127 127),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2838,Z6812,Z2838,Z2838⟩,⟨Z3947,(R Z7695 u88 88),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4531,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1242 57),(R Z5353 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2175 108),(R Z6042 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 Z3220 64),Z6999,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z459,(R (R Z4783 u12 12) u127 127),Z459,Z459⟩,⟨(R u96 Z1432 96),Z5479,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2440,Z6372,Z2440,Z2440⟩,⟨Z3533,Z7136,Z3533,Z3533⟩⟩,⟨⟨Z696,(R Z4881 u12 12),Z696,Z696⟩,⟨Z1712,(R (R Z5692 u100 100) u127 127),Z1712,Z1712⟩,⟨Z2662,Z6721,Z2662,Z2662⟩,⟨Z3756,(R Z7454 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z1004 84),Z5042,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u69 69),(R Z5810 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2945 57),Z6847,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4014 u12 12),Z7801,(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z5234 u127 127),Z1064,Z1064⟩,⟨(R u7 Z1992 7),(R Z5846 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6892,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4650,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1325,Z5388,Z1325,Z1325⟩,⟨(R u108 Z2272 108),Z6138,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3353,Z7044,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u12 12),(R Z4808 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5535,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2547 121),(R Z6450 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7192 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),Z4941,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),Z5727,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6749 u80 80),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,⟨Z3808,Z7568,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4307,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5962,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z3047 121),Z6915,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4706 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5414 u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),Z6202,(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨Z3415,Z7093,Z3415,Z3415⟩⟩,⟨⟨Z586,(R (R Z4843 u12 12) u100 100),Z586,Z586⟩,⟨(R u96 Z1580 96),Z5570,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2610,Z6542,Z2610,Z2610⟩,⟨Z3653,Z7250,Z3653,Z3653⟩⟩,⟨⟨(R u84 Z891 84),Z4974,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1813 u100 100),Z5759,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6787 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3862,(R Z7641 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5308,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6976,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4750 u12 12) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1393,Z5459,Z1393,Z1393⟩,⟨(R u126 Z2394 126),(R Z6338 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R Z7118 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z4863 u12 12),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u1 Z1672 1),(R (R Z5671 u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6662,Z2646,Z2646⟩,⟨Z3712,(R Z7413 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R Z940 u20 20),Z5021,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R Z5785 u127 127),Z1893,Z1893⟩,⟨(R u120 Z2855 120),Z6822,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z3975 u12 12),(R Z7715 u88 88),(R Z3975 u12 12),(R Z3975 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4555,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5358 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,Z6054,Z2202,Z2202⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7009,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z470,(R Z4789 u12 12),Z470,Z470⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5487 u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2451 u127 127),Z6380,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,Z7145,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R Z4887 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R (R Z5697 u100 100) u127 127),Z1723,Z1723⟩,⟨Z2666,Z6728,Z2666,Z2666⟩,⟨Z3776,(R Z7468 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z1011 84),(R Z5050 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5818,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6860,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4023 u12 12),Z7840,(R Z4023 u12 12),(R Z4023 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4046 u12 12) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5197,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u104 Z1952 104),Z5830,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2954 121),Z6868,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,(R Z4587 u127 127),Z268,Z268⟩,⟨(R u121 Z1279 121),Z5367,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2220 108),Z6078,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,Z7019,Z3318,Z3318⟩⟩,⟨⟨Z481,(R Z4794 u12 12),Z481,Z481⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z5497,(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6406 u88 88),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3566,Z7152,Z3566,Z3566⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z4896 u12 12),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1734,(R (R Z5704 u100 100) u127 127),Z1734,Z1734⟩,⟨(R Z2687 u56 56),Z6735,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3784,Z7491,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4239,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u69 69),(R Z5252 u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5856 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3019 57),Z6899,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4666,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1337,Z5397,Z1337,Z1337⟩,⟨(R u108 Z2281 108),Z6166,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3373,Z7051,Z3373,Z3373⟩⟩,⟨⟨Z529,(R Z4817 u12 12),Z529,Z529⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5549,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2563,(R Z6496 u88 88),Z2563,Z2563⟩,⟨Z3610,(R Z7200 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),Z4947,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,Z5736,Z1768,Z1768⟩,⟨(R (R Z2743 u54 54) u61 61),Z6754,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3824,Z7590,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4363,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u88 88),(R Z5291 u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5976,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z3069 u127 127),Z6949,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4736 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨(R u77 Z2339 77),Z6230,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3428,Z7099,Z3428,Z3428⟩⟩,⟨⟨(R u77 Z626 77),(R Z4849 u12 12),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1590,Z5579,Z1590,Z1590⟩,⟨Z2620,Z6602,Z2620,Z2620⟩,⟨Z3665,Z7262,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z903 84),(R Z5000 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,Z5769,Z1821,Z1821⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6798,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3875,Z7658,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4510 u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5325,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R Z6985 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4775 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1421 96),Z5465,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2407,Z6350,Z2407,Z2407⟩,⟨Z3506,(R Z7125 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z4871 u12 12),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5679 u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6708,Z2655,Z2655⟩,⟨Z3722,(R (R Z7434 u80 80) u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z950 84),Z5034,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R Z5795 u127 127),Z1902,Z1902⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6832 u88 88),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R Z3994 u12 12),Z7747,(R Z3994 u12 12),(R Z3994 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4090,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z5203,Z1032,Z1032⟩,⟨(R u104 Z1962 104),(R Z5837 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2958 121),Z6884,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,Z4602,Z289,Z289⟩,⟨Z1302,Z5375,Z1302,Z1302⟩,⟨(R u108 Z2224 108),(R Z6110 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3323,Z7025,Z3323,Z3323⟩⟩,⟨⟨Z489,(R (R Z4801 u12 12) u100 100),Z489,Z489⟩,⟨(R u77 Z1476 77),Z5504,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u57 Z2512 57),Z6414,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4903 u12 12) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z5713,Z1755,Z1755⟩,⟨Z2694,Z6739,Z2694,Z2694⟩,⟨Z3791,(R Z7515 u88 88),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z35,(R Z4267 u100 100),Z35,Z35⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z6904,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4674,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1349,(R Z5402 u127 127),Z1349,Z1349⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6180,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3382,(R Z7076 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z543,(R Z4824 u12 12),Z543,Z543⟩,⟨(R u126 Z1546 126),(R Z5558 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6510 u88 88),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3633,Z7213,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),Z4956,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5741,Z1787,Z1787⟩,⟨Z2761,Z6761,Z2761,Z2761⟩,⟨Z3837,Z7596,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4387,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6957,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4742 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R Z5447 u100 100),Z1386,Z1386⟩,⟨(R u126 Z2382 126),(R Z6298 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z7105,Z3456,Z3456⟩⟩,⟨⟨(R u77 Z635 77),(R Z4854 u12 12),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5586 u127 127),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2633,Z6626,Z2633,Z2633⟩,⟨Z3674,Z7271,Z3674,Z3674⟩⟩,⟨⟨Z915,Z5006,Z915,Z915⟩,⟨(R (R Z1839 u40 40) u44 44),Z5774,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u126 Z2818 126),Z6808,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3895 u12 12),Z7676,(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4519,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5338,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6030,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6993,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4779 u12 12),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u96 Z1427 96),Z5471,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2426,(R Z6358 u88 88),Z2426,Z2426⟩,⟨Z3527,Z7130,Z3527,Z3527⟩⟩,⟨⟨(R u77 Z686 77),(R Z4876 u12 12),(R u77 Z686 77),(R u77 Z686 77)⟩,⟨(R u65 Z1703 65),(R Z5687 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6717,Z2659,Z2659⟩,⟨Z3739,(R Z7446 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z998 84),Z5038,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1919 u69 69),(R Z5806 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2939 57),Z6842,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4007 u12 12),Z7757,(R Z4007 u12 12),(R Z4007 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4115,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨Z1975,(R Z5842 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4642,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5381 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2241,(R Z6126 u88 88),Z2241,Z2241⟩,⟨Z3337,Z7041,Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4805 u12 12),Z493,Z493⟩,⟨(R u77 Z1487 77),(R Z5525 u100 100),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7188 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z782 u32 32),Z4932,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1759 u100 100),Z5720,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 Z2703 120),Z6745,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3803,Z7549,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4291,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5267 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5956,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4691 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1364,Z5410,Z1364,Z1364⟩,⟨Z2295,(R Z6190 u88 88),Z2295,Z2295⟩,⟨Z3388,Z7085,Z3388,Z3388⟩⟩,⟨⟨Z580,(R (R Z4840 u12 12) u100 100),Z580,Z580⟩,⟨(R Z1576 u32 32),Z5566,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2602,(R Z6530 u88 88),Z2602,Z2602⟩,⟨Z3647,Z7230,Z3647,Z3647⟩⟩,⟨⟨Z882,Z4964,Z882,Z882⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨Z2769,(R Z6783 u80 80),Z2769,Z2769⟩,⟨Z3858,Z7615,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R Z4470 u100 100),Z88,Z88⟩,⟨(R u7 Z1143 7),(R Z5302 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z5992,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u128 128),Z6965,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4746 u12 12),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1390,Z5454,Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R (R Z6308 u80 80) u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7110,Z3471,Z3471⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4859 u12 12),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1659,(R Z5665 u100 100),Z1659,Z1659⟩,⟨Z2639,Z6646,Z2639,Z2639⟩,⟨Z3707,Z7281,Z3707,Z3707⟩⟩,⟨⟨Z932,Z5017,Z932,Z932⟩,⟨(R (R Z1844 u40 40) u44 44),Z5781,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2848 u56 56),Z6816,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3967,(R Z7703 u88 88),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4539,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1248 57),(R Z5354 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),Z6046,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 Z3221 64),Z7001,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4784 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u96 Z1433 96),(R Z5480 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2448 u127 127),Z6374,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3534,Z7138,Z3534,Z3534⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4882 u12 12) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1714,(R Z5693 u100 100),Z1714,Z1714⟩,⟨Z2663,Z6723,Z2663,Z2663⟩,⟨Z3757,(R Z7461 u80 80),Z3757,Z3757⟩⟩,⟨⟨(R u84 Z1005 84),Z5045,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1923 u69 69),Z5812,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2946 57),Z6849,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4015 u12 12),Z7815,(R Z4015 u12 12),(R Z4015 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4214,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u69 69),(R Z5247 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1993 7),Z5848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6893,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4651,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1326,(R Z5389 u127 127),Z1326,Z1326⟩,⟨(R u108 Z2274 108),Z6142,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3355,Z7045,Z3355,Z3355⟩⟩,⟨⟨(R Z518 u12 12),(R Z4811 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1533 126),Z5537,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2548 121),(R Z6452 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z7193 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),Z4942,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨Z2719,Z6750,Z2719,Z2719⟩,⟨Z3809,(R Z7578 u88 88),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4310 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R Z5276 u127 127),Z1121,Z1121⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5964,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z3048 121),Z6916,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4707 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z5417 u127 127),Z1373,Z1373⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z6206,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3422,Z7095,Z3422,Z3422⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4844 u12 12) u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u96 Z1581 96),(R Z5571 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2611,Z6544,Z2611,Z2611⟩,⟨Z3656,Z7254,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z892 84),Z4977,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1814 u100 100),(R Z5760 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2803 126),(R Z6791 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3863,Z7644,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4490 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5309 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6004,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z6979,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4768 u12 12),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1394,Z5460,Z1394,Z1394⟩,⟨Z2396,(R Z6340 u80 80),Z2396,Z2396⟩,⟨Z3500,(R Z7119 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z4864 u12 12),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u1 Z1678 1),(R Z5672 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2647,Z6670,Z2647,Z2647⟩,⟨Z3713,(R Z7415 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z942 u20 20),Z5022,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,(R Z5788 u127 127),Z1894,Z1894⟩,⟨(R u120 Z2857 120),Z6823,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z3982 u12 12),(R Z7721 u88 88),(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4562,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5361 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,(R Z6058 u88 88),Z2204,Z2204⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7010,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z473,(R Z4790 u12 12),Z473,Z473⟩,⟨(R u96 Z1439 96),Z5489,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2452 u127 127),Z6390,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3548,Z7146,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4888 u12 12) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5698 u100 100),Z1724,Z1724⟩,⟨Z2668,Z6729,Z2668,Z2668⟩,⟨Z3778,(R Z7471 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u84 Z1012 84),Z5052,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5821,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6861,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4026 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4047 u12 12) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5198,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u104 Z1954 104),(R Z5831 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2955 121),Z6871,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,Z4594,Z269,Z269⟩,⟨(R u121 Z1280 121),Z5368,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2221 108),Z6090,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3319,Z7020,Z3319,Z3319⟩⟩,⟨⟨Z485,(R Z4795 u12 12),Z485,Z485⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),(R Z5498 u127 127),(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6408 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3568,Z7155,Z3568,Z3568⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z4897 u12 12) u127 127),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1743,(R (R Z5707 u100 100) u127 127),Z1743,Z1743⟩,⟨(R (R Z2688 u20 20) u56 56),Z6736,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3786,Z7494,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5256 u100 100),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5858,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4667,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z5398,Z1341,Z1341⟩,⟨(R u108 Z2284 108),Z6168,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3375,Z7052,Z3375,Z3375⟩⟩,⟨⟨Z535,(R Z4819 u12 12),Z535,Z535⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5550 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2576,(R Z6502 u88 88),Z2576,Z2576⟩,⟨Z3611,Z7202,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),Z4950,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z5737 u127 127),Z1770,Z1770⟩,⟨(R (R Z2744 u54 54) u61 61),Z6756,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,Z7591,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4366 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u88 88),Z5292,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5978,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3071,Z6951,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4739 u12 12) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,(R Z5430 u127 127),Z1381,Z1381⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨Z3430,Z7100,Z3430,Z3430⟩⟩,⟨⟨(R u77 Z628 77),(R Z4850 u12 12),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R Z1605 u127 127),(R Z5580 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2623,Z6606,Z2623,Z2623⟩,⟨Z3668,Z7265,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5001 u100 100) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z5770,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6799,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3880,Z7670,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4511 u100 100) u127 127),Z141,Z141⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5326 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6022,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R Z6986 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4776 u12 12),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u84 Z1422 84),Z5466,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,Z6352,Z2413,Z2413⟩,⟨Z3517,(R Z7126 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u77 Z683 77),(R Z4872 u12 12),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u65 Z1698 65),(R Z5680 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6713,Z2656,Z2656⟩,⟨Z3733,(R (R Z7436 u80 80) u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u84 Z952 84),(R Z5035 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1903,Z5800,Z1903,Z1903⟩,⟨(R u120 (R u104 Z2910 104) 120),(R Z6837 u88 88),(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨(R Z3995 u12 12),Z7751,(R Z3995 u12 12),(R Z3995 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4095,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,Z5206,Z1038,Z1038⟩,⟨(R u104 Z1963 104),Z5838,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2959 121),(R Z6886 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R Z4618 u127 127),Z290,Z290⟩,⟨(R (R Z1310 u30 30) u58 58),Z5376,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩,⟨⟨Z490,(R Z4802 u12 12),Z490,Z490⟩,⟨(R u77 Z1479 77),(R Z5505 u127 127),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u57 Z2518 57),Z6418,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,Z7161,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),(R Z4925 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,Z5715,Z1756,Z1756⟩,⟨(R u120 Z2697 120),Z6740,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3799,(R Z7520 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z5262,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5868 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R Z6906 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4679,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,Z5403,Z1355,Z1355⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6182,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3384,(R Z7079 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z544,(R (R Z4825 u12 12) u127 127),Z544,Z544⟩,⟨Z1553,Z5559,Z1553,Z1553⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6512 u88 88),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3642,Z7217,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),Z4957,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5742 u127 127),Z1788,Z1788⟩,⟨Z2764,Z6762,Z2764,Z2764⟩,⟨Z3840,Z7605,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4399,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5297 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z5986 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3105 108),Z6959,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4743 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R Z5448 u100 100),Z1387,Z1387⟩,⟨(R u126 Z2384 126),(R Z6300 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z7106,Z3458,Z3458⟩⟩,⟨⟨(R u77 Z638 77),(R Z4855 u12 12),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R Z5658 u100 100),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2634,Z6630,Z2634,Z2634⟩,⟨Z3675,Z7272,Z3675,Z3675⟩⟩,⟨⟨Z917,Z5010,Z917,Z917⟩,⟨(R (R Z1840 u40 40) u44 44),Z5775,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2825,Z6810,Z2825,Z2825⟩,⟨Z3931,(R Z7689 u88 88),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4527,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1235,(R Z5339 u127 127),Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z6032,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6994,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4780 u12 12),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u84 Z1428 84),(R Z5472 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2428,(R Z6360 u88 88),Z2428,Z2428⟩,⟨Z3530,Z7131,Z3530,Z3530⟩⟩,⟨⟨(R u77 Z687 77),(R Z4877 u12 12),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨(R u65 Z1704 65),(R Z5688 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6719,Z2660,Z2660⟩,⟨Z3741,(R Z7450 u80 80),Z3741,Z3741⟩⟩,⟨⟨(R u84 Z999 84),Z5040,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u69 69),Z5807,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2940 57),Z6845,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4010 u12 12),Z7766,(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4119 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,(R Z5221 u127 127),Z1054,Z1054⟩,⟨Z1977,Z5843,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6890 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4643,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1320,Z5382,Z1320,Z1320⟩,⟨(R u108 Z2269 108),Z6130,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3351,(R Z7042 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z509,(R Z4806 u12 12),Z509,Z509⟩,⟨(R u77 Z1490 77),(R Z5530 u100 100),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7189 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4935,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1760 u100 100),Z5723,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6746,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z3805,Z7550,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4299,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,Z5270,Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z5958,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),Z6911,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4702,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R Z5411 u127 127),Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6192 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,Z7088,Z3390,Z3390⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4841 u12 12) u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1577 u32 32),Z5567,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2607,(R Z6532 u88 88),Z2607,Z2607⟩,⟨Z3649,(R Z7240 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R Z885 u20 20),(R Z4965 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1805,(R Z5749 u127 127),Z1805,Z1805⟩,⟨Z2770,(R Z6785 u80 80),Z2770,Z2770⟩,⟨Z3859,Z7616,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4478 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5994,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6969,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z387,(R Z4747 u12 12),Z387,Z387⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨(R u126 Z2391 126),(R Z6318 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7111,Z3472,Z3472⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4860 u12 12),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u1 Z1663 1),(R Z5668 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6650,Z2642,Z2642⟩,⟨Z3708,Z7290,Z3708,Z3708⟩⟩,⟨⟨Z935,Z5019,Z935,Z935⟩,⟨Z1871,(R Z5782 u127 127),Z1871,Z1871⟩,⟨(R u120 Z2852 120),(R Z6818 u88 88),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R Z3973 u12 12),(R Z7709 u88 88),(R Z3973 u12 12),(R Z3973 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4547,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u121 Z1265 121),(R Z5356 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z6048,Z2187,Z2187⟩,⟨Z3231,Z7002,Z3231,Z3231⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4787 u12 12) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1435 84),Z5481,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2449,Z6376,Z2449,Z2449⟩,⟨Z3545,Z7142,Z3545,Z3545⟩⟩,⟨⟨Z705,(R Z4884 u12 12),Z705,Z705⟩,⟨Z1715,(R Z5694 u100 100),Z1715,Z1715⟩,⟨Z2664,Z6724,Z2664,Z2664⟩,⟨Z3763,(R Z7465 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z1006 84),(R Z5046 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1924,(R Z5816 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6856,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4019 u12 12),Z7821,(R Z4019 u12 12),(R Z4019 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u69 69),(R Z5248 u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1995 7),(R Z5849 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4654,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1328,Z5390,Z1328,Z1328⟩,⟨(R u108 Z2275 108),Z6158,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3357,Z7046,Z3357,Z3357⟩⟩,⟨⟨Z519,(R (R Z4812 u12 12) u127 127),Z519,Z519⟩,⟨(R u126 Z1535 126),Z5540,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),Z6472,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,(R Z7194 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),Z4943,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),Z5732,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z6751,Z2735,Z2735⟩,⟨Z3818,(R Z7581 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4311 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1123 u88 88),Z5283,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5970 u80 80),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z3058 121),(R Z6939 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4715,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z5420,Z1375,Z1375⟩,⟨(R (R Z2321 u13 13) u61 61),Z6222,(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨Z3424,(R Z7096 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4845 u12 12) u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u96 Z1582 96),Z5572,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2612,Z6568,Z2612,Z2612⟩,⟨Z3658,Z7255,Z3658,Z3658⟩⟩,⟨⟨(R u84 Z894 84),(R Z4978 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1815 u100 100),Z5766,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2806 126),Z6794,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3864,Z7645,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4491 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5312 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z6980,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4772 u12 12) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,Z5462,Z1398,Z1398⟩,⟨Z2401,(R Z6342 u80 80),Z2401,Z2401⟩,⟨Z3501,(R Z7120 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z652,(R Z4866 u12 12),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5673 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6672,Z2649,Z2649⟩,⟨Z3715,(R Z7416 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z943,Z5027,Z943,Z943⟩,⟨Z1897,Z5789,Z1897,Z1897⟩,⟨(R u120 Z2858 120),Z6827,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3983 u12 12),Z7741,(R Z3983 u12 12),(R Z3983 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4566,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R (R Z5362 u100 100) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7013,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z478,(R Z4791 u12 12),Z478,Z478⟩,⟨(R u84 Z1440 84),Z5492,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2453 u127 127),Z6398,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3550,Z7149,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z4892 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5700 u100 100),Z1726,Z1726⟩,⟨Z2669,Z6731,Z2669,Z2669⟩,⟨Z3780,(R Z7472 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u84 Z1016 84),(R Z5053 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5822 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6863,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4030 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31472 ok31472)
