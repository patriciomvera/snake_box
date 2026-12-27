import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s37892 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 53328528777241) (lf 756688306053644312) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512300269574) (lf 14227783764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616103) (lf 5534689829625983565832) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11342651529) (lf 3408249) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 8634112137980363456536) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 8412697182392592056374) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 7969687071156861091852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7674638256168252833928) (lf 360459) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 8486511196778003169364) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 5903651740395191353366) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797321) (lf 123154631229498) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 1026932871938015276) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 9150621013826612281444) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211553) (lf 8191102056431446442020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 119856968712216) (lf 3422871587) (lf 3422871587)) (node (lf 14027366537) (lf 17046683734) (lf 14027366537) (lf 14027366537)) (node (lf 57731273498665) (lf 738665112659066888) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918813498284261508) (lf 3408255) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 57727112224777) (lf 123151745122332) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 1117004865827602490) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974480) (lf 7969759128750899150860) (lf 1974480) (lf 1974480))) (node (node (lf 14161240211) (lf 1138746) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 9150503887250951602216) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 9150666041026793046100) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 738672809643114518) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 972861642219094152) (lf 1035944471588290644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564833) (lf 1080987063388209196) (lf 1564833) (lf 1564833)) (node (lf 12986944728738332016672) (lf 9372063010803357253738) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457325) (lf 7969849215037097885734) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 83568655548440) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 131956697071716) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609034) (lf 999873891449683976) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695889) (lf 981868287690473483) (lf 1695889) (lf 1695889)) (node (lf 58826892337187) (lf 100061329932316) (lf 58826892337187) (lf 58826892337187)) (node (lf 15101206673) (lf 8265096220299510841420) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 7453160227091591118868) (lf 2023651) (lf 2023651))) (node (node (lf 30238247673875) (lf 15436144742) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691307031) (lf 8486529186987256873000) (lf 3691307031) (lf 3691307031)) (node (lf 1117015867454554264) (lf 1117021358502264918) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3482023) (lf 855766399954960406) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 139646433148939) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 112162400469046) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 765696606900404250) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 999892582744703018) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3260783) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 981868287690981400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 918834385313693750) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 666609717644263436) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731785) (lf 128652189450268) (lf 2214731785) (lf 2214731785)) (node (lf 11068532857727317475340) (lf 92364748455976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 9150621000632472748108) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 7969714097152671875092) (lf 8523800663) (lf 8523800663))) (node (node (lf 711652314142883974) (lf 17046757502) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691323417) (lf 15033172012) (lf 3691323417) (lf 3691323417)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7453205266386399789082) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1053967666459263076) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 15301640250) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162520133) (lf 104461859930174) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211591) (lf 972888577166475338) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 10805829785) (lf 8855193843688383250456) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768159698950) (lf 126458065109076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 666607518621007880) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 221195) (lf 3506553) (lf 221195) (lf 221195)) (node (lf 57727112241189) (lf 9371999915328597213208) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 9328836652) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 819747496929968168) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 9371954912317672259668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712122584) (lf 7674539171474529533974) (lf 16712122584) (lf 16712122584))) (node (node (lf 84628054144109948558278664) (lf 131950724382778) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11732412989545260630046) (lf 1144026463994478636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1144037465621479582) (lf 9371999957110039068772) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326241) (lf 7969786163542802956324) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3293535) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 128653061865496) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 128657491050586) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66528037642341) (lf 8191102041038283653128) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 7046766601) (lf 14227767324) (lf 7046766601) (lf 7046766601)) (node (lf 12396716473473078771728) (lf 125351037157434) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16174940336) (lf 7674737324360576057356) (lf 16174940336) (lf 16174940336))) (node (node (lf 46731190542357) (lf 14228217940) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691405347) (lf 1008898681950879784) (lf 3691405347) (lf 3691405347)) (node (lf 12691792317210438565912) (lf 1026943867054456918) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140204243140798) (lf 747680008495218710) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 32437673631771) (lf 1117009265149542484) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 1053967664244621356) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 666609718919331852) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 8191246172719034187814) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 92370051022980) (lf 8412634115505134338072) (lf 92370051022980) (lf 92370051022980)) (node (lf 129207314784459) (lf 131956831289446) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 5903624713299868942348) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 1116976279532273688) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 1026932871938015260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 9371900864724097204300) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 675621314945531924) (lf 1859763) (lf 1859763))) (node (node (lf 47830836371475) (lf 15704580202) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642841239) (lf 8855473075661373751336) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002650) (lf 8486511200076538052698) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227913) (lf 891795196571336726) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 1053962168901124186) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412128323) (lf 123157516910646) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 765699905435287584) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 8191327250706466537534) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 1053925882802651160) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 8855355989767643299894) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856929895) (lf 6124994649384040972300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 11274616839) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 1116985074618040360) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 9372062994310682837068) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 7969759133148945661972) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 954863185889493046) (lf 1253401) (lf 1253401)) (node (lf 171527438139416) (lf 16107044908) (lf 171527438139416) (lf 171527438139416)) (node (lf 69825498701911) (lf 8634112177562782056544) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 738675008263716890) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 1053968765970890854) (lf 10805829783) (lf 10805829783)) (node (lf 15369609413) (lf 16643981370) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280612) (lf 108859503788102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 122053173510238) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 1026904284635430936) (lf 123705863905425) (lf 123705863905425)) (node (lf 1035941177349128326) (lf 139652204838996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135255434215622) (lf 8191029983444245594120) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (node (lf 2751782921) (lf 819747494782369820) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 9150611981338590085174) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 720652913172807692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 128652189450284) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126824) (lf 9150404808059149271080) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038389123694614) (lf 9371972926716181774420) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 6493974572352735019030) (lf 1007707) (lf 1007707))) (node (node (lf 88520954929289) (lf 1080976068271767559) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292335) (lf 1053958868151468076) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 8855491124144743727206) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 855774096133701668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 7527091320773662916632) (lf 11476983971) (lf 11476983971)) (node (lf 118761216049288) (lf 125359358771296) (lf 118761216049288) (lf 118761216049288)) (node (lf 13282196226605860044900) (lf 855758702970912776) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 385055) (lf 10201653272) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 15301640220) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948559) (lf 1117015860944044090) (lf 16174948559) (lf 16174948559)) (node (lf 1007735) (lf 8191327223218675843084) (lf 1007735) (lf 1007735))) (node (node (lf 117108257235077) (lf 1138774) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 1144006672785260584) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 1117015860944044118) (lf 123709622493337) (lf 123709622493337)) (node (lf 3187075) (lf 765694407004733462) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 123154631229526) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1053968763756265516) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 936825696562053132) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277107) (lf 999890384124100646) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 125355601207428) (lf 8043735262827291246616) (lf 125355601207428) (lf 125355601207428)) (node (lf 8634004080183119200394) (lf 136355146301546) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207784521898) (lf 6493920523659648335884) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695903) (lf 2953019403) (lf 1695903) (lf 1695903)) (node (lf 128654538793098) (lf 1026943867054456860) (lf 128654538793098) (lf 128654538793098)) (node (lf 5839151123) (lf 8634085144969901506636) (lf 5839151123) (lf 5839151123)) (node (lf 958565) (lf 7010456383720266088468) (lf 958565) (lf 958565))) (node (node (lf 84023517546404981246148614) (lf 16107233392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 9150666016837537234984) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 8634103167064992415834) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 8191327228716233981974) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1144034161448697946) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 131953610063926) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007331) (lf 87969185464352) (lf 15504007331) (lf 15504007331)) (node (lf 3326271) (lf 999906876798517316) (lf 3326271) (lf 3326271)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059360931) (lf 8412697165899917639704) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968260804) (lf 8486457137089800208438) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856897103) (lf 7969669056758351577100) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 92368305340456) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (node (lf 118761551708356) (lf 1053958868151484500) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114783975) (lf 891794097059708948) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 1008906381418037302) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115755) (lf 954863182198259756) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 8855491120846208843872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522841) (lf 7674737332057157451802) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 1144046255204073483) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 119860458373196) (lf 15369543813) (lf 15369543813)) (node (lf 15369781444) (lf 999913474338046032) (lf 15369781444) (lf 15369781444)) (lf 3260747)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 10201022488) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 15435874390) (lf 14564335815) (lf 14564335815)) (node (lf 135255433986214) (lf 720650714149552136) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 42333143932933) (lf 3506557) (lf 42333143932933) (lf 42333143932933)) (node (lf 26940786647049) (lf 360476) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 9371981917422762115126) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992464) (lf 7453232280287582666764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 12214255627) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 1053934678895444008) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106603545) (lf 9371981933915436531796) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 6493992586751244533782) (lf 2089087) (lf 2089087))) (node (node (lf 119307817394325) (lf 981901273039798279) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114325151) (lf 125351037157420) (lf 17114325151) (lf 17114325151)) (node (lf 53332287299617) (lf 9372026979807314968678) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 972867686848200740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 8412535036313332006936) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 136354475212896) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860028456) (lf 8191291192222633558024) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1187979) (lf 83571943882776) (lf 1187979) (lf 1187979)) (node (lf 96768366002312) (lf 16643981340) (lf 96768366002312) (lf 96768366002312)) (node (lf 132506252353741) (lf 1144039658134208570) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007699) (lf 76973196771340) (lf 1007699) (lf 1007699))) (node (node (lf 954846693886673028) (lf 15033524320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691405351) (lf 8486511172588747358248) (lf 3691405351) (lf 3691405351)) (node (lf 16711950553) (lf 1117018059967332438) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 792716005171658774) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 131948912230411) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 1117021358502264876) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 972858891627593748) (lf 7181475939) (lf 7181475939)) (node (lf 3277113) (lf 792726999885283370) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 8634031073187070640152) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 139654620758136) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 7453151215494289850380) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 1138716) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 1117024657037197340) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 8855464088253328293964) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 6051252713483388846100) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 16644104312) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 13690830892) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122060489244826) (lf 9371981937213971415130) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260687) (lf 6051252716781923729434) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1080987065200279648) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565910645915652) (lf 14227767354) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 93466340950058) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 972886378143219782) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342520453) (lf 3424627) (lf 11342520453) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 8855446045267516456984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362968211596) (lf 1026920777310191670) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826438324327) (lf 6125012663782550487052) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940553) (lf 1053934681110429736) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (node (lf 118761551593620) (lf 8412697198885266473044) (lf 118761551593620) (lf 118761551593620)) (node (lf 2039929) (lf 972858890352525332) (lf 2039929) (lf 2039929))) (node (node (lf 5972893719) (lf 1080963973643681803) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909018) (lf 1053942375476805676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 9372026976508780085344) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440925) (lf 8191327230915257237530) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 1026904284635299864) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 128656551526476) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369535652) (lf 122053643321438) (lf 15369535652) (lf 15369535652)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 53328528777233) (lf 8264898033328603856920) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736546106338197510) (lf 119860995244116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 5903624711100845686792) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6198790635083801870468) (lf 3424633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 9150620972045170425880) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 8486484158687564480566) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567638062) (lf 8191048000041778364428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1204243) (lf 1138732) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 8634085149367948017748) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712122584) (lf 6051225692985136201750) (lf 16712122584) (lf 16712122584))) (node (node (lf 48930482233353) (lf 126453166161978) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705591) (lf 1053954470104891436) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 9371981942711529554020) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 747687705076613156) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 123155503644696) (lf 6644097059) (lf 6644097059)) (node (lf 14564237449) (lf 123159932829786) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642343) (lf 6494001586253917896712) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112159850864778) (lf 3441023) (lf 112159850864778) (lf 112159850864778)) (node (lf 3288670217) (lf 12214255644) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192721) (lf 116554004594746) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974448) (lf 765688909446594572) (lf 1974448) (lf 1974448))) (node (node (lf 7748434236364146507923) (lf 13691347020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026295952) (lf 954855485751328808) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287332377) (lf 9372026969911710318676) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310257855) (lf 7305658333195195957270) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972865490711134344) (lf 1035944471856726100) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819243169) (lf 1117015860944044076) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401054597152) (lf 9372063014101892137072) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522861) (lf 8191210143922015158310) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404677) (lf 981868287690752024) (lf 55528357404677) (lf 55528357404677)) (node (lf 129206509478091) (lf 136354743648356) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176133265261609002) (lf 74774173515784) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302667) (lf 981868290979348504) (lf 1302667) (lf 1302667)) (node (lf 58827831877675) (lf 1026920777309929500) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174948497) (lf 8486457149184428113996) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 7674521155976508391444) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 15435874315) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 8855464068462118993960) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1117024657037197398) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 882787997316579350) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 139647305891926) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 116560447045686) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 792718204664676378) (lf 7181459491) (lf 7181459491)) (node (lf 3473723) (lf 855780693203468336) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 1008889885857857560) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8412634131997808754742) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 666609718046916620) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 131950724382748) (lf 3288473609) (lf 3288473609)) (node (lf 11068532859376786243596) (lf 1008898681950535720) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308436063486623812) (lf 8855491109851092566092) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 720657311219318804) (lf 8523800631) (lf 8523800631))) (node (node (lf 819738705199775878) (lf 17046683659) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8120623145) (lf 15301640236) (lf 8120623145) (lf 8120623145)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7969714100451206758426) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 1080989262411497479) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 15435874362) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971973) (lf 107759992160324) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227975) (lf 999910174930747466) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 286731) (lf 286731)) (node (lf 123705863954585) (lf 10200907800) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893165251) (lf 128657088397396) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563847118798886) (lf 5903633718300100444168) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 9150666008041444212760) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 8486529194683838267446) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946281) (lf 7010483400919983849484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812127763) (lf 119856096297004) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 8412535045109425029160) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 8486529211176512684116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040024) (lf 8191048005539336503318) (lf 2040024) (lf 2040024))) (node (node (lf 88520954929301) (lf 954875280517398604) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732696719070832476190) (lf 116554004594732) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9371954918371161129118) (lf 9150666049822886068324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522851) (lf 8191147092427720228900) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 131951596797976) (lf 11476967587) (lf 11476967587)) (node (lf 114362498449544) (lf 131956025983066) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129454227497) (lf 747672311913824264) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647185) (lf 100064886702087) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 704540) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448525) (lf 136347495612474) (lf 14027448525) (lf 14027448525)) (node (lf 974965) (lf 891789699013197836) (lf 974965) (lf 974965))) (node (node (lf 46731190509573) (lf 704519) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959840803) (lf 1026913080728797224) (lf 3959840803) (lf 3959840803)) (node (lf 12691900407449987498008) (lf 1035951066443415638) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17114579134) (lf 747680008897871894) (lf 17114579134) (lf 17114579134))) (node (node (lf 32437539397651) (lf 1144030862913814612) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 1080989262411497516) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062288) (lf 675616917771436044) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260721) (lf 8191327237512327004198) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 125355601207458) (lf 8486421091800106762264) (lf 125355601207458) (lf 125355601207458)) (node (lf 129207314800843) (lf 136354877866086) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772434634) (lf 6051198665889813790732) (lf 15772434634) (lf 15772434634))) (node (node (lf 1433735) (lf 1143997877296545816) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 1117009263874179100) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 1026932871938097228) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 6051225691885624573972) (lf 1728691) (lf 1728691))) (node (node (lf 47832446984211) (lf 15704342539) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 9150620980841263448104) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844702937114) (lf 8855446081551400173658) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 1117012562409111559) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505150531) (lf 125356540198966) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 936836691275677728) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7674737355146901635140) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 1080947480969527320) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124497688531337228) (lf 9150503894947532996662) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 69826572574827) (lf 6272568601973985820684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436219409) (lf 11275395112) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 100066832859176) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 1008922871206690900) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800375) (lf 7969786154746709934100) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768341) (lf 100064886964278) (lf 18143619768341) (lf 18143619768341)) (node (lf 171531867439144) (lf 16643981356) (lf 171531867439144) (lf 171531867439144)) (node (lf 69825498701855) (lf 8855473106447699329120) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 6272640667264605274138) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 1080992562758418538) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 17046683706) (lf 13758931077) (lf 13758931077)) (node (lf 107598678076771388835266596) (lf 936859781019861066) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3359063) (lf 548899) (lf 548899)) (node (lf 15100813465) (lf 1080947480969183256) (lf 15100813465) (lf 15100813465)) (node (lf 14027382981) (lf 14630469718) (lf 14027382981) (lf 14027382981)) (node (lf 135255434215590) (lf 675614717875765256) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 7046766631) (lf 92364748423196) (lf 7046766631) (lf 7046766631)) (node (lf 14027448519) (lf 9371972910223507357750) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 7969732107153134878732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 131950724382764) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 9371765736944066543656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 8634112170965712289876) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 8191075027137100775446) (lf 1007675) (lf 1007675))) (node (node (lf 119307817394327) (lf 1080976070084001868) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819292319) (lf 1080980466318344236) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018385) (lf 9150639029324633423974) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 891802893152731172) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 7822239225953552613400) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 7674737322161552801800) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 647199) (lf 10200743947) (lf 647199) (lf 647199)) (node (lf 96768366002340) (lf 15435874332) (lf 96768366002340) (lf 96768366002340)) (node (lf 15101206733) (lf 1144037459110920250) (lf 15101206733) (lf 15101206733)) (node (lf 974947) (lf 972854492306014220) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 14630838362) (lf 83572884127876) (lf 83572884127876)) (node (lf 12282388627) (lf 8265123222106065813544) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1144037459110920278) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 7231916392896497319958) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 126452897726550) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 1080990361923141676) (lf 6644359235) (lf 6644359235)) (node (lf 123709555343520) (lf 972854493581082636) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178809) (lf 91266847932454) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 139653681234026) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 7010429357724455305228) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 9328492572) (lf 1695919) (lf 1695919)) (node (lf 128654337392778) (lf 1035953265466703900) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698586323) (lf 9150593979034708475980) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 7453178241490100633620) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279848181766) (lf 16107044875) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 9372062974519473537064) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 9150612001129799385178) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 972859989864153110) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1026943869671735392) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702338) (lf 136351656640566) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15772442819) (lf 765703203970170918) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 107759522349124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098481635332) (lf 3506545) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005875298467) (lf 8486484142194890063896) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 8855392018564662329398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856897071) (lf 675616916899020812) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940557) (lf 918826692289069096) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 11274993704) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708308) (lf 1080980466318360660) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114783927) (lf 7674755343157132083220) (lf 17114783927) (lf 17114783927))) (node (node (lf 48930482233367) (lf 1026920779927552054) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576115739) (lf 981884780365135916) (lf 34638576115739) (lf 34638576115739)) (node (lf 105785658228184424395685918) (lf 9150639026026098540640) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 8191246166121964421146) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 1144050653854679160) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369781412) (lf 114357061926992) (lf 15369781412) (lf 15369781412)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 112160387203096) (lf 2617548835) (lf 2617548835)) (node (lf 14027382921) (lf 15704342614) (lf 14027382921) (lf 14027382921)) (node (lf 1108012517094375590) (lf 6125057697579801018376) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128485) (lf 100059182366748) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 9150639002936354357302) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488510992432) (lf 747674510937079820) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 12214951990) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 1116985074618155048) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769431) (lf 8855491114249139077204) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 7010501420816051503126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307817394313) (lf 981901276328181844) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551833775) (lf 128649974693932) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315920) (lf 9372063008604333998182) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 7010528451209908797478) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 8633895965198249279512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 139653010145376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 8191327221019652587528) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 918817891967762443) (lf 1187975) (lf 1187975)) (node (lf 96768365985928) (lf 17046683676) (lf 96768365985928) (lf 96768365985928)) (node (lf 123709085556881) (lf 1117021358502264890) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 5682272796012252938260) (lf 811091) (lf 811091))) (node (node (lf 116558232961156) (lf 15301640199) (lf 116558232961156) (lf 116558232961156)) (node (lf 3691405335) (lf 8634085125178692206632) (lf 3691405335) (lf 3691405335)) (node (lf 15101272217) (lf 1144039658134208598) (lf 15101272217) (lf 15101272217)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 119857371897994) (lf 136348502523990) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235326147) (lf 1117024657037197356) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 81372115697684) (lf 7181492323) (lf 7181492323)) (node (lf 3309881) (lf 8191246174918057443370) (lf 3309881) (lf 3309881)))) (node (node (node (lf 73735) (lf 3506539) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 8855392002071987912728) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 981884780365168694) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 7674512144379207122956) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 100064886702108) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 1144050653250650140) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 9150611993433217990732) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 6272613642368306118676) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985504407) (lf 16643981323) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107986125593821334) (lf 14227767340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122060489179290) (lf 9150639022727563657306) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293455) (lf 6125039693076896153626) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565911115702276) (lf 704570) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 59930430972003) (lf 999895882152001584) (lf 59930430972003) (lf 59930430972003)) (node (lf 3227973) (lf 999907975907491910) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92919001391241) (lf 3506547) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 9150593950447406153752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 1035927976699150390) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 6272586616372495335436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 1080956277062172679) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (node (lf 48934106587207) (lf 8486484175180238897236) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147497) (lf 972858890755178516) (lf 8121147497) (lf 8121147497))) (node (node (lf 2214797333) (lf 1116992772475125814) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957843482) (lf 1080963973643681836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195679) (lf 9372063005305799114848) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 8191093047033168429088) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 131955086458956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (lf 3490125))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 10625473221738958618640) (lf 8412471985918548705304) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736550504384708614) (lf 123159530176596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 56631493189671) (lf 7674512142180183867400) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 2751782949) (lf 8855491081263790243864) (lf 2751782949) (lf 2751782949)) (node (lf 5302214727) (lf 9150566945342316298294) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332299202606) (lf 693631315408535564) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1543675923) (lf 100064886702124) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 819747495050919976) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040054) (lf 6125012669280108625942) (lf 2040054) (lf 2040054))) (node (node (lf 5972959257) (lf 128652189450298) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 1080976068271767596) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621479630) (lf 8855491123045232099428) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277089) (lf 7969759141945038684196) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 3422904355) (lf 125354526933016) (lf 3422904355) (lf 3422904355)) (node (lf 14564335753) (lf 125358956118106) (lf 14564335753) (lf 14564335753)) (node (lf 62129454243881) (lf 7010510420318724866056) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112159649513604) (lf 3473791) (lf 112159649513604) (lf 112159649513604)) (node (lf 7046832169) (lf 475164) (lf 7046832169) (lf 7046832169)) (node (lf 12396644407632502292496) (lf 1117009263874179130) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16174940336) (lf 7969786150348663422988) (lf 16174940336) (lf 16174940336))) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1080983764853276758) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114775774) (lf 7969741119849947774998) (lf 17114775774) (lf 17114775774))) (node (node (lf 972865490711117960) (lf 1053958870366240852) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1450145) (lf 1144037459110920236) (lf 1450145) (lf 1450145)) (node (lf 123710025179345) (lf 999873891919446024) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 855775195645329446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130211) (lf 1026904284635545624) (lf 125905424130211) (lf 125905424130211)) (node (lf 120410282221763) (lf 139653278580836) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261412394) (lf 5534689831825006821388) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433739) (lf 1035911486239457304) (lf 1433739) (lf 1433739)) (node (lf 90067113590792198824411146) (lf 1053942375476805660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8855446076609906966672) (lf 8634031101774372962380) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 7969669061156398088212) (lf 2023603) (lf 2023603))) (node (node (lf 47830836387863) (lf 15436177510) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 9150611973642008690728) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1144046255204073558) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1008926172627337306) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 12214517814) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 936833392740794394) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 8191291214212866113584) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1026904284635775000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124497688531386436) (lf 8486421108292781178934) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 5682272791614206427148) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 139647305891868) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 1026913080728453160) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 9150639015030982262860) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798679) (lf 7969732111551181389844) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003801809030) (lf 17046790270) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8120623129) (lf 15435874348) (lf 8120623129) (lf 8120623129)) (node (lf 53332690034767) (lf 8855464099248444571744) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 6125057707475405668378) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 1080989262411497483) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 15704342586) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 936857581996605510) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 999913473465630800) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 548875) (lf 548875)) (node (lf 15100813471) (lf 954846689523761176) (lf 15100813471) (lf 15100813471)) (node (lf 15503777987) (lf 131955623329876) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 7674521149379438624776) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 9372062965723380514840) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 8634103147273783115830) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946257) (lf 7453205258689818394636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422740499) (lf 125353654517804) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672337) (lf 8486322021404397453352) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511405016791359471638) (lf 8634103163766457532500) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 693636812966674454) (lf 1040507) (lf 1040507))) (node (node (lf 84122774184073) (lf 1026932874555457612) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719070564040734) (lf 1008922871206674476) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1144037465621381278) (lf 9372026978707803340900) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162407) (lf 792723701350400036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 136349643374616) (lf 12013838499) (lf 12013838499)) (node (lf 118760544960648) (lf 136354072559706) (lf 118760544960648) (lf 118760544960648)) (node (lf 66527500738601) (lf 765686710423339016) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385035) (lf 83572212203544) (lf 385035) (lf 385035)) (node (lf 92919941079177) (lf 14630469660) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573325) (lf 1117012562409111610) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 891789699415851020) (lf 958563) (lf 958563))) (node (node (lf 10182728842672787832836) (lf 1106006) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 1035920280117755944) (lf 3959840787) (lf 3959840787)) (node (lf 15101272277) (lf 1053965465221333078) (lf 15101272277) (lf 15101272277)) (node (lf 140204243140798) (lf 7010528442413815775254) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738724379) (lf 119855827861590) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 1117018059967332396) (lf 5033730115) (lf 5033730115)) (node (lf 123709958062240) (lf 747674511809495052) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309873) (lf 972868785957175334) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 1026913085091496068) (lf 9150503878454858579992) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314768067) (lf 139653412798566) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772434602) (lf 6124985642184786214924) (lf 15772434602) (lf 15772434602))) (node (node (lf 1695879) (lf 1143997877564981272) (lf 1695879) (lf 1695879)) (node (lf 95668988559498) (lf 136347495612444) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 1117004865827684428) (lf 6107619411) (lf 6107619411)) (node (lf 135255098540210) (lf 6125012668180596998164) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84022336846697872777953286) (lf 15704612970) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 9371981909726180720680) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 9150593986731289870426) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 8191291199919214952470) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 1144034160575987719) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021443) (lf 126456051843126) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 999887086058979360) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 8191327254005001420868) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79790579942186610048679940) (lf 3441009) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 1116976278525362200) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 954863182332723254) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 7010438364923710062604) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 11274616843) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 11274764328) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1026937269984608340) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7969849205141493235732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910037) (lf 981884780365135879) (lf 1677910037) (lf 1677910037)) (node (lf 171531867439128) (lf 17046683692) (lf 171531867439128) (lf 171531867439128)) (node (lf 69825364451415) (lf 9150621011627589025888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 8191102050933888303130) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 1117021358502264843) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 116561923440716) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304034852) (lf 999910175803162698) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1116976278525018136) (lf 15100813457) (lf 15100813457)) (node (lf 14564253893) (lf 15033172054) (lf 14564253893) (lf 14564253893)) (node (lf 127008761233574) (lf 8191047997842755108872) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1663115) (lf 3441021) (lf 1663115) (lf 1663115)) (node (lf 57727112241161) (lf 1008898681950502940) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966989007) (lf 8634112154473037873206) (lf 14966989007) (lf 14966989007)) (node (lf 62129722695761) (lf 738667311682322444) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 139647305891884) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 92364748570664) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 8855473099850629562452) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007725) (lf 720658410730946582) (lf 1007725) (lf 1007725))) (node (node (lf 119307280507017) (lf 1117004865827602443) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325175) (lf 1117009263874179116) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018337) (lf 9371999958209550696550) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 8191327236412815376420) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8043600154838469885976) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 128657893703776) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196222757368004648) (lf 8191246156226359771144) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 647215) (lf 10201686040) (lf 647215) (lf 647215)) (node (lf 792726454291169416) (lf 15704342556) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16174948557) (lf 1035953265466703930) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 999876090070286348) (lf 974931) (lf 974931))) (node (node (lf 954846693886673028) (lf 14630871130) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 9150566937645734903848) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 1035953265466703958) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 7969786155846221561878) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820755) (lf 126453166162006) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 1144040757645852716) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 999876090942701580) (lf 1859683) (lf 1859683)) (node (lf 3211577) (lf 7453277332776530870314) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 8412670144302153367576) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058123378647646346) (lf 136355548954736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194667) (lf 7231790286609372577804) (lf 7584194667) (lf 7584194667))) (node (node (lf 7600842271574581133446) (lf 1105948) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 1117018059967332380) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 8486529206778466173004) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7969687075554907602964) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 16107266160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 12214255660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 9371972930014716657754) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 999881587628425238) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1035951068658057312) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 139650191573046) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442787) (lf 999890384593862694) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 7674755370644922777670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098951421958) (lf 3359091) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 8412724187497681911832) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 9150539923744552026166) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574799) (lf 5903651734897633214476) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 1026913083346157608) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (node (lf 972894631594852500) (lf 1117009263874195540) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781943) (lf 909808495569223700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 1035927978913873974) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 1008906378532012076) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 9371999954911015813216) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 10200776728) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 125358016593996) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909249589412) (lf 999917872787210328) (lf 125909249589412) (lf 125909249589412)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (node (lf 14564253833) (lf 16107044950) (lf 14564253833) (lf 14564253833)) (node (lf 62129454243941) (lf 6493992579054663139336) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 3892674588) (lf 2751766537) (lf 2751766537)) (node (lf 999913480378728646) (lf 9150666024534118629430) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13577312605488510795824) (lf 747674511339733004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 1105978) (lf 14161207443) (lf 14161207443)) (node (lf 11879653521) (lf 8265060171711282511912) (lf 11879653521) (lf 11879653521)) (node (lf 53332287348761) (lf 9150639019429028773972) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529118) (lf 7969732112650693017622) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 720660063086346376) (lf 1008922874092453972) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019320927797406) (lf 136347495612460) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401457315872) (lf 9150666053121420951658) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260715) (lf 792724800862027814) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 9150404799263056248856) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 126459138850916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 972852293282758664) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302673) (lf 954846689523597323) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 918834384642424860) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 1117024657037197370) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 5903633724897170210836) (lf 679987) (lf 679987))) (node (node (lf 116558434312324) (lf 15301640203) (lf 116558434312324) (lf 116558434312324)) (node (lf 4228309031) (lf 9150593959243499175976) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930329) (lf 1117019159478976598) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326211) (lf 8191210135125922136086) (lf 3326211) (lf 3326211))) (node (node (lf 119857170497674) (lf 136348770959446) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624729795) (lf 1144050653250650156) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 936831193717538838) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 8191327239711350259754) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 9150539907251877609496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 1053942375476838454) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7969660049559096819724) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 9328836636) (lf 3288473613) (lf 3288473613)) (node (lf 11068532859376786292772) (lf 11274649640) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981901281160872082) (lf 9371972922318135263308) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147447) (lf 7010483405318030360596) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 16644137080) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220062870) (lf 704556) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410617757850) (lf 9371999951612480929882) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326223) (lf 6272613645666841002010) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1144037459715145824) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 14630469690) (lf 14295802051) (lf 14295802051)) (node (lf 57731139264581) (lf 936853183950094398) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342661) (lf 999907976310145094) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10268844169) (lf 3252619) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707362447494) (lf 8486529178191163850776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436465227) (lf 1080963973643943990) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 7010456379322219577356) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14027071633) (lf 1080956277062172683) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 8634058127770183745620) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147481) (lf 999880488116797460) (lf 8121147481) (lf 8121147481))) (node (node (lf 1677893641) (lf 1144014370239397942) (lf 1677893641) (lf 1677893641)) (node (lf 11585104749883086422042) (lf 954875276826345516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 8634112179761805312100) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522845) (lf 6494001601647080685604) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 756688304174596120) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 136353133035596) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 5534653800828964536328) (lf 57731273482311) (lf 57731273482311)) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 8486258962213521129496) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736550504854511622) (lf 125358553464916) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 9150638986443679940632) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 8412724203990356328502) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 6051252709085342334988) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812111379) (lf 116557561364524) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969082534) (lf 7822239234749645635624) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 65426780905495) (lf 9150593983432754987092) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712122584) (lf 6493947550754970746902) (lf 16712122584) (lf 16712122584))) (node (node (lf 5972893705) (lf 131948912001035) (lf 5972893705) (lf 5972893705)) (node (lf 69823216705567) (lf 1117004865827602476) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 9150639028225121796196) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293473) (lf 765702103586127908) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 87650737709102135901454371) (lf 126454038577176) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118761216065732) (lf 126458467762266) (lf 118761216065732) (lf 118761216065732)) (node (lf 66527500754985) (lf 7674593206973476683784) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 57727649128457) (lf 13690830876) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716465226540220432) (lf 119852807929914) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16174940336) (lf 792710507210866700) (lf 16174940336) (lf 16174940336))) (node (node (lf 46731190509587) (lf 14228185172) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959873587) (lf 9150539916047970631720) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 1117012562409111638) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114775742) (lf 8191102048734865047574) (lf 17114775742) (lf 17114775742))) (node (node (lf 1269787) (lf 1080980468130512980) (lf 1269787) (lf 1269787)) (node (lf 12752126112) (lf 1035953265466703916) (lf 12752126112) (lf 12752126112)) (node (lf 123710025179297) (lf 666609718516678668) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 855775196047982630) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 7822338305145354944536) (lf 125905424130181) (lf 125905424130181)) (node (lf 129206375243971) (lf 128658296356966) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288167125515646877738) (lf 5682263784414951669772) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695883) (lf 1053925885017407512) (lf 1695883) (lf 1695883)) (node (lf 90068884478223274941366282) (lf 1144014369366392860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 15704342535) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 9371972902526925963304) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844703002698) (lf 1144050653250650198) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1026940571136852058) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 999883787524096026) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 999895881279586352) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 1035911484024733720) (lf 100616656707747) (lf 100616656707747)) (node (lf 12249124497688531386380) (lf 8633995060882726027318) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 5903633720499123699724) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 92368305225768) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 1035920280117411880) (lf 3288719403) (lf 3288719403)) (node (lf 102762974708232082422267924) (lf 9150666036628746534988) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798647) (lf 738671709728833556) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 918834388870463542) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120508441) (lf 15704342572) (lf 8120508441) (lf 8120508441)) (node (lf 69825498701915) (lf 9371972933313251541088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7969732114849716273178) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 1080989264223535204) (lf 10805829787) (lf 10805829787)) (node (lf 14295867589) (lf 16107044922) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304280644) (lf 999907976779907142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 999917871512141912) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 10805780625) (lf 83568655433752) (lf 10805780625) (lf 10805780625)) (node (lf 15503843527) (lf 136353669906516) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 7969669054559328321544) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 57727649128487) (lf 11274616860) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 8855464076158700388406) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 7969714092754625363980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 82814444134824463330082835) (lf 126453166161964) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11215841098488869093392) (lf 8633895973994342301736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215052822) (lf 9150611997831264501844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007723) (lf 6272613643467817746454) (lf 1007723) (lf 1007723))) (node (node (lf 119307280507029) (lf 1053954472319729740) (lf 119307280507029) (lf 119307280507029)) (node (lf 96114251522628260181950494) (lf 1026937269984591916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915530023070) (lf 9372063007504822370404) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211559) (lf 7969849213937586257956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 139648178307096) (lf 15235063971) (lf 15235063971)) (node (lf 118761216065672) (lf 139652607492186) (lf 118761216065672) (lf 118761216065672)) (node (lf 66528037642281) (lf 792708308187611144) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647179) (lf 10200743943) (lf 647179) (lf 647179)) (node (lf 97318121824393) (lf 15033171996) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101206735) (lf 1144034160575987770) (lf 15101206735) (lf 15101206735)) (node (lf 958547) (lf 8191291194421656813580) (lf 958547) (lf 958547))) (node (node (lf 117108257235091) (lf 704523) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289668611578869858322) (lf 1116985074618384424) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136904298930389) (lf 1080987063388209238) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 7969759134248457289750) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 119856096297046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644342851) (lf 1144039658134208556) (lf 6644342851) (lf 6644342851)) (node (lf 123709957996704) (lf 882782501033508876) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326257) (lf 999890383721447462) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 125355399856260) (lf 954846689658306584) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 131957099724906) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772237994) (lf 6272559594774731063308) (lf 15772237994) (lf 15772237994))) (node (node (lf 1433759) (lf 2953019399) (lf 1433759) (lf 1433759)) (node (lf 1053937981793255562) (lf 1035947767908483100) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151171) (lf 9150566957436944203852) (lf 5839151171) (lf 5839151171)) (node (lf 991349) (lf 6272586620770541846548) (lf 991349) (lf 991349))) (node (node (lf 84023517438318590189256710) (lf 16107044871) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322663) (lf 9150638995239772962856) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 8486529214475047567450) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 936831192845123606) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 1144034161180262490) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 128655075131446) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 87968782811168) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 999906876395864132) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 1143997876692238360) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 8265096208204882935862) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 7674521151578461880332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 11275427880) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 112161460944936) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1035944469373567060) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 8191246162823429537812) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768329) (lf 981884783653765174) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405189058061467672) (lf 918834384642424876) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 69825364418639) (lf 9371981940512506298464) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375385) (lf 7010528444612839030810) (lf 3375385) (lf 3375385))) (node (node (lf 10671579287) (lf 1144042957541720170) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 13690912844) (lf 14295801989) (lf 14295801989)) (node (lf 125909316706469) (lf 972891876976427088) (lf 125909316706469) (lf 125909316706469)) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 100065759117336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13356277897) (lf 15301640278) (lf 13356277897) (lf 13356277897)) (node (lf 1108012517094375590) (lf 693629116385280008) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 3288670245) (lf 1116985074618007580) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 9150620988537844842550) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 7305658327697637818380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 12214919222) (lf 14161191059) (lf 14161191059)) (node (lf 11879702697) (lf 1008898681950650408) (lf 11879702697) (lf 11879702697)) (node (lf 66526426882133) (lf 9150621005030519259220) (lf 66526426882133) (lf 66526426882133)) (node (lf 208915397509228) (lf 6125057705276382412822) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 88520954912905) (lf 116557561380948) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325167) (lf 123151745466412) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 9150666050922397696102) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 972867686445547556) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 8264961083723387158552) (lf 12013887651) (lf 12013887651)) (node (lf 58829040083011) (lf 131956428636256) (lf 58829040083011) (lf 58829040083011)) (node (lf 13282196226605860044840) (lf 909801898499457032) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 81605370723245044590002182) (lf 819738704125280280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 92919873962120) (lf 16107044892) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027432081) (lf 1053967664244621370) (lf 14027432081) (lf 14027432081)) (node (lf 1007715) (lf 999876090472939532) (lf 1007715) (lf 1007715))) (node (node (lf 116558434312338) (lf 15033491552) (lf 116558434312338) (lf 116558434312338)) (node (lf 4228309043) (lf 8412724196293774934056) (lf 4228309043) (lf 4228309043)) (node (lf 136903762026649) (lf 1080989262411497558) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260675) (lf 792716004769005590) (lf 3260675) (lf 3260675))) (node (node (lf 86871821664394) (lf 128652189450326) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 1080992560946429996) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 76974069186572) (lf 6913040483) (lf 6913040483)) (node (lf 3227961) (lf 7969786166841337839658) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 8486457120597125791768) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 139654083887216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742821) (lf 7305577262904345001996) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 229387) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 1117021358502264860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 8634103159368411021388) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 693635713455046676) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421443301523) (lf 16643981319) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989974220161190) (lf 475180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060489244874) (lf 8634112174264247173210) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244303) (lf 999881588031078422) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1080987063388209163) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 13690830906) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8634112179769926238370) (lf 792727000757698602) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178821) (lf 8191327255104513048646) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10268778629) (lf 3391859) (lf 10268778629) (lf 10268778629)) (node (lf 6715398561535624495238) (lf 8486511163792654336024) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713499443340) (lf 9371900852629469298742) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574767) (lf 6051225687487578062860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456905) (lf 1035920282600914984) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 1144030862041071700) (lf 117112082825364) (lf 117112082825364)) (node (lf 1144050661371723958) (lf 8191327227616722354196) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 48929945346057) (lf 1053942377691824182) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751532957909034) (lf 1026920777309929516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195727) (lf 9150666047623862812768) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 8191291202118238208026) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 83568655302680) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 126457528238156) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909249589412) (lf 118755511042136) (lf 125909249589412) (lf 125909249589412)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 10201251864) (lf 2886000675) (lf 2886000675)) (node (lf 14564335813) (lf 16643981398) (lf 14564335813) (lf 14564335813)) (node (lf 66527500755045) (lf 8191093033839028895752) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 79174300680324) (lf 3383707) (lf 79174300680324) (lf 79174300680324)) (node (lf 7046766629) (lf 5771722780) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 9372026953419035902006) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 7453250294686092181516) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 475147) (lf 12013756563) (lf 12013756563)) (node (lf 16174686377) (lf 8633995053186144632872) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882073) (lf 9371999948313946046548) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529086) (lf 738672809240461334) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 972865490711134356) (lf 1026937272601968724) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564849) (lf 1053965465221333036) (lf 1564849) (lf 1564849)) (node (lf 1585320401457250336) (lf 9372026982006338224234) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 7305766428382346068006) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 55528357404707) (lf 954846689523875864) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291233317385788735498) (lf 128658162139236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 999873891047030792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 83571944112152) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 954863182198259740) (lf 32438613270563) (lf 32438613270563)) (node (lf 16175079633) (lf 1144050653250650170) (lf 16175079633) (lf 16175079633)) (node (lf 111830139851395718072385586) (lf 6272568606372032331796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 15301959780) (lf 1237015) (lf 1237015)) (node (lf 4228309015) (lf 9371954888128416448552) (lf 4228309015) (lf 4228309015)) (node (lf 16711884953) (lf 1144040757645852758) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 855766399552307222) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 139647037456470) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 12214288438) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 82471627325462) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 972870984980430890) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3244399) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 9371900836136794882072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 7822338321638029361206) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 8191020978444014092300) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 123154631229468) (lf 5435957261) (lf 5435957261)) (node (lf 11068532859376786292748) (lf 819747494782402600) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1744981) (lf 8855473095452583051340) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 7453205263087864905748) (lf 8523800679) (lf 8523800679))) (node (node (lf 6715326495144419672198) (lf 17046683655) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 14630469676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 9372026973210245202010) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424531) (lf 7010483408616565243930) (lf 3424531) (lf 3424531))) (node (node (lf 6375596059) (lf 1144037459983581280) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 15033172026) (lf 15369543875) (lf 15369543875)) (node (lf 57731139264549) (lf 104461457227838) (lf 57731139264549) (lf 57731139264549)) (node (lf 3162439) (lf 8191327257303536304202) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342585993) (lf 3375481) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 9150611964845915668504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1116992771199778870) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567834702) (lf 7453178237092054122508) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14027202705) (lf 1105964) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 8412724220483030745172) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032793) (lf 81371243282452) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972893717) (lf 119856096297018) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1008918473160097836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862815) (lf 8855473108646722584676) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 7010510435711887654948) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793629) (lf 7822176175558769311768) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687883331) (lf 139651667968076) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 630578721601978376) (lf 61029942616135) (lf 61029942616135)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p37892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124c06a513781fe1d9e24a80d48eaf12fc2d9475380b602dc02d87530eae222c43e87450ece01b489b814ca2731a4c253513785020cd413b449d881e127289ac7df0e891cee02d808d0e7642da816c05b20591e0e3c18206a2670ec4889509ba13602da898c2ef210144be3f087ed911a1fb2896c09305f60352229c09508a5428602d80b70ea6222c3a28071000a44222bac71b0ae91f8e05b90a1029d01be05b87530eae222c43e87450fc601bc0038400a2570d341ce4457812a115a868c06705fa035203ac07521a2081a891c1dd0112448a894c5910949449e24a858ea24b0d143ca512382160d148665121896e0352888c0e3090a4442816c28d062a40b484050b788fa016c85b511f80b6100a88ec0b70ea6222c3fe84a6a23710640d1511980b6001c037475d8eba02da88bc71b071d445602d816f029d444e31f843ea2230a9c39ac05b0e69443e3a980b68e931d2443e87a90629443602d8074a21702dc3a9888b0e8a01c2884d08304bd441e0ba8794a20b40b418a4877912621dc35f510386ea0e22880d0cf0f5143fe83e8074a1fb016c03750fb80b600ec03750f98b2e12a2845c1d121ed1e5602d90ad10561e5412e800f000a422a856c05b0e9a1dac856509ba136098a87bc71b071943d605b838d0eb21f3643187cca11f005405b908f0e651e7e415879ea1e701940fb81608fb721f43ed47e98fa61fa23bbc7cf10561dda878c22b04911d563aa80b6a02f02dc25490170ea543be02990ed84520922875c10b02990b161ba82c4a1d313342b18548a0ef019c83b50e791421efe44987be8f07428c3c150e585fa09da871c7171102224c44850ab817a032485547438e86203a83bc2fd20ed4386450881f9126207a441c88511051d6e3ad80b6a1bf206441b88a69013224c40450dd84de0d5a390c6e10ad21c8286dc1f107394366193838306f141ee077907a913b227c44e905e810703d40c880828e7f03b439f50d7858e02dc847879a8f33222c3cc50d5843e181c13250d390fa1e42868c783219f21f43a450cd80ba02dc85081548f7b227c3de50cb8f361e9c18950c9a0fe0c4a806c6bf0e2e403443a50c7a1861c82862c6cf20be430e38b900d113942e67fd8838a11317a435f90891071427e446879aa137427c3c8478d80be42e239fc08f008a027a39dc7e9016e1cfc3ae47318f1a1e54398873b0e8a1f9c84d50c18eae02da39ac0b70ea61d5c39887350e8a1f8c84dd09b00e142fe05b84030eae42f643e87e2a1771e5441587e6a173087c12f50b78762100a85ac3b10a0a1022859c175212d42c6085909ca15f017407182a302ea02dc3a987570e621cd43a28767215b01b4001814c8f4f22343d350ab808e020a854c095214f124406a50a5a14202da84ed09d016d428e43e8766a1431d9c84fc87d0ead42763ac902702991eb639d87aca137001c201507b811e41ea3b1c88b0ec5426602e803901c205bc84bc06d20fb02dc83e87448eeb218c3ba47618ec21e3284ac1db0299424e445878ca123018c0414773911a1dca3efc88b0fbd423e4468754a11b081405b907d0efd06ee04881ba8ed31da44318792a117053403687818ec61d864458744825b08140968781111a1d82844c89f10e9094604982509ddf025477750878e761e52842c8a110ab224c42a50838f2a02dc39d875a84a30c0c168424b8496007412841bf812206fa840c21f04b906fe08c81bea0ff02dc3d2907d91161d4a83dc04d013d41e6033830520ef08a413b507580ce0c141148278a0e72294437c69b0e831d0443750718dae1c7c7fecffd0e0141be00f802f049141b607b8322a0d7127c2385069812206fa833c49b0b1d41961f384f0a0c708cc11a86cc8e0714cc38147438e862222830c2010b3907260d681c8a0bf1b5c82850538e2e167c8298890a0bb1bbc383505b845a00c282cc6e30e41415e2cd90559012414e4498830a0a31c34390487990f21afa25ec4bd0d4d202e442880aa09f1bac393504d8dda1c12825c823106e1f1240ec89f103941264038813913e204a2ebc5d70d99411e190831b01a9175e015802d0bad4116374851d028e142a821c3030599410618082cea07f0fcc238503d889211c2434c70d0e3a1a6444e889f10d140ee38090398b3640de4418885106540d611582cca067018c07b82b10105404e1de9012a063025424b83bd08ad40be0c58ce1822204ca66fd02f19be18743148ce099bf339c30f8cdea05f336c66c862319a940b63c6888b0f491f2644587c8a05703040688216a0531f94813c8630ed1409606380cd0061408e32e90218da217b4117c717107a221444a422d845a08bc3664eef8932115a763cef71d8e1404777501f83da161a80ec6ed0e11406e29c870aa0331bac383501791161ff2809c095092e113a2c4c095076e404a2c2c58901a2161280ac1ed0b5212542c5501388da124422750118e2210e432c900f8a8e1c5c40e900d913e223a805c23105994026388865908721912803c8811077224c41d500585ba400e38b87a110e2225a800c711087215327ffc4af098203527fec87f1ff7227c44e41b9824206e27fcc6c70d8618427fbcff71a0a145c6974ff78a3614846794ff589aa135c0184ff38a6a28aa7f8cb690cb6313a7f7c231060209fa7f6c7110ac613342a34feb8cbe1192380c6cf0e01) (ReplayFast.packedGroup 6 0xc28e6c4d30aad1916046808b0caa19128e5d0470d4d47260f881b6a38f07c486551c590b21e2a8e1c49f238314b42d551bf823e06da8dec303206946ee2e385f2a3731ec43de837ca1c7438c38051b784560b3a8d9c08d010e46ca8dac88310ad46ce2508466a36316e4323454d8996153286dc30321b546be02f87e7217a421c860800b04bd46b60468489106d46ae04780ef01a946a600d8248871f0dd41c751a78762469620191a3a26a01c28d0c1e70371467e0f680fd0ecd467602e8505090e40a40aa519b8076038c1538070a333173432551978076100c8cad13521f9011602280a0a3270464746455183de04640db41b98aa206e28c8c68f0bfe1a028c7c33f0299463629d85b0a31707841a2814ca313044c0f381b6a30f1bfc31b50cb836e06ec09085569dbf0b5410e90ca8783175476f43bf87820efc36651858ec2097a875c34521d61da412e5183852244c28c0c03900e545fe212819ea2fb00940b3517b80ca07d406a51798e9e201425451778b8e17c2670c04719c1450603291408ea3036401a90fc835f0dd40ee81ae813b1d4404e517585fe07e489b5173875610028b8c11102cd45be0fa8160a2db456c1bb516b8026100a8b4c33504c5459e1a883490d99459624d8410a2c70ba430086910d0145862e3865099c306346705133a26644c28afc7b90f2545761a09094a2b71ef43d843d984be1e3c3cb87d90fd221441ec84050a2e18d28acc50502a9455e3d68314a2ab0ed420851538bf610428a8c22d049d453e3498314a29b180c8a2c3ab080544ee2498410a2671e4c3dc8368a24712fc354511f896a1aa2865c2e721960b1a88ac65d10b91d463a887850409444e867910ca22311fc41b510f82fa01b21ddc30f21321ea21dcc3bb07721b32884c06d0f0242520cbc0f5032e011c84850f990f620d42cd50d98ff621ea86ac7190b19431e0888160a18b05bc84a435d81e6027a1aac3550d8a0d7285ad0bb0805426e37f836ea133433c038475380ce1d4a03ac05b00e941c602f9108a0b3017c84d502d8e1a431a7f5c08d22211cee242873a913f0ba4816473180c21cc244dc1d521310b1604582c49133120487c489785d60c5244ac08d2225224e04691328aeb123c2ba489185ea448a447c06121a9121e24390b4911b1c34862488b83aa4512442c069227521f60ea911490f311fc88f48758e264362438c70d20e1219e386905880e3016c038406d80b601b2039c05b00e5191638786448c8f1c3c32346438e1e190a320c70f0c81152e388854a8a8f1c442a345eb8da217aa0d7c089035d097602f825c858f022c16341b1811206c20d9c08903651016030840488070184201409d810e027221ec08d08791006030840088130184204440780c2101a130c05f04c1099602f826484bf017c12f426380be098a0aac05d02a9053e02e814e82a301740a8415380ba054a0a6c05d029910ee046843a90cb12847f544e78da6139a274c6d309d1139636984e48593022c164443f811a10fa38ec70d0e390dde38983768a9b1c442a645498e2215221bfc71306fd0df6389837c86f71c4c1bd43798e260de2271c6d309c51c7e386871e8bdb1b442f645e78da2179a2f4c6d10bd1218e4428878821f22140874845910a211240bc885102d20f6442883c90bb224c43a47f791261fda426c87d10991ede43e87b6906f222c887472f91161cba3f5c88b10b91f5644587ea844f1f5411347c78faa1f1a3d1c7d50f451df63ea877c8ee31f543b84835906e20d2411c8371045206641b8818901f20dc40747fb906e1fea3bdc8370ef521664388858908f21c442347f990e21fe241fc871107d1cf644f873c90a7227c4294843913e210a3e9c7d310cd21463e98850905b1f4c416481b8fa6206a402c7d310091f763e987dc905720ac432484f9056213a3ddc82b0f750cbe431832e904f218c41347b990c61ee23c2c8630f091cce44687328fb322343ec471791361c5a43dc8990e2d21d644887168f63223c38b478b912e1c5a3afc8950e2d1afe43d86be8e7b21d435f432f8f620cba113c78b044d043e3af810e802b1cf400a47398e72005239bc73700291cce39980148e5f1cbc00a438986ea07741788388a263017c89850958216017484a514b81da011484850e580ce4392874c71121d11c8638687208107018c04151498dda1c0a820c0932081410e0499042a06b024c81a444f812a113a052c08f014909de033827688a302542284455812a115213fc06704fd09ee033827a84f3019c13c427d80ce09f2166c09305990b3e04982ce85a3024c168500b8126402a169c09305a5057e032815e82cf01940b340a1811e0282051c08f0145058e032816282c301940b041b9812206e20dbc091036d06f604881bc9fdf019c7f7510783d20596032816480eb166403a4edf8ba600c23d0c8710f41027e047809e9d1b01940f4819102bd1e9e3d381c3038239623d3ce8d038a3b7a3cdc7a70f3543ae0ee805f068a43aa881c1ed0b4e085a208c069082142060f6858e8f970a343e547cf90561f3a3e5c0e3220d1e4617a805f03ba440c3c890808f2b0d043ca47918f2221f43e547f38fa61fca819c0492065451e25a8470a28b04140b5814ca28702440f99136a28307a406a513f805e0fea3acc229049902de3ac80b6a27b14ec2d9513b81fe)) (q (ReplayFast.packedGroup 6 0x266a0ccc2c30cb60c9c367808f004a00640498e8b1b82066419f8e6b038607147878ebf042604d20ccc6cf018602e404780931362145c0cc49779dba24e44818ed111b21b3c3898095011e024c0488977134a4584766899f1316199404d87170f8e39940d6899b1db6156c94489aa92ef240c76888d90d9e1c4c04a808f012245b44f0898f0cce026c38b87c71cca4a3476d855b13de25dc95a49e18dba1b3c95489eb1ebe217444092070e0218a495889e0a40f144c2929207118d39961938e65067e0de2960cffb0e3d3b3604a808f1d994afe2b0872a8d7f1afc95ec80f09c53b7676e88d8a5770c7c354515b8cce263276ec9030d9e1c4c76e915b12e625a43d88f01103a25bc0d690e912d5456e76e915b12514ad62b0888ca2b73b4448186cf0e26456c33287170f8e0c9c78092b506f206b449a52b59e020e0495a81ad25754ad61c08f01256a4aee94a8591018e030c95b52b587060e047808ed112063b7495a86cf0e26456c33287b1103a164406380c3012a024c87489c30b0e1ca495cc6c10ca14ad6367871322b619943d8881d064e1b742c892b51e024ae44e4928d21d226da95cc665064e031c06182c31d1637041c081ad252a4ade2c3872aa56b1c4c33287b1012a02444d282c30b72370439e81ad098e15744cd52b386120b7a8adcf2f129a0c9c2c886cf018602e404780930586066474586ff067e3cc24e3c99f13c23c0432d82c3138e06b46e04f2f812a024c8b0893e9dbb240c2908ed11e5e3b720ccc7130cb6456c0cc4edd8d9e1c4c48d893f1dba1b74332885d11021c0431491f712a94abe1c087269e5f14843678713255e1c5c3e3891b012a024c8b085910d9e030c05c808f129a066619382c31d160df419f8e6b1e5e070c0e28f0f1d7e066410b52b1812a024c8b0894ca55f0254049916124fd4ab604081a29d9b12cc23a490d812a024c3318659121a45844884e7d9d1239f41ba8ecca5573b640e18e4a9d9b023c0488ecd1cf94aa604a808f097211d2953c5b90bd13b3e74482c31d9d3b6e04a80910af2156a767c0c50186025404889c90ab615e41ce89771cf93a260498ecf1d12070c0e28eda9d133b3c04780931c9e0704744528da51a23824c6c0950126196c332898ca54b10e42a352a389961392780c09501223c02950c8d9116a04a4494529f89921464272529d8dd2051c28c81290a1641242724f0189a61572766cecd068a3aec78081c71cc94a6e01a806c9eb715844334ecd811e02447ad8ecd038e39e294cc78b0e821a626e0c713012602441be8dc122b51f0e42c87c290df21bc3c54f5d8f1620fc2f34ecf811e024c0488e7b1eba071c767529790b2190a4bbc977070627ba94ac9d1070625ba8d3c485234d4a4e2dd865b058647168e28642a523430c38f528f812a024c32a865f0cba26364c7916113194a360d689c8a4ff240c32d894ca2db0254049864e9ebf3d7c4f5866112213d7e32a865b12253a2e389916c93cf279c32e865713d5279e4f0865513cd39f604780911d1639f276ec91b06c623ba745d27f1dba07147454e7d9cfa3d7a945c65f10f525ce04a80930cb619944b98976a51315841c1888ca50f159c2a44973a2c225ca3a1c74309c94a168f184e2a5071c4442e52818d9e1c04440917d9076217435b85e89da3030c8be4e7d9da2071c73e527f8382070c7294e8f838a3a3a93ec301046209e293dd0fb24f31e040a65277855643b293ac2fd04520aac13c52738e1a196c33c885d1142497a8b6c65b058645b211bc23704721b32938c08b05ce1d6a937c58d017a1312936c48507621024897d12f087d49ae2d3858ca4d303fc262526789120ec43038408a4cb181c203526382161f8a930c2f503ca43020bbc17702a515ce2c98572a4bf1b7c38f525d81f607ac06a525b81f649660f680d4a4af0bec81a5253a4a638bc1488f9ca4ab03d40249090a4a70a9414582a31c55494632e922c913b227443f445d88ba116c72a524f8e82221a8cad1950801493672e81771c8943868708548a49703f40778e5aa34711fc8d184069dbf18fc76f524980a604e2923c83510f5491631f8682a487024c18180d4a4831934818523f820a042c72347e380ba1f8a91ec057006148ee24685ff080542960ea90a502a548e617e82af064548de29d85aca46b48d491b8b010c56310a91bc62f0c522be291acc5515fe18b462052339ff61c72918c53f0e1548be0fe859ca45b16dc2f4522b8992145427252298c16210c41c52238992488a844c5b72111489e2ce9225906a229a911c5150e42139440588a2a44314fc0cf521f8dde1c1209ec113036d04de09e801b026d4876335871ea4370fa42f8521987ce13e290bc6c70be148562699064a427134c27852118bce20f442b520f8f161d0434f520d81e60282905c5670b39482626984f2a40f12cc902c2130b65480e86c8468a4030f9c27b51ff901220ec2f386bb09c547f629684f2a3f7134c27b51f989a60fcc27b51f7863e1a8a8fac5690a3616728f9c3ed09f147c62b0871ca3df02040d251ed8f16216432351eb863e447a8f4c52d09e1479e1f985f6a3cb13948f1c80f10f547862e3864aa3bf11242ab51dd8ef621ea8edc081086147662e391d787da17c22a5c5670a954756044808d0a9a132c410880b09c9474e25091d18cbe119a8e7c5cb0b92) (q (ReplayFast.packedGroup 6 0x3a02963c1e3258b14140a752c3819200840db52b98be24ad636384f6a563087c838478d85de1e32141c2831f45088e0b981d5040d088611182210e794a563f290bd204e4304004814ea51b17142f94e2f9c5e38aa931c7ed0f1d48ce2db85e68c330bd489246158c321b0430a51a5806a425a8c2c6d70e394126224864a9fb71bc48c24fb1876210ea71fc1db24c5382e009800523492756915859d024a16860fe819c819716840659232936701940318e0a8283050c0a0908e934319744bd45a1a466168424f806900c6487c299842b078e48cc28980650e0a1b543768fdb25123ec44ea89a10c0605d47aa49a192ea26844d984c9028e41224eac06500c6384471f834113a94a26034806500c638d40ba8f46a4d7132427152338b42127c0348063085d465e1d591969fb703340648fda9fbb01a403280631c7638442808e348b4316843854fdb8dd61632705cebd1c1605ec700c1711c01382e0328ebd00c6380e705816d1c053af60c0817d02ea3af27d7c2650ed205524eac60312e9241606480bb042d168606580c9227603342c685330a2601940318faf243e41344ba89d5134226cc48284c903fa16827d8c06700ca018c71481751e4d3ebe03480671fb63ebc7d485ff1f613f6e9198fdb0c023f72919c6030c0e3fa2065c53f0195481e919882e917301a403380651e8e0d047d440cba276033406580c91196487c45b858d073a019c0328973070622e2717c2831c5d16862d090d9a1b241128c2c06900ce186282bd05709c54126285904909c544ee3758704a257218c419511980d2019c88bc5c50c2d4366409882ea133019c032839506a942361579091003a09da7d3c74b0fca44642004fa385d241c23cac1750f291cc6398825e9f37086c7bfc2f704bd3dbe84c88009edb17343084f41860a44aa79ec3b7089d3cbe0eb908c9e5b1bcc3934f2b85da03748604f13a0c609da787c2a506293c2e0f282f9222d3c1e0ed810b02a93c1602e81e30eb53c0e0f0810502da463a0c5c18b02c13b7617782649da304740b34ecf842a12ec2d74ec18af226ba75dc6db0dba1b5475d4ebf8f1621643204ebb98fa0e543934e83834e0de273eca25156204a46034e6b80ca058401280d49ccb220441d85e69b831bc439249ef8db21c024e4c66708c9270e216913b086126de2999064935f1bcc1ca8728935707ac921499b8c82421438e49778dae1c024b7c44908ed24562e285f09223199c04d890b8f161fe423549098ace151a483d0d910c923de33485bb0c8123961ef83f100612386298920891a7014405248cd8c5e188c47b48c38a6e1c1a456d18500e1021604289208e73020415d452f867e3dfa15fc8130a1506667a0833d1e5502167688085057e06644bb8739121214bc383899b11862442297c8d3012a009400c80910a5e14f409a8907115a13240948147253a3aec76085610a8a156c48548c39da2031406186ed0dd6243c1ce89150cf20e0c7a083411f4d1ce64bb8ed1018a030c04987391356238416185390e0e1bac1ce88e50706370239cc9771da2031c06280c30122230c2a181ad0a721c1c375899b073a163c39c88cd058626dc2b689ee919b024c0488f6b067a3dba461ced1119a230c161896f135725f44cdc09501264ae24b7c095012227244db8f010ab615744d28561098e1b0c94e87070a7a231a466c383133625bc04a80911db6156c2ae89c31356158426386c3253a1c1c29e88cc93373c042979019252925be1c08977252a1bac4b787070b4e1ca2461c977064e3b4406280c301260ddc3e0880b1b820e743758edb0e0e26bc297853d1336230c6e3c129253d37067cd83411e59278637385bb2019274604a808f096a11d24c7c6f10e4d25c636988dd864e22ae1c18e8a857f0afc0ccc19912b90afe4b888dd131e25c44bb80851da20afc06380c3012226bc2c388aa931f0afc4b8898f0e09271e2db86d12019263e37589af1362159c4e1498d8a7e1c1a4bbc0c5004e413413f4971810a3b4406380c50186009c04882bf0b0e1c1437686eb04fe0e744b8873912e60e0c94a81ad11c925ce79e83411f4525c64b889c50ad227424b8c5630ada277a4b7c025003239f409d813312d714dc38549678762423a482c1471e26060470848ab835a1ce678583411ed90afe15f870486db128487c42bf818e030c04a80910d861bac2c6855e810b066404a8091120a259c4b8897712de3c044b4896b010a15842ad40858e2625cc369887b101e22ac04a808f010a024428a84c912f607f427184e50082049446d8201024e071c0e08e891cfe0db415f83ad0f761ce24bbc97711b525ee923859c92ef06b44b88543120a25cc38980c7018602442c3896b21d2158c4118dc710f5259e0cc897b120a25dc46d890512ce1bac4bec5390e0d259e4be81ad0a86031c061808f012225ac2c7856d1d06026c766896692ef236c06380c3012a009400c8093012225bc7808edb0ab6157436186c70e0e14f493581350ca23b3a0ccc91b1da2240c0cc8f0111b225dc49a498b8426067a4bbc3270d9e1c4c062808f004e02440d6898b0e2e37043e38e6506f20b5c16c833d067e3c1478189771e0d262e26f8095011e199c332898d1e5e11dc1f989c692ef0aac13b419992063b7476888d90d9e25dc0cc899d0586196c1938e8b1b820e0c0d689ab1db6) (ReplayFast.packedGroup 6 0x19bc3118868a80b1bd413785c50c25437637a90dca807195432d8ba0a80319bc3118698a7ff0fb448a53fd8ad2146c7fe53fb845a09226aec70d0e2235729fcc53f20394fde289901ca79b1c449e653f58942026c233530781364c1a9f9c73f08554fc61e285f099c736743308bb8976f15a48304b839706338c3338bb6a7df08044bd4b838cbe19845c153ed902e20829f5c51309e94fa62668546a7cf14cc38553e589a626da9f1c6f527c3174436652118ada159c69846418b72190430f9210a00f401c38050e38d9e438a9efc5cb048a17ca971c6f525c5215e19e8857108a182a9eec4d300ae497e02984f6a10b19e4320908524bd40e681c8976a7b7190484293cea7b3199442e52bda57a21029c2d3850e014f5e1b28a24a7634ec42cd45dd8bba40329eac3cf20414f4e33183cf25094f460fe85b0a79f19e436f871ca79b132c94253cb879e47fa9e4caf906c62f2a797c0e91e5d4f1e040842ea78b026c0e753c3825228ba846c0f721194f0642787e6a72f4e5c42053bf8ad21c729dec6570cb62d8a9ddc52118654ee637a835aa50b1b4c94253b7897216ba9dac4b50d414ece3758724a763127c35053af809e02929d6c2130b594bbe94686150d4a4bbc83b53ab834e15629d4c6f50c214e9e28b85211a514e8e32b93a28c8316ec33c8640a74b196c32c8b5899af12fc3504ba9975219943318b8297532ea43338cd6a747196c32c8b80a7431c5c04d877d039d0b8680182e0a407026c901539f809e02829cec61f13dd4e6e24885aaa733401c4bb5397901e13a29cac8e50be14e4e2488450a3c7478c27453918ad225ea9c7c3bd092e11429c6c427009610ba696c5171a594e2e38785b90cae4e2611785e89d7f1c3c2dc86571d7d4e1e236849109e213542698456a70b220440f8feca36b030422b48f791ee46d49b353838a6a13c29c0c6e10ada40b29bfd2250b354df6517836517a94dee22b849108f14de62ce9037a06e1c029bbc6cf0da2310a8c4d1890b594dd61f3906509ee14d4099537386ce28ba8d8c65723614dc61e28456a6df0a14305536d901e210230dc6f10c354dae1e283b70be14da611c822b0be54d9e31189eea6cb0fa448a5363878e17c29b0c66f0c4621c20dfc1ef037d4d7e1e38914a6bb18a434d535b8b6e187432e8f5c9dc7080477153598dbe19bc38e4d1b9a3619bc689535785ea1e5268ac66b0cf234529aac66b0cf231229a9c36317914d46075911ca5f34be40d1534f95da0d8c5df534d8cd23462323c86310ae191a9a5c9770e021b6c6105349901e22244bb5347827e142a9a2d17b033d4d0e25a83e908554d0625985aea67f1b3c3698c0ea67b19bc92f50a580ba429299dc6031ff94c8628d9320a3db1c3c8f653398a261c2299bc70d10ba22044bb53358d622172999c6551b154cc61b18a16a65f2204380532d833e108c0ce532b88321852994c3550ded293e28d8a4ea64f0e0c43a9325a1ce1c7a991cd9d0cba361a990c66f0ad23ff298fc6d70dba2f5298ec7130e1e2f9298dc5210a2a307a98ccc5115fa0d8c5e753178e1a1c3c62953158a42148c5165313a62630fc32a8c40a627197432b8c4ea62307dc0b3407581ca01d2914c61d24513e9e0728fa68f2b0a443ca4f0f85d63c3a795c0871e55453e075914ea4c3017c930526f892a49ba2b9c4810ae5468e07291a2a33b078c8ce438f85e20e3a8c8c48d232143ae17a90ea8f970ba43e5473b81ca1cea44fc0e3113d3a3e36d8e8ea11b0bf48465265891a499292ec2ff24b94a76264929ca31f07848c751b38cbe46ca162c2f1058922660748898912f039c44b530f89122252449c485112515d60f28574911f0bcc447448780c2121a97ec2ad25f910ee23e843aa5b307cc96c40db83e6036a0c5c1e903153d060fa8f4091ef195447b523981ee48e2928c61d24a1222e02e888a921b199c48641b983e606e2805c3012015114e229845109a60edc27b530d832640aa985c6070e614c26250859aa60f1e2c3fc84669e5b0e5479653058c420904332922ca6070bf413e406f80de00040069194a21f08a413d4e0b9c1609824bac6c90c2d1d861a08974816305bc30c4037868205d41488105006e443c0a680b1014e098c3b0806ca21f00dc148876b204e421c3a582630152443a980c78121f94bfe365835aa5fb01248765077855641da97dc3ab08094be60b2917103494bde07980a28e63382c39852f584360a1412e4edd843e3b72979c053027532d6314862319693d8e31486231af936167b18d850cbe197466b4d859ec636143318ce29ec7195432c865719b13a3e28b84c90a193a067408e8f1ec54bc637286db0dc2366a977c6f525db171430852eb8b3212a2974c0b5016609743b4815281db086c17a825c808b03b402252e789a61562972c1f302794b8e36683b925c317440184ffd8dae3ff438e443b875a116c21d50418462410296fc2f5067a416296ec18101c201b296dc0430bca0f5a96cc4990aa6162a96bc5d3088f111c32552d5951e2a641208ab0a5a71854308835302cd4b46114827ea45316dc928866f2451405e34b901680a3014404f4e079c0e05d476252cf8a32147428f8d06a59b198c2f34f7f8c0e3dfa965c4cb09c50a0e10d8282a48f491c2d152c98b4a150c2c340db8aa641a204ec1c701b60272740c1c70382)))) (q (q (ReplayFast.packedGroup 6 0x202493555198a7e4172a8bc3ed24254a561e39229893e10aa8a7c6df245132be176914e871f07741c747cb86821f2a377c70d195d062e088818a8a7b1bbc29e414180ba05024f0c70f13c1422e17c908a93431b444d0509d80ba42728cac05d252903b619e80ec9e1f0bac3ad87ad1e1d42d630390b51efd3e9e0b78fa7204e21f40088003232938fe0448e3eaa2b012482d53d98da24f62912c59b244a41428bec6d122f9544ea838728aa23518c4c7550f8be24f7c472550d8afe16baa85c2152a0d542629884f2a95b188ca56550787320e5c06a53ad8a624eb2a82c5790b5d504619983310dea44642e2947111ca5044693489d913a25daa81ca1d06ce2bc2a80c56710cd53fe047809508ed53f604880950ab93e3e0ac835a9f0b1b0c362812287ef0fdca1e4f678b920f942f84ee59d4a15720d7cf671dca3e3c7cc8f851f2a077c0d754fb8d921b041ac54a18dae5282a7cc5610b5953ce37a86169f333e3ca798f98a9ef134c26b906893bb48444ee8d4ca5e3172c2f94d3fa5e234faa7ac56921f1536e7458d409983149c66042dd85860b727dbc71317d532be3888713195d3e261f284d509ed3a9604a94da9d433a847db8ea505b23e22750d4f505aa0b6c75054f59d260b5c7c254f38e363e52a78c4950b1953be17d82d0a9db16342ad54eba6d61142a74c2fb0c99539e17d82cca9cb0b0c1bb54e383de0582a5fc5c70be652fca70c0570be1537e11582d29c1f0d845e94e079c0e05f40b68e0ea9bb07bc08c815ea35300ac8d454db876e00c23e8c7d30fa1536618182cea9af530c5b554d58786113aa69c22922df0d6c8b78356a9a31b1c2fb4737817a1cdaa50d2f1294150ce18282788eef50cc2ae41af820e06bc3bb838ea98353045de54cf8a0a38faa66c16106a9532ea20855ca9931bd469386cc996332c42b48caaa52719e494954c786b6531608e86cca9872fa41618c50a98336841618cbea97f171c32890f10be5349e1988d26a97b07dc0d14d27866600c24eec5691a4d273e3908d26937f27744e78563137d52ee3658356a97328842b68a1e80df01840375253a4a60aa415282931c45045608a81170d9952de625862518a9525636b9494a96b0ccc1ab54b383da1632a58cbd506c62c0aa57c4db0ab152b632f90e29a7f1b6469f4a69a95a145c2928a689717147c52d4a0f9a422a2c28c8d42941b283428b8525141d28365c5851f141952b6678851f14b152ae265944e942b2e545ce8519142952a636b86db1a89327e36b86dd193d529e30f86291891529636184f0a9471b0c83254a18dbe34f2a4fc6f50c255276386870f1a3d526e29d8756a89f513c3d85499810214ec21854978dc2437c38e54958dc21b8c63f497d8dda25f2870c6e10ada1334870871c8e6f03042c7453d8a7a1c1a197c32f0e6d524e450871ea92315f4395513d896644f2a47c4cb099a33d29c5c61d0cd24e2a694c4bb095a035253aca750a3e34a2a45c51b291552369eb8bcaa917149c53254898a3633b2a43c12509e552163f9843c88cb0f1c232540f8e1e503a970c5cf25c1451e1f39146a907174413486169a67145c6994a038a4a280aa40c3e109ed437e86f850aa8ff1af42a4546d8cd651b29b9d373160551f61b28a1ea23b03a488e547b86c62bfaa3cc365145551de28d8521171551d615f887ea8e70f1c27c53a3899a4e8aa38c6f504de173c2068616a8df19ac315938a9773199432b8bb8a8db18a49c554639b821a8c8ba86a0a7171994368885d0f624e2c43588530d360b54a3150c981d61a4c17690c89673187c3168b38a8d7051c7a94a638a4a145c53153a38dd2051c2b193a2a8d313349d1d3a30a91519e37084cd0ada4384828416b82d6142a913d22720a14a9e335862b0e3a42e495354658942491a903d2070b3934962b385691a49518e2dc8642a7db09044fd52978f1616e494b53a3a7da142a890c4ab2241137601784dc97534e8c5d45461877e1042a2fc6d127155176060858ca8b7034c95b5459823a058a439c8730b35436686c859aa8af0344262506b886641aaa2ac16b0b394ec641893b0a8a715044e1545186161a6aa27c81d0a914ec62b493b0a89b15a49ac4873906a21caa25c3f10be95126337869aa88f0fa4238544590ba228438e54438e1a1c3c6d0544189321142927d401249e4d9aa0ac49f0ac2166a662c4b10d411cbe39787d707ad2e462e285f4901b1fe44064b7d96fa199c32c8b9096fb331432d8b7ca74b4e94a0a8b66a003132c800543f8d6a4a126aec70f1ab94a1e265928699a3334432c865b16fd33466688667173d50f612385f8a877198487154398b9609142fb54378db23132a1ac495088211c2a19c4990b19326636b86dd0db23262a18cbc906ca288aa17c5bb0cd2190aa16c7110e1e30a2a15c6dd0db62f12a14c66116cd509ea138c2f0ac63082a13c5690ace304aa10d421145550961c083a6a847289c1b28bcca8430d945e8541fa83e288c28f8c14a83f149c28d8a1ea83b0d8c5e8541b83fa506618483a6a82f18bc3138c48a82b199c5fc54138182161a9bdd37b08ed504612385f4a81f1ec440e9000a81b0edc22851858cd646125c1cb832817196432d8655170942c602e90b099c7338c32d86551775339667286590cb62e1a672cbb90cce3392a04c5690a364dfc8c254078dae) (ReplayFast.packedGroup 6 0x1932aa1c113022e1562aa0c61d0cde1b7c4344d17867a5502541cd3d1506146468b554185ea098a85dc26321764beaa5dc6c3297554fe301913eaa7b0c1413b530b891a4c2aa9dc5130dfe1c2c5905539aa720a9414f82931ef954e6a9c8285052e3e72a9ccf8d05163e0aa9bc26f056554ce0178559089d54be369885ca5870abc9614ed59cba3b540e18ee0a16b39547268e57091a086c1d590b496932d04a978b4516a218745a54b438482310a5a0d53316922d0c3118b40aa6b2f2c1208b549693187c3148b48aa67189c316862f1afd54c602493faaa5f54bc6c586251b0154be310862b1b2d547601c951caa5b0a9c8865529807243f2a91c02b026554862e394e9226d547e09e855c846f08dc821430fa2020c3aa8ec29900d9538e1d884850805503629881a4a7371244a065349864e0de2994c1f3036d4b6e0fb81649c0305ec0fe8ebd1c014b0e1a683a6a0ff0bb483f8caea52f07543c1814c85cf0b9c18a4f17867a3c5a734c33d1cd14a565118a1f0ad228ba746ce8d0036020a944c231060209da8c1c11929c5457e24b83bd082145663008f9b0f2e2144319513fa35e100c89cc00d002641c2899c48f0906166a88cc48f0d0d442e224855ca17315e42ac50a78222058a84cc1f502c9417e2bb939b0aad412e1ab835b05720e4418e917a9fbb158c2ce4fbb80ae44fc1274fa988fa129a7d0c057049d3e7e25f91c09eaf132428b934909c93d46314865d1e771b4494086b30d624e22793c6c70ab215741e294409e4b12642274a15941a2852076c33d01da457c1b549bba29e0cf44dd4ec784de0d52703c70d25212c7e2e6861293e708244dfc393074d26ee99e90b924a126b602b8ea492e720c4450859b0d1e1c724b0d04b0a912566368929692a31c4c10092469283197c58f493783ce024407e90a6926703ac89c492d8fd20052493c05b22152476156822904ed245e22d92da920b0d048c148ff891645ca3b3c0f900c607e43b348d581260c0406a48cb890a0ec4200423985a20b3411c864a81b7046406d48c983b6053a45fc1e322b111be079849108de028400f844e9173171c326470787460672302c06700c60ae201bc605124e22e448b8707006e01a403280630a6a40640d0895906c623aca90842d09da54b2302c8b9122e24b401b8605126e1454034806700c6005c011913b12b20d8c47582b705725484184895111fe093c330911912824d9c3118881110e20243a0926b252a1a7a45cd099006d1c1e01b87072132245a383c03711620d9489d8958819b038c03840cb8e9643f201bc92d019600dc28980cd019216343028937117e019c032806312c215a445c87072a3e245c1b2836312e622c4475951d033922fe49680cb006e0334064858d0c0a24dc4b08569117204944b09223124e144c383951f2a46245a45cc06700ca54a2383c56900d2019c44e861712824d8431388b88197032c38381691209032e3838169006e24dc01080170272032c29989f28e0f1c1c065c0cb12b11c1e3838037126e14fc4f94707919224da01bc0cd01921634302893700ca018c46a81a1006e1c1c45f88c9919254bc06548bf8a3a381a383c707137500de0328063034200dc45f85271c0d00de0328063034201a4033851b1c0e232ca978fdd1fae3eac7a88ec7267600da483c65f120d23560108017027624b44df89ad019a03242c680cb126e256428d88d51266032401090691ef206b448e49bf89a60334064858d137d3a0e1938e829e470414268850a9c6b10cc3254e298d8615626f0c1ad21d1275629a92088c0b24dc361892d0c0a15842b18933137f4b0c2ac4605937e1bcc48b9329126e01a403380650c0a27547d48f9f1e45275649b9329137e18143798917125a146c4ea806700ca132428189272a463c924ead329126e24b428d89bf0de2250437989171bc2222441a887f10262204404806500c641144588e2913aa249a714c92d0daa4ca449b851b137e1bc44a086f3122e378443f8813208a22c4285860500ce14d47d58723067e3e826f0d36706c622e64a8952111d5181637989170de22504496851b0d9e1b5403288b90c0e180c380887f0c0a0d047ab46058de2250430286070de6245c36a87231c52140c1a283431bc21cf2714c7230de2250430386f3122e019c032819891731bcc48b806900ca22e43918341067a3cea4dfc937125a0334064858d12c215a44df8e29251222c2714c16900ce01a47d480631c6a01947a3802306820a4448b913306aa410c7dd49bf926e24b44b08569019a03242c693290a36019c032806320be3eac71489bf1e4d54a61c0952906aa245a4dfc92d0a06146c37c89bf02ea22c24dfc92d12c215a429a89bf124d417e36a80652676250437a891720be132428189271ea2548e29a9522a677181c99d505faa52417c1a090dea65324dc4ac892d01961bac2b489609f3f1c8c19f8f9e937f01a403189bf1142229c404883509c64a542cd49bf8daa01a4033806520a20e0430a9328920b24144d949ad926e26fc2b48567135954be4658569117d54b606680bb00d2018c83284c5085d27ce4f98569137554ae3df8376aa53019c032833f067a3c9aa93c22f2599549619f833d1e51548e1b288b0aa43019c031831f0571545e29a9516aa3f019c03286c90d820d6aa8ec3a305711d0e3a18700aa37)) (q (ReplayFast.packedGroup 6 0x3d862828b2a9dab00bc2084ed383aa14040a94ebd88fe4baa740c105213939ee2be87249c5f116c70d863f1c471ffc3f6843c9c3b015409d4e1b88b63ea2701c2f7052a4282700d027165b1d2c03949e99a7a18b459649d9891e226a4e9c2f3248927463768b1e9363004420049a5a606260e9449544928b25147c182a91c35251614e829f1c55248e10585ac92274f0c55d48f59c5e244c7be88f51c5e244c7be8e1c922738bc14d82a10512388a47ac28f1c3523cea7486a291e306b487048e38da221723d3cebd1c02380a232c659281d04d609a88e308ca00640138249251a2512232c13511c656a4313846511ce176447a87a71d0223cc21c86590b761b3c76988f0921f171437895b50c21238e8fb8464919b084c1d34135826a56a449f862d11dd04d623281350032009c18f824f0e711196ad489550c5224fc3d395931246116447187a70e2256a4ac98f5f12461b3c3c587f90f421ec442988cd0872188c31780c50172260c04289a506120c8c48782c305ba40248f6823d0d1e16d423285f4921f244c48749a5ab52188c3178135134a0b0c473890f01023d624d2c7a70872025404990090d223ed24c1c98311e2244ea028084919b564c48987a7119a26947af95a9122a0f1c37f93cc933f0fa42fc4923ab82248a489d5a913d6188c4f448cdab7a04d406380b91226233429a83ed23b6571426248cdab52006401382491cf62332489d5bd2b261e9c471c91311c51e9e01280190f4e267c09d49299ec224a24cfcf01126924361f685f88f4f1e9c49a95a903fa3c044cf95b7133a24e448686cf012a02444948ed5129a24c4491870f0992274494285610ad20f3c2af8965127e1b0c4d849d18d9e25ea4d8d59303fa5634394856112f62616389870f130926764ce85170a4226c24cec9970a3626724cfcf012b52025404780910aba131c2ad856113a211d4a7f84b307d2267cae5905713b218a44e955cb9fee18a49d355b7842604d28adc4a10b4526262c389ae8f4f1e9c4c44f618a2e24c24c4c9892b5224fc316861f11de251400c8027063e093ca9b80849d1309bc04095bf056d39fe264851709c92626ad48f610f4f248446c8e892b2626244a64135a2b656dcac987a7124224d44a6813511b23a244c4c2c312051e9e2a1898922b656dcac98e7f2b821e9a73dc3ed1721262601280190265244e48989891cf6264aae4c4cb02521392adbce7f2b523d864aa8629127d267ead489a70c52267a76ad5a901263b5273fd15b2b52024c73f813511b23a2448189210586253476ad5932a8a24fc30f89449ceb06b473a4ed3858647b273fced31cfe456cad480250032024c099893f0f4e187caa289449da739fc8ad80250032564c09987a69cf7025404780930122026c74f8e7b087206b44c247a7926a2364491894d08721e9a73fce7f127e3a0625a95b69cff56a431691eb11dd23e67408ed491eb23e4ac988f48f4f025404780910f4e3b4c7b081c71cfd571e29687569da7025404780910f4e3b4aae2c3ed242e47a2adec3f329fd456e8ad95bd2b8356a44aa86290c4624fc9b28944ab7b456cade95a9012a023c01280192b82255449a89230c5224fcac9894d0872240c09988d92b86026c9508e58ab8714b48f955c1921a56f48ad95a903fa57024bfc7110e2625faae0c6cf127222d44aa89351246149c3889464a2b7030c05c915b042d56fe00c8027049d456e1d29122921b456c4868b58ab7b030c04880950aba1b2c361802502c202141d08358826b3c040128019026956ee2b089aeab73158c87c55b7812a023c1f48472ab6b245420986a0a9db031c0618095012253b282bc095011e11d4a7f849f078e415a75fc6d11d7d56ce18f9122a5571b1436486109eb309bc15c4ed9813611aa743d2ab1d9507167438f59038a3b627bec295054e0a847be4967890a259a0d5c4cd0a9106a60d481ab211d56c61f494feab5f00640138249251956b606280b9064556ae21185f8ab53568c04249758d8a25d2ad3c63710a21e5aad2ce4b0bca3952ad1d21f12b9568685e84028c2f09bc30b959f8d920d5a4c4c91313d60b0c4c4559d8de23db2acdc3f3256a479aaccc70f0cb221729f0c6f127c1565e01684d92b2b15749948556ab27024c04a9160ab230d8c5e3535d8cba4d72ac7c59703b2081aac4d589181d44068808caeab1b0e54042558ba94e30f43118c40ab130f3c5fe5587978656161b18af0ab07154c80f428784360a1c130558195ee30c41208b60aaff44d4039557d8b6e3d72abdcd010a4e295a53bc5210a4a29daabcc5210a4a29e2abbc31904d60ae2abac52514c955ce26186a8aae3130410885b2aadf1f3c1c6507f81d641fa1afc6f506bd55b6161837ca5231b8c38683832521413e350904f0d4555ae98186a2aad307e42c343c38786153c22b5567822a00c2ab2c35706b607d4a638160aac70e541ab556189a613ccaafc55d25ca155a8ffd1ff265d557602680a4aab71c4c871555981ea085aaabc3f309e1555624c9198aaa71bc430952e39a4e4b8a717d5531c5e3882aa9d553051a0a1c7c655539f060a647ce555196ca2f8c1618c46861f547414c830ea09f4ecc8ba904eaa9f1b6c2b1903aa1bf1b8486f9050a41b013c906554d80aa13c2aa5c383064e0dda952c4cd254955263358642aa8f1b4c50e55458b9a) (q (ReplayFast.packedGroup 6 0x58ce17282fd05fe3934729821f068a3c1e13287691e0d4d463499350ac6307540eb962f9c8a0d3472954c582365312b15c4151cb954a607f8e5b2c5603ec72480f71bf605bc0ea808b00b6035ca948745106e58b61798e62ac5711f423f96299cb2457c72b562782d205bcb12c15f1c89574e7ff95d32c47120c72d55d385da16447ff8e5b0d2612a4ae98680ac4315742c74a0981ee394450482a51cc1282607a8e4901f2396c07b8e5100fa01fc20e8e611cba1a5c0b986a91411587e31d82ceac3b0044009814f0ed2097ab0dc7e50fce409c843814f001e097ab0cc1351cc1585e3018e60ac2b018c07b80d4ac270224acf561181ae02ec886952921fa0a4472580331c9a08a4752560f80d603ec0ce8349034a05a406b843b082a395c1d891351cc110ee07f8e5b01f6392406b80c1017a395422e90fb0e8a1d3c3ea8805087612942a185910b2e161c72f560d83ae0bac41b51358552100c89a910cab3f06dc72342f181160bc4860434986a20d248af8e590912398a1a4c0652c0e567c0d295cd1cb6398c244848f1cb2397c04a8349233e09d4726559fab3e582eae68e5aab3f10641a8434984a64ba472b915f08261bd49958e550c260d24acf5609891e398ab02d5cd24950d469748e5686930cd41a6834906a23934b0281a52c0f573472d8e63091a458ab02c06502d202ac05a847b032237ec01d829121fa1d14849913104c6393c2fd89ab28c2492c23f8e56a47b0aa473043b9877248f2b01c0672a3a01b47258033045200ec01883b91ca9580691d8e62abe7107421295f31cad57fe0e881d503a63914723819502320582afece5d032a43caafdc34d1c9957e601c91a6a47308a41188e61046a105c2fa95a515ca106c350923895cb393c7258e5105aa2b92afac2350462393c11e80f71ca20b5420b8e610bea5694572c29b15c94bd611482ad04f126c614b89b11c9a05e4afa92f52bef0bb473155f58fca1fa4813874f1e0e3b4c0a881531c8e392400180a703c2078c048806d1ca6397c6fd83050ece57ce73086311cb54bd60bc92f51bf6038ca8e87450ec605440a980110166100297ac17925ea11fc0758401001a429472484271cc14bd672d917325d312347315173a2e6108472a49b182f20ba41a0821b25ea4ba43c98797204e1fa44d88150abe3039403855e7abce100a318c4271cba108c72a83ab0336398cac6868f1ca240ccaf88e4a884f18c421355f1853e57a2213c3fd0a26127c21346318096144c23f83fd1cc656342ff8e510dfe18c4203850109fa391472f81e903224b6c041816120ba0abc08e84f30c2a2a0a318d58d1ca21a3c2ff8631002203d43f287e7204e213c8c3828105260a7c84880831c9a392c0b48e4520ee140419a81508c63398c2ff923b0d1e1f9c42791870dfe0a04149829f0c62393472585d90eb157be1d18e52abdb03ac34b84a8abd70a8c17355e98bfe569491d95e7a78218caaf2c2a900e5578e1d888930fde42f491d43c389320f0aaf0c3b1075a395c20b8e54a563022c95855db9cc21a44aef8607091a109472e86ff0c6e21243ef90932bb5577e1478e60abbb0a2caee87a9195d5776303848d217a434caedc40300263dfaaebc0eb05ee0a34985539b88da4e6aaeac0e703b241c2ae8d5d11c9e1e343cb87d30d0218ec31f8e590aa640c2ae8c49b03f2018c92180f51c9207542a88e44a9b3029c300828f0f1a1e5c3e987490c7618fc72c95d1206146f672d91638836395a882c219043e536472747498d220a3c09a82e922c6120c2478e5b1cbe4414002821f1c9e0c0c3b387491bf544163488601051e0ba4882825ea0e31a44300828f05d20a0c045800b1c9e097c181879705a21f4c31d868085070ba48388283043e392c8de8e4e9c0718044568e02aba30a3c0e880b31266127cae8924b1c92074c0ec95d6aba3125c03486910c020a3c17492431c9e1e343cb90930fa61d14340863b271e11b472a919b083637ea499c6910c0202cc0e882e91cb6563472b8069092e0ef4aea95d91ca657449218e4f0f1a1e5c40287d312661a0422c863b08a157660f281dd2baf397c2a98e46abab0ef424b86912026115c22c863b094e458cae9c82b1005574672d958d1cae0ef403483090d4a1a4430080b303a204d417482532ba2391c0e981db03be39247228e5f0a9e457cae9816102ca006c19a94c904c617343cb8f27100a116449955d381ea064c10882b9203a39749048ff716a157462a98e5f03c6391408c91c8ab9f396c2fd82e9115a4284ae6c4831cc522b6000800b1159572e046847d21411f2e3e58e44ab8344346fd51259c8a493489255b79ca60e8472455b5ab1a3982ad4d00b1c9d5636ac682a5195d56362ff82ed0d2603ac23f87a90f4a1ebc85e87eb100a48ec20391910d0a24cc25483a9076215a431d84591cb2510472f54ff9ca20bb4349828101d639848ab940f8fce1d3491d800700e11d263a48070a7870a4c73040db9cbe036c72352eb8d0a15cc4138860a5a304d434786911cb6394417f8884a48b181c1d5848d081145e624180e505461a4c8bc910ca3db04f4279505781aa1c9424a86a6971319943318b88a0130c9c7454fb584fa4b4415d4ef394162a640948b5a88c7118c77984611cb5118e231845b1cb13dbe0728f6f1c353ea601782350be60fea7bec3ab2475) (ReplayFast.packedGroup 6 0x1e240248e4b2b4a2e4414f8af88f130abc17e827906a603fc033841b212205643bcc0310b9e1842384ce61003a08d411490911c9656942fa8195053e397438486ff16891d2614e8e4a8cff03ec8a0463788fe00e4af8874f100a1d3442787450fd61f7c0728e630d1e17fc91d84a9094e18cc8d190b70756198c72c846909321fd472f88530ad219fc34282f3236118c607281812b1d088e24180e90b32088c3c48805095217f63478e60844703a42cc82228bbf020cac6868f1ca203dc283804b265a4242283ce55075657a2281c2af2b6a3942213c5ff1cc100462128e5b0022087614f8e608023020c724817108fe03a419f8011043a1dac3dd836887b33964188c3b1080508760418e4903aa01840a68009016e081617c8e628023020c72480e908fe05c40ea8da71b52409c3c28153029a425410285070a06004408681cd0ef21df443187171cc217f42ef86952bcd064615783a681eb0cfc722408387b2066c04180f51cae064473082ad055e3944b238e54810703d472b81912be639740cd86311ca6020c7468e450a020cfc58440839cc20644af98e5d0dfe03d472b84271cb6108472a819b0c62394c09a8063066a020c72595a5043a39141a98709168a2e445a5826b8bfe398a10ec1e10a0258fc4d8876d1ca21fa417e88ff233e397a041c33501ea395c73095f31cba109c72d84211caa0eac0cd86311ca601240418e4503c258fc3b687e92c0106460cd8e61053e0a947258e51009249da07ac0f50322066c3188e61026a018c14f82a51c963944024927520ee183c1ac840d1a4d06461408e610322495414f8e4a81eb066c730813501ea18dc0f483d91caa087472882af05fa4344af98885092e397423984632a750876730819b0c6e398c1ec86311ca60c24348826b043a1d22135ce611cc61a4417583091caa11ec24d8493092e397c72d86a51cb211cc23181e5011a26449a8421d83360ab472586311ca60bac0f48e61026a03d403180d511aa09ac727919305aa087472383110f360b123a4c63703363984af98e8d1cba0d4c20d86ff0e12396c3528e630d1e2d4231bc19b0c62394c7308e450c6e397caf9849b1cba1d2419f88488e93066c03180f503da398409a80d51cc6434472882e50c62394c3db87a90f661f240f681e1067e0e3465787191cb616a42c64637833618c47298e4503c2398c17c871b0c6e2cc43d9833f0f920e3231bce450fa217ec0cd86311ca6398c38d856103c257cc72e84ff0c6e274c414874893a7066c93e8e4f1cc6123c3188e530e3639844158f0b0926125c72d8e590d1e274a785c82b0f9e066c93e8e4f0116398c24786311ca61c6c17c81e100ba398409a80f52472434413d8e51066a1a4478586830586432431c4b31833618c47298e61055e394419f96411cba21260bc909a8fa3066c3188e531c8a07847308e6305f21c6c2478849055e394419f8691071a1f4434248499cc6123c0cd86311ca61c6c17c85611c8a078473095f31cba13fc31b88490926396c34792ea9093123c0cd86311ca61c6c17c8e61026a03d48688e510d221a1443088270e9315cc31c4637833618c4067923904f2183c3968b308c6b107472b419b83360f662118e5d1cc2108420b8e5b084e395a0cdce611c9a398c30082f703360a041ec95f31cba40741588e510dfe18dc42490930fd6345c12f96391ca6441431d874887b339547308e4d0c02066c140868f0d22396c72882b11c963e6c3cb87e90836395c1d5960085131bfc31a419b9c9a398407a8e6307b239440cd90332122392c02582892b4a456434790b50c73106c72d419b9cc2180417b81690336064472e8e4505260d0431c826287b3398430082f7051e1a44af98e5d07b2064472286ff0682569c13143d987b2395c7308691051e495420b901d9c9656948ac46398f261ee484d43d99cc20a3caf98e5d05d2109c3018e5b084239541ec81911c8a14041a090ba87b3398414795f31cba109c72d84211caa0eac30182e901ea424492a80331c96569410d83d88c633984b2280f50c6242440cd8e5d0106391418281eb00c604d431c86ff01aa395c23d8501084e396c8cf842122e6397c3f281e3204e58fc19a891d04fa56945c8901d1a7118c618281eb01ea018c14082af1ca2398409a863901aa395c09a80631cc618c42ff86911cb6467c21284911cbe397472c86ff09fa232c9e08636ac8b01240258e552c8a0a041578e511cc218e472b96478756398c34895e8ac8b3984182801d04ee0d34722833504f217ec03180f503d6006406a847b0096395431c8e570c620eac72d8403233e1f942128e5f204e39740f1963e8c73018c07a81eb026a0c1406a84931cb6398c347849b1cbe11ec1d18e51054a03acb1e86ff0b2612a4400884d0c72461c2fd92f5082e5692b21c4191cb559060f082eb083a37ec071879502ea0a8c72690ad0f9e1eb41c683152016393c04590af0cea398ab1fc50102f2054ab1ec41d1cb958ee3008e62ac73039c724828b01d6396c05480d700c61e341318e4f067a394c4d584931cc6576c72b46818602393c04582fd1ca2398c02e82e501a6033c07584830d261d743aa87d30ee61a04342863f0e321c6c72c8e5f0b1e150c2a98e47247e0dd40d9563783c201741a28faf21824334869800f04c93ebe004800b1f5d58d618295dd1c99))))) (q (q (q (ReplayFast.packedGroup 6 0x1e941118dfb043a004473082af1ca2020c72480e70bbf0c3c73142898d2e396c21284211cba5694144430f85da274a111ce61002208741118e5105564604725422381c654b2064c011019237ec11182ab1ca23984071830f0e8a54b2187c01104460aac19a876302ee26fa111c0c91bf60cd410e8e4b007201cc3a2876302a6394c06480111c9639847d18e5f1bf600e41378335043a03443ef876302ee392407089ab25ba39143a5834b06a61e14a3086311cae396c245879b1cc505de0f481e71c8a4254723415383d607d40f88e49169639120a4c0e305d60c3c16a95a88193004404182af137d004610e80bd019e00440648dfb123a056c848801d04f202f4848804b009239845c895a515f1032600881e91c920604064801103d23924070805b03ee397c0fa8e53043a0744036874b219e1e143dc81492512393cb0482f0829300440f48e4903ee397c10e81d1066a056c500836f040e15a44d793728193004406780c9018600e401d8e4b1caa08a413c82770dea0d2c0ae83b8802308747228e63002205240bb40118022395c84d82228023398448e8335010639247318e45043a074491c87791ca2039c176869102e200440a983150f5a1daa111ce61123a0cd40418e491cc639140e8848d04461de472880e705da004465742239cc6087405e801d0452424458a84250bbe396a0bbce45043a07446fd8b3113fa03847b08e5d044605dc85ad0270e964432856c1751bf5426e722808302e23922845c481124d27f672481eb1ca607b472f81e71c8e033c4fe8277066a398c84a876b0f9e422a4fece4903d6394c0f38e47043a08c47278375041227f27b0ce631bf605bc070821d03a223fc0a48f610002000c01c909d1c960bb41798e5124ae393a7b0c16f043a052407081d11ec201b400492789ec32cc402d821d03a203840a49109212e391c17c81f11ca5088e6fd8e5d1c0213fc72f8fa31cc100460088e5d0a02395c20d8e5b0446398a008c91d027e033c20e8e570a0a397c0fc8e5329f6004472593a925e92c56041819e923b087405e80cf04fa09dc944891d003a48e48488e57162a39147258083265a067c0088e531cc22e440fc95a51ec2397a58ace4f03ea07bc0fb81951ca6391c72f8e5d06ea13f458a421d819e407484d891d0439426e140901d2136391405e815b2122012410e509ba15a426c80e50ad8502033c13b82290439426e84d8273027e39843bc90a5854a394284dc0cf25ea087610e8e4aa03b39841548dfa9f4707dc0fc81ed1c8a26ac7244f0b83d206147244f05904e1f92700ce5d249a060c0f48e489663060472481e913b305d472248ff891a120cb218e568feb141420347c985021f240f581f103f239247238e5f0fea02240b78e8d1bf51f2614081d11ca60be447f8083055e39247308e5102e21a44073833f062a1ea43d290a30f9242541c68e470e362cc24c8c7450ec6463a47fcdfb02ea37ec72982f911fe39240f381ed1c8e397c24789d90072392c155899101c639424ecc1e7247e0a04700918e91ff26ac73047f583e207e47238e5f01123a346fd887d11fe1fd44ec4e8d891e0abc7308e5105da1a4407391571e0923fe0fc8e5f091e07c47238089247e07440678dfb01c221f4a6788ff1cad21f643e8e6082930cd405e80cf04ee4a2413e82291c9e392c04582f31b4e1fd40a48dfa9b4f0cfc7294cafa32a4294045800d1c9e10242fd927c935726ac7314b4ba18a391a598c1f31cbd26ae6fd80e11356391c0f9887d0552394c19f8e531cbe1c6c07081d12ade42b24d5ce5310fa26ac72b848d132127661148e4a9357042c729887d1bf626442418e5b1356392c01c82a1067e44224e9c691062926ae0e88dfb13560cd493d89b1882639524d5c1fd20ee0e9a4c8c10b0112074419f909c90fb034405e80cf019237ec05482f305f20bb47278e531ca208c44d581f503e207e47248e451c8e48fc72f816f24ae392c01c82a100da44243a2874d066a1d8c427827f10fa4b1c2fd84ff1cae397420a95a50c6610643478e5a91ff022471f875309fe00ec72e84151ca92126034813501aa490c18282ff1c9e3934728808b043e58ec07194d91f4515ae17b829508f6126c24984970d0a397c72d8e5901ca572c2b584a8905317fcabf84068feb07ac0fc8e4913b2397a0a4c269060a009c00e80832122052472b841d081e4d120a4c01d04d242441188e4f1cc60bcc045827304520c142e8802b0bf60ff42468149080e1fd472281f525a51fd60b480831c9204fc0ea919501d245fc72d414980561f4472281490a0a07e472f41499c9639142828e5f0432009c01180d5092a126472d8e59029237ec10e85df1cc105261d88061007242dc39d87e102921cca3e8c1f502cd1eee09a82051ca658b472780b501520b9407f90d1110a124472b8e631cb217fc1d887091bf61eec9449077050257e472547bb869a39140ba91348e1308c415792890e121de23cdc5ff05f248ec8cb800d0762395439a8e592bb216223c4c4991cbd1de672280831c9258c407b82af05fa398409a833500ce09e42fd86f50f1242440b4819f265a109420e8e551cb6395c1d5847f08061f94813814d02061de23c4ce610092012c5c8804b009256947258e45010639241578171053e01dc5024709855e108407f82fd1cc204d41a9870904f2) (ReplayFast.packedGroup 6 0x1e6e0c38e5c8307120c24f8e5908c6060c31f83ad1c4515ae30082f7052a097c3cb88050fa615aa3cac2f70a0a181c783478380ba017cafd8e448c6b120c24684891cb6395c72c8095110918c63a587b902de0da2295c1e100ba054c0b7852b0ae61d148678763029a0024294457382a643f2295c1e100ba054c0008003029a428c294ce6309060be486040cd851a0332252ce57084e395c1d5847f080642f440085fd1131100672a8e57075611fc030809502a6004424c8e6308023924914806301ee5854868912d05fe39347278e530c0e075cad082f08803395c23f81530022020c07d8dfb21a2393430382f704450bbe3498e628513166473095cd2bd9060e0a9849f1cb2118c23e84a480eb060c03a425582a6393472b821b1efe1e5c40280831c9217f475e421d81c2060c87e419b8f2e424c3f487450806001c0394177855e18520b9ce610c6e392a064c1e10f2902d68ca84008163004417282ed2c2a3942056d0871db9004605a8e5b02a6004472680ad0902397c0648dfb091602c2064c1771cae58f40088e4d016a396c05684811cbe07e472981f71c8a0d140f68e4903e648fc0a9859902e64a5a056c0b51cb6054c0088e4d03a236a4064819b1c9208746fd80ad04aa394c0fa81f103f2391491f8e5f0b2e05c41448e5d09fe1f8c0a782f70eda201440d882d1132129429585290ae6197ca9786d729250a2610e8dfb02ee18d212ac0b51cb6054c064821d1bf602b40cd8e4902ee395c0088e4d00be074417a80b70f0a095472281f71cbe165c103841d1e16397212ac0111c9a017c05a8e5b02a602b40e882f52182434c0bb8e57068a0994007841d213a07be0b98e5c815b02d472d815302ee395c0088e4d011202b472381ef03e207cc7228e531cbe58dc27f963c843b066c72480b51cb6054c0088e4d043a022400080091c8e07bc0f88e451ca605bc980918a843b02d472d81530192004472681d11cc20a5485082f51ca607d40f8884d1c8a391c88687450ec645720cdc0b51cb6054c0088e4d03a2066c0f481eb1bf639149ab8e5282a703940748288819317ec0bb8e57016a396c0a98dfb0106392420b841d1cc2395472e8599019205dc72b915f016a396c0088e4d00be07440678e5908c60eb425288010ffe1ff43ed87ed106e245c21e82ef1c9618ec8db8e4e82a708740088e4d05ea096c12a8e53109a42d40a9421d8bf60044726821d1cba380473082950f920004318421d82ee395c0088e4d03a210547308e55052a00ec49380c9811a03220bbc0b51cb60044726847f02ee39140fa81e91ca6392417a80e9043a37ecb0b873109170a54730422385221cc210ec0b51cb611fc0bb8e4503de391c04481d10022393402f81e91c9203a40fa8e5305ea430485e81f71cbe122c72e84fd24ca398a0bbc0b51cb611fc0088e4d00be07440bb8e5d043a392407482230a0a397c0fc81f31ca6391c91f82f5068a0224860909d217a05bc6fd848b884639848a68e54844702d472d821d1c9203a423f82231ca607c4723848b02e238fa245c0111c9a101617b8e62844702d472d821d1c9211fc07480111c9a0bd4b0b9636843b02d472d847f002239340cd81e703da07ac6fd8e471cbe394c0728505112105de05a8e5b08fe0044726850102ee39240cd81e703d637ec7238e5301ca22420bbc0b51cb60744074859902e61e0c0bb40b5802239347308293016905de0b980111c9a3b4c3cd821c816b05dc73080b51bf6004472682231c8a07d472988c91a2d088e20280b51bf6020c0bb82231ca239840088e4d027e0d040cf90331c96086c4648260880b02d42128dfa82ef1e5c3f48e61016a37ec0088e4d084a106c2108e5d1cae395430192fb09fa14040bb8e5e8447398405a8dfb010639240088e4d03a20a3c17480e7084a106c2108e5d1cae395430183ab227e088c24587971cbe1fa40fb84050a023912464c60322c521f618482b282ef07dc72240b59cc200447268295016a038472481e903ce07ac7228e471ca60d14598817721d6409c0028b2c909b07ac0fa8e4902de39123e4c0111c9a0a540588e5f221a1d14867876324c2394c0fa81f11c8a391c27f923f119102d60088e4d016a07443e48e628c6338040088e4d00be074484b80891c8e07bc0f886308f930a5417b8e02816b00447268295016a398a058c0111c9a07440fb81f903da39140588e52816b02ac05a80111c9a074424788ff1cbe07dc0fc8631a24a394a111c0b500223934301848b04c6397c0fb81f91c8a08761a28e52816302c472440c9a2be3962008c0c90022392404181e913b237ea008c0c9002207f410e8dfb055e05c472281f5074d08760c080c9802207443188763019239441578e611bf608747d1805b0446394c72f90cf0f92392407089ab1c8a07bc72380891cc621f424790c08f9307a407a8176819303243d5c0e701c60a2672480831bf5087600881f51c8a1f2473140c98c621d8c0e8891d0f521eac867884d0f0a088c6fd80831c92081c10e80c91cad08760418e490f36394c10e8e5f0b2a165c72e84251cb508760fb81f31c8a48fc8c740c98022398415686310fd6032410e89d30bf60a2473187c91c8a07d40fb8e531cbe1c6c24782ed0d09274e06880cf1daa09fa48ec21d0bbe39823cdc1d103ea07c40fc8e45247e4b1472f46318e8a)) (q (ReplayFast.packedGroup 6 0x206c0108025014e02cc0e981dd1c92394c041925d060a398c6fd8e511c9a0a340d8930b1cad06c600880e790923982071c021004a00440738e4d01c6035406b82231cc60c4472c82c51c9203f433f8e51036224cc73041b1804a008400880e301aa0b14724924b1cc619fc72884830446035c0d88e5301ce393408c8e470112151414142c58622396473180250042004407180d501ae039c2a282c5091e120c31a860d0cf6397c72d8e510b9a18ecae995532242130c93742c58232391c0e985451cc6088c01280210022038c06a80d701ce393402f8089103600ac3ad882b058a4ac42b886868a8b398c07387851c990b1608c8e4703a6039c7268e630e321e140738e4d0232391c044881b004a008400880e301aa035c11181b1058a394a188ce6304460094010801101c6035406b80e71c9a0464723881b09120c4472b86070a8a39240e9913e8a8b035c1c7c083261637ea188c3110e32398c24482230022038c0d88e5301ce393408e811b103600b420885fb0de21b342e68e6125a21a1442f90d3220a097a188c38f1cae398c244843304460094010801101c6035406b81b11ca6039c72681191c8e047440d802d082217ec18896211cbd0e3e73180e71c9a181c11180250042004407180d501ae039c72681191c8e206c242913f03a6392404187311bf50c4604481df058b416419a839c8447009407180e71c9a0a3c73040e381ce39349e180e71c9a038c1118e4f08f6017c08c8e470112206c1888e570936125c72f8e591cc6077c2a291ad0c7e1d743a287f305890c460738e4d01c6088c7278e63043e11ec08c8e4710363dfc303879725621fa40ef838f1cbe0ec424c8e5881c706c472980e7023204740a98e5b092a12442af83111bf6038c0708e510aeb0e8c72443119c8e054c72d84911cb2125472f85450926398c30a80831c9239340a98e5b0926395c3038acf040612bc6a4422388f6039c72681191c8e206c18881df03a6397c724849b0106398c72b8dfb0c0e088a188c47b01ce393402f81191c8e022440d875b1056398c18884970922395c72d85750c764644730457580560b3a1c7c47b08050c4608c8e4701ce393401582cf1cb2398c23d80891036017c3ae87f32182433c85e863b058a151472f849b1cae181c18842c588f610fc1d883ad1cae395420b84151bf639843cd829522190a3e008828f052a3944b0a8dfa8363046472381dd01ce393440d81030042009401580111cc60b1406b815301aa396c24984950922395c72f8e590c0e1c6c2a2838f09fa39740d888610fe2446444985718c760b3c72741b182a6396c24a8e5f092239642a280ab0eea209c0d885710b22080c9868e48871f499c7828574858b398c16281191c8e022440d81dd01ce393402f860d0eb620ac84387551cbe0e3c3c2c6011cc10e3e38d80e71c9a206c01591190c760b3c7278edd066a0e3a3aac0e71c9a017c08c8e470112206c0ee860d218242f43ad9087005a459472b8607067a09968b582648c1b12342449628858b398c0738e4d00be04640108025002217ec16286f10dea05941c7860d08f6123c2418e5f1cb63ffc2c6460d8c7617ec7318e4703ba022440d875b016e20ac3c286870e36397caaa816903ba0084012801101aa16342c88211040e39221c7c1191c8e039c726881b00560b3c727833d071d0b162fd8e630232391c0ee838101ce393402f8089023a046c40d8103005a006c01586cd0b9a17141678e4f043e0dd430682c5059218fc72c867b016e4ac43ba8281036609342a18e4b1dde090472f872d0e3632e233dc02d00420094008847b090611448908e5a8c1b022440d81030f3a427c3ba87550366123424485431cae40c472c438f83ba017c04483751dba31743c990d30f9a430433d838e81cf04647238089023a046c40d80e7066a0d4c0ac834d0d9a394c0ee860d1cae0184448826f0b9a398c820848d1c9e0dd446583898eb61f3c1c448cba082393c00d8021004a004406b815301aa424472d84911bf6396491e863f163122463068e5701ce0d3472983530232391c08e8021004a004444880d702a6035472d8491092a39642af8e631cbe1cb42a2871b084e3562448c60d1cae046472380e7069a394c19a8e6300c20774044881b005612343ad87cf07120b34727482d891a0a042818dfb084e1cd2306c1191c8e039c1a68e5303ba046c08e83530d9a0cd4044881b005a18348af84111cc6396423d84930936396c72f855f0e5a054c2a2871b139a43d2073c11d023600ac13f80e71cae05de306860f0d99039e015827f1cc617ec13b81191c8e206c1fe889101ce37ec465817703be397c24c84951cb2396c41694fe9197123401581531cb6124424a8e591cbe39841d885450806578c3f08e4f0fda587c21f417781ce37ec731848d050217ec044873481cf398c246806107fa0a04044808302ee39247288e6103a6039c3ad88c98f5a0c3a448c02b1cc609dc0108025002203544488dfb0a0603e472d4891804a008400880d501ae00ac13f8e63091a09dc14085fb0232391c044881b0e6a0094010801101aa077c0e98e5f1c92492c92d94fe909b396c92580ff01f239247288dfb02de54b2416ce5704fe09dc83b85fb050205dc72595f91bf5206e01582051ca6398c17990431c9d1ffe0aa902911951f2639286c10c95) (q (ReplayFast.packedGroup 6 0x39640b889371c91039e6e090da801b046c72680f5060a038c72281e30196395c28280b71c8e048408f881b020600ac45f876d0fd2039c866808b011a00347278e59081217ec820827f0c920d3c36640e78196039c72b40f5823639340658e571ca603d40a787ab1ca20bf4073ce63084e039a0a7ce530196395c08180e31c8a03d445f876d0fd2428c08d8e4d03c6141405b8e47023e017440d802b219a0bc40068e4f08120c042fd827f1cc60d64379871b1381046e0a7811b1ca2032c72b8e630c0e088c0718e4503c6141440d810301ce3ebc86642238196395c0718e4502060bec17f8e4f1ca60d1411188be8237046c73141b382e21f8a08dc7ab01c639140f180cb1cae141440d86072bbe04668d79139081102de73180b71c9a038c72281db0196395c40d8607091a046c0d98e510f560a0c08c8dfb068a0e2c72941b38236034c0658e57016e393430380e31c8a076c081801105f60bfc7278e53043e58cc1ba83450f2a140444781191cbe39743c781530ee6396c96481b28237032c72b80b71c9a181c0718e4502360d04073411b81c6391405b8e4d068204660658e57091a038c72281db1036022402e875d0fd21d6c84380b71c9a181c13240e78196395c0718e4502060084012801101ae054c06a8e5b092a124472f919d1cb102de0658e5701c639140818021004a00ac00880e7016e035c0a987ab1cb6394417e90d1226e09fc2488e631cbe0cd472c8e610bfe467205bc11b01c6391405b8301060a393c729833f023102de731808901c639140ed881b00ba069c073811b016e409c0658e57020600ac008827f04f20cd4199882d219a22fc0918e5b0a02397c26d8e5d092a16942c3411b81960d4208cc0e31c8a02240ed881b00ba0e22073c1a70196038c7c292ab0c221b1c09140cb8196039c07a8e5281cf038c722805d023604641888e4d0a8a391c0ed881b0112398473180e704da183c2fd80cb066a0084012801125a20e722b8c4931cb50e761ce87190e4a1a1424d87d301aa035c3ae4545823e04840bb414f81c60d0472240e78196038c722814f01cd0e2e17f83031ca2393c3d5828d2561053e0a78dfb0236032c19a80e31c8a017401590e5251209dc7318e611ca2393c18286910f560a9c72981e124e21eb4173414f8196038c722814f1b4d0c460718e450682032a0a7c0e31c8a020c72481d50236046401080250022103c20d8a091cb6398406a815305fe0c147318e5120e2393208dc11b1bf6398c20d96228237038c722811b02ea053a08dc47b01960cd4012802b0022046c05f8e61054e0a5472890d11c99046e14082770235053e0a780ab2219053eb05847b020602cc0718e450e8a1d8c0a780cb0832397473084ff1cbe06c472882a70e9a1eb405585de8363038c7228021004a00440d84119805a046420841b1a2ea03fc72990d1068a393208dc48b1c990466065833501c6391401580d304fe039e1a08e4c8197038c722805d1036040c065847b0936125c2498e5f1cb2396c73181e3011a054c3ae90cd100a13fc72e84151caa39843478e1a8197038c07390270e9606c46fd811b1c9a032c7288311249a105408c8e5486231eaca968e608197004406582fd051318d4731411b836237ec07390270e961dac843881b019a046c72880ab019506c6073876d100a020c20d841d1c92396c72e82891ca25734065411b9036122c08d8070819b0a34066811b800a0972073c0e31c8a00441888e530236029c05981e303aa032c72f8e491ca2020c6fd81b11c9a0a341c5924b01ce398a1c5c0cb1ca2206c0168011082217ec1318e630f2e1a4c40287d309521a142c890d48237038c7228103029a046c856431181c6391440d8103005a07840a684110bf6046c6fd924d082a106472a8e5b1cc2573401d8153019607bc7288e4d0d2e0a9c49386a511fa09bc4bc41ef852a22b482c411b810610740f78e488197038c722805d1036040c01680cb05fa0bfc17d8e631c9a394c72781e10116046c86081531cb6106473086011dba421c20d876b1bf649348c542238ed23b72065c0e31c8a206c0818021004a004406a961501ae03ec6fd8e4902de07540a6909d204e000406541b181c6391401681e303aa076c72f8e491c8e468408f838a81eb038c07a411ba1a6454c76e4119a3363982071ce6301c6046c72882ff05f60bf47298e4f1c9a04643c781b10bf60cf476e41b182321e3c071811b1ca20bf472682ff1ca60bec72781b11cae0cf444741b181c6034c01684108233046472380e30236394417f8e5305f6393c1ba82fd1c9a087c0d880d31036040c016909f0ee60b240d9863b0c7e150c22b8e588237038c069811d023600b41118e4d0622395c1c5c17708210c4608181191c8e038c1118e4d060a394c1808e4f06ea06c43d5808910360c446fd805b091a02dc3ba81b30a861f341518309071641fc38c871b1cb60e9c80a8e5e8623038c1118e4d060a020ca0c4223abbe088a141d5dd2bb6396a111c223090623fc246860d1cb6397472b85fb0826106c72a8dfb1cc21a448cd874d109e461a111c05f0f5606c408c8e470112206c3ad87ad0446394c1418dfb0106392444b82c58d223982141c1b10232391c044881b01c6034c01682831cae181c96f4283882217ec85042238f5641c473041b181c6034c05f81191c8e) (ReplayFast.packedGroup 6 0x39140f0912481eb171c2fb40e78f9637ea054c34d21ee394a053c1350f5639440a98e5b002201ac06588851cae02ac0548e4513b2029c2828e5f226e019c1548e4d0c060d040cd8262814f276472281350f5639440a98e5b002201ac06588851cae02ac05380a901ce397c89b849500ce393414786032c3a586c20140e793b2391409a87ab1ca2054c72d801100d6032c4428e570156039c05b87f500ce180c72640e78fca1fa4813874f258e000caf240ad826a1eac72881531cb6004403580cb110a395c0708e4901560e8c72980e7015a3932073c2a90c06066c68b40cb9bf61eac72881531cb602ac003801105fa0bec7318e4d1c9e180414a878d0f2e1fa40658e572476066c1d581691caa058420f924c819737ec3d58e5105fa393414a8e630c020bec727878d21261d140a98e5b0196038c0b48073007626c2071c00700220582065ce450f56394417e8e4d052a398c30082fb1c9e1e3484987450f26409c17f8e5302ea463c0018072816f004406b81531cb604d43d58e511cc6221406a8e57092248ec1d88e58815b04d43d58e5102a6396c05480d70022019c17e90d1226e22142488e631cbe395c72c871b0bfe0ec491d87e71056446431d863f1c9e08c4167406f85fa09dc1a68e4502ea01bc72b82790bf600447318635232e03842ba406f85fa09dc1a68e45068e09e437a83350bf6019c0038011077e05dc7318e610ef218d409a92d11bf6221401881750552396c01981530ae644243a6874f1c8e213c4029187094e397422c84151caa118c24b8555089d00368e48e46800f032c72b92e91cc6003472f80ad01ce01bc05b8e470196395c0718e451036040c00d8021004a004407a8e512286396c08c8281000e39240ea8fa71bf6585407b8499212239640b4808d0fc5001e056800d1cbe03d4728806f01c639140038e4d01ce206c0658e570c0e58dcaf74119815a003472f80cb1cae001c726860701ce01bc0718e45103604640ea838f1c9103d60658e57000e3934303800d1cbe02b4073806f01c6391440d8021004a577c08c81d51c92020c8cf8dfb2bae396a056c06f000e39340658e5701c6391440d80f5015a398c30396371ca60bfc1818e511c9e577cb1a878d1cb61e5c3f49267248a39642c48e54815b034c03780071c9a003472f80cb1cae038c7228103014e054c3d58e5b1ca206c417d81551cc6393c3b58607015903d673180f5016e391c0068e5f0aa639642a1806f000e39340658e5701c6391440d86072c6e49b4729863f0606393a07ac0d300de003472f80e31c8a040c05381530f56396c72881b105f605547318e4f0eca1fb407a406f800e39340068e5f0196395c0718e450022140472e806f02a61eac0738e5b1ca2034c2d281b105f6161c7318e4f0c0e3b7493180f480df032c72b80e31c8a001c726881b00de075472480831bf6398c148930a80df038c72280071c9a0d04731806f000e39340658e5701c6391402e881b0c0e046c86090bd21a6099208dc0cb1cae001c7268607001a397c05b8e47005a00840128011011602344a18e4f1cb212642a9845701aa1cdc324861a80df001c726800d1cbe02dc72380cb1cae00b400880d300de022c0468e4f1cb2154c22b8e630b1e1924303861b128501be0378e51000e39340718e4500ba206c86090d31cc6032c72b881b0c0e577c131406f800e39340658e5701c6391402e881b05f6398c72786070116420c76e4007801a397c00383011c9e398c045881b05fa39443d580e31c8a01741828e5303c21d743f980f5106e1dfc3ad87cf01a6040c008806f1c9206cc0f085870b1e164438c8207028e0e3207ac0b71c8e032c72b85430aa6224c72c406f800e0c04727808b10360bf472887ab01c6391402e83051ca607843ae87f31cc6034c0068e5f016e391c0658e5700de140472e85a70236407c72c8543112501be0418dfb000e0bf472887ab01c639141828e5303c20c04727808b017e003472f881b02061f8c0b491032499001e731800700de003472f80e70196395c0718e45020600ac07a8dfb1f4e392408f85fb080e1f943f490270e9e048413b833502ea0542090c0e31c8a0a040ba910c823f03d46fd80cb1cae0084012802b04f20a04a7f927502e6496a003c06f001a397c07380b71c8e032c72b80e31c8a206c01585011cba001c0a28e6301ea37ec0b78e490b4e046c72c808d0e7620b42fd8278800f01bc0038dfb1cc603d60658e5701c600ac28182771cc21de4ac68e50800f032c72b80e31c8a01bc0068e5f01ce206c081802b01ea001c0ea81e12b6d046e24c958281eb003472f80b71c8e00b4008808d0002396487e84990aa6113c3a7858708b22014894400780ba42743ae8753066a1fa4003827f0bf621e2037c00d1cbe039c05b8e470196395c0718e4500ba206c01080250022396c8cf84951c9203540ea80f91bf605bc03785011cba16942c385531cb2023441b8745109a3982037c0cb1cae206c03740e78042009400880d702a6035424a8e5a801b032c72b80e31c8a00ac282811b1c9a03d4182800d066a09dc1408e6301ce1eac7289077055e392c7308dfb007205d441440e7816e391c2b080f5001a0cd4015811b1c9a0c1413f80e71c9e022c73185fb04ee038c72281e30196395c282805d1036040c01087e30eba20b43f48e5b090e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c0418e4b009208a401883a9076a0ef472a8e2f1cb1020e730805f0bfe395c3008e4d0bf6002c04180bf2bea09e2041ce610016017c2fd85ff1cae106c72d868f0906054c3008e4d24fa393c1798135010639240088417083a395472e85990952060c40184970f5a4344728829b05aa0c4a02fc0b11cb6017c72b848d1cc2002c2108e550756100c3f390870242393407c80630022576c72880f71c9e0a4c3c640f7a25a0bec07b4121840e250c02f8e57091a398400580b11cb6108472a83ab08061fa407c8061026a020c724801124fa393c17982552c621d743d581211ca10956005927d1c9e3984981910f1ca2392c14d82d515cd081e02f8e57091a398400580b11cb6108472a83ab080642f40308135010639240318007002218541038049045200c42e7861125a61bd47229077251241e40ea8e511c9e394c3d582f0840f017c30a8e57091a398400580b11cb6108472a83ab080642f407c80610106392403180111c962e4410387092512235472884b10f561a4414d88fd2c620bb486042079cc2002c0588e5b0842569407c813500222b94090d0d105fa03de2588322816302c472e805f1cae3984ac68e510d1e054c0418e490846395414184a5217a397c4008401015d02c607b894300be395c730868f02a6123403081350106392475e8801100a42f42018407076213f42808e591cbe391406d849901621d7207bc05f1cae3984ac68e5101ee1a3c0a9848d026a020c72480110c2a43440908e550846397475e8801217a100c20383b109fa1e2472c412180be395c30a8e61026a0044ac68e5101ee434434781530106392414184a5217a397c4008499015f386c72c405f80be103c02f8e610926396c34780831c92126c72f8597015e35ac20e85b0815f017c24986a080bf398402f90a500be398409a801101ee43449e18e4c80bf398409a801100be39340578e5101ee4342057c00b00be393491c80831c9202bc72f81211ca6075c20d8e5b0906398434883090016396c35288fd11f641fa090ce610d220c24005813501063924182876704ee396c35296310f06120c09040af9cc21a4418481350162002c0418e4900c6004424781d9015e394c18280d504ee03e43c18e5b0d4a048647e907e815f123c38d88970d0a1fac3d2405f9cc204d405880831c9202bc72f81d90242394c1038e510f561a4402f8896840f02bc72f80831c9207642478e61026a02c4031801101ee44b472792b102a618e2090c48f1cc204d40418e490022575472882ff2c2902be73081350162020c7248011015e02cc0eb81d31ca6391c96895d0815f398409a80b1024239443d58691015e017e02f8e61026a018c00387a90f4a434c8d6825f1f36396410c8e4b077a012401841219cc204d4031801101ee44b4b0a8e4f05fe394c19e878d0f1e1fb400380110f22391c83485430aa6396424495e11129002e09081531cb6106c0058e510022398409a8207062e5852103ce570502002c72882b11c960abc7268e610242054c72d8e630c023e6c3cb87e9015612441ec4121801639441578e4d080a398c73081350022002c72881212c2a11ec1578e4d00be0ac47258281010639243008f9b21a6081c86081d91cbe1254aff849b1cb6095472e42079cc23934300808d1286396424b86148243002c72882af1c9a0a0473080831c920b9417f82fb1cc6394c727860103ae4ac4241848d2379002e0058e5b0836398c72b800b1cb60a0473086910242108428341218016396c15695db1c99002e14080831c92002c726828f1c8a07540b881210542395a090ce610d2e1eac0418e4905de081c3c387ad05ce225c0908e4e85df020c72485992c790a867308295ab1a398a147c08101c5002e730869705020ba40058e45051e02bc3d788052c0e57b2057c7ab0629002e17487ab050239840418e4903aa002c72b847f2a7d002e14a82810016020c72481d51cc21eacae682e900be405a005c2e91cc20234057800b1cb20ef424b95ed1002434c8a9825e852b020c72480110b22165c72f8295011a022472c8e470932154c2c34295810639242cc8e5d03aa0ba402f8e610d2e1eac140841d062a395c88887a481b739240ec81d301b50a3e0418e49000e165c2cc95fd1cbd0a0e23f914484cb394434b87ab092e398c72c8265045208c47258e4f05363b7a132c4971cb2023424d8e5f1cc61eac003827f04f20a0413682651bf6020c7248e8d25863912136c1e303ca58ba132c05b011a0bb423d9351124e117401983b52049088e0d98e5f0902054c93a8e4b0072088c24b8e631cb23984150868f00e23dbc3a78e55100a12a42c9962a8367126c0d98223ac3206c20d9c49b1ca210440a983a9076a0ef472a8e5908fa06cc140927d1c9e398c3498e2e83670ed472a803b077a39641778f6e836300440a290d08337444c3d441738e8a1d8c84a800c82ab188c730414581f639240c092751c9600e407d8e4901fe396c06b8007028a4c0c7f782811c9e01b473195290e9e17f4722880511324c4472f41459cc203fc72d80fb1c9258c493a8e4b00b6035c00380110542443486781451c8a0d340a8ce53029f584c294414581ae49d472582a1221a03ec72483350c61048611890431ca5047e14682e90f56001c00890cf21a644340668169249a0cd40af411b893e0a343d595ce8233) (q (ReplayFast.packedGroup 6 0x1c008924b1c924314acf405f802639140f0800b1bf60cd402f90af1ca101a611483b880bf00140058dfb0026391419a80fb0a563922009c00501ae02ec05c800b1bf6001c008816702c20cd40b483490026395c02f8e5100d239341a683530696394c17582a32c061d2c3a687b90f5a0dbc18a80831c9608a41dc8e5502aa465a041c169001605246fd40698026395cb0b805f1ca20ba40058dfb051a004c72b80070022059c0b08349000a035c398405f8026395c003801102ce05841a48169066a001406b800b1bf6017c729834d1c9a0a4488687452126585c705405f8026395c003801102ce05841a4833500be3934b0b800501ae002c6fd82f501f639240eb81ef1cc1017e00280fb1c92075c0098e57001637ec07f8e5b000e00440b38161069205a406b805b028a17ec8cb960f1caa3964b0890cf029d004e003801102ce05841a48169000a035c0058dfb00b6004c05684151caa017c72d810121f610ec8678e5901b60544003801102c2004c0058dfb02ce0d240b48005082a02b402f81010876396473082a922be17ec72a80d721f61d148498335069a393489882871c9e495c725405f8832004e003801102c20014005801324960692009c00700220584002800b00be004c728405f8016127c003801102c20014184820f0201004e07d81a4800b002c6fd80070022020c02f8e570166396c07180050936397c73181d903c639247228013015a39742c991788027038c02f8e57000a126c72f81e31c8a001c00880ca800b038c0598e5b00be395c03480131c9a020c0058dfb0022001472281e11ca6490c7278e630d2602a4057889e8153017c72b800b1bf6004c72680e3000a39140f08e53002201a49218e4f01ce1d148498904800b02cc72d80b100be395c04180131c9a0ba40058dfb051a001c008816702c20cd40b480e70e8a424c12e8263000a17ec8af91551cb239540548e6281cf002c6fd80830026393414687ab2219038e058808300263934174800b1bf60a343d5805b01c6430473180e70bf622b2073c0131c9a1e144a140e3801637ec04180131c9a0a340598e5b219e032472a805f1cae105408f40c9807657c2059ce6300be395c04180131c9a002c6fd828d0f56106408f8e610f520c3a058c05f1cae01a404180131c9a0ba40058dfb051a1eac008847b0162032408c924d1ca6490c72780b31cb6398c2098e55007601b43a28e61212618043c640c980be395cb2180b3801637ec059805f1cae020c0098e4d08fa396408d915e8163001c00880c880bf001c00880b10166017c064c1610692059a058c0131c9a585c04182e9001637ec14687ab0e6102be19a8007002205a40a19624815b064c0b0405f8106004c726800b01cd004e0568e630106004c72d869309060c04727808b060a394c17280c500ce1eac0058dfb000e00440588e4b045202bc0648e5700be397c0d985fb04ea059c72281e10d01017e0058dfb00b6001c0f2908b106e00cc3fe805e81930c240058dfb29fe032488095f0819308a4033800b1bf6001c019803b006239541ef8758815f002c6fd82a30105004e0568083001637ec1518e63058a0b9473183011c9e0c1472980c901a61eac0058dfb015e004c3d295ea8027022c3d5800b1bf6016c00887990faa1fac41b960d0d0607940ee8e490e320e1c72f8e470b52162c16492d90a86004c9878e58815f398c1808e4f001637ec3d5848d1cae104c0578e608193002c6fd87ab0c7618fc72c939b1caa00ec038874d0f5a0b14af540b180720a6416a83ba815f39548cd874d0f5a57aa056c083001637ec0568e57054602ba056c0ad1cb6019c00884932c320352057ce6101061eac0058dfb1cc62324a0740ad80ce020c18480111cc204d406a80ad04ca0a5472b40ad9cc202b42078e56815b0a54041ce5101063982054c49f08c63dbc1d695f10cd21d143ea843c814f589c7244083801637ec09a80830bf6029c72681b1015209ac72b40a9801637ec1118570814f58ec041c08300ca019c7228e4d014e1d84041800b1bf6029c03380651c8a0d540ba87071189029e041806900ce01944ba93b90106029c033800b1bf639340328e4502ea0d0438388b6814f002c6fd80671c9a01940538e451ca60bd40644083801637ec1548e63026a002c6fd80110152020c72640a9815a398c09a800b1bf6001c00890d108f6103c72b92ab015e396c24884950f76396472f83b124761fa43a780a920ee392c01c80b100e6029c0b4815e8153002c6fd83b124761f943e6808d066a09b439a80a9014d02be0058dfb026a001c0a980b11c9641dc11486f507723954141803b0fd21d3caf840ad826a002c6fd8011015e39340d882fd24ea392c05680b11cae22141118e5a815b002c6fd80070022029c05680cb82d2058205bd06304f102c60058dfb0072469c72c84910c6e396a057ce63026a002c6fd801101070bdc041912d01aa393c065878d21261d140578e57091a1cc2057c00b1bf6443403881690076038c72a84152499020e17b8135001637ec00880d308f6020c3988e57110a396c347856b043e393c92b821b1c95020e0058dfb000e004405380b7015a1f9c0b4908722d2057a005c00b1cc5017e01883b5077a02bc72a400b8016398409a8063000e017c2fd86010bfe393472b927d1c9e106c72d81530906) (ReplayFast.packedGroup 6 0xe2e66b8c4f262e1c2c62886cf015218a461f936517f22d9c1c4d35f12210de63149365187d0dde98b83132a5d0d4e909939b23990d461099236869b0d34109834d069f127c8c6434d869a470c605434d893e16ac5148c1b0a261b4c66b8c4f06324c5c2648ab5025213944058b67069719843af4349956a1324369931702850d1624f85ae86330c641a2853918a10d161a28347935e2f3a1a2c31906ca14ec51443198b5a084c4d78a29179e4ecc1b28c508627335c188d429189d0c3e80c8c508603147c60d42fba4264824269939b2a3d0bde37a861685eb0fcc48a42f396ce19846278665187e4e94178d21b096a267c1f485cb0492013c23c42ef8d960cc40db8ee485db0bb46cb86791b390bb6335866f1b250ba66cd8da30cd23682173c08700b603648d242e583b2075c44e42e3a196156a170c2db01aa160ca8942db8b021c92167c09b20060b8a164c66710b90b162e3921a84b733dc2928a6e84b3022c86b4253a3524bca0a0c25310f902d612c825b0dce182434c83ab08fe0504847814b016902de1ac835b060a02da158c30504fd0a9e389832710ed0a8e2c9935880230044363910a854318f4a9541ef800a184a019c515006507760f781dc853b0d9c316836314710a6e364833306624e5214cc01d02650a5626984492abe13da006c5c7002203d44b7822b009e0032147c6f11cf50a3645087bf103e51fc1bc42898da6478a0dec1b7037a07cc2ab4287956630240948a2681df03bc05142778e262172136c6f10e5109ae73c8f6b05b23d92132c491089d098e22d845f21f1097e046896684bb0b0c03742558ebe1adc2f3419183220d52118c6430f860dda0e4d1dd0391088e08981e720d1028602680a0843f205c4198fdc840f159c903420593ba35ea0f7c293128907764a28291050a38820d9c4490c9d06c629090e28337128434c4193878a11520b5c6d30ebe47944bd881702d5060e32b895882e7309457a8b5f260a309a0b7c3190d45057ea8793df239e2394a1e4155879e4b320a9c3f509ed05462e2944a829f1ad435891e4829309bc30a4145842246320a1c12923c90486016801f0265047e6068129156d046e0948aac82334b3c07185250a4e33aa07dca772af503de04a849924b1000e0018ea71d2a0b5475140e3a59e038c69840e7896611e2071d2cf0a4633d206dc0db1fca1a447e240db8d1e1a4c7e340cd8ac63512065cd4b1a4a357a05dc0b314f6297428a8a6c816702cc5318a528167148452740b1a0561632057c6c30d960d62056c217074d02a66238623189d029e33392028107199c04d82e080df1954a17406d8d82475a034c2c32a95017e28b803389920f3c271401383f21632008c4490ca1003604f80bf01e640f4167400b8e221b4ca55400793ba1c72002c6c90d820d5a001c0031f720b647c6400385b60b5c7c34001800e0cd402f8e4d00020014001962d1c9e0c74944400380060002003c0131c8a002c6fd800d1c9205bc000800501ae001c0088e5105d6394c73081732a59004600080112c5a393a008c0691ca6017c7268011002639140058dfb001a39240b7800501ae001c11891c91c8e442401980391c960aac1244069840a000202fc40500010046005901c801b000400280fb000757dc7284001800a000400696051c92004c722800b1bf605bc0018e51000a035c7308e6303360042006c00d0001000e00180008023001406b830e801b002c6fd80031ca20a9c7304003800a02fc00882888003001405d80b9001637ec003800100da39340018281001a0d1c1a782a3053a3944725822900d201bc72a400d8502002c6fd90790e91000e0098e45001637ec0ba8003002639140ed8e470002001c8e44003800201b4726800d00be39440098e45000a035c0058dfb00b6425c0198003007600e484e8e551c960cd4056400d800e0224006406d801637ec0098e4502ea000403680830e8901b69e1806c81071d8c0098e45000e4574006406d800a035c00595c080bf004c722800501f639240ea80d7001637ec004c05b21fd00060098e45000a035c0058dfb1ca607840008e5101f639240b780091c9a122c30c4009802639140058dfb000a000472880fb1c9205bc02f8e5301ae41dc72580390106226c03680091321020e0058dfb20ee392c01c80050026391407d8e4902de03fc72d81e101ae016c14092891c9e0bc486785728003017c0058dfb00020a6414680a91c9608a47264001800a035c0058dfb00b6004c7228e5303c2000486090d3106e1d140418e4d068a0332041c05f0026391472981e1001637ec02d800501ae000441b87450106395405380330072392c056c229000a02fc05d80b9001637ec003827f0bf600c475283b51cb2395c7f58e60814f004c7228e5303c2002c6fd805b000a035c00090b28107002c6fd803b014d000602f8e530026391400280bb001637ec003808b011a00040048e4f1cb2020c725822b135a395405480a70e8a1d8c0ba918e8153001405f800b1bf60a0414682771c99029e00280d7001637ec0038011019201b492580a68107394c0058dfb002639140ba800b1bf600240098e4503c2001406b833f0105017e02f8e52810705343c0951c80bf017c0448e47000e00440db405f866a004c72281e1000a035c0058dfb00b64304851805f00263914002800b1bf6))) (q (ReplayFast.packedGroup 6 0x2f9415383af03aa0d440938ab483ab062c61a816b189e306c28d86db09422fe41bc8c470812438a05ac18b186a306c28d816b189e1b6c2508bf9077e22044048a290a6a302c935837909921d0c020887f1026128c2cb85090a163c8c1d581d508f602d4202447b8d1a117205ac16b189e062c61a8c1b0a361b6c5fc83bf110e1d044238379016a311c204845da63a438a05acc4f128e252c1a8860b062202d21a8c5b70b7e1cba1a3c16b189e062c61a84a117f20d440b58c4f031630d460d851b0db60efc44488350b3a0d942b08346861f306c36d818b186a146c367816b189e11745fc865f0942118c1878701080e2202187cc1b0db61be40b580a9061e3702231c18b186a306c28d86cf285a56e4614445d98361b6c0c58c350a3605ac6278379077e2204404881f20ca302c93583c708ba30a47f6906b2a9d11760c58c351836146c0b58c4f0db60efc44087bf0df21054187c561061d10567968bcf0e5615641c08e8317c910262048c4e877319bc94c437986f202a2179c38326c105ae22e8c53082a30fc0b583b9188e1b7c8fb8afd031630d498b8949129a1a8c350921f06363144313845f08c646a423d85f105e61b1c8e781b121c6014c9f58c0a88f7105461f86a116ce05ac90f8c510d9e117424f9317156a0f1c48883e917f1118e57e8415187e17e421081dc88bf09e493a92f0877347dc48a928d0b8a1bd402b90ed0c2505ae20a8c3f02d6245494686a30d4241dc209861482d711746298bcf0dc647dc57e8c4704ae55ac0c58c3508ba314c98b93b518364e941dc8569276205ac6ea885c88bb25244a6904f1e5a47dc98c445ba276314221ec3212ae5105620a83b9183510560c58c351836105498b8c5316ce4f649d84415a63a2d9c21e8c5118361b6c4a4894d082a5444623443da09a311c21e86e708a910f621e8455a43e2f3a21ecc1b17ca1b440c58c3516ce199421d913b18a510ee2b483832059109e36c84158c3e19948714409a626197c9b28bf8880f09dc5f243bba1c61c0435b8e64861f062c61a8c510d9e05ac60d830f077628a41b38afd16ce2ad498e820112f619849d291eb189d0eee0c58c3502d6306c1878407189e0eec6059213242a0fb45fc8c3f094218a481d44079e5a2f3c1b191f715f90eee0b583bb15fa0d8c202cf2d179d0eee0c58c350d12306c26486cf02d616042c1830f0102101405483bb06f24e9497c8bf903fa083c2509053098a37ba1ddc3bb189d101638087431112049441a922f034910062189155085d0c3e0c58c350a26146c18743d9898e4d1c057416b9836062c61a838d02d6313c60d818b186a314c1ec8c5108022fe4250859b105e3feca26904d188d1006627818b0b0a30d462993e5181613248268c47289a19bc45088a7292e202441a813f24561674092816d03fa488451443d982d6313c0c58c1b186a314c98b83bd17f20efc440887f1ff6513462383c5a6ca0c621bcc379189d0efe9b3870106f2311a1dec6cf189e062c61a93170717197c1b6416b8316306c61a8c53262e0e2c1dc816b18a21b3c9d2885d276105ae98b83b9031630d49188a290e164e942998c0b099205aa1dcc18b186a0e3628d851d18a248c4514438b8316306c61a838b14520e3428d923118a10e3698b838d10622d9c9ec8c3f05e347dc178438d9836062c1c58a29186a314c2cd849f16ce4aec57e923105e2314461f93770cca18b499b438b98a60e2c628836723d62bf21c5c18b186a14745f28ab520c220bc7fd8721243e0ee2058c1ed01610dde09883ef09e90d461008ab48337197c0cd43498612509218ccc3f2626238a0c5c18b20363142189c6d323c90c062da85e685f73b448b884f283170c642b086cf071a4c5c62986d705f60e2c2d381ed06260c041bb813f18360efc0c5850b06a248241a4881486030bec1808a2887170bec514838b06ee1bfc0bc81851e290e2e17d831907160c4c1c693170d9e158409f81f7078a0d4460d8161077a04449048c0a86a32ad41a88c28878b0c640fb82fb07160efe60d8161099213340888c0b241230a21c5cc1b0a260ddc09f83bd07150dde17d8a2906ce2bf41b28bcf19ae313c1bb83bb815218a4a028c3e86ef0bec514836715fa0d945e7838d18a60c642b08cd70776313a17dc53b18360bec605838d18a6335c627851704260ef409f81a301022bf4317897706ee22021dec51709920e3462986d706321584285837710290bee10982fa877722747fe83810cde0d541378c4687530f7427842fb863214c41d481a303ee0e342d9849505f6163a1dcc383179d0ea6298838d18a60c642b08cd7189e0c4c2d9849f0842501c2788c47073b106c7fc438fa8ea1c021c6c3190af230a460d84cd285a1b3c2b08313156a0d465f2834d835a513a18cccd7189e50a418c434986ee302a18cc319069a144c1a88a290a5a306c1a48c0a871714b460541438da6050a1a6c38d18a2417455a8351145216b4106834d181604dc0948bcf1452306c0b281470a323b121a6c3130b560c64629838d18a241745e786e3069a2ad41c58cd7189e0d4c6148c1b0ada21a4337897d188d0e3618c834d06a228a466b8c4f18a60e341898c470602493a1c6c35114522ad418c834d0716314c98b838d0602335c36b931321c50e3666b8c4f16ce1984367920f06160d9457e9405179d) (q (ReplayFast.packedGroup 6 0x206e00b950a900b005c8e5415f802e057a401c0171a51200600b8d268ffb005c89047f5802e23923f8c01722591fb600b925c8fd7005c8d547e9802e467a3f3c017208d035600b80d48fcb005c7ff4031802e00c22eec0171fe90c0e2bc91de836711240d9904904721b0418187268bb708f404144638bba176c2f184628fc7005c378828f2a25081e1e782070d661ad495e92cc895312a499747d58a4a050a2f4c83d0d7617a22f0c2a70bc24b2a11bc30304721f3411b47bb8c9e1eec32647d3864e1b7443147c9802e1a84351916d0f92192c8ba86c10e4d137601584dc8f9f567480991988f9b1b0c2a787248f974bdc2d7455b8892471c2ad46b78e2a1adc9ce861f1cc91f0e7808f270783005c1e047bb8ba63c923d7c7270d82412226dc44923be156c26d81b68f5b15e42d647ab8fe610fa297c711201d03fe1f084f0815703fc8684071a98a058201bc13309e5008e20180ab00e100862978f171e35005e00b8021006e04cc01180371161008e01183a513651e962bc87248f3b0eac1ea479b8d621ae43a1460589920c4a032d0070bd9008e011860511d500de032803680cf4c24031c5610e49008e140806700c6005c011824903b91e6629c905c8f2f39a473640658a7601923cac4c908c5019603280630426068a3c9c56120c11e3e388875e840f198c10345dd8bba4a123c6c6630b6e549a340c6811f491e2632a86690d3116f682486c723bd0d462de83508f0f145c93547858b6e18742f3478389a648023c0c6d126b51dfe36c86dd16191de61938bc88eeb0fcc95c4773825239fa3b6c53523e51dae08a84ed06311da62e582290be51d96a3b8b970a2e2e320e2c1c51d0d06be96a81ae838b07140e381c11ced1a1ea13868718450b763d182dc8ec3026c000475b9d523f542308fca8eb30224858454f8a9e1264a6a47558eca1f641eb45058a0a1ffa3a9c6d10da6343a3a6c08b010e023474f47499fea13da08cc3ab091902ee08c80ba891b018424690be8e77140c27a44d989b613640184545881a151401847358e4e163a398c5170a422ca238dc18d022242ac0b042118b6607b42d5410184220402384c70d0e2632fa383cff71aee350c28a8d208d7f359469b85691b191a4e28b8b8a8d0f30ec2b68c148d0b174c2ea85028d0740f4a0a91de8a5f0d04297468186823cfa33dc063008e559a324cb0304822db216bc0011dd20b5c77546439842145c6084641823e28aa176cd9b1b4618746c742e985da0ba223ac4b90d5211d4078805082ab0f3c9cb8154837306e497284f280a311d402884708c7b2ee45d6865b1b0d114e332866316b10d4e1a991cd0a6a114409084528c7311248cc463789ae04ca31ad5570d8e479a318c3e70529186e13382b68c3314d490c46178a6a4852306c65d138d1826388871317b917f60f981ba8b2b132c0d68713001647942ca81c88bef0d3435a90e28bbf128434f45d78a424a8a2e7cc230a42300a07ac3e901e916fe32a80a88b63244c60845a9805a007c09d45a5857a55122ccc9612691165e06c929a8b1728b455c8129181d16268df85d7036d15d632e8bfa8ae7149466045719ada35cc9e78d7a8ad70fa400645559fde22e22a9c1f1237d14ae266856d0a1114a61c188668a0f27746b04503825e04c401844fd82b24b8a254c6632795129e37093be888b1114acb44a58caa552216ec65b05b9128e32e9540891f084ca0643c5878a263a1dfc0cf077d12162428fb086ef14d41bb414589820512245c5cd2aa5121e38c94a0871b1be41c6447f8db252b223dc0632a29118e36986be88b70ccca6344558cae4a9a20ac70d28dd1026386946c880f1b3c99b44058e1e4e2a1e2cfdb28c50efe1cb945a877b195c320438d8dae34fa1bcc33127c50d1e3678c2c8633014c82d4055826604dc02a9212862308241d341e180ba07843ad430f8d864bfa13ec4b1081e4bba131c4b3288d0966182827c840f0f3c29091fe83ab1b3c29084cb10f64f3441182630a8d062e12c837c82d716dc019861d26da055205ac569244902a60c58c3518360e340b58c4f0152314c05a8c51031630d460d8569077a2fe41bc8ffd0cde311c37083bf11024c5c1e240b588aa02a46298c1b02d6313c0c58c350ad202d45fc84a10b3620bc7fd944d188e20cc40b9231145241142649149181502d69188a29016a30a48268c1b099a062c61a80a918a61b842b4816b189e311c337949702e2081a05ac4551836075426480b483ab306c0a3818b186a02a4629856921be0e0c5f240b5a7ca302a054c45b183605ac0c58c350a361b6c98e80a917f20c3c18840a9816a02a426d816b189e25244a681d50c5e18a457e815f187d0c461bc90e2861f05ac18840b598361b6c0c58c350a3605ac627942d1852133405a8bf906f20efcaa788811112127c40f88351fda43a47ee8433063240fc6058ab503821d0a05ac18b186a05ac627865f0942118a054c18b186a306c28d86cf02d602d418780a9081237042b0859b10624c7442e430f816a306c36d818b186a146c380888111121efc41a859b0ac210520eac18b186a05ac6278c1b0a361b6c38088810d9e197c20340b5861e306c36d818b186a146c367816b189e251c4a584a117f20de41df88811112202441a8347145214d460584c90e8649ac02080b50b3a15844d78bcf263a) (ReplayFast.packedGroup 6 0x7bc13a86f5026a26c4104815b12f9011e2989204807300e409b84c2807301fc01c84bf00fe00e4023896f2b8d011e024807f098600e409081350a5a571c0238215205e04cc400896706be135c0bb40398072280403f4039898604dc37a8a390092064c4ec84c321563cb42fd8121272629e453b86ff25ee092c2c289d30d0e294c3168e3b1f2a3ac47ef8413007203648d38fd694f301fc02489d90986048437a8a3927263cb428984eb2abe1a8c16ed3171752127c367830913a61a1c31690f90e2e560458b8b3b05ba2b8a53bc4d32abd064e03f8a77098604dc2618f2d032616342c28a5f8932134c972855c832701fc37a8a39098604d40c9813d25cd130e03f84c3140312d44ec44c393b201fc25f807f0dea28e44ec84c31e5a012409a8a77019e28042b081f30fd22ea412586f901764c5c52f4a018dea280451cd54520162c7a500c07f13b204d45048ba90092092c03f8f2d262e1be426180bb1472276424f86cf26e6274c316885d1f3220c4ac092d52762168c1008a0094ef12c4537c13514c71f9c3514a5f893e1b3c97b90f90389294e2c289d30d0e3f342f28f94949f02f4a2e4a398df2130c2a0496f87461a92261c96f09f204d44ec83dd07de104c26194f304e62702261c13507ba0fbc40089d900fe282426184b113fa2122514c5270a3629943168a0093fb1bd44fe496f826a01fc4ec84b500921064212841f145253cc13984f712de1772514c9d9083e4ad2504c393072226c24fec35706b209d40ae8e6a93b31a8403f49d3944a0d9c57c4193832620124e6c4d30d990716ac081c5152a18b4568405987de01624e0c5dd105d011e1f78431008e13e24bed4fb12fa18420f7c6f503dd26ce1fe8e8e936312c426180d4935b546c450414d8e1a15a436787b110f640b44bd8ffb1026203c0eb814d094d12761e3926a8327103c24e81930c21053673f84c924d63c8c284850b029a40a47be41af91f206ba4d5d48919fd2646591851b164925f620d911a92eb056c1aa496fa5ee092c02c4967885e4e34848496192b213cc27883e10a05256626a85dd0a060fd427c494b8b1a07cc2ae4037924e00da4a3d3bd0151249eaa684f292470c6427b4049809201fa475c8c9143a147c60048c98a2e149450f425b84b6145c28f8a5e84c3103c30a4049863e54dc7ac804904de1bd40408261049d143e1fe813f0a1d125e26988ea84c300ac198916e8437086c13041e383f2035208fc267057101fe0f194a7128e078c3148c1d124e078c31486f504de28ac28f894b12b21b3c03f89171856248c62b8395119252ec8fe407f826a1bd41378be70e26303408f84c908c64794192931306ae0d6c24b839122f601fc82547d589921f52464d47104de1bd409a8395119252eca5a831892471bd449186c9293d249e493894a92b33aeca54494b83c6529c37c923503c618a461b81e30c52307413781e30c521b3c36d8f2d18ae252c4a6c66516d1252e2b486f5205a0e040f749478df248d249bc71327b1118e2648462926724cc697851f14f124ce293851b14d52326137813507370e6c15b42cf8cce0b3a0f1cc410c46078c61e468b8992050a205c135042614ec04081a302b61a2c3f291db278e46348b2840b22a91a2e1c883171199078e46486f9026a1a2c14781e3072a26bc2bf80d5042a48d418e83a68d17305c37c868b246924162d985ad0af61f923b9c39104ea24141d3468b919224dc367868b0dde2ac46228c2517c213342b681ad12651a2e37a86db122e31143868ab1128e0e045128c0709921dcc3ea88070d164b024a4c51f0a2e29524a3c26f0dea3b1c00294bb0aa201c42bd8558926f249c4644933869a1a2c87049278dea09bc47f8213026a51c4462853b01021b1c15b83190349248e2b684cd06ae0d6c1c0813f21bd24761ee8502828b1cdc0a249058dea241248bc52d242a482402a8113022a1734793490585fe07ba47fc3331f1d23f61d8848c91f720244b948eba7ba454234ac5690d9e1a52472c65f28c91a564b9869510b9238e386870f1b110e6e0a4947104de1bd403c807f10020d5c1ad839b22f523563878cb68293103c0a448c998823cb46188be1188a232460b48cb82b200c2464c6fb0dfe1b3c46448bf8dea173445f48c98ad225cc13b86958d2a1a2ca0448c58dea22fe1378612916f0e4c06a48b1a01619322b3c4a112210a361c195010ace06b414645e189961782456c4b90b65227e28994f891330e0c7fd87bd10ce158444c93489137159c8164899834e4b9a43ac1c110e9225e0d687b10f7a21d224bcf6d092e4662419c727072e0e6425e839f106522563688f5c846f08dc39344bd864212f23ddc57f124501961e38064846f08dc3dd489384022682448c1ad2745223e16180a8910b0c7418b80d490fb134c90490b90af2462243cd2090af221a6aa1805490c3054c018485f87461c9a427c395010a209a282c57f0e5505d671e81751ea5078e1cd898e820b078c0828504909b52443f3476b81e2028a00bc0170ed51d2600b87488a8b005c2a244d9802e136239dc0170e751a1600b86848633005c18c4503802e140a27ec01709f90bbe00b82ee85c3005c170429b802e0a6a07bc01701ed212600b92e0908f005c8544833802e415a417c017299120b600b91ce9057005ca894829802e5482413c0172a0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde01b892302120fb48bb9317280a0e340a681950c46313460c8a270a3e0ed434a8c32876b0fb4296832e832b00dc4918109032a50141f6917716490cbe09a85f9065e13c21b8d1e90bf20cbe26a82ad89ae29ba112d0c3094d05361f680810a6a270c2e485f08213248c0ca82250212303431182ad1811042601b822522ee0f1c0848525029a188c1978c19189a2d94264870d0cc24a12197c923006e0ed4112414d8212149401b822522ee0f1c0ca8b6918ae3074386814c855b0ed401b4225924600dc1128623055a501460442ad844a188c59681090a4a4c5c60c80a90caa1a2c5594225832a30340ca8109183a02a42928b1916d2196c3458ab68213248c01b8109044a188c15683b518110ab6084845b044a188c01b810922ee0f1c5b28c19189a198428b84c90e1a4a12112c037021245dc1e38195181a2da462b8c1d0e1a145c0a6c4c907d22fec333928482130654596810916563032084cb2d0212188c5138923165a0424311838d066a02a460c8c4d0caa145c0a6840b186504260ca8c57032a307428b80a9032a2da432d8c1d09922cb49aa80371246312458c838d066a1b3c08482ad029a30da084c0a90b762da44a7895317062fec189900d238a4a14939804106e2089408483c9065d116e01b8923076b171c8bb86f504de445c1da845b159d284e250946528361a72156c99f04c60fa4259843322be17c42158081055a2a14509800507024212239c42b22be518423980c1013d2cb64919405006d2cae3118c08964b3fc40548c490b76315c33c8b69262e1b3c8e282c317cd2c8e32a86611761284e542865b14252c7e386870f1b292c66386870f1b3d296eabc8d050a4e296a57ecbfb015210e46154acf826a4a34537d3df048e00c252fc5dd0ed10c3e10981a4831b06341874a57819e02f41914923832a248c504d41715fe188c57d4a038db22ed24ffcd910cb62eca4c8c0bf01a613124bac36715dd1cc63988990924700dc2e286f50c2600dc49183f104e6092494680369247245401b419599ae06523b4c5032a110fe62bd85ae86b7006c1fc8acf1ece04d42f886c70d82248a0cad1f7032908e693e864c832b065401b83ed0ed22bf20caccc504721da437c8037032a10f44ff939f06b6460c37c854112ea04dc8d4816103d223e4547862715650d6e3b482390df215044ff8037087a04d4837841106b6259c3608a090be20fc452f835493ff00dc2f986c125e21da409a829b14dd25d607d8627140625d429389fe94071484501435b826a0a6c1ad473b87da14d439d49759a02189c59242398dfe331401b876915fa0fc452b85f314be1e4421e8135047223cc06a4791872625d211cc2390d8600dc3b48afd07e2295c2f986f9032a297c87891a907be04d419a84510d422824210841f06aa056c2a895950b1a1a1c3c842398ed200dc57e83f114ae17cc52f8135053608e41ab4b158c4e313252bc13514ae05644164afd826a0a6c2f886c10b9629be11c8ab48ed300dc13e8135053629bc1c9891507e24a3437a82490ed20d5a13ac6f504ea184a572cd090a3633da47fccd10a422df20cad1eb032a486c36086c707d212d44cf9365026a0a6c05b88ff0a8254c421848ff95ca1dd20cad21b0b921b0436383e9096a267c09a819508624bf447f847a832b486c4cf9365026a295c90d85cb0b9212d49b283e902b206540188ae7a686013c8af847295cb04440998053159d1cee7b381350be21b1c2e5873a94af1b2452b4ad185924ec2567c1350bf217cc1fc882c956b0d5c53cc27906361a8a533c3f3242e555a52fc7690491295e360835a8f233de471d8fc91f563ef4154879086b70d6c1ac87692865294ea1a858c948b3d9c1f987750be2172c2814a299952147c5224949929255d46764a1193f2292404d8a10940b234c022843094032804677851f14ad2806292851714cd27a625f853b278e476c8aa849b0b55276628984c7290d25f68a383e712df457c9f98478923b149c28d8a668b4314d4904891d2425143e264856921be488c9138125027e1682168ca4f00a1071602a920881b315a438680812722217487c81fd102a127c0d1850f278d01fe03f80390ad20b4203fcb390ad2036201bc07f19ae00da0d7c1af03892356109949a8fd31c4c46a45d58fd20e9a01cc039166d130e502862714f90d7e30f862d15f50b7629a93c685a32cac3138d34806f00dc03f81350473282435041ef94be4b9a0e2cb470c4e360a01bc07f006e1a820d7c61f0c5a2d320c9cc1701b31be430f89e88073189c6b1403780fe1a8c18f813500fe1a8c18d8039136212c425a803701b20d5400294bb0aa207dc325864d2a660b3206cc27924fa1754326403780fe00e409a86a3063626c425a80d906421be401b81e9049607bc0c9403780fe1a8c18d82d1007204d44d884b501b23cb437c81af03de15440ae81f725ce0714a5d8037096a144c16e41c580fe00e425a8135063626c40fb855125ce0574125832101463cb413c801d0266071451482dc83df02bc1aa8279003a00ac09984f3083e13da0d7c24b0d460c84051831b066a04dc0c9855103ee150405d81ae83270d5413c801d005e3ea4848945281b33cb4067820902b653ec057835504f249f4015802f0c9a4e4caca81bd0b0a07ea024c2390c9d00e603f89d9026a282403f89d90072) (ReplayFast.packedGroup 6 0x100c97b8b83093e1b3c471887b0ff62da45fd8ab7013619042338afd086b084c2bc9236880700e45c1849f006e1b3c471887b0f161fec3d08b6901522fec5e88c0d156e254c4a78c37013614842339247086a07fc1018be7064e0b0c7458f0f05bd02d605a840307d217c42da803926ca00dc36784c30c462c8c58f87b110a602a462695510949130e36780a91fe22f4462b935525222f9a201c039170602d420184c31632357436787b11ff62074054862f16f21a1c1da8af3160615b457a4b79a30a2ffc61092a5185d2c6601c80b50806130c6ae8b83093e1b3c5b48bfb156e2bf498344c387da134c1a991e924dd100e36780391706130c98b878b0e8221ec40787b11ff602a458c862f0c4602d424f8037263e2de45d4866b243a100c34e838106120d9446689f497532c0c6108c111cfe244c496c1250adf14ec040830e880700dc98f86cf262e1e2c3a087b11ff602a4335921d0d3a0e04184840306ca233450e4403815200dc98f93170c461b3c3d88ffb243a0e04429866b0c8a46141b28337067e100c4668a1e88071b3c43d880f0f62204c26487871cfe15bc747900d0082049c03083ab0806170c4964b798d9e21ec4078bc517862f349af878688272d745b0841316d92c6658c80390986188c5c180b501524c5c36e849f17522fe45bc8a1394262aea5fcc5210a2e30525bcc6dd16f12ea66088c05082630025bcc6cf093e284c5b68bff07123132509c6cf10f6203c3d88ffb243a0e045098c1518662d2e9af926a942719ac367878b0e82104c5098bee9633130c24f803701522f245ea84131789130e01b803916322e0c36787b10f7a2d2c5e840b5816a18a426180392626127c01b86cf0f621e2c7fd8741175202a45e58c450dba19ac90e869d07020c244668b78975302d424f8b12816b02d401c84c32626127c25986cf18ae30dc60e8ae529e902d605a80370072327c2619313093e1b3c3d8887b1ff61fec5b480a917f6310455b8c571222026c2f2846701062bf431f91f106a502d62618039093e2ea425986ff01692ea63678b6917f631046068be5156d250632a8940972f507457f4b8da94e31025c5c4af0982209c4c74b79806e2c54596c62929192c5601c8037284102d62618039006e31045be86cf015230dc60e8bd1181a315c2dc84c9016a15a42cd833722552c4e31480a91862305c62284138cd650221d4c1350de21c942bf87e5131e0c141d486150d8e104c8f44b0b896615e41a94ae5986e28de28d8c1c93571b6c36e8c7891c71c3c62745d5834a04440d145cb826a1b0ca4185dc86a747342488352898700e458c862911c512c67fb862912f911a61f3847887f70fbc29a807708610ea630a932b0c26104ca52437787de014c27c435b8bba0a74099803107ba1d2214ec53509e614d41d4850284331b7436c8c8a835f148428d8cf083272b942908d3282df10bc218840d07f501fe7da82b8807328dc01c807f026a0c7c0c984c323ae10f4354816f0d82209c2ea882a832712c4352403999ae086451b829d007206bc28d8192853b475c1f685cb06b617e20d7c219006e0ddc14e81af0c3e26aa1bbc219146e0ddc29a8468946f130c178821923ee00dc3678a070c4e2bac9d28af3263a02a45788aed0ebe13242dd87d2940f281c1b18afa940f00dc58a8b0c835f00dc0d749ab940e0d94586497da74e26aa261d1f7171507ee36c8b8c82af06d40ab81fa88e728dc2928c6e88b7020423941af89860a741b28b0a80ff335c0d7845b0e7601fc8fb9372835f086403f91f7035d01fe8fb807e86ef12d44be407f8dfe01fc22d83ed0bf2475c2e586c704320dda1adc35b04910dde01b824906ee2cb458a8aea80ff1c3410c93b5175201fa234cba9172e0d8c2348adc961f1c3ca4e85211ae92c1668c85211add2b7e9dd8c0888b747dc10c9317006e1b3c22d8b13162a2c345878b0525262b7a58ac0370c4e2f32589c037162a2c4a03fc039035e1b3c03f86a11673127c87c4039967200e21fcc20d07f12dde5fc8b770cae2de25fcc65b0cca32325f2c3cf122108668fb821897bb103c2c34bb98a6a484a5dad48d13ff0c7c39c443793621a9210cc5fb026a2e2c9ff936504fa0f1448a928d29d60f1c1f888d304a6092487882190e9a00dc21b8add10970d8c5aa44378bb21a2421b8363006e2f0c5e293a5262e145c4ff44378c66212c36780a9151e23a4577931715e2026c0538001086e049c09587329717251c5c58bb506c62b725dac03716ee18b456f4b8b8dfe2e2a5d9c2132b8d2e2e5cb8b2d172e0d8c9da8bb30a6a11a6502824b0d9e2be40548a8f15de1c3c04d871710f63a4c3be87fb0bca11a4219843915ea134c5c5920897670d8c57880a90d9e1c3c3af880b15f22bbc02f8af2940b4bdc5024b97806e2bac3168bca965b0d8c596445bab0a0d8c22d4b8d8db61b7463d47a58d821e925c5c55d024a069c0e64b678af22d9a5becebb193d2d9e2a98728969b15846e04b4b81522da45f3806918ad2d1e21c8b378586026c74f4b3195d62cb61b289fa96573b3c3f146418c822c9609b8000959f4b2c6154a858d72138a4ffd28509922f1226cc4d9036a1572491cb6116be2d5c1468a9888b702a456e8b0312e22bb2205c22904f10f8e36d86d9183106561f185f0806f3cb401b4109964627fa05bc6c9016d)) (q (ReplayFast.packedGroup 6 0x956368825483931c4c0e4447d88fa38ba177c33305dd097e030825e829f1aac0a7445f85fa117a0c1c70f03051516a7b91ec8963280454140ed850a03b2239c66727e91196ac9882888b7116c28b85251481116e51f851f1945104e53b845101a204f40f7440d8d962d9c85c4403900616ba1fdc03921c50f46a458a74879319ac25342278a7612cc11343b59b1a187c6cc438982c6429c26b84f285bb13342b6834c83eb4be40fa81a2816b1b745844063841e067201cc039006e018c58a8623284500e601c82dd006e018c5cb862f1661018e03180b506a50b7605a8063071202a401c936528160ed438780370d9e1d7c40582dd15522a8c555851706ca49ac4fa83c729310b769b2815105ba1c3c1e4947d0e1e0f24367875f10160d9450e8a0b14361e1c1e38b91047a020c1618a1887932f0c50b87d517890b7629d808105b90e2603180b5006e0e243148bcb06a64f5a1c4c03900c602d401b8bd106a651e21b6c56123190d4e29d920485bb084c18785d50275054612381508583084c89e40d98d2633cc2928a6a80c702d403182c107da03643118039006e0b745048bcd06ca0ea451342dd80c64ffc160c06301b218a405a8039006e1be46188bcb246a02a432a870f0d9e0d9451283a905ba305c1f3938f0a362fd41b685610ac64734612406381b218a431180b5007200dc0318a09187a2f341b28a2705820fa44cf85f1048e1b24360845a858302a456f86cf0caa1c3c3d887bd0ebe202c5598c0918662fdca328c191cfe07045f19551064e0df2031c0d9015219543878629006e1b3c3af880b00c611649b28c0718622f2c558893b127a148460b84c91cfe49ac095812717c20b043e940638d9e036405486550e1e21744188623006e0d4c37f806315522a8c5538aaf0dba12849848a990ac217d4509406381521c3c36786550ebe202c0318c0516963052031c0a90d9e1954387875f1016018c1c48bef122a12745f640638d9e19545ac84a100c6104a1c4c4a107110d4e36780d90152195438787b10f7a1d7c405885d106218a401b8c0718622f2c5588bf50a421284a3293090ac2305c5898e7f04da07041c0934917c10b062e185c10e5d089e1f491da844311cc29085271465036605a80d904420fb401c803717a20d941fd947a8443036405a8039006e2f4411083e926ca267c2f88a09048e1b24360845b28f1088601c8c3701b202a401c940b17f600dc5e88c0d0e1e2adc05a86cf2b321d7c3d88717102a202c1b1836515fe28ac040822118923074367870f0ebe202c264878713c20f1c19d89b30855088601c803717a21b74054870f129e254c2ec86cf0bf618cc5b48c1d10a213243c3922b078e0f441e481271722005411e822106520b042e1822681b302d401c80370df20d4c5e8923501b20f9c1b283fb9fe6476c51540d9806e00e45e886dd186e310405485b90e1e1be491a9313156e2e341a980b50d9e04d43af883d06ca3fcc51582dd07f602048ed8c1d15ca10341e385eb047a036415b873918ae09a4307854510be140c46988f8875314d48ed43538072310405a8c0d186e4c4c290803700722f4436e80a90e1e18b457f86cf10ba1d7c40a880b06ca28ac0408c1d08c613243c3833b078e14341fe842a816b100c05a803906a60ea450483b5171a18a431180b508060ea4585803909661be43678f6319be353c5698d35099a11940d68cb486a7100c01c803706a6529c2588623179a30f41b2873b144d12c601c8403006e2e345e883650e7628aa1a9c03906a64d942588ae50c52176e60b851b186112c6054870f06a600e49b29313096e12ac05a86f1093e1b3c09a85db0c5212c461845db81521c3c1a9803926ca4c4c25b84ab016a1bc424f8135171512c65bc90f886a71bfc20193ff0072100c1a9862901521c3c5c180b50d9e2fd46188b4d06d90d4e054870f1706127c3678bfb16d22adc2ed809b0ac221ec1a987fb15fa119a201c039080612cc49684b115be188c7fb492d81521c3c20184b7096612ac05a849f00721b3c09a892d294e2ea43118b23187a30cc87c83e90be21584360882a975302a438784b7096612ac05a849f007204d45c68b6907d217c432d86c11717176c5bcc561105524b6054870f080612dc25984ab016a127c01c86cf026a4d943789313105615842ed862921f230c22edc6cf21f230da258c4b300724d942584403816a04d420186230bb624b45c58ab2925b176c2018623125a2de4604851718312de609a8b8b016924b6054870f026a00e405a85db0806188c5c18b8b1812282460c84c90d160c4c4968a26963f14ec8f745db8bb6238e4718b1997f23012471c52110a7146c60047a1979214845e145db81521c3c01c84030c462e0c05a849f006e1b3c2ed8a9915662a8c55785f50ac243e22fac26d16322a922edc0a90e1e00e44c884030c462e0c24f80370d9e176c5048c3317ee2d943c5924701361e841008a27010201fcaa892b28bb702d4054870f080618a401c8b83093e00dc367885311c617140318b1f17e624445ef83c70586176c2fa4b1f81521c3c36786f121f215841c4872917ae2c661c09008871302a438786cf0711018e38786f116c2018c87c48e38d9e100c054870f00722e0c05a8629093e30c45a690f890a7127c5e58b5507122f02261c7130e1e3172201c0b50072) (q (ReplayFast.packedGroup 6 0x349628b8c1c83b309fc0ec41df842614ec0ef41d9970602a455b8b6917f62f44387809b0c8214ec0ec8eb284ff02940a8827e8f7730d42d6407580ea34948dd8b83121a1b3c98e80a910ba2284289864311d6461410994f880eb46ec692890d1a2a01d20efc0810f764be203ac513140a2e0c367931d01521e2c3d887f9103a1eb40ec8bc115462d545e1809b00e907663d686cf0f6220743c587f90a2628141b281df03b2349a3d6c5130f5a084c4754d2797da232628b8bee83bf2aa428b8aaa83b3076428b807501362d7203ac51705021b3c4648c130426020421c84cb20023a446ff84672022077c03a41d985022d6c50e8c030136084c040843908ce3a446ff8c0127d2076403a4d25a376345498e8b831a4750ac8714d21893e481268fc6cf21c6217436a86dd1782019c5e44d1ba62e4c7c8714d19909e0e9a68bc1a5034207a40b34a85950a2172432c86508664782544c525151134568dd8038976f14745db4d1399ae02ea688c1ad1d0926a6aa291992512404c30a4997817a515a1c7c6db071d0c4e59189a90626438c36d899684f308d441680c504f1239e04988e691eb1bccab148e7826a023c00188f511cd342606884509a0702f4a094d0181de4bdc2d94cff892a1caa5a0c48b168133de193956c992f32743128c9687670ecc2464cf5a55e3a2a033c83100cd33ce3788dc10e4e5554ab44cf1991e321c0338c6297bb1bc46e087270c2207e45ee4ced86c62dc2675c397131d31a61be854d16f70af421991608f4b2dec3338c68881b134c3d2840c816b1b6c05a486f8d9e21ba673c7e50b651e361e7878c99bf13343064c7f99be31fc3728c9699bf1b9c3748d3c8fab084c3ea404fa3f2013a593cd2d1a0529863988b3d165e14545934a5194c21e1c5284cbfa2ee00e25ddc3990a092e1e65f8b870cbe2eea669c3bf2069311e68383cf19a5290e3888713148526f6991865726651e6e18986050d7a1e6a0dac583036a52ba4d4c9bd13522c8c302420b8a76311c1054cddaabe1144a2080d1027a156257ecb1501a62bf2585cb0b19cd328e379835921e61ca2158c2b10e4d0ad628e9060846f1f2411b8ca30d82193213fd3af0ed61cfc05180a5056a02fc00e827e99b31b0c8fe4cbb8e261c3c65d473584a21c9a0f5c1eb0e511cb61669043019e034c39a872c99834b6c39441f1837607c40f98728997f199c3308ce6996f4dec026835d013e11c4060937098df3c943254b89971231ba65ac4b500a1111e1e084470061082e06a820b1209268e4d18517136932be36d86d91a6932b62da864a8f131e2483588f6995316dc3054ca786ba11c2414c82908e132964ee885c974319945bd4b938cba2e8433285211725328e35186a129ce00bc1324c9f8e221c4c521851f194d1aae3788a38846f08dc392455b8e22109a181c5790606156c3554c8d864e1b8c3688717205a271c3e38561098e4eac9a44c7b8cc619945bf4c6f99ba199c5d74469896a11a262ec04d01cd314e207858e941f03645074c51950e2a2c3358a8c8a0f141c5dd865d1759313ea7786a2824706d40914ba18cca19745d04c478a7655c261fc42b24d20aea61ad4bd25f10b46a7882d098530f040498ad28adb34742b68ca49837306c68a8d1a97532ea45fc8d8a9837348c9a68d1e98171c34a2243b5876a438a5fcc65d0cc6339a3cdccab29b62e721dac70d25021e6a176c3b505d91e6e3cd8d109753197c32e8cda972b1e6c0a74b8b8b6e2e025c2cd9b1ada15a469e4b818da24e22226c02d089a56525bcc7110e2632b25b3cd730ad23502587c70d161d2d3e22294ed0061001e2438006966b46149ac8d690a42344a1dac3b50c4618a46c14b23933a26a44ed851513792c56166864c9627525481647778eee1562585c3cf1a412c263898cb893bb2774330865f0cba2e024eec9dd1756199c66c49dd8cc619945c245078cc219946c5420593ba081428385631a8d2c1636e81b0825b034c0608322820f041c0964a6b94d62d3a57ecf3d0c9505e612082ce82eb05d40c381791c251eae3d5875c95cb29dc1d34ad38c9a193c04a83c0959b07ec8714a83874607d253bc0bf019e085a2cac6d30b2929d671b8e2d0c7e390a066cfe91f8218fc7f140cb819a032a535cb2108722cd2520c2c30b8128fe5368d3104022b322b6c2c31729032e6978d790ada032a066cd25019a032a439c8730d3d17a607e84c488af19743698241069617a40a14155825218742db815486e30fb41b8404fab360fcc7c4937b009e027c06080f308ae40fa1e1c3e7078528ce2698785076e1572509c6d90dae2c120a7c14f21c50e6e137839a94031b6c28d90e293670f1c05349598a2e438a4a9d5bd2b36479c4a7c12f026220b212ac881110620ec12a45e19012178249dc56127a124b629085a291f3196c32a8b688d9b14ec9b283e904c612cc073915f0e7e10a2206c6f1081a1b32428d5bd07e6555ca1c89589053457c21446338e1e18ca3eac53b033d1e1626994cb25cd1d4e16182d31d451cee15e954a8d8b0fcc90941a983520df2355c6c30e511a4e32d81b0878712cc8f4847107864702319c65b10b9081e29082068a571b84295460f8a36553a206c6c50819168678085a08beb19743c241958b9206522f5c6cf0ea5170e26a9480835302240d4434d8e260d322e0c70f2389) (ReplayFast.packedGroup 6 0x23aca1587008e07026c74a415582aa22443818ac900ea27743c78b968f5b14c4909842118691e3e02393ad092a14c4109878f10fa30d430480f90f5a34623c7d3ad0ac214c4109878f0f5a2be63868fb68f1f07ec36783a707020964816953916051c0e564807502aa1c0c28981fb00ea27745cb889104261b3c1a488790f5a0e9c3c782592a722be243cc70d0e222d6461747ad86121b3c690920e8f1f084c1d382590c1254e457d8af10f1a2bba1a4c51304261b3c3d692050b5a127c2b086430e1a40b41a4920e8e0707ec380888113ba2244367885d0a7637da2adc8810cba09545bf83cf14f10556564807502aa156c2898be50def144c4ee948d0dee21e467686cf144e287c5108a170b6e1e3c2668703143133b61b2851f17891bdea46851313ba1be49be870d199628ac37b870d0d9e21743af88a1107a0454180d4b926b2289a08ad209242601541e383010229332e3678365030a05fc5518b5527422f022adc155159201d4296855b17cb084c521d3ad010230d22adc9dd291a101c9be887903f6156c52190e28ab70d945aa8bcd0ab62f1a0aac1550f7623aa5a0c3650a4a2f0a0aacac900ea1eeca46815503f61c044408809143e287402f8a1a82ab0d945518bd117822f340aa8bc28f77084c040853b0f750c7603d831d05752cc61d0872a961f0c7418b808501a92b26ad988d511232cc41b393308fa71474448444d89a6113226cc01b09b11c0e36787d281ff135407f406d80da1c0a231c6d308c5143e370850e8d2b1b8434a49fd866627f244bc713112d10ee370843a956b1b4c5f2468b8a321a2a0eac71103a911f61d6847c89b3030c26c4833a2da20ca3e9c7130fa51d660ed875890d321a490441e783ce4b9a544c20f074d211e37c8037007208dc5a48983168108de3e486a306360c84350884707321cac2c18236950b1b3c4408a79040e2fcc1e78254948329045fd4a7984ee2f5a2bac6630ae9296e289887d0f59292618582ce941b30145068a22948330dc1038c0c941b149425448d38402073a39bc8d325ee03bcaae80a323f61cda501c3a50d4d26d65248ac9176e332a4c9c30b0bbd0d3e2b0834e91ff2d8c1648bf491cf2aec04d8bfe8d934c146764101898201f408045f98ed64bdc35445938db61b644da42d9a51e264a13cc6cf04f2220438086b1287d09e64048a84816f1b043648357016e056413c425b8a9e192a128cb5b24d62d720ecc52d19cd01d6946890d00e903ee0548b6d04ba2faa03ac251073e01d41288393072a0e440ec91bb1a2a0b642c985f9026e096c07d45f98e7201d4128839503b2164c8dd839107260b6450140b78d8e02da2c9c07504a20e441c982d9237634541ca8ab485b317e497891f70d5229e44d8842111cd0946486928d00ea3cb416c81d923763454128813701f628348fb825b94b6096c77f817f0165096e60d866f0cd22a22128c1d923760b6458780751a2a1b3c1288a0d0e720c2447f825b1142064c7fb8d33241e2cd42c98b26941b01d412881d923760b64501cb0f1a2a064c7fb873111fe28343b242d980ea3cb494682d88b4f04ec0d242d980ea09448dd8d151569096e5c1885c84a317cc97891f70b4d0516ad68323120a05120ecc1d9251a01d479682510a260b648dd86f914062e0c12d4a0d81520c2c699425b8df21b3c5348a0d0962096c22d86790b762902501c51305b2344a128c1d904a20e7c03a8a031e5a46ec68a928d156b2e0c1c68d2c9407094403a928d0be64bc418f85a78d921b0455a42d9842648142fc84211a4e0c3a128c25100ea0b641ca89af0b4e0e9a16cd1232376094429d8d1505b256ac15d42d997062942128c0751e5a46ec16c931704a2448c5c18d15251a34047508a0285b3448c4668d15237634fc1598a0520820b6269fd1bb170634545284d3d855e068a1dbd5612412484c1db84129a6719ac437454589a61512696d31721c534a62f9845f000911462c6845123990b6609b8fbf1f2e3acc77c82d91de51cde39b85ae98cf03948fd4c5b8a624eb40239561224d280e2038a0321c515162a2877696df07dc9734acf92ee27bc6264a51880e4dca08dd50326e625dc4408809259613a408d8a508f4b2dbc3d249418e221c4c62d4865959e30323fbc8810fee21923a2c74516d2199c5fd4075921a25045e18d292376250403a8b971a2a319c28b8bc498cf319c98e8d229a5346ec4a08075178202a432c870f251a2f3436c8d289283243403a8d1506c62bc469691bb172e250498e83630dba438c28b8af29a5b24341b1807515e22bbc8dd80a90cb21c3c36e8d299a2a06c466b8a7498cf195432f8c669a4f175470e4b6f8cc2197c5b74b7f84ee2f625acc7ad0c1129d69a98af6906f0d8c5e0474d8cbe19845bf47458cbe19845ac45058a0a2132336cc13035a2aaa13fc5ad074e07e42c741d987da53448f440e58242104a03ad1f7121a46ec68a8b8300ea03940e8c0a9181a30dc5e8870f160903960ec8513237602a498e890d00ea09fc5c182811a2a1b3c3af880b1a3605a404082bb056e0c2418e8085208221bc90784830cda19a424f91db278e0f1c9c7874d14ea016c072910d0e8a20dc0e890d1081e30643c38c089a3708841b280b283b346ec5c18d151a3646ec98e80751706345468f40759a2a46ec486807503b22e0c6068c57080e)))) (q (q (ReplayFast.packedGroup 6 0x20d416f8bd6891f0554001836d0d9e438c42e86dd10620e6c50d8aa7178256ec830439b8de2019c4aa839b17a10db649c8c3704d20e6c68f42b388a60acc79686cf03f61c04871888111121c4c41a8a7905bf2a9450c820122b62f9a159cbf3186e30cc23f82698e262f7a10dc003063e086c11dcf2d19d6263c3528399010a26c210dc45300061b3c10d823b0d621b640fd885d144e2acc4d788310f2508ee22990e30e1e08dc054421b80063cb40aa943082df2aa41038aa6800701d40b78c4500061bfc001815500ea05bc10d8c410e1a0db4618421b800600dc03a816f1769000e0aa816f000601d45c480751ace32e43898a011a75000e001807502de2fd2001c6d70e1a055403a816f0d9e000c4ee885d21c621ac1e88739061231042ef8c308007000c03a816f063e13fc39c948c8007000c36b870d02aa01d40b786cf13ba2174871886b1862146c69b84a1280234d2001c31f00ea05bc2fc82b32016000c5b1416f84761bfc11d821b0a3605bc610421b82de055461d416f843608ec0b782690a362fbc134851b02aa507c03a89dd0d9e1c3442e886b0e720c242ef8c1c84d30554367807513ba1c3438b87a310f61dec2898bf3155e2d8461b809b081202a412a8a2301021ce4184920f10de0b7c24f866f057a30cc39b85cd04d210bc32985a1248109560c2817f039d086e11d8255063e08ec293821b0e72282a10dc21b047509560aa8b6104370c7c2898a0504360aca11dc23b0c5209548fb8c5684ab08ec3148255069347dc5fd4255847618a401b816f02aa01d48fb839d2b1630dc55b8b690a6a1cdc04d8a05183a09a42b485a10b0a3ac211dc16f02aa08ec61d8bff1576198c1a48c57091e0804517854f0e221ac4617870104aa156e1e38bb88a9f198c5008c20891f1b3c472915b0d6240da1a4cfb721c61b6498f84ff189908ee229840682df055403a823b02de0d2437f8c31188a3104386836d8d2a305a1a4c075069205bc0aa897c869305bc11d807513ba0bbe2038c4482f30f3c13c416f82aa08ec0b78629186e303462b8bfb0a421c349e984c9183905be11d815502f20bbc1a480810a261c34520807513ba1b3c652886b0e720c249ae920f0cde127c56f873702de10c400d8e1d04de345a1a4c07513ba101a177cc3b1822081c5ff423b93fe05e210dd00b000505e603a821b13ba05e401b8966843705540bc803700ea1b3c27f821b12fa3114567870d11fe220210dc17909fe055401b845303722b3c50980b30ae6149c50641b98d9e22045428b7e82f347dc03a839d23ee4c7c0aa807526fa523438685751a36438a0aac1551e5a086c0dc8179042605541a48047275a14c424a823b04fe295c2c7423b8a62134c78088e124260edc2bd844d0ed2249c177868519ce09c4165823a8693086c0dc817902aa01d401b8349188a305c6208bf5180e1c3436b865f12b10d262ba80370ab61bf449486430692084c1c08391072622343f2836c869300dc10985750ab6190c3868513119a04b452b92370b1e48141a4849f156e2fec6068ab516d1086e46a817883730554796817902aa06e409dc213010214ec0d185d5034a04ec00c821b1e821cda0dcc213008e4eb429881b9092a02040d1848f0baa056c0988c5b0b1e02542a787c322ce086a39bc081056d156e367934b080e156c62b421b8a76084c04081a302b6233418b8ce682f3055403a891704363cb49b9870d13a600dc36787371456282c4fd8a1b13ea0c2c0bc47378d9e0d9c5648aff15ba4d2c441834a84370554796821a86030b74538421b82aa245c528873700ea277401b821b145e2db461088e70db6147c871852d1b65086e03a8155006e245c4ee878f14a21cdc14083350d9e1c346298a2b14160da450d89f50f66026c9ec9093080e228428983010bf609bc74d821b1d290c063868301144e484c1e3957c98a701d40aa8037122e277438686cf10f6101c3bd851f030a05fc5f78aab278a2d72528c91700ea055401b8a50965b25242034a5193ba259e475934b0f1e101c12a8c11079e2ffa48bc1551e5a055403a95b3006e274c2298a5126e612fcae3852d04220854596852d1f3e12fc37a891718a6259a596c70d080e2b2450589fb144e09045c54ac986ce147c5794a5191d629423c7ca25182e311428f84068cf709bc76394b521e5012e33d804b23f513fe18f953682ab0554564807509fe4f243148b9689ff0554564807509531eec1cecb2d284105560aa878f042612a42988047275a30d4210839d09e112a627f80752792561c41b942b0952145c665caf306c62f1241bc83715dd1e3e44884ff8f1e13fc5f2c2130a62290a5bec6cf0dae1c34816920f10fb0e0418488cc90f31c3448844ff80ea523456481550f1e1036a10865d09fe1bc4206942b0c12438c2898ccb1a02286c4fa8a0b144228640f8809b1a2113fea10865d0d9e1cdc98f937d0e1a101c2898ccb1436285c4fa8a0b01360e2450f8e73067e13fc816478f959201d43c789dd0d9e21e46208b6317ea2ac404d87390a761dac6db8b7c90f31e3c0ef8be510fa2b2403a878f13ba1b3c98f8c1117fe12a4289834910f22df25f2c87d159201d43c789dd0d9e1c34203851316fb084c39c808106120c3c2ea920f1c3a127c8ed487d95922df46068bfb1a4a12a23c7cac9284201d4a4686cf0ab6) (q (ReplayFast.packedGroup 6 0x2d5433281b1045e010c2338c710d922c1a2b9d1eb0085156eab084670a264e622a7ce9b0c0e3aaa27fd2150a5a0db226bd283185512a602184b90d41036616080d888eb19744a6446788920a541e38cad0bcd118625c8a031159110654c8aa515462aa455786650e262c121fcc4b907f21a9c10683a310990fe69db84b90d4e54342be84bd063603521f1c6d10c1221721e5c4b907f24aa425e86a700a211043f3439d9c6a24221b6c44909a60f9c8e6910b03e6294a1a4ca9b16ea2dc45b985210bae4a1c0e0920a8453112423a40438bb2010a103cceb206a551202fc047275a127c2b0869f10fa4142021c04300be20dc5f982070692055411e8f50840f146c5f7405f8086017c314862d06922bba02fc45300862f0441b83651436017c5e086dd23ee2fec386846717da2324871405f83be2ffa021c0430df61bfc31480390cc60554367824b00be47dca53839d17a230dc2e68c1d040e315c2458bdd04522f9c2d08713064e118c606420788762f9a02fd5b30951010e1f1805f0796198c0aa823d008629d410d8f3a80870f2c230866302aa08f48fb945f1e7602a4103941f02aa010c37885cd092e2f72021c66300860db2230c66302aa08f461d8f3b081b146c61043cb82aa092c33195b308c20f2c0aa823d1e76135c5f2840c89af077c37b43cb82aa08f43318f3b16b240841e783ca88c356cc3318155047a315c9be8f3b0426144c9d78b6d0136290c11e8c111f760f3c6d7902287c7017c1f1870d0cc6055411e8f3b20422e0428983c70d76081c909871902aa1b3c9d785850d0e3ad404d84610a5e2d7a1f1c70d0cc6055411e8f3b2042144c1e383cf079613e4278824b00a6135c3dd81328797561c5a087bb1439017e1e58abb00be18a40bc8ab680bf2a8c1b289f500be0d8c547815517ca2abc331823d1e76146c555405f8cc6055411e8aa9079e17b44208aab101e017a1e5c3e30c5218b41e5448f8baa4bca1f1caa306ca27d41b1870d0cc6055411e83cb07c6119c5578a011555119e9d68047084f158424f8b7c87c7198c9ea8aa887972a3c8fb8ab6877710cc15e865087371c34584437b9362476a103cb19040e214a1afc03b00e50c7626983790b4105ce2e6882e82df146c5e2415582aa01d40b7817317ea2d8c3338c31006e2f84389830d9402305a0b7c17302de01d49e4417388a6055418680371e5a2be40b98bf314022fba0b9c30d006e05bc18e8f2d15f2114c0b98a0105be144c5028b5d15560904381417382de0c340aa81731e5a00dc57c80750d9e2abcac08b6128be020c2d280a8863b05bc1868f2d16060c3401b807502aa05bc0b98f2d063a114c3868a0115e50c76367958115c62c7459f8a950e1a020ca2f82bd2a8a2cea186c16f02aa01d418e8b970c5220dc3318a75061a0d8ca9a884b22fa21ac4c9430d861a1c4c576430d972e29d4314866306190c760b78173063a1bc4675898f073202144d886a50fce103c1308ff91e250c760b788370cc6055453a81730d9e52c4386885d10f61fec18e80390dfe18b435091992762127c219846715c2026c549431d82de52c438688370cc6055453a830d9402332a151c8a110d60a8ca00423b8b6e20f4422936f245905ce11d8f2d02e50b861f190e282e708ec0aa816f14ea114c4488075108e07ec41b82072b0e086c87183bb0e021c441e388810a6a484c41d817285bf101c3248f3a847705bc0aa8075047600dc22982e1006e2be416f851b08a61b3c3af883d15e62d749828c1885c330ecac08c330e1a2e2a16fc453035306a4203943685ab2bec1b18bcc847705bc0aa845314ea32641af81a90437146c66541a9880e3edc871416f80063cb40b7851300060b540d4821a82df000c16a86f1043601d40b7815504761b3c4ee808505c20b7c99a830c85c31bc46758039063a0b843e7430d90620b7c36e8cf085ab000c796807502de05542ed807502de086416a958b05bf2774871871317c10b564ff821b80063cb40b78075291905e611b803882df000c0b7817904de1cdc1ca89af0de219ea0bcc00302de05e4289821b03531bc4040873910be07d461a826c82df000c0b780390c52187c11b8c4882df000c796815500ea000c0bc839b0a360b7c4ee8bef0087146c5ae851b17b6306436787130ebe20f43d887bd126e21ac28d85210a2655f491683c7084e010c9098c1d0bbe0b5439383810cda0dea021c6cf0e261d7c41e922d047e55f41e580430f621ef449b886b0a4229040b787a1124a066c2ef83270ce219cc16a830d0351109e36184f118010e6e10d807505be05e4001815506db27745b08c3317e62abc04d8f2d0db22abc28986cf17be1c4c3bc878d10f655f44e38c050ef60f1c2638bb909ea308c09281ad03990b7e18f8739043705e40aa941e82f3000c03a8179007200dc314823703721bc46e0959d0e4e126c1cc8b0f0e7250820dcc629171905e603a800304360b7c11d89dd02f2055436781b90d621b6c36e885d07362fba16fc1790436000c0aa807505be277436781b90d621b5436c885d17ee019c62441b993ba1c0487183bb078e27740dc8bb90c110b7e4ff821a82f3055463d821b00062fcc0bc8c3306da08ee18f823a82f32d840bc8427180a1c4435b855b18450ace1ca867b135d086e001815508a6086c159836d091e1c4c35887011112) (ReplayFast.packedGroup 6 0x68c0df82230cca3cb45b688e3006e25dc440881f10121b5c23a86650bb2092c0aa894716b62d7454c8b6104a212d47ab856926f20f1c81e8b5f038243a2111c1bf11c60d720dfc2710cca06fc5ae851b16c106fe138866502d200dc1118f2d16da25dc0df8881103e2d7c5ae8b611bc22d5a138c5d90346092c0aa835d04463cb41b4851312c23cb4343861920ca0f9c4468381015e52ec0ad871b04e609c43fe882886d300dc231435d834600dc79682de844717640d1824b0445039e61b8be701ce30720d1c1a305cf11d48f5845284f314d425441bf95422a744688a9f119e0e120d1c1a311c600dc20381be829f3cec608896312be2db41b48abb17d609e4121823f0f6a1c4c1e68733024e053a0dfc0371e5a118a0d1c467037e1c641ae85850e1a1bf4289828102d21b4419a868706d202043d8887b111a302c3d981a3103a1dec1738aaf182a2f7c16e8c2285cf0be428d8c1317b624ac55581ad0a960e1c70a8489235a0b9c07081ca86bb1c6428984a88447185c0aa41bf806e12f41ae41a3837e068c11181a0897b144c79684a98b42099c3c8854488cf12a423344b997622e7ca268b9a895300dc2034467806e119c1aecf2d187630841ae8c2e88cf00dc7968c3b1842280479d9317047a13fc0aa438592ee222441a887f1ff61b5c3908569094e0e149bc859b22663cba231cc3b18422fac073c7131401025e259847101ce10cc04b852f1276073a22ed0e32042144ca394441889240f432586c72216477c0f994f086bb1c445004337a6aa02a2181cafb06ce289a16ac6f510020d5c1ac827311950a761f380d9086209cc0c6c4f1031a13e2117ca2b06ce2bfa10dc97514350746269844506f2140c43041b9872203520d7c02b0662099c8b7416fa0ca18dc90c40d98bba0a72065c1af164d02ce2c08dc080bf02cc29285271809010e02f80390086176406593b50d5606e2065c0d90086017c37f86290da24ed45cb942105820f9c29a861920ca185c1d48585019604c4263849f06ba37d47e684770bc610cc87c852f1a95036602f86fb0dfe18a402186d102de03649da8c57186e11d4606870d10ba228460e8463066e1c820b7c05f0c522f449da804281b3017c31484a9172e1eeca10405f82de144c06c805f00860b540e88085045e0c0c10d941f0c2e0f9c04083a9096e12ac415858703da30d210dc21b14e910368f58890845f010c52d822f0582103435583c2881b18241b286dd2842288450c8a1f144e0c9c66f41d183a2103461d42d582de010c16a88e283a311049be416f81b21b74021816f03a211d4380888110760f8c233845c83a3036436e85d903a24c74114c94721c5074602181d1045e021406c8363106606cc3608609097a192c22183bf104e035439581ed074e08a418f866515b9074606c86dd00be3edc0e890e282df03640b780a90cae4c7436e90e2845f156c117889082df03640b786dd008606cc30490e30dba1b44332870116b62d5c5af85e1110105be06c805f17d61c4c60886dd02de30ec0d881d18cca2db20b7c04300be0b049be40d982de03640e843cb88925582181c513294508a641986d521c5074618181d10452250436890e30d6a2a8c5df81fb178e2d341a641d180860c0c1e581d10892466456683f98e262efa1e5c5d916ee06cc021430380be2f520e8c4c31a4505be02181d102de0b041e188ea82df07445e7865702de2504691422f842612e495493b72a1a15f440241d180860b040e88043058202140b7894100be010c9be83f90d5608bc566416f80860f2c02f816f179e195c261804306061106160804286074df42bc8edb1d9e1f8c566416f80860c0ca5887bb26f903660b78bc880bf135c06c805f08821c6436886870e1a1be4589838317be28045ed44d78882017c06c86651245110602f82290e1a2f245008bc48693127c95d42298cca2d5202fc05f0a26010c06c86d108c208a41b285de8453010c02f82c103a333b450b405f83a20d941b1897710fe3fec44387411102010c11480d90e1a15cc36b86d10ab611d426b805f0bad074602181d100861b5c386855b045e438a114c22908820d24ac3852114e90d2606c8229088225dc440870d06920d8c2b9d3d915b90d2644488351102207c404870d27b20d22114c229088316942b9857501b21b445c987a1088217b444b85ce8bdb2f7c2908bd88aeb15cc2ba45a581b2010c368855b0aea2d042d285df88ea0b042ebca1913ea225c51045a58aea2d0402182c1142d15d636b870d08ea438a2adc31f09721a9a213c28b229d102610993ad0f5a011a114c04303a30b0444840d98452010c06c842708ea156c0e885a5080d074605484750da20744335840925222d5a2adc22908ea010c224855b0086112411484750e1a1b44203885d1fee2c64151919915bd109e02184270aea169628992148aeb08a41178406884f08a411787a1080d0366114804308ea03641e182d5080d0366114847501b10f2e289921505a9036606c804285ab0b0447540d98892101c289956101b223ac1099205084e16b2117c65d174108a6021857304521b441e5822f06c64d3c56e88dd015108be2ec8b770e1a29d436b81b10086438c2899215178508a6021870d089246642b9822906c64d3c16a8add070619946464229808615cc2249199045229d436b870d0da2))) (q (ReplayFast.packedGroup 6 0xbc2e98b1481fb015402c804b16f222fc796820501fa0e041c88191063e10da0c8c6d117f22174450815b1af62b6c5468d470a3a4fba0adc48720a103f679680fd040a22fc0ad405f80be22c4a5d8355218e13da0adcbf916f2017c45894bb06aa0584863802b15fa13da02fc6d110ba22842ec86c729f6431c27b83c700be0bb462a93591895012e02c815b00961134091c17307260344269841106620d540f389bf03220c7c93482ab187e10bc1f784ef1002048c18141e78162079a0b9c583135d056e0b983950bb2056c09e81b7241247ec0158423073e3e8415d417380b205ca07ec31f074e1aa407e821682e73cb4198835f06a9012e26986f504de17341bc844d02e64f7402582b686bf53ec458433384de4ee42a98ec6818309bc37a8ec70cf652ec8c1855880a3030422184ad00a105be296816e8663460c5b7815a862f19ac605418f831e17d214ec6d10cba04ba132c26f0dea006c03c83ef22de0adc365925e82230ccc088825080b348c402c805512b9016602c826504f3084c79680810a7604ee09d848f0349099e62a861d1895063e0c7884084cb3cb40408265063e27ccabb843684cb052490f80551872176428386d118aa307c625812f18b10526040826f1eb21e440a48884844b1c34a7a41b99e06142a0d1c9ad094d068638683b8831f203c273412f8e1a19bc112411f98724c6c60740a58da21e2c41f8c550bea312a02cc20b00b2029409885d9063e02044ff811f049d029602c805502d20a0419a836f0f721d2c0d080a51e5a0b7c0b48281025e0ba4040861707ce08142c28fd106be3902097c13104de1e4409783910ffa14d414e412f84de3b1ca5d818f04ca13c2052cf2d00b204c405281a105be01540b48281066a0dbc3dc874b025e0ba404081a3040a161418b41a38a6a0eda097c12f02621bd413788490c25068602c812f026201540d081b925ae111c40081a283730b7c2ec8507025e04c436882790a6a020483283e706b620a436186cb04ce12ac25b83570f2206e213cc12f02620b7c13281d10e124b5c12682050f6220040b984331ff6207486e84c70a8e0e046b089cf1a99068602c812f026206841ad83310347099c47a41a180b21a140d08535010209e41bd81a311620ae20d1c685025e04c40d1437b89aa13b44e141a3810214d41ad84f1005e0c0c92b81a283431a14462405980b20c7c4f985d90a6a02044ff82b92aee099c7d0837a80b3186402c82df00aa05a4140833506de1ee43a58f2d0a6a020490481a50342161410280ef05ee0ba418bce410b2e3ada17bcf59062e0e8c33f840f05ed016630c8535010206940778535241202040d081590bb201641de824f078200bc11581a38346194a1dec53506ed016602c84f906070f7430d803085bf14dc82e426582620f84276880109fa0942126cca708ed068e8098265278d056e2698776829f2d9c6d0405f8da255f4625405580aa017c2ec8019004e093c7668154812f25fc4b288d9124224d416e893080bf01540a789030cca056c02f809682b701540a789030cca176400c8027049e031c0618025006e3c04099815502b6101c4c4896482b7144c90c414f80aa006401385d9034609340ad82df00aa240c332814e85bf068c02a8f0100aa240c33280c7018600dc2c38931135e1b4403282de8347068c2ec80550032009c127815a829f267402a80978122030c04a80250032009c49885d9049e055401b86db0e02220443f881307c615741718b4f0ac20e541ec406592fe146c4c089c511be0b744ef4055829e0154332835d00aa019423a855b08a501562388055029e23aa02ac065029e00dc23885130912015456485130bb2092c0aa835d0dfa1b449f68461045e327c8118b8108ba21ec1e386bb024a1dec4fa80971441015603285d9049605540a78ec109a6417c90992092ac20f2c9b983c708da015421980a90b660ef410a83a113fa0c0a244c14f00ca11c42ec8513091205be1f3816f18ba4862244c51302aa0ddc127802b035e04cc66c427f89a64824493827e88e300dc79684071842088c5f542e78da24222032c14f00ca1994173835c80cb3cb403243858e264fba032c065029e017c032814f006e101c2d88b95182101960a7941f070a26bc2b08065006e1b443048471155e308c2fb8bde88e318244d78561006e1b4487c8a011e76438c3af87b1093e08f435986b5107a20740aa85e7078e11c4219854718250e160a7941f006e0e14233c40718750e1601b8407006e053c03283850da22aec61782010e221a1c4bd4385880e28ba1b4ca2306ce2bda032cf2d00c90d76505836715b9019626980650a26249c904814f0bb209fe02a802b049e48540aa425184de4ee20dfd29514464c2450d4065806e101c032803716da4d2c44086d10c6613fc0544065829e00dc2ec8155047a125c9ee86d5049e00ac099806523f5053e2ec81bf029e092c0adc2c102a9053e0df85d9029e0b0446a89dc829f06fc128814f0a263cb410985ad240a12540ad414f9e5a053a128c1bf0416084c12885130b5a48142bb857b110a23341c888030ece09c60aa848f061d09460df8ec1029f00dc20381bf04160a040b48037066a053a111c6db2ab5082e02393ad0a6212541058f2d02b7084c13f858f0f22056c69e420ba75a011c24a857b110a23341c8820a837f) (q (ReplayFast.packedGroup 6 0x15a45b588a1114e215441a930917fa0fa42f891770b6a08ee05494c30949053e1748ce3288621743c5823b114221642438c0b094e2e140a78d43173a09746554151829a2434a3881510b8a09144e0423b9b4253040d78d9a842f487c00293771b16141c0028d391b1e085c0a4812f1b01085e0028d8f1a7215a43868a7f0a3a4fbc56a4031a7be0fdc0ca8030840b19e405441f1880e118a0f4c35d03cf196c05441af8b7617020d2d0350c9906461e3917682b7134c0ad417390b209720b0c4071ade32cc36c955a82bb1b6c36c8d2a82b74f749fd415381fe18d4156955682471b4c60641118e1a1c446aa40ed849e3e8492f405586165122002d21f00aa2574796800480e355740d24005a43e015455c8071022214ec1098757243e0154088807105822ff4331821317d214ec62c870d000a2c043688c5501da312c60f82dd185a1dcc482411594ae27ca088cf2d243e015408a800516020a9414f8c590e1a2c043108c4b0da22dac3328110822b487c002805516023cb45b58c5904821c345b5866518721b4455c945f10f62e0405488230b6a1aec2db8c4b2332551421982bd1212020c0914071822a335c038411196d62fa4088888f2009045690f805517d21c4c55c8b6b187228b47968c5927b220c40a941118dea28e2038d21f00aa01c409b858b00aa487c0028b010bb248d41258b6b04823b9a038c071243e0154088800515722c042ec923504962dac120811518b21bcc7608c2d03e22fa40d68f68822b015490f8c55000a2c045b5830b04822ae42ec92350da21c3407682cf18962ff437a87190e1a0c2c32e86d106961054907883d0152127c08a80510b5642042d94153976e307a038c055243e31540028b01187228b42ec923516d63cb462c80710e1a303c98a815a80e3015490f8c55000a176491a8c590e1a2c045b5830b048217641258c390cba1b4420a80a900e2483a088c15d0222001490f815300aa17641258b6b048205843798ec1185a04dc5f48ab90b1607c40d68eca82c3487c02a8c590e1a05746078c550cba01320aec52d02a7487c0a9854082b7115c55c4153a43e01540888c5500aa487c61c865d0a2600143688153135e15845168be9070a2ae20a9c5d9049618ac32e8c390a2631645b58c1f0ad21b84120830b08aa02a4038887282472ff4090d049185901c660f8c590ad228b424f84a117fa0f9c1b684790b0a452c7c583a500e10446002921f00aa2c02076c65d01d903f6386939102f61812076c62b0dbe19bc11d886d0d360a5c21340dda45641545db40c1a2de41d42058359019e0582038cf7b0302387a02fc53320b9001e9f68a0a800b0154ad180072b66001202cc1ad1859001e90f80551e5a001c38480550bb2141c6078059009b28b455c868b183d001e2ec805900be487c79680550bb2141c36887090ebe217441e88451142312c1338c5518b248b4337933d090e03b46544005800a016402a804d243e001c8f5858b197630e460793150bb218f4ac48288809b001c002805900aa01c437a82b3243e162c09b86d10bb202ec2a08cbb0dea26f40d7804d05a63ba4060856d07021e6a026c585009901c6796805500b2487c17481370b16099c77f4007800e01c418f83a7137e0e4421b40a594ba341c1008aca80e30164002921f00aa15042c581370176001c7708a3f1b72487c05d85d90a0e1814607400780b200140388a77014a0c7c79680b101fa001c02c921f0a8201542c5813701760c7c775868905020cd477680ef05d6000406e83150f521edc1b540fda3be136c1d081e9015d029602c902b14ee07f4002921f0176150409b80550b1636e403880a50de626bc0b9885f035e15843f582cd18aa0b5c4d08ba2814b01640fe8005243e02ec2a0813700aa162c03880b11dee16f405286f504de1734a389565100201e47ac82f707463b1a052cbf91b721b440528b851616311c77d88e50cde33a2038c00500b2015490f8541017604dc2c5804d1e5a1612026c9af040a3bda002d21f23ee0012025c1210b85001e1c98436800b001402c80550096013402c80551e5a17644de8cbb0da20ba443d885d106a228400384d30f06557c2198ebf1ae62a1c6a0814f056a2b5a026c04b0dea06bc1f3826506b604443a4404b9976012c0388f2d0bb226f4368885d11420132038c5d900bf51c437a81af04de09942ee8031049e044415b84f3084613da025c5d909a6319c51985510666012c37981730b11012e6338a330aa20ccc07283b70bb226f465d86d105d221741ee84231142048c228902b0f4e012c53d84a714d9001e174800718b1013617482050ae2001c5468da31a8e33a428e838a80972ef46d08da3080a366a002c05900aa012c8f5805f072618c45bc85d9000a1bcc4d792d70a0e15840fb80af06b220041fa8153124e01342898479093e1b4487c8c38800b01c40688b79040a4b5c20883930da2176428383e7000a22c436394fb187213c40f492c30a262ce42154005819e0014a5d8355162a13dc0ae829880e30e4c37a826f297652d4132937480bf47ac3188b7900be0e041ca88bf0da201c445088a710ba20d432e8d771516368c6a18bb715b101c6102815b1af62b6c5468da31a8e1474449405f9e5a01c431883e70bb2141c5bc820500bd01c637a85cd00e23b1a025c04b01fa03440678049089e) (ReplayFast.packedGroup 6 0x240268213018202c408a80af023a14ec03880bf020204b419190d10fe20e44a5d88b906a648dc2c780770b52337203bc53b0faa0c3c0ac8077105a10842f841018a76084c466839119cd02fe29d80bf028a040208ec00901821b3402640af822a011c9d684952a2e163a026c11d001202bc66b80eb18b21c3402640af801202bcae380af001202c4060813b07220e4c0ec413b874e295c1d38d2908be46a4a6640af8012085410680c1016202bc1c880d507da570c29687e5032e04f40f791c120ce10a2057c20d07da570c8f490c7015d04763cc800881df181453240c1801200143cc8c42816302c418f9123001102969b280a481630024058837104f20dc47968217243e02945c3921f0b1604dc05280c1177a2b6c67480e78136000439f876b01974ebc15d40c18e1a487c026c04d181d0296259826307d225ba02ac2130a760204796820b0275002600480a50182015406588e31e5a00dc00280e7186203bc0a8811d19a2119a073c009014a030402a80cb11c63cb40b48037000a0cd407380ef02a20e3408e9317274a438a073d34b111220d443f88131ff63114603893d182e1b5c9fe85691eae1324390913320724de4791838f05f203a4172909c819714d405d824b02aa12d41f384690e7e10c202ac0a501ce30dc01b805511c62d8460a8bdf0cc2088a02ac0a50012039c61b8161018200dc367951701964ffc796874518661bbc42e886b031a2d8402a8c3a831b1bbc5948b1716662a5416e8b3e81cf3cb4073415d8b7e3fc2073c0a501ce238c0b0803702ba1c543a2936507d20e34380888110fe207c7fd818d0cc230746068c5704ca13242e38441073a30aa0c6cb5d16da2da4a268b6482bb029407388e3006e07c2073c0a502c2030400480370d9e545c06593ff1e5a1bbc3a2885d140221ac4508b5d01ce118c0ae8c1882c300146208005001202945b18661018205844718f2d000a2d8c330803705dd05860028c31049600dc0aa86171e5a1bbc18640c1814a00dc004921f000a274c1b4941f1e5a4dcc4bb8889106a0584117829b01de030403a95030a8246a49248ef90d42127c9069039125a3acc2b4817b038e27da0b0d41f006e4dcc36b870d28760d720aec661289a19bca288af281f728b455c858b0136234a077c4b526ca0fa44cf921b032a46a436386c1105a11ec57340718e7e03bc03840cb8a6a0fb431a861926ca46a41bb90ef049a03ec0c69387105102960658009243e02940588c391e5a054408e9443276a02ec99f8b6b183e316408f8ad117f9054621e827d251a24542e291a904ea1fd406a82730f2104762e3823911e61e444d886a08177475c4a7876c8163487c0028c42814b032c004921f000a310c60f8c3905363cb462c8569018202ec9d888090a8202ec09b858b1dee48ac05880a51dc103069ff890d23ae46a436080c081973cb490f8c39243e03ac06540fb8a6a18644b0813104562b4a065d21f0012001407d80cb18b2487c9ff933f26ca1c3462a8c1f023e2ff42b4838a8197001490f8009019603ec08e8c59267e315460f812f1895047662c83ed1772315460f8c4b185a2ae45f4866f11e103ee5a29377175a2d0c6c78d8b1a720c2c38686e10ad204bc8028c0b1b020af433595451b0d032e004921f01d63cb40658c3881d731543308b6a819731640028c4301d602ec99f8c1f18b215a4386885d01964d9462a838b17f9032e62c84871602032c62a8625170a25ca075c005188603ac9ff94b7160103ae0028c4327fe032e5808c5516d60c2c60f8c4b0cde41cca264009a3ee03ec14c8f2d0372047490f82a302a202040b48f2d023a057401b86cf050205840c987070eca1c34330878b0f6221647fd826f166a032c3358d330c8a487494c8e4301d60bac0f28481001109be04085c727be09020b0c15d006e1c04440887f10123fec0b09403055634bc682826f1ae10aae330874d174a0b1425c4161806e0582151c0370d9e30ec619870d05461ec42038ffb0a2602ec49983ed26b2484c34342a3986e19845b0429981f6001461840fb9e5a47dc07d426f893a45da132c0a916d21a4c60641498d9e099207dc149037200dc08e826f071a315c6108c4d0a361c04440885501f622044049177078e0fa41f6926b0fee332214bc701110e1d043c4426f8372052408e803704de307414b8b5c84df1b5c01b851b0ad222747fe937907020cdc0fe91bb1172495c1d3411d8dea51c49b2941104de171408e8074852f1b5c38686cf0cc2101c42e81b1054633bc0a6891c84cb101c42e82a2829300140a481b9006e31141328c16829306e401b8005052e052414c80050556363469d8661006e0e6c50042ab800a00dc65782ab0cc2199c35f89e513c634dc6bf851b113a3ff49bc903905f219f4172911c85571c3465786cf21c621745008d37054634d214ccbab175e2e649908ba6852f06e401b8005188a0f4436b870110fe3fec6208c17289a15a461e86f51472461405442658a3615a41a49038837306e490f8c38837347dc0dc425186a249aa0dccf2d03710476128835714de04748b34241962a22c4a7482b8842f1bd4a08826f0b8a55920dcc217243e0a0419a8c5518b2307c1b586e10ad21ecc3b182651142228c1208809102e02040a88c0f023e48ac26481b90a1d0996a2694051895090660f8a2d0a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x65e9428193878e32fa0c6cbe70e2603fc2e385f1078e307404f8ff7181a05cc367926b101e1d1443d417381fe15ac04f8c0d02e63fdc29282c1145505ce5f3800317a20c9c36e8039015205cc62b8977080e0e0c44082a110e105ce5f380a90e1e00e404f8c0d0d9e25545b488f9058606c461b85791d9e1f8c6248bbb0b76307417184c90866191a0b0c003172d027e55b809f17f62da404d8155275e1d140b98161186e36dc5008c1c82e700dc0218c4102db0fb465f416181fe027c4aa8075000605845cb8245048e002204fc09f01ff02bc620409f87e603fc61b809f001a30ac0478c1c81ff1b340b0409f813e05b41f992130a62058204fc16d02c2013c1f98531026203fc9bd809f236a09320b6c0a9183a30dc51b83f3197e1b3c36d8701110218cc5b4408f8db60fcc65f860f011e127c219903e82c3000ca1041598ac215e42a48c2a800f28ac0018a1702b241340a88a27144a447c18f8007049627ec310825702750566001840d14590546382814f8d82486a0a2c5c5117240d42f94143858225f2017c6610cba2d8a00fc02f003e093a066d58b019904eeab58f82823f537496d94590ab1046e02d907d0439038602d80e120fa046a08ec94b0b09046e01d821c822f04dc099811709e10456368865d0f61044622483830b7a193c2b082bd10ce439caa5410b8006010c9e440698caa170201ec6e300d100d601a803d1c110416001948c820315a49bf84a681df0d8c60f40e3892a078a06fca25144e187451540db8a32145451140cd84ce310a063c2010b45007600e9522818b549434040c396022d0c5b540c1a3c2404c97640bf8cde1b8c7fd8843267a0cf4654406980d20e0c99240b991c6047a05bc29305523892012c025044231d42918c888163239c5b640958d4202549c9939b27e1025605885c7012a23cc4d840b1819e46ec2e381a4815f000c0214097a4ae1a8a047c51b270901de26486df0ad2145425381a3292e228445188a71012205c41a922b0a121674020888b07fe1d52032c5150ad2132425394971142229c404883528aa4a7a028c0e3145900961108a3c8033566c03a40058056006c12740038006009402880052b5e000c012800500a200640138065243e092403b92a900ea257203bc0030032009c0288249000a01dc1ca80b70be501de0288005000600640138249121a487cac98b23026a25744b2927f080d01960018025000a564c09a80c3012a3cb4032853d0426316c4ae933f1262164c4b28f5f0352268c28b8077134d019600180051e5a487c03295931646025cad8808e812f261409a80af12b90196ac98985026a56f4780808f12ba1b3c498859300ca438a028c097280a014204bc0511d12000a028cf2d0006025c90f80c3012a316c028895c812f000c002921f1e5a564c4c2813523ee3d7c0a6933f1646025c057c59321c5025e0a789da804b000c012921f012e501400240258006009490f809791de25741b388b4811f4a3c16c865913d500967968003004a00640998003000a564c8fb8f5f011e1b2c90f8091012a025a047c003004a00640578133011d02be0018025072a328a047c005243e000c0489593012a47dc7af808f0d86025e05795c30aba4cfc04b40af818a02e406380c31cd604d404a8093012216342af86871eaa3bf4066816d118d023e0028003018e564c06291f70052104405c80c31cd6487c09a8095004a024419a916f06b2023cae192a11dfe3bc476b8ec91dea0ba460d810b03b625947ab87fe811f031405c80c7018639ac09a80950026023c59185411df23f647f08f53020a3f9a047c135018e02e404a808f012656f478083ed098a1a1c2158eb51fd23f8c7f28fc11f9e0abc06f80db08f90016002893f000501de33781a1069e302a038c70d14024ff428d868d207101561008a70809b267c03a40098a62297c2ee83e509e1000e02a8003009a0024160815511aa092c79680af04a601dc1a9405580120154001405184260b0429d808104e1000e79680b1009a000c028815523524dcc1ae803700e202fa058c04d000602c400440bf8dae1c348718667043502c69b986d70e1a00144e980372b8a23ac08d90e3078e45dc0f44051800a013400189d305e20142038c513038a23aa028c003009a01440aa91a906ba08bc33093730dae1c3400289d3006e0024871851302aa23acae183770265000e00495b3009a014405f8009016201c401b86f90d9e085c1c68003262e03ba001c003048a00dc2e39177116209042118421082e16ac2b088eb026e3be47ec8fad0b624cec14340bf8012013402880b106e201c600193af047a00dc0028c4513ba1b5c0388c07026e39f400083b50a4a2842058c04d00a2000c0588245006e1be436786ef017e085c1c680c101df2e0c871878b141e285422d84b102e629a2060c5c715fa45da05fc009009a01441b880b1806e0014622811113ba101c3678005182e28a428f830113f1014600480a5000a0134622870d18822d8c3308c1700a2301c73e8949099203bc0a18ab080a30134028800900e314b413f405180a202940044051809a00240028c41000a2d8c3308c45006e2cb4259852d23820f0c10880510b1d01367968009018202c40268071042614ec0a88773022a339a038c04d0dea0304058928d122a46a414d94d30fe90136026800911aa) (ReplayFast.packedGroup 6 0x2fa203fc02506ca015c034c51d183d00c6012836518aa17ec0378c5900620334012836517d201a4012836500ae000c60f8147031a08043e98f15023e30b2034c069073207b439540698bf6000c0528069072e0e8caac807e80d307f4012836500062dac5f4871326ee015c0528069183e441c0a3851d1e623cfc4728f5329860dd45fe85411e1a0f9c14a81ba80d300940018fef02ca0312018c02506ca01bc62c8c55014a03ac0b88057004a0d940a0800316d617ec4ae8be90e260c9c0b980a9298616ec12e823110b621541c0833d106a21ac0c9818100d200c45fe84a10d3a0c241d3832f03fa144c8ad40318062486c4cf802b0d82537c1588dd283270fb40c0d33f00d105ce2e391772436192c1e383ed17fa10cc99f890682e319a405491bb1172091481a925720862b920a0c17106121a6c012836500ae06345f482010e2605020b8c0250bf6015c1b2800317d21c4c9ef818d040205040cd869917fa127c90d83e90d8211e4158873f05710506373886b10da217442286ad1b9e182c1d0833d1bbd01be012836518aa19bc0b8933d11462294422874100de05040b98c42828319bc37389bb0cba32a411e81410d3505ce012836518aa22943a0805703362ff44508855243605cc2da823b16d501be012836518aa17ec0b8933d1142215406681730152535c0374173914e20d44508809004a0d9402b80a50b8e45dc90d83c707da2ff4607805122b605ec2744171804a0d940b1c38317d1015e01280a500ae288c1b28c3880af00940528a2306c22bdc8fb80a514463054385913b18761c3461b8b610cc2015c3458aae820b000c5e44025814a000c0128bc880af14cc6024025804a05c402b866502e5015e0018bc5020a009402b816302e21b4438585130e1a000c2b4818101fa4fbc55f4181a7ce058a0b8c0031795058e0128151031d015e012800300ae2f4c0a8c0030086523202bd13b0301009602b80250e0a1c2c360841f0be1009602b849f004a04140a8800316aa199c5e985270d9e058a02bc105004a015c07392bb02e1061e100818c82e305440018bd317a21b3c29384a10cbe058e5df813992a2063202bc10500061c14385806d0d8205c42f985f10d52015c211831f235204e40b183a50f4d06060018bd482e31c2c289806d004a04140018187032606040b8817b032a000c0a884a117a1065670290a71c19064e89d800317aa000c0ca87a5032506563698bc283271c3442e9391106231848ad8c7c830f1c2c38286c1084617c20a8c003178100960a88105014a000cad883e926ca45dc2f886c10e0a06340738031030e00940c78039284207ec05482971799061e10083e90be245dc9b281950eea299c0898cb70a264b9c2b08bd303f6061601c937882a304140a891eb01cd03a637085690992145438686d327221814112887b181640b40eb80e91032120c17c8e810a1504160018a16814b406c05280cb145902960018043020a029406589f50006010c0828155275e286450d86f901fe282c04d82450e26061401c8753015106165058a1b0d9e171c8bb81a90c9505d62c58b2481cf000c4488e0f0006224458040cb832e406c5b58193032e406c60f8361160205d40c680cb181e162c09b8dc7253a202c0c280e717f906162b0933f12ba3b3c3f18c590e1a47ac1a58c54819705bc0c981972036307c0a3818d00062ff404d80cb0ed606e40018513030a061c1c48dfd1cce42341d187968197406c0c98197031a0d845808c1f028e2fa43898bfd0cce026c00180cb038a144c12a83890efa36ac38b41c581962ff404d8003037314b41c48e70819701140654193832e064a0d4c4331365065e0ba901b031a000c0218365032e2f2c09b8159251a4d945aa8bc1275e1d820cbc3650006010c4488bcb12360dc20bfcdb721c505d6001817502fe065c0218bcb123606a41b88bc2835305fc0ba8003032e2f145e68ced203606346e3880f11124d9cad99420832f05d40c9d01b031f000c5e9417f82ea406c001889117a505d680d836506c22c0480d800306ca31fc0c68c1f028e05d4607858b026e13246e38519253a201c408856110261dc43be850d07fa05fc8fb8c4b18aa2dac0c78bfd0136073c00081fd0f95063e60f84c9096602942158c43078e063a0bfc365031a01ac0c481fd16d61cfc000809b26822ff20bac3652036307c0a3895d1896000c29683712b660e2462180cd18aa36fc32e85b71ea605d40bf80791d92045c1e38894831b06341b28ab8831b000c551417380062d520acc129178503fe00188911459027e0b98c2b013e30340cb880b156e03fc51585252b9103fe07f81610006077c0c640ff832e202c44180ff031a05640a28c4902e6027c7fb8865032627ba0cbcbe701fe05640018bd1064e05cc615809f181a065c0d68ab6832f20843e08c68828b33ac0a2415997ce05cc6158ab7035a000c5e883270dba00e4054818d013e303426587110d9e25545b488f919ee06c43e087c5186e218c41185bb200205646248b2b17f506360b98c2b18ae2f9c0018bd107062adc0d69467183903d607a807482e72da40c680a917ce0b0c55b818d01521c3c0b980ff00ea08f45fd86cf01062da20c6c18d18ae1c3407f809f181a05cc3a28c1d0a2e13240cb8406831b03fc0b98075031a2da45fd809f156e4ebc04d84350c81)) (q (ReplayFast.packedGroup 6 0x1a48dd40318062015c61c41058e220d2a018c10516c2052c01c80a900062f2453a8c33006247dc61b40318cb600c45ef414b815e30c416280af1862171c55786cf16c22fcc03a823d17be1c4c0c88140820b0594001810518761b3c5b08bc9029602a45ef87791155052e082814b22ed04160a28b6100721be43678aaf01522f7c32d870f0ebe1c5c44187c7020a06b4611800317921b743808a7506ca144c51180b910a20eda082ccf7020905960578c3082970fa403a823d17e62d840a580a918761c343678aaf01060b0c5ef414b878e2d8461d870d0d9e171c55783e917e601d411e8140828f000c53a414181060eec05340d38b8e47849b5844f01a6069209cc66110f5015e9188056823f27444d286a28223153c75c41018b16010c73e40d19db615e4068810110361caa080c0d10af2541439584c1109d03fe20f917681a315e406880ff2a0a124417140ff8af22cc207dc0031909037e8f3807481b7000c51d40538a6a010606d8a250082001c0368a2c800f014c06d8a2501f6001a020c04100a6001c22c80df0a2603fc80c8a2c81bf014c9b29547008244ec5138053000e28b49b3888114161984088405380a6289406dc0410272036a029c0df00a2014c8fb8a2a81bf44ec02040538082014c06dd13b1459014e0528041023e00e43118145144d010602080db1456037c5168139144a03ec02940dfa7ce010651780a50081036e06d8a2f19ae010206dca2f27ce28b409c8a2519ae4ffc1f69295283e45dc5138cbf01bd010650e8a23143e036c2648041020228940a084e310124ec20a0c3cf276a286a080ca1f2762202493583c7122a45dc51386a10152127c33c810081bf08147fe40419456050450e8a1f01b61c6494a95471446010409c80df1459010622c84c90dc21c3445988af144a4d941f4921b144e45dc2da866f289a02a40d18077292e228432a93db0296202443b83ad24560ca4020872e8283287450f80db0e32288c50d81bf094220c408088090cd600cc93580a90322289206fc5d9143a551c51187190e1a28ac50f92950dc2036c264904d243e289c06f8a170b6e19bca2694971142228c43b8845068632a209cc5d902a1047e50d8a23094227d403a823d0cbe1b3c9d78a0b013636dc94c80830f160af43fc88b908e618fc0544053943e1b6c50d865f00ea1b3c1f68cbf00a6507c3808881022309dc50c405387da570c2968053022d03fe50d80fb81f64d9451386d901fe1c04443874107d245dc3c480a881ff22d428983e926ca507c47584b308f20dc48a5882881f7188c3148a2726ca2892073c0030109032ea7085f2819314c42d6407f8da6302a03cc0a90cf23162037c6df0dca351a028c05101fd01a604b88b8804705a401180e680a305a40734023a3ee008c62c816916d601a462180cb00ae01e45fe86670e1a31540378c4b27fe245499f8c0f00a20f1c144817b11c901e60b4936523d601bc625406980d2000c5e9802318b22fa41c1816916d6199436886e30e1a01e45fe80c91872226c9458c2d022a1dec44c80fa80f301e40018bd3004631645b58be90706199436886e300fe03260b480ca80ff30e444d8111185901e60018bd3004631645f48383064e2dac33280a929ae16e4118866b00d347dc62a403f842a0834675828f01a900c616183270dce16ec334825d10ae08c2011c16900062f4c02b91f70062008c62586f116d62fa40a2873529860c9c054803f19ea061c6e4403fa3ee008c0b4803118960514054800317a62fa41938b6b29861bc439a80eb18aa217c9578e8b0d5a37646eb86910461008e0b480310046312c378800321323302011c02506ca3154621802326ee00c46258057007e01e462c8c1f06ca19740a3851d17d201a40c6820112a225ec34b85611e220e7c1364079804a0d9402b8c1f0a3a15a45f48529114e20d4830818c807f00941b28c55188619749bb803f183e015c28e802506ca04e45f440698e262fa201fc02506ca31540118697188619749bb80311896015c0528c1f028e147401f8c0f0a8203f479a8c590de2217a01fc057004a0d9460f851d028e31542508bfd00461a5c24f8c4307ce01a42f2803f1e3a10c48198f3480d30e94799403f804a0d9402b8c5509422ff401183e7183e147437481470d1e1a5c24f81fd0062312c4ae803f08560ff42078f2100d213dc8fd84c7185a087c286406980a63ce43f69277033100fe1f3851d03fa01ac03c841d0b9613dc09281890ede3fec2538c590de2217ca4180ed1e31008e9bb802506ca00c4625836100ae000c0348bfd00fe137c08f8c1f220e051c28e8f5307ce3d0c0118f4f019210747a4828307561f843ec83d5007e0104739907b1d9103260a38f4f1e863d4c6df86e909be0d84709842b02fa032401d83fd1d921d1c27587d907aa133c1d7850d102a21dc192833902ee3ca2011c4250832384c7a4803b07561e743eb87dd0fbe1d3c011411f80d201fc0128365183e051c5fe805700060f9c08f81871e29047e853945909ed01fe052802506ca000c03f8051183e441c2a0946a80ff00941b28057031a162c09b8ee280d300941b2807f18aa310c32e937700d2047c6e8885c823f061c02b406980ae00941b28c55094220c40c380690b4501fe02b802506ca31540fe807f22b620c4012836518aa310c32e937704ee) (q (ReplayFast.packedGroup 6 0x15a433b866f0dc21af419585110232097c483406189a20cb4087405d80ba026c0e18f770aa23d34007c1e1213a1e7c007810d058e0df202ec45908d63abc07080451c71016e22c926f149e016c2c68499093601740e1846b078e038408c875b008a38ca02ec05d00c215447ba88fd1ee101867a588fd1e890176280909d1ee2040c0db405b88b207cc0fb805b1e120174740909d039a003c086809b0315016e0e081c30eb23b0c0508e6e8027006c22c865f094200ac33b86750b221b842b480550d121c6402d858524de150c0368201040607fc03080130b1a37740f981f7070637143ac8dbc80c3126424d8deb1bca023403083b10f5501b638c859100b616142a1801b08b21a24937865f094200ac33a866f0dc215a402a8dcb2966126424d8deb00da379202dc01b08b2197c250802b0cee19d433785910dc215a402a86891be2016c6e6859f0bd220c42498491103e379c6f68de100db0ec489794e280b71644100820303fe016c24984911bce37b41d8808d0919016e262926901f203cc6ed8da51b6a016c3a890cf1e5500ae34485690dc21c642c8802a80ab1a2438c866b0057302c6fc926f1be5006e03f801b005601b40388689137a042445083c91b0e356c368817280370154015817d00e21a242b486e10e321c342c8844529da01dc368865d033240b4605843b10620e043358bb701f6006c37688c301b5006e6288c9b03a2006c16a40fb8e1a01dc0cc8831176e1b442b486e10cba302c335843b005601c403f89ed01d2347203fd04d00a901de02a802b00da01c42b486e100ee41343448d87137a17ac18b4077805601b40be807100ee361c1e488a7106a2edc30b8a7e80ef4f940be405580fe01dc0388c4b02fa4f9402a407f80ee250c015806d0ad21b8407d8d0b00fe35f207dc6890ad21b8438c870d0da219740cc8c0b087620c460d8bb701d1015603b8071189600ac0368569023a20c44508bb70a520f240dc81bf1af900ae03b806d02fa15a407d80550056047441888a1176e14a40dc81bf14fa5464645402b8e321644224844120920fac3638c2923be00ac168405582fa173482480fb0dda173403680551bc2208440b861107fa4ce42954055a7ee15a4370921f039e32041c193f900aa489a0e7c5690e1a1b4432e89a1087608049fc8a34837f250c368865d02e603a467d41b983721b4432e817314e60b7c64141b999160b7c53e411d80ee01b4386881f033237846a740fb82fa01dc0388c4b00da15a431c8109114214a408e86d10cba05cc07d411d80063242084c0710e1a207c0cc8de11aa501de036817d00e219bca26829d1142229c3df8809103e20d46f08bb700ee042408e8d0f1aa6014c1e5411d823a33e453889b70d86230a08ec71909fe412452a86c113190426a2688a110121efc14e866f114e20d403b881f1bc2215403685fb02fa01c42b487190b22042432a825d27b604bc6fc8585088a45946f483ff090a1fbc3ed83d31bc60f9c5c741099a1a35449f28d8680db05f42ec83e9037e0b14036921b0d8e1b040e781090cde513445088a70f7e202441a8bb700ee04744c68a58823b19bc2b487190b2219549ed811d025d042690d85b50d8e1c649b282c507d215a4370870d0b22042425388a1114e20d45db81b90caa266c42e811d886637e4a1a811c837348c454041098a861a2438c9365058a01b43358c1b0da6487c0dc81090875073e0df806d02fa0b149b285690dc2073c0eb81ad051a4384335921f1929075e6ab8cfb00ff1954335807e839f1c642c8858502fa06fc162806d0bb215a4386866f289a37e445088a71ff61ec43df8809103e20d432a8de100ee33f20dfc17d26ca17640388c4b0cde513445088a70f7e202441a807726ca01c4625944d114e20d45db88a1103e37843df866f0ad21b842c88003037e0e0caa582bd1172073c0e2856c839f1c642c28d5b1bf2195481641c580a61b120dfcc85147a545c63a41b9990615ac64a417d837e05f42b4870d0372073c0e28528839f15a438681cf0a3a08044d0921f18c5073e0e78c652a32292a0e7d3f9243e28c20e2c8a1114e066441a8cd527f226d20dfc17d0ad206e40df806d198648c490f8a4b253a31920dfc17d039e14540e281bf10622edc9fc88ba839f01b40e78721114e20d45db93f9148d073e0368383243e317a0bec071132a05f40dc8c4b038a4ffc66341c58ad21b8428a81bf106222845db859b0e3a1a3429480e8837f20245a5417d80e22654386868919b62ea4368829d033210ec0b98c4b106231ac6678bb7149a03a418e8cc680e315a4386817d00e106e6386866f289a0a7445088a3114e1efc404881f110620d46f081b9176e01dc0df8ccf149a336ca8b8cc6837f19bc14e944d11421efc40488a7106a01dc5db944d114e20d40df806d12d626d203bc5690a2a132403b84e510ea16720dfd231148d06e6370851b02fa1c020d4c51b26cd0696018851d09420694357865f0d7243e20d2c51d21b1068e28084171f25066e0018bc483331b4488a41978c6a01d20cacaf102522a3a0c9c003296101be36c806e82a756f40a9418dab7a29120c4c1fb18fd00ae01584d8830f027c62a4181826a0c4a0bec51b0d2905ee363825a82ef1b0463741738e220b720b8c6671db105960b08b50829702543e440b7816e38c41488fa480d3) (ReplayFast.packedGroup 6 0x30b4266856300420bc4502814b189e02540434021800602fc061824b01f62f4c001825700423e040fb82fa81f7000c5e980b901f503e6001913b00a202140818c39131e312c0c480bf0142017c07c8c2d018603f2081c2130a0a0e9a07ec4cd0e22144c001856317a603ee5b58c430cca4c1431082e710720cec15f40f980be144c89d898f00a203e405082f10296028c04a8c4f285a021c00180f3274a2b3202fc003131e028489d805101f203ecab58cd705e2052c04a80a3189e03f402f831b060d03f654b8ae917fa29ac0548b37163503ee0858b0081f30c8454440e194ae0c42050d13b0142000c042872b01b716042c18a62818f4cfca8b93768143263c05f805101a2008c06380db00a6545c90a8bb909a613cc5a4810b22aa030c1258f9701c210bc05085e9074d038667081a31e3d036e0018189017e4cfc07080db06c6312c0c38c0f01722fa42648713064e183462180eb250a27841e391770151036e07080db267e000c0c480bf02ca298458080f780021c044748a8f15f62bc4576888109921d0c389880908fe0a9c093812b04a1038606d933f0006062405f818f0216238c380888117862efc404827724d6064405e40db8006036c0708c9701e7189c50340e182ca2c443118b0c81b7033c5048b00819f0d8ca5b40bf817e066a063c5810e5502fe0778af2816733ac05980d480bf44ec02880bf041e051c085877f0e5607f42b080f723c2017c0c240bf828e042c3bf83a70e561584681832300d21a8402f8039093e40ea04cc0230081023637193268037006c3fd91d2811747dc878954481132ff455c809b16d5021e0548bfd157230b45f48b4716d5015e8fb93b513510006000800300ae1be436780890116061c48c891f0e260c9c4808661237101b68f582f10215015e02b91f711d9015e000836300062462000c0012036256a000c00112b61c2c918805700da008c29988bc80db1c2c28991d5008204a446b4057a462008c460400180ae00044ad40658e1614fc0204001923e00040188963125e003c46b400180ca00044f889d7130e01b4001897880db0224045832707060dfc3e388a90e4226e2000c70b0a6614fc90f91f7023e10f40008449196900064a1956b026e0234043806d0146000474c809904ae0654020406da2be17e44a18087017e01b474b85ff1d3902fe4a18087022101b604386010c063ab2032c91f00ca258c90f808d015224641c19085209a250a032c1e71201015e89d895a804b0e4445b4023817e47dc012836500461c2c032870522761b0490d874500da14cc012836500461c2c2898057019e30846008b5d17de1c3436984a101b6031c55540db859220c2067c0570b2200941b280230e16144c06780db0ad2069206dcb6d18221b4c06d883500362faa06dc057094200941b280230e16144c0638aba819f015c5ff8bed0da603f2036c057004a0d94011913b18ae307438585130e8a14cc09180fd181901960128365004644ec012806518821b441b280230e16144c02b8c57183a14cc606847501f90196012836500461c2c826806d187a033c6228c170cde015c0128365004601942998c06819f00941b2913b004501b60128365004644ec32e802506ca008c826870b019e14cc06d806d00ee3062036c0570cba1b44012836500464134097806c81b705a409b8c1112262aec6108dbb0d15033e32e86d100ae00941b280230e16144c826861d0a66306462680fd181102fe012836500461c2c02b80bf151e14cc5788af3253a15a489d8b0280af00941b28057004502fe1b0802582d2009202cc05917d102f62df8186814304b49348400813b134c8934099942e0564551407f874207d203bc70d017e0452036c43b17c50176030805f00ba4eb4109851300ee01b40fb92ac80db018402f805d275a011c24a82130a2601b403f83a7109e0e5407c8c3480ff017402f806100ee4eb4023849500062c3a03bc06100be0174289807f013201dc4f940999e5a01b203fc05d00c2017c9d680470426144c2048c350e7e108427886c709aa4dec0aa85f1049501de05e80cf17660c8a036d3ad008e449c62d9387076d0186030805f00ba000c3dd8cca80c3017c02e851700061eec578800306c62f0a02fc8e300be146c018405f8006017402f83ed199624540a6405f8006010c60b405d814a507a025c04b196d016e8718003263d01563148c4a805715fc0f5950c80371c4c09c4013a512122a007c5690dc21c6438685910d1201c400d84590cbe128402a802b0cde19d433b8013071605cc81682770f6221ec21d90530a2a14741c388150f7a1dec3fd82032366016c00781a706e6070c3ac807723a6131c2678433087e157c3f9875d1332272c02f896c801f15a400d865f09421644370845900aa00ac33a86770e1a004c1c5902d0876414c28e83870f621ef443d87fb040646cc38c86890cde1dec02d805d04ee205428a851302e6003c8e9846b039a10cc1e380e102320eb40928e810a2201fc21f84c70aa21fcc27a855f13321d72007c5690036197c25085910dc2116402a802b0cea19dc3868013071640b421d90530a3a0e1c3d887bd10f61fec10191b30e321a24337877b00b6017413b88150ebe026404d809d0236003c030806d00ee13ec03f85511c2a106c7b9407f9e8e106c70840778a220ecc39e406d8e1a)))) (q (q (ReplayFast.packedGroup 6 0x335c1df8d0301c61a82035c8270041018e3268b8280af11d45b18661013d01165ae808f02b62d7a01ac07b00c5000600080e8802b000400a4027aa8a312a007c08b06c6009c0328c590136061c01a803115722fa400780ee806b01140458361008214c4385804501160d84020803501360d8c140895d0426011c9d6806b01c21f92022c0570502000c01a8983008901ae18282fd074d011604d808b06c20104918818706c6009c62c80a90cd602f499f804480af022c1b1802706c201049188c5901364cfc0c38281000600d4944827b189608d4337864d017a01169488be8804f0a0400180352512008412c954501520e04045836100820d8c01393f9018e0112013c2810042009c01a80032a7a08cc12c84dd27c1009e01a828100060084a9e823304b2174401386f1060a022c1b08041139a0e6429a805704260762022cb6b20122fa201ac09b01160a04001804505260a2c142833d00d600d406280a11f8500d604d804505260a14045833d00d60a048d4804505260a2c0458341006a3cdc00187d0806b026c022829301160d04148828100060bfc52b812d2b5a0e8c191961501ae03c47098dff22e2011414882931c32022c1b08e09006a071c03e8e1703a6041a03ec04505260a4404583410aa2384a035c2812a7207747c882ff20d9011604d804500d6494c140894501160aa403e80c50006028652b91a902cd01f6022806b073e494a022c08b06c201040518e2b06c648c403e80451896026c0c3808b06c60a045b5830b1f3a0c8c17f80211f6619bc62c404581460a0402280a104963e0a050c08b06c20104918828106c6030c022c5c5008a08f42f940458502028c715808b06c2010403e836324622574050809b030e01141858b6a8147026c0458361050204d414f82a50146019402080cf246a01f4050804581160d8c2e2921b17fa316438685c524362ae40228b6b011236b416740a380ca028c05b82810042022c1b1816318b1028e929809b01160d8c1b08281000601940208187019e48d49b28a8317fa14ec01884a12656389a050c02104c2209a04dc0a10502028c04d824b03ba1a8420d86148147022c1b180a1209a0a045b5809b26ee257400192892a8a02a41e28be911ba3162050c08b06c2010404d83630502000c9188c431896188412b824b018604ea04dc08b06c201040458363050210f4918895d01764cfc60780f918b21c3455c809b01160d8c5b582810b8e52fc8bb921b08660f1c0538bfc8137022c1b18281087a257407c8c5916d602a44b88be88117000c0118041011648c45e9408b80062a8c14086cf0df2042c0458187013601d441b823d16aa0fe4524409b8502042c001802300820b0404d8bc300a6071402b409b8006008c0208281058200c4085936503f61be404581870c5e14843808881013619845aa409b80061b3c13b8bbe81170a0408580031546008c020891b19ae02ec0188bc316aa14841788281021610f4060800300ea20dc0518667013605fc140810b01e600e465f83f10115019601180648027004caa24057a462015c140818f014202fc61c8563099a2ae40558c59051a2fa207cc021198a209a02bc057050248c405f80a100060d8c085942b028e246c2b180f9030e02ec5e182f116aa20dc33381d481f3158c28d828102160d8c001862f0c1e1c049bc84a1110207f441b8809033e023c09292a31785015e0508281246202fc2668003027e03e40a3851b0ac60e3c07980390c5e015c0c340f981420a0491880bf1872158c266818f015648c40c780a1187231645f4828d157102ae050836315720a04010838101562fa2070c1f901c1030600186d703f6243c0c940ab80b21662050c0a106c201040508363246230b2050c003178d017e617805f1856021e21e8cc5109e47dc01040618086309202fcc2f227630b402f80af1849017e001805f185a021c0308bc70dba008c02081df006202840188bf1009a2d7c55693af013636dc5008c128143021c1f4818d22ee300c98e81b0810f00e43148623184a309c9b286f101810186344865d017a197c612917707d22fc202fcc2d15ea000cac840518072018487140218042028489d805f185a014461c8563017d0086395913b00be2fa40508021030e014461c85fd010e07f41d28b01185a2de45b58ab900b203ac185800b1b86303c1a681c913b225ea043c0a1004201441d38a57025a161a028d13b0042017c02880a10006084c1d380bf010a295c096872b185a13342b081bb17d201440018bd316d62ae402c86e9064e06ac2cc8825067a0cfc3e3946919ee0df428980a9057a481405584650c9e11bc125826a80bf008489d80510142000c367816100be084c05f8087012a0d8c5e38aa316aa2efc2668661257e0d3204ac6db0d9e2bd45478add15da1824266866121c6227c1a6405f80420584367913b0142000c0a3805f017e02d428d80870e02220c57a810515b9021e08580390c460514503405f828e000c1b18b550142000c1b18bc70e2244ec01081610c5e198450080be804344ec02880a10006263c04280bf0312040c01086cf0216051c28d805f06c603cc3808bc716aa0bc4440871105922f02010c0a12276014400180850042040c18892b719fe1a9a010c98f00064c0c89d8b01227602845bc80f900a2000c04281031872263c6258189017e) (q (ReplayFast.packedGroup 6 0x845af866100c20034617870d00320d1c3c587f9005e00e465f8d150b8e0f1c1f4823d0c9a0af48028697155a05c45f8402f80420034617870d0dae00bc5af8019068e018401b943b001e008c2898af5008201340408213048e00a201bc6d70e1a00dc01c8cbf1a2a171c1f4823d0c9a0af45568b5f01062fc201bc03116be300c01ac521287500be0068c2f004200bc0188071182500be03080210d1205b4ae183ed0a5a065c1bb811704261eec01a402180322f1c6158c2d0086309401082f119ae00c4601852116be0034617815517e2199c20380d30071008649a83650176010200cc05f00322ab200fc3c70281006638592310a6614e40208c0300620064609401d8c3a015200cc12901b9005e5c88c4a8017002c052800b0de61eec00b83530015005e04284c1095e01aa009c43304c5002e00686eb0de2312c009933f0d8200c460f8c0f002e061c00c8c430cba05ac5fe8b6b080a02a455c81210e22158c0058605038225ea00cc6eb002e03ac6078c1f0992004c3608be90e264d8c94240178dd6303c60f86f317a61bc462580130daa1b0400b8c4300d217c405483c70e1e16ec3ca832717d1005e3758b6b181e307c018801700261b0400c864b08664ed43508bfd2b12127c019880d139100668f58c1f181e02a438784c927a62ff200bc6eb001e2c02009c6eb017100360108013002e00340178003003e47ac2e480190bde007465b804e8033006400e401f803e004a017c003001a008401740358df2003c0b08095017d00be01c805d285a02d4053401981be254c00c83f3009500b601189f48043005c1628012803f486c00bc0170026003403a801f0b8e192c3e6822d0e5a22e200fc003003e335c0068b832856012200fc003002600b4010807d001a00bc2e2801e805f00b401091d7002500b60068013006a01d2010c00300420072014c5d50b4d00868fb8021001a00a4009807519a622e4001801c80530034009807519a622e4a1680170d9e01f45c1800300ba051c41b816110ba019a00bc013006e01d400b8029005a057c8374017802600dc0178cd70daa1b0400680171172018c024c03900ba50b48714017802600dc03a800d206a537c1cb8016806f053c009402f802600bc00680f5006b334c45c402f810e1bcc378800d003f50b402e803900a22b3200bc1770e55004e0018013001a010c00f801702aa092c103821923ee27742ed809a802f042c0a891f70102005c29a906500fe1b0c3934017803e05440218143002e00bc620401f82a20b040aa81df0495005e00680431356026a008c28f19d61bc425d88030afe20aa006c011002e003478080da801b003400f801102f2034400b85830b0215847968043135602144be8c310e02222441a859b093e201200fc00d0366004e01c805d263a3cb402189ab04510046006810b01ce00440928017001a1be400f8003002600d43c18100806b000c2c08583110a01ec10780a30339004e0068155000a004409280170b06059c01a8012803f005c2c08583110a034441380ad002e160c0598581104e221400683a703fa007c024803900ba000c0218036803f004409280170ac2003406889dd13aa000c02189ab016d004600b85830b02158400680d10022055404888850026007c002809313ba081c04f882701aa0e9c796872703fa010c4d586c30d82193416580ed016f25f4ac58acd26f209a204fc07b041e0e9c79687230fa205ec18c819c8127005c006801102aa16040488013000a4ca400f8583110a00e402e8d850f0a4bcc98e809300f6083c1d3819d1e5a1f42049c0170b0602cc17040918022055400695be8023003406886f9013e02440498f0129fa004498e84c713ce060204fc0af002e004c024805d001a000c04f8037935600dc38040498b02160c44284490092083c41387ae80930e9c1cb80488147059c00282ba806f00343f488810d9e4c4c42e4017935e003401b80170e520b6c1cc84db02aa092c0028497109e4bcc0db815100f6083c2ac8ed10339005e39580370d86477c0aa800d0732005c71440379b8226bc021800d128e00e402e87e91599005e00281b680270544006c0870006005c0068145003900360068099002e0204001808502be00742e3864b0aaa112c15c8b0f0b060e641048156801b005c01b85130146004c00b83e905e20034796801c816b003c054865b15b9029e871800f0169007698e801c81471be43678003001e02fc0b081fb01ee2baa01bc0d1002e238c0518d15197e17bc01c80a70131004e01c8237006e004c50440a38132028c2e380a7814e1932055ca6f01021752053c1450b8e034432584492376171c06590f126d201a4166864b1322457c9e340a3802e000c6fb8087003b0074028c6f901790076a158050802f005c0508196802f4f74a8b8f0109a6034405092092426555c1f285ef002e0074aaf813301ca21a412481b508961c8c44288b9074e29dc81a40a18046014a04fc0390c72562a04dc71900be1c44871803919e6562a045c08b011f023c04d809f0e262f8a04fc00303f6171c5b28c490cc21b3c8718cbf1a2a0f1c11e83e917ee0504559409ba3b22b7a047c03116ca31243308039263a280460c408b801e47dc57d4021998a10f4427802080fb0fb4034807d09a647ecaaf936b05e2104a03ed1d70d821c943938f2d010a) (ReplayFast.packedGroup 6 0x12401c86e30e3e00f444b806c816702649d6800b0e49028e39480c9001501fe38687110096012201ec049030e001c33780ab007a4662031c543037500662ac801880b3157400c403d8892006201cc02d0cca196c33380b101520b14039401580c600e4051818700da1c4c018805910f600544078835003200f403a80b900d249ac1e386830d8e412202cc043267d00560558039002a0b1406640158072005416280b0802b010c034806d01461c4c3af883d0072061c01892512466090c11f83cd002a13842ca8026802b010c03484cb00da1c4c43d880f0f6220742a1863b08b201fc951802700b20d34093854d0aca521400a40638d5600e201ec639052a02ac1e383f30f0202c201cc0a3030e01b438980a9007219a400380ab0de23cb4393806b07020c9ca7287bd0f624ddc17a933e8073029c05480a3030602c4021933f035e4d940554035815201b4024803d000601aa00bc00f001900260048063007210ec01a40018002005a058c00118850116000804480430004010408980020222057c00119610166000805880f3000403c40ad800205d2055c0011895029e00094d68147000407540a18002562204fc001170d026e0008ba8812b00042c5409380020ba2048c001291d023e0008ce48117000490840858002257203fc00112ad01f60008d4280f7000469840758002307a039c00117f901c60008ccc80db00045f4406b80022f4a034c001181d019e0008b3c80c700045a94061800235da02ec0011911016e0008ce880af00046a34051800235ea027c001194101360008cbc8093000462c403b8002327201cc001163500de0008b20806b0004597402d80022daa014c00115d1009e0008ab8801b0004580400980022c42003c00118b2009c0c3400589a60062000c03502aa003437c802d030e008c0038003015e00040858c45000a00240188071182d00261098be525e62c7a000c029005a00d43a2800102aa08f401180070006003c36780370062084c29d80090e1a1eec41b8add059e217418488a1074e0e047ad85ac801300d40aa8023000e00340c98965010209141238008806f00a401680350e8a00040aa93af001a1be40c386dd007600e45b68bff0162128402480371b6603fc6d840498d9e01244884039805a00ec01a87450e1a016c000803502aa1c3402680230052001c0408039005a1644047803b0b8a08f437c81870dba1b3c8ec9177078e0144027850f0ad21e1c2648066809f2fbc2b38b5c809b00b4014803b0006000401a87450df2061c36e800f0d9e20dc56e8567009306441fd403b8b221be405c91d900b900e601680350e8a1be40c38623007206a4027800d184100e637c802d030e188c01a874502aa4ebc00686cf110600e45b680b11b6e0d2a01cc623009d00d637c802d030e008c003800f015e11641608031006a020401c936507d20b140478cbf015219a47e98e43007601cc3a387d907ae0f6c1d6852111ed00e60148023000e0b040188043001a1be401681870dba02bc3678057188a301c386852110ba06c40318972806b00a401180070582010c00686f9005a061c007810b03261cc49b28afb05e62bb2016c06d19ae00c400186f9001a003c36791f703262b7441b80bf0e1a199c42e851b276100a6014810b23ee02bc0018029001a0124001802902161eec0a84029800600a404c8081005a00d402183ed0a6a0ea421684930f7602044cb85e925f100d6016800300520264040804d048e0914006803512d231cc63b8009180a01c46364035805a000c014809901020134123824500020034367891b001200d401c8cbf058a0f1c5ea8b5517a200c45e0870d0acd00d60018029013202040268247048a003448d800917aa1c340168003001a2f545aa8bd100621b5c01a402da3ee00a6001800f15d5000600180af00c22b0c54d80010cb6199c56282c515790006001806111b600b40578ac3001e2a440268245048e02040048aaf0046000405d8abe800300340018ac700022b02004c2130a760024014405b8072003402d40638ad2305a030c023000e003400780af15762a3c558870d00c22a9c178936507d20b14113815d156e022c65f8149006101860578ab1001e2a3c0268247048a008c00388d900c200e406c80af1562003c547804d048e008c00380811552018c28985210052084c01840639532199c0068407157501860578ab1001e2a3c0268023000e02040068abb11b21b748ec917715520f1c1ef806100621484031841f15564aec264850f0ad249ac55b8067867e23ec1c74063815e2ac40078a8f0046001c46c804d00c200c4290800d157602ac0fe8aab24d641548fa4061842614ec055405f8aae006202ad2e7003101465f68aa902822d6a027c70d0291005e6728cbb01522dac0188be929ae2ae45fe8089030e1e2c04184a11216216411e83c704ba005a025c0d10031010e9f38043013101160188ab917d2378460f4043809e1864025803100861b3c1f38131049a10cc29a84f10d8e1b0c2638019001a1a1c29793b5030e015c3308153008a479a027c3e70a6a13c436184c70096010c00c800300622ae45f48bd3183e0164146856318b24abc2cc404b858205ba024cc93191e321c0388c788087028490a4037801a4c5a017d3ad03ee14c44c540278cd602a2010c66f004d00660018019185a))) (q (ReplayFast.packedGroup 5 0x740008561006a15a402a81a7011a006a00ac015015e128a00fc00700860004024401d800202ac038807b00fa015c250801d0341004e21c805a801b001c005c0430001001e0068689000e00040368013001602c2003c06d005a0034344800700921c3499f8039000601ac37183830f62381c3de873b0041006e001805c802b2f7c250804e801b061c04380490e1a01a4016800d047a4cfc00d8025002a092c16285c722ee009c00f8072802b021c18f91eb0d5201cc24f803d002900960558187010e4cfc01c80a9014e01e40d7401b80da061c016800d267e025caa280a9010e012400188dd00d50036007800d004a061a00cc00f013e006433391f7006d006600791f700510046001803a800301b438980470b2200440158019267e1d7c4058075010e01cc0348027006600b405880630001006604381868023006c03a4005800a14d402884f107ba004400c401b80da02640b480470e26021c0c38073004e0114002804b251600bc01680890ef6073400d81a708660162025d37707da4e0a022c027008e164403680990056158c2668045035a0d3429a882526ee1df401391f3024a02240e6403d878e0f3c01e4047806200fe0078003008e003201ed177016100be092805300a100ae043809e80330164a208018804b27fc04c4015809200b443c80268023044c0de8d090279002e00880430015004638980390da221744508049004e000c03583830079002e03485d9005a021400a800b009600bc02f801119d600fc01585b3080601d428985612546201c40e81ab035a009a009c02d002a004c2b08043267e002c39483810049004e01680150086012c048933f0026012c01c852e80c71e2c8dd87f9047a11cc5bd808280bf03340c38003015602c4035805f00ee012202fc01703be0292023c7bb014900be023802f024a406c2b78094808f406c00b402f80be04940318099008e5424017809c80c715fc0928003013214c417d898a80a300142794035811601442b18056804b00d42598035004a009c04492f700fe012c04c821301460e6403680631ce901fe01a92f7011201cc01284bf030e127c03f80270072012438b87b112161df47fd81cb267a069c05580a1015a02cc02a40a1a75a028201ac5af04260262003c007006902ce9c0807480bf4eb404c402583fa16bc25f8025011201cc059804903fa01fc01680270072061c3c587b10ff23fec99e80ab068a24448e88433014201d49c0800500bd02861e380a1122a02c2012c0b3009207f403f80270072021476793b70b5e061c24f84ad0f161ec43a08ffb267a02ac01e806b004a1bd4a0c818700721a7451c8006807b) (q (ReplayFast.packedGroup 3 0x3400380010006005c5f280a48003001c00093ff000a001c021809f00064ddc0054005800e010c001800500224ddc00c800f0012019a008c001063e00440118f5901020102008c00526ee0064005c075009200c4036843b00d5001600393ff0003005c8fb8099000e002c00b800700220534000808f007e024c00380ab00de02a40589377000a00d460580131d7d004602180068003005c00391d9000202944f4805e800300048fb80168003001c02191d901624ddc04d801d003e0004030804d08760042000c0070086000400f91d9013602ac058806f26ee19bc00a8c0b0156007c337800723b202c402193770136) (ReplayFast.packedGroup 0 0xca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37892 : (runProg 6 (evenMask 217) (s37892,get4 s37892 0) p37892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h64 h94 h96 h100 h107 h116 h119
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s37892 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z771,(R Z4759 u107 107),Z771,Z771⟩,⟨(R Z1787 u36 36),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2620,Z6731,Z2620,Z2620⟩⟩,⟨⟨(R u100 Z187 100),Z3859,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z970,Z4894,Z970,Z970⟩,⟨(R u7 Z1986 7),Z5482,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,Z6928,Z2848,Z2848⟩⟩,⟨⟨Z386,(R (R (R Z4191 u26 26) u86 86) u90 90),Z386,Z386⟩,⟨(R u71 Z1167 71),(R (R Z5086 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨(R Z3092 u64 64),Z7173,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4396 u93 93),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,(R Z5262 u86 86),Z1553,Z1553⟩,⟨Z2441,Z5855,Z2441,Z2441⟩,⟨Z3470,Z7498,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R Z4791 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1857 100),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2670,(R Z6804 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R Z295 u78 78),Z3882,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z986,(R (R Z4930 u78 78) u86 86),Z986,Z986⟩,⟨Z2044,(R Z5540 u93 93),Z2044,Z2044⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z6978,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),Z5146,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2254,Z5786,Z2254,Z2254⟩,⟨(R Z3234 u64 64),(R Z7214 u119 119),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z596 u92 92),Z4570,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5295 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R Z2479 u64 64),Z5871,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3531,Z7601,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z877,(R (R Z4817 u93 93) u107 107),Z877,Z877⟩,⟨Z1899,(R (R Z5405 u26 26) u90 90),Z1899,Z1899⟩,⟨Z2740,(R Z6882 u119 119),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z322 71),Z4019,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1030,(R (R Z4957 u78 78) u107 107),Z1030,Z1030⟩,⟨(R u100 Z2074 100),Z5710,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2955 121),Z7047,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z496,(R (R Z4294 u26 26) u90 90),Z496,Z496⟩,⟨(R u28 Z1349 28),Z5178,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2291 u107 107),(R Z5812 u107 107),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3335,(R Z7264 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4619 u107 107),Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5316 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),Z6245,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,(R Z7685 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3822,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,(R Z4868 u107 107),Z941,Z941⟩,⟨Z1931,(R Z5455 u107 107),Z1931,Z1931⟩,⟨(R u62 Z2787 62),(R Z6899 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4108 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1101 u30 30),(R (R Z5064 u86 86) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,Z5745,Z2151,Z2151⟩,⟨(R u57 Z3030 57),Z7078,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4310 u26 26) u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u28 Z1402 28),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3413,Z7301,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z4680,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1743,Z1743⟩,⟨Z2566,(R Z6599 u119 119),Z2566,Z2566⟩,⟨Z3644,(R Z7838 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z790 96),Z4765,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1791,(R (R Z5377 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2634,(R Z6746 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z974,Z4900,Z974,Z974⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4220 u86 86) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R Z5093 u107 107),Z1182,Z1182⟩,⟨Z2210,Z5773,Z2210,Z2210⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z7183,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z568,(R Z4412 u93 93),Z568,Z568⟩,⟨(R Z1574 u32 32),(R Z5267 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2450 u107 107),Z5859,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3475,Z7518,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3755,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z4795 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),(R (R Z5393 u26 26) u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2677,Z6815,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z990 28),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2055 u36 36),(R (R Z5553 u93 93) u107 107),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7017,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z453,(R (R Z4276 u26 26) u90 90),Z453,Z453⟩,⟨(R u57 Z1250 57),(R Z5158 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2264 u36 36),(R Z5796 u107 107),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7225 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z602,Z4584,Z602,Z602⟩,⟨Z1659,(R Z5299 u86 86),Z1659,Z1659⟩,⟨Z2489,Z6031,Z2489,Z2489⟩,⟨Z3547,Z7615,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4853,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1905,(R (R Z5409 u26 26) u90 90),Z1905,Z1905⟩,⟨Z2764,Z6886,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),Z4042,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,(R Z5006 u78 78),Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z5716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z7051 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z506,(R (R Z4298 u26 26) u90 90),Z506,Z506⟩,⟨Z1379,Z5184,Z1379,Z1379⟩,⟨(R Z2318 u46 46),Z5818,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3353,(R Z7276 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4636,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1717,(R (R Z5320 u26 26) u90 90),Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z6301,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,Z7791,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,(R Z4872 u107 107),Z947,Z947⟩,⟨(R Z1949 u46 46),Z5461,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2826,Z6904,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4125 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5071 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),Z5752,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3034 57),Z7114,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z546,Z4332,Z546,Z546⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R (R Z5205 u26 26) u86 86) u90 90),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨Z2407,Z5843,Z2407,Z2407⟩,⟨Z3427,(R Z7318 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),Z4696,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1750 100),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2582,(R Z6649 u119 119),Z2582,Z2582⟩,⟨Z3651,(R (R Z7852 u116 116) u119 119),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,(R Z4778 u86 86),Z802,Z802⟩,⟨(R Z1817 u107 107),(R (R Z5381 u26 26) u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6761,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),(R Z4906 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2007 71),Z5497,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,(R Z6944 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1204 u32 32),Z5100,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2215,Z5778,Z2215,Z2215⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7191,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z577,Z4541,Z577,Z577⟩,⟨(R u96 Z1584 96),(R Z5273 u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2454,Z5863,Z2454,Z2454⟩,⟨Z3501,(R Z7537 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4802,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5397 u26 26) u90 90),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2687 u36 36),(R Z6854 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3986 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1008,(R (R (R Z4946 u26 26) u78 78) u90 90),Z1008,Z1008⟩,⟨(R u100 Z2062 100),(R Z5570 u93 93),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2938 57),Z7031,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z481,(R (R (R Z4280 u26 26) u90 90) u107 107),Z481,Z481⟩,⟨(R u121 Z1276 121),(R Z5164 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,(R Z5800 u107 107),Z2281,Z2281⟩,⟨Z3318,(R Z7236 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z621,(R Z4596 u107 107),Z621,Z621⟩,⟨(R u1 Z1672 1),(R Z5303 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u128 128),Z6083,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3559,(R Z7631 u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4860,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1920,(R (R Z5413 u26 26) u90 90),Z1920,Z1920⟩,⟨(R (R Z2770 u118 118) u125 125),Z6890,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4055 u78 78) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5036 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2099 57),Z5734,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7059,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z517,(R (R Z4302 u26 26) u90 90),Z517,Z517⟩,⟨Z1386,Z5190,Z1386,Z1386⟩,⟨Z2334,Z5824,Z2334,Z2334⟩,⟨Z3376,Z7287,Z3376,Z3376⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨Z1730,(R (R Z5324 u26 26) u90 90),Z1730,Z1730⟩,⟨(R u121 Z2548 121),(R Z6343 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3612,(R Z7816 u119 119),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3830,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z954,Z4877,Z954,Z954⟩,⟨(R (R Z1971 u110 110) u118 118),Z5468,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2831,Z6913,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),(R Z4136 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R Z5078 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5757 u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3055 121),(R Z7156 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4344,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1458,(R Z5212 u86 86),Z1458,Z1458⟩,⟨Z2425,Z5847,Z2425,Z2425⟩,⟨Z3439,Z7378,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),Z4727,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1754 100),(R (R Z5365 u26 26) u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6677,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R (R (R Z4785 u26 26) u90 90) u93 93),Z811,Z811⟩,⟨(R u100 Z1849 100),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z6791 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨Z265,Z3878,Z265,Z265⟩,⟨Z982,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z982,Z982⟩,⟨(R u71 Z2018 71),Z5502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2899 u64 64),Z6965,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4255 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1215,(R Z5111 u93 93),Z1215,Z1215⟩,⟨Z2246,Z5782,Z2246,Z2246⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩,⟨⟨Z585,Z4557,Z585,Z585⟩,⟨(R u96 Z1589 96),(R (R Z5279 u86 86) u107 107),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2472,Z5867,Z2472,Z2472⟩,⟨Z3517,(R Z7563 u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4807,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R Z5401 u26 26) u90 90),Z1879,Z1879⟩,⟨(R Z2692 u36 36),Z6875,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3994 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z4950 u26 26) u78 78) u90 90),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2070,(R Z5576 u93 93),Z2070,Z2070⟩,⟨(R u57 Z2943 57),(R (R Z7036 u116 116) u119 119),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4288 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 Z1343 28),Z5173,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u100 Z2285 100),(R Z5805 u107 107),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3325,(R Z7247 u119 119),Z3325,Z3325⟩⟩,⟨⟨(R Z647 u78 78),(R Z4611 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5308 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6155,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3585,(R Z7641 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z87,Z3806,Z87,Z87⟩,⟨Z932,Z4864,Z932,Z932⟩,⟨Z1924,(R (R Z5417 u26 26) u90 90),Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z6895,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R Z5054 u78 78),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7068,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,(R (R Z4306 u26 26) u90 90),Z522,Z522⟩,⟨(R Z1390 u92 92),(R (R (R Z5197 u26 26) u86 86) u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5831,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3386,Z7293,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4664,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1736 u36 36),(R (R (R Z5330 u26 26) u90 90) u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2560,(R Z6485 u116 116),Z2560,Z2560⟩,⟨Z3633,(R Z7828 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3837,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z966,Z4886,Z966,Z966⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5475 u107 107),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2836,Z6919,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z367 71),Z4176,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R (R Z5082 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5762,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3071,(R Z7168 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u28 Z556 28),Z4359,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1470 u30 30),(R Z5218 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,Z5851,Z2430,Z2430⟩,⟨Z3454,Z7392,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),(R Z4745 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R (R Z5369 u26 26) u90 90),Z1758,Z1758⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6705 u119 119),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z773,Z4761,Z773,Z773⟩,⟨(R Z1788 u36 36),(R (R Z5374 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2623,Z6733,Z2623,Z2623⟩⟩,⟨⟨Z188,Z3860,Z188,Z188⟩,⟨Z971,Z4896,Z971,Z971⟩,⟨(R u7 Z1987 7),Z5483,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2849,Z6929,Z2849,Z2849⟩⟩,⟨⟨Z387,(R (R (R Z4192 u26 26) u86 86) u90 90),Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z5087 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z5770,Z2204,Z2204⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7174,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z564,(R Z4404 u93 93),Z564,Z564⟩,⟨Z1566,(R Z5264 u86 86),Z1566,Z1566⟩,⟨Z2443,Z5856,Z2443,Z2443⟩,⟨Z3471,(R Z7499 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R (R Z4792 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1859 100),(R (R Z5390 u26 26) u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2671,Z6807,Z2671,Z2671⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3883,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u28 Z987 28),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2050,(R (R Z5542 u93 93) u107 107),Z2050,Z2050⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R Z6980 u116 116),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4272 u26 26) u90 90),Z436,Z436⟩,⟨(R Z1231 u86 86),(R Z5148 u107 107),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2255,Z5787,Z2255,Z2255⟩,⟨Z3256,Z7220,Z3256,Z3256⟩⟩,⟨⟨(R Z597 u92 92),Z4572,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 Z1640 96),(R Z5296 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5872,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3534,Z7602,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z4818 u93 93),Z883,Z883⟩,⟨Z1900,(R (R Z5406 u26 26) u90 90),Z1900,Z1900⟩,⟨Z2741,(R (R Z6883 u116 116) u119 119),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z324 71),Z4020,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1032,(R Z4960 u78 78),Z1032,Z1032⟩,⟨(R u100 Z2075 100),Z5712,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2956 121),Z7048,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,(R (R Z4295 u26 26) u90 90),Z499,Z499⟩,⟨Z1355,Z5180,Z1355,Z1355⟩,⟨Z2295,(R Z5814 u107 107),Z2295,Z2295⟩,⟨Z3337,(R Z7270 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z654,(R Z4620 u107 107),Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R Z5317 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),Z6249,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3594,(R Z7703 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R Z4869 u107 107),Z942,Z942⟩,⟨Z1937,Z5458,Z1937,Z1937⟩,⟨(R u62 Z2789 62),(R Z6900 u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4112 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1102 u30 30),(R Z5066 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2157 u46 46),Z5747,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3031 57),(R Z7080 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4311 u26 26) u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u28 Z1403 28),(R (R (R Z5202 u26 26) u86 86) u90 90),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨Z3422,Z7303,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z4681,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1744,Z1744⟩,⟨Z2572,(R Z6625 u119 119),Z2572,Z2572⟩,⟨Z3645,(R Z7840 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z791,(R (R (R Z4768 u26 26) u86 86) u90 90),Z791,Z791⟩,⟨(R u100 Z1792 100),(R (R Z5378 u26 26) u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2635,Z6749,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),Z4901,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),Z5494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2879,Z6937,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z398 1),(R Z4224 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z5096,Z1195,Z1195⟩,⟨Z2212,Z5774,Z2212,Z2212⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7185,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R Z1577 u32 32),(R (R Z5268 u86 86) u107 107),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2451,Z5860,Z2451,Z2451⟩,⟨Z3486,Z7519,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4796 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5394 u26 26) u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2679,(R Z6816 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z306 7),Z3914,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z997,(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),Z997,Z997⟩,⟨(R u100 Z2057 100),(R (R Z5557 u93 93) u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2933 57),(R Z7020 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z458,(R (R (R Z4277 u26 26) u90 90) u107 107),Z458,Z458⟩,⟨(R u57 Z1253 57),(R Z5159 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2267 u36 36),(R Z5797 u107 107),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7226 u119 119),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z605,Z4588,Z605,Z605⟩,⟨(R u1 Z1663 1),(R Z5300 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6033,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3548,Z7627,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4854,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1911,(R (R Z5410 u26 26) u90 90),Z1911,Z1911⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6887,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4046,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1062,(R Z5019 u78 78),Z1062,Z1062⟩,⟨(R u57 Z2089 57),(R Z5719 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7054,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z509,(R (R Z4299 u26 26) u90 90),Z509,Z509⟩,⟨Z1381,Z5185,Z1381,Z1381⟩,⟨(R Z2319 u46 46),Z5820,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4641,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1718,(R (R Z5321 u26 26) u90 90),Z1718,Z1718⟩,⟨(R u121 Z2542 121),Z6329,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7798,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z948,(R Z4873 u107 107),Z948,Z948⟩,⟨(R Z1950 u46 46),Z5462,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2827,Z6905,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4126 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R (R Z5073 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R Z5754 u107 107),Z2166,Z2166⟩,⟨(R u121 Z3045 121),Z7124,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z547,(R Z4336 u107 107),Z547,Z547⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R (R Z5206 u26 26) u86 86) u90 90),(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨Z2411,Z5844,Z2411,Z2411⟩,⟨Z3428,Z7320,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),Z4712,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1751 100),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2585,Z6653,Z2585,Z2585⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z803 96),(R Z4781 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1845 100),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z6762 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z979 28),(R (R Z4912 u78 78) u107 107),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2010 71),Z5498,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z6955,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R Z4244 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,Z5101,Z1205,Z1205⟩,⟨Z2242,Z5779,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7199,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z579,Z4544,Z579,Z579⟩,⟨(R u96 Z1585 96),(R Z5274 u86 86),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2459,Z5864,Z2459,Z2459⟩,⟨Z3503,(R Z7550 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R u65 Z851 65),Z4803,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R Z5398 u26 26) u90 90),Z1871,Z1871⟩,⟨(R Z2689 u36 36),Z6864,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3987 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z4947 u26 26) u78 78) u90 90),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2067 100),(R Z5571 u93 93),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2939 57),(R Z7032 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4282 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u121 Z1277 121),Z5165,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2282 100),(R Z5801 u107 107),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3319,Z7240,Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4602 u107 107),Z625,Z625⟩,⟨(R u1 Z1675 1),(R Z5304 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6087,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3581,(R (R Z7632 u116 116) u119 119),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z4861,Z917,Z917⟩,⟨Z1921,(R (R Z5414 u26 26) u90 90),Z1921,Z1921⟩,⟨(R (R Z2771 u119 119) u125 125),Z6892,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4056 u78 78) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5042 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2115 121),Z5736,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7062,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z518,(R (R Z4303 u26 26) u90 90),Z518,Z518⟩,⟨Z1387,Z5192,Z1387,Z1387⟩,⟨Z2336,Z5826,Z2336,Z2336⟩,⟨Z3382,(R Z7288 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4652,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1733 u36 36),(R (R Z5325 u26 26) u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2550 121),Z6401,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R (R Z7817 u116 116) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3831,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z958,Z4878,Z958,Z958⟩,⟨(R Z1973 u118 118),Z5470,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2832,(R Z6915 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z364 71),Z4148,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5079 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5758 u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3057 121),Z7158,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z553,Z4348,Z553,Z553⟩,⟨Z1459,(R Z5214 u86 86),Z1459,Z1459⟩,⟨Z2426,Z5848,Z2426,Z2426⟩,⟨Z3443,Z7380,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z4730,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R (R Z5366 u26 26) u90 90),Z1755,Z1755⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6685 u119 119),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z4788 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1851 100),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2665 u119 119),Z6793,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z983,(R (R Z4922 u78 78) u86 86),Z983,Z983⟩,⟨(R u71 Z2021 71),Z5504,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2900 u64 64),(R Z6969 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4256 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1217 96),(R Z5113 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2248,Z5783,Z2248,Z2248⟩,⟨Z3231,Z7206,Z3231,Z3231⟩⟩,⟨⟨Z590,Z4560,Z590,Z590⟩,⟨Z1597,(R (R Z5281 u86 86) u107 107),Z1597,Z1597⟩,⟨(R (R Z2475 u46 46) u64 64),Z5868,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,Z7569,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4809,Z859,Z859⟩,⟨Z1893,(R (R Z5402 u26 26) u90 90),Z1893,Z1893⟩,⟨Z2719,Z6878,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z4951 u26 26) u78 78) u90 90),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2071,(R Z5582 u93 93),Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z7037,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4289 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 Z1344 28),Z5174,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u100 Z2286 100),(R Z5806 u107 107),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3326,Z7258,Z3326,Z3326⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4614 u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5310 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z6163 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3586,Z7670,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4865,Z935,Z935⟩,⟨Z1925,(R Z5423 u93 93),Z1925,Z1925⟩,⟨(R u62 Z2781 62),Z6896,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4064 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R Z5056 u78 78),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z5741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z7070,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z525,(R (R Z4307 u26 26) u90 90),Z525,Z525⟩,⟨(R Z1391 u92 92),(R (R (R Z5198 u26 26) u86 86) u90 90),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5833,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3388,Z7294,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4668,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1738 u36 36),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2561,Z6521,Z2561,Z2561⟩,⟨Z3635,(R Z7830 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z184,Z3840,Z184,Z184⟩,⟨Z967,Z4887,Z967,Z967⟩,⟨Z1977,(R Z5476 u107 107),Z1977,Z1977⟩,⟨Z2839,Z6920,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),Z4177,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R (R Z5083 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2191,Z5763,Z2191,Z2191⟩,⟨(R u28 Z3080 28),(R Z7169 u119 119),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z558 28),Z4364,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1471 u30 30),(R Z5219 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2431,Z5852,Z2431,Z2431⟩,⟨Z3456,Z7408,Z3456,Z3456⟩⟩,⟨⟨Z754,(R (R Z4752 u26 26) u90 90),Z754,Z754⟩,⟨Z1763,(R (R Z5370 u26 26) u90 90),Z1763,Z1763⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u32 32),Z4762,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1789 u36 36),(R (R Z5375 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2629,Z6743,Z2629,Z2629⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R u28 Z972 28),Z4898,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1990 7),Z5486,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2850,(R Z6930 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z389 1),(R Z4196 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5088 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7175,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4408 u93 93),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1568,(R Z5265 u86 86),Z1568,Z1568⟩,⟨(R Z2448 u107 107),Z5857,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3472,Z7508,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),(R (R Z4793 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1862 100),(R (R Z5391 u26 26) u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2673,Z6809,Z2673,Z2673⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3884,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 Z988 28),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2052 u36 36),(R Z5549 u93 93),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),Z6988,(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨Z440,(R (R Z4273 u26 26) u90 90),Z440,Z440⟩,⟨Z1235,Z5150,Z1235,Z1235⟩,⟨Z2258,(R Z5793 u107 107),Z2258,Z2258⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7223,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z598 u92 92),Z4576,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5297 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2485,Z6017,Z2485,Z2485⟩,⟨Z3545,(R Z7603 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,(R Z4820 u93 93),Z894,Z894⟩,⟨Z1902,(R (R Z5407 u26 26) u90 90),Z1902,Z1902⟩,⟨Z2743,Z6884,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z325 71),Z4030,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1044,(R Z4962 u78 78),Z1044,Z1044⟩,⟨Z2080,Z5713,Z2080,Z2080⟩,⟨(R u121 Z2957 121),Z7049,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z500,(R (R Z4296 u26 26) u90 90),Z500,Z500⟩,⟨Z1358,Z5181,Z1358,Z1358⟩,⟨Z2310,(R Z5815 u107 107),Z2310,Z2310⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨Z657,Z4624,Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6273,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7724,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z4870 u107 107),Z943,Z943⟩,⟨(R Z1945 u46 46),Z5459,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2790 62),Z6901,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4120 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5067 u86 86),Z1129,Z1129⟩,⟨(R Z2159 u46 46),Z5748,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3032 57),Z7091,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4312 u26 26) u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u28 Z1404 28),(R (R (R Z5203 u26 26) u86 86) u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2403,Z5840,Z2403,Z2403⟩,⟨Z3424,Z7307,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),Z4683,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1746,Z1746⟩,⟨Z2576,Z6633,Z2576,Z2576⟩,⟨Z3647,(R Z7846 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z794 96),(R Z4774 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1794 100),(R (R Z5379 u26 26) u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,Z6759,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,Z4903,Z976,Z976⟩,⟨(R u7 Z1996 7),Z5495,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2881,Z6940,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z401 1),(R Z4232 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1198,Z5097,Z1198,Z1198⟩,⟨Z2213,Z5775,Z2213,Z2213⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7186 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z574,Z4532,Z574,Z574⟩,⟨(R Z1578 u32 32),(R Z5270 u86 86),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2452 u107 107),Z5861,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3498,(R Z7520 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z4797 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5395 u26 26) u90 90),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2681,(R Z6827 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z309 7),(R Z3984 u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z999,(R (R (R Z4944 u26 26) u78 78) u90 90),Z999,Z999⟩,⟨Z2058,(R Z5564 u93 93),Z2058,Z2058⟩,⟨(R u57 Z2935 57),(R Z7021 u119 119),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1254 57),(R Z5160 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2279 100),(R Z5798 u107 107),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7229,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z609,(R Z4590 u107 107),Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z5301 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6049,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3550,(R Z7628 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z913 u86 86),Z4857,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1914,(R (R Z5411 u26 26) u90 90),Z1914,Z1914⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6888,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4048,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5027 u78 78) u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2095 57),(R Z5723 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7055,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z514,(R (R Z4300 u26 26) u90 90),Z514,Z514⟩,⟨Z1384,Z5186,Z1384,Z1384⟩,⟨(R Z2320 u46 46),Z5821,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,Z7284,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4645,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1720,(R (R Z5322 u26 26) u90 90),Z1720,Z1720⟩,⟨(R u121 Z2544 121),Z6337,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,Z7812,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z162,Z3828,Z162,Z162⟩,⟨Z950,(R Z4874 u107 107),Z950,Z950⟩,⟨Z1951,(R Z5464 u107 107),Z1951,Z1951⟩,⟨Z2829,Z6908,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4127 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5755 u107 107),Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z7141,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4337,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R (R Z5207 u26 26) u86 86) u90 90),(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2413,Z5845,Z2413,Z2413⟩,⟨Z3430,Z7329,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),Z4715,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1752 100),(R (R Z5363 u26 26) u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2586,Z6661,Z2586,Z2586⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z804 96),(R Z4782 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1846 100),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6776,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z980,(R Z4914 u78 78),Z980,Z980⟩,⟨(R u71 Z2012 71),Z5499,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2890,(R Z6957 u116 116),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z421 65),(R Z4252 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R (R Z5106 u93 93) u107 107),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,Z5780,Z2243,Z2243⟩,⟨(R u62 Z3181 62),(R Z7200 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z581,Z4547,Z581,Z581⟩,⟨(R u96 Z1586 96),(R Z5275 u86 86),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2461,Z5865,Z2461,Z2461⟩,⟨Z3505,Z7561,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4805,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R (R Z5399 u26 26) u90 90),Z1874,Z1874⟩,⟨(R Z2690 u36 36),Z6866,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3988 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1019 u116 116),(R (R (R Z4948 u26 26) u78 78) u90 90),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u100 Z2068 100),(R Z5572 u93 93),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2940 57),(R Z7034 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4284 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1341,Z5170,Z1341,Z1341⟩,⟨(R u100 Z2283 100),(R Z5802 u107 107),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3322,Z7244,Z3322,Z3322⟩⟩,⟨⟨Z638,(R Z4604 u107 107),Z638,Z638⟩,⟨(R u65 Z1689 65),(R Z5306 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6089,Z2507,Z2507⟩,⟨Z3582,Z7637,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,Z4862,Z924,Z924⟩,⟨Z1922,(R (R Z5415 u26 26) u90 90),Z1922,Z1922⟩,⟨(R u62 Z2774 62),Z6893,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4058 u26 26) u78 78) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,(R Z5045 u78 78),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5738,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨Z519,(R (R Z4304 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1388 u92 92),(R (R (R Z5193 u26 26) u86 86) u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,Z5827,Z2339,Z2339⟩,⟨Z3384,(R Z7290 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4654,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),(R (R Z5326 u26 26) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2551 121),Z6437,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3833,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z961,Z4883,Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),Z5471,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2833,Z6917,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z365 71),Z4168,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R Z5080 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u122 122),(R Z5759 u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3059 121),(R Z7161 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4350,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1461,(R Z5215 u86 86),Z1461,Z1461⟩,⟨Z2427,Z5849,Z2427,Z2427⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R (R Z5367 u26 26) u90 90),Z1756,Z1756⟩,⟨(R (R Z2610 u116 116) u122 122),Z6691,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z4789 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1853 100),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2667,Z6795,Z2667,Z2667⟩⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨(R u28 Z984 28),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2024 u119 119),Z5506,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2902 u64 64),(R Z6970 u119 119),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4258 u26 26) u90 90) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1225 96),Z5141,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2249,Z5784,Z2249,Z2249⟩,⟨(R Z3232 u64 64),Z7211,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z593 u92 92),Z4564,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1605 u93 93),(R (R Z5283 u86 86) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5869,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3522,(R Z7586 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z4811,Z864,Z864⟩,⟨Z1894,(R (R Z5403 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2723,(R Z6879 u116 116),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z320 71),Z4011,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R Z4955 u78 78),Z1023,Z1023⟩,⟨Z2072,(R Z5584 u93 93),Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z7038,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4291 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u28 Z1346 28),Z5176,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2287,(R Z5809 u107 107),Z2287,Z2287⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4616 u107 107),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),(R Z5312 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z6213,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,Z7682,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z4866,Z938,Z938⟩,⟨Z1928,(R Z5427 u93 93),Z1928,Z1928⟩,⟨(R u62 Z2783 62),Z6897,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4088 u78 78) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5057 u26 26) u86 86) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2131 u107 107),Z5742,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3022 57),Z7073,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,(R (R Z4308 u26 26) u90 90),Z531,Z531⟩,⟨(R Z1392 u92 92),(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5834,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3390,Z7295,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4670,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2563,Z6581,Z2563,Z2563⟩,⟨Z3641,(R Z7831 u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3854,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z968,Z4889,Z968,Z968⟩,⟨(R u7 Z1981 7),(R Z5478 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6923,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z369 71),Z4179,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R (R Z5084 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z5764,Z2194,Z2194⟩,⟨(R u28 Z3081 28),(R Z7170 u116 116),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u28 Z560 28),Z4368,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1472 u30 30),(R Z5258 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,Z5853,Z2435,Z2435⟩,⟨Z3458,Z7490,Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z4754 u93 93),Z758,Z758⟩,⟨Z1765,(R (R Z5371 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2616,Z6714,Z2616,Z2616⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),Z4763,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1790 u36 36),(R (R Z5376 u26 26) u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2632,Z6744,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z4899,Z973,Z973⟩,⟨(R u7 Z1992 7),Z5488,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,Z6932,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z392 1),(R Z4216 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1177 u119 119),Z5092,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2209,Z5772,Z2209,Z2209⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7177,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4411 u93 93),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1569,(R Z5266 u86 86),Z1569,Z1569⟩,⟨(R Z2449 u107 107),Z5858,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3473,(R Z7510 u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z833,(R (R Z4794 u26 26) u90 90),Z833,Z833⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5392 u26 26) u90 90),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2675,Z6813,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z989,(R (R (R Z4941 u26 26) u78 78) u90 90),Z989,Z989⟩,⟨(R Z2053 u36 36),(R (R Z5551 u93 93) u107 107),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z6990 u116 116),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z447,(R (R Z4274 u26 26) u90 90),Z447,Z447⟩,⟨(R u57 Z1248 57),Z5155,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,(R Z5794 u107 107),Z2261,Z2261⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7224,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4580,Z599,Z599⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5298 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2487,Z6029,Z2487,Z2487⟩,⟨Z3546,(R Z7604 u119 119),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z4849,Z906,Z906⟩,⟨Z1903,(R (R Z5408 u26 26) u90 90),Z1903,Z1903⟩,⟨Z2744,Z6885,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z326 71),Z4036,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1046,(R Z4965 u78 78),Z1046,Z1046⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7050,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,(R (R Z4297 u26 26) u90 90),Z503,Z503⟩,⟨Z1378,Z5182,Z1378,Z1378⟩,⟨(R Z2316 u46 46),(R Z5816 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨Z663,Z4628,Z663,Z663⟩,⟨Z1712,(R (R Z5319 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6281,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,(R Z7730 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,(R Z4871 u107 107),Z945,Z945⟩,⟨(R Z1948 u46 46),Z5460,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2792 62),Z6902,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4124 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5068 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2160,Z5750,Z2160,Z2160⟩,⟨(R u57 Z3033 57),(R Z7093 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4328,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u28 Z1414 28),(R (R (R Z5204 u26 26) u86 86) u90 90),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨Z3425,Z7316,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z4684,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1749 100),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2581,Z6641,Z2581,Z2581⟩,⟨Z3649,(R Z7849 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z801 96),(R (R Z4775 u86 86) u107 107),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1797 100),(R (R Z5380 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2659,Z6760,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z977,(R (R (R Z4905 u26 26) u78 78) u90 90),Z977,Z977⟩,⟨(R u7 Z1997 7),Z5496,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,Z6942,Z2884,Z2884⟩⟩,⟨⟨Z410,(R Z4236 u86 86),Z410,Z410⟩,⟨(R Z1203 u32 32),Z5098,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2214,Z5777,Z2214,Z2214⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7190,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z576,Z4540,Z576,Z576⟩,⟨Z1579,(R Z5271 u86 86),Z1579,Z1579⟩,⟨(R Z2453 u107 107),Z5862,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3500,Z7535,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R (R Z4798 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5396 u26 26) u90 90),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2684,(R Z6837 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3985 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1002,(R (R (R Z4945 u26 26) u78 78) u90 90),Z1002,Z1002⟩,⟨(R u100 Z2061 100),(R Z5565 u93 93),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2936 57),Z7028,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z470,(R (R (R Z4279 u26 26) u90 90) u107 107),Z470,Z470⟩,⟨(R Z1256 u26 26),(R Z5163 u107 107),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2280,(R Z5799 u107 107),Z2280,Z2280⟩,⟨Z3317,Z7234,Z3317,Z3317⟩⟩,⟨⟨Z620,(R Z4592 u107 107),Z620,Z620⟩,⟨(R u1 Z1669 1),(R Z5302 u86 86),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6071,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3551,(R Z7630 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4859 u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1919,(R (R Z5412 u26 26) u90 90),Z1919,Z1919⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6889,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4053 u78 78) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u86 86),(R Z5031 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2097 57),Z5730,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7056,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z515,(R (R Z4301 u26 26) u90 90),Z515,Z515⟩,⟨Z1385,Z5188,Z1385,Z1385⟩,⟨Z2332,Z5823,Z2332,Z2332⟩,⟨Z3359,(R Z7285 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4646,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,(R (R Z5323 u26 26) u90 90),Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R Z6341 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7815 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z952,(R Z4875 u107 107),Z952,Z952⟩,⟨Z1954,Z5466,Z1954,Z1954⟩,⟨Z2830,Z6912,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4128 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5077 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z5756 u107 107),Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z7155,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z551,Z4340,Z551,Z551⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5211 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2418,Z5846,Z2418,Z2418⟩,⟨Z3432,Z7334,Z3432,Z3432⟩⟩,⟨⟨(R u71 Z742 71),Z4720,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1753 100),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2596,Z6675,Z2596,Z2596⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u78 78),(R (R Z4784 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1848 100),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2663 u116 116),(R Z6777 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨(R u28 Z981 28),(R Z4919 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),Z5501,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,Z6964,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4254 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1213 96),(R Z5108 u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2245,Z5781,Z2245,Z2245⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7202,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z583,(R Z4556 u107 107),Z583,Z583⟩,⟨(R u96 Z1588 96),(R (R Z5278 u86 86) u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2463,Z5866,Z2463,Z2463⟩,⟨Z3506,(R Z7562 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4806,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1877,(R (R Z5400 u26 26) u90 90),Z1877,Z1877⟩,⟨(R Z2691 u36 36),(R Z6872 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z317 7),Z3990,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z4949 u26 26) u78 78) u90 90),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u100 Z2069 100),(R Z5573 u93 93),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2942 57),(R Z7035 u119 119),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4286 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 Z1342 28),Z5172,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2284,(R Z5804 u107 107),Z2284,Z2284⟩,⟨Z3323,(R Z7246 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4608 u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5307 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6095 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3583,Z7639,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z4863,Z926,Z926⟩,⟨Z1923,(R (R Z5416 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u62 Z2777 62),Z6894,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,(R (R (R Z4059 u26 26) u78 78) u90 90),Z334,Z334⟩,⟨Z1079,(R Z5052 u78 78),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z5739,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),(R Z7066 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z520,(R (R Z4305 u26 26) u90 90),Z520,Z520⟩,⟨(R Z1389 u92 92),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5828,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3385,(R Z7291 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),Z4663,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2556,Z6449,Z2556,Z2556⟩,⟨Z3632,Z7827,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3835,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z964,Z4884,Z964,Z964⟩,⟨(R (R Z1975 u110 110) u118 118),Z5472,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2834,Z6918,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z366 71),Z4172,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R (R Z5081 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5760 u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3069 u107 107),Z7167,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z555,Z4356,Z555,Z555⟩,⟨(R Z1469 u30 30),(R Z5216 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2429,Z5850,Z2429,Z2429⟩,⟨Z3447,Z7389,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4742 u78 78) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R (R Z5368 u26 26) u90 90),Z1757,Z1757⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6695 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1855 100),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2668,Z6803,Z2668,Z2668⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3881,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u28 Z985 28),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2030,Z5507,Z2030,Z2030⟩,⟨(R Z2904 u64 64),Z6976,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1226 96),Z5144,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2252,Z5785,Z2252,Z2252⟩,⟨(R Z3233 u64 64),(R Z7213 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z595 u92 92),Z4568,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5294 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5870,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,Z7598,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z871,(R Z4816 u93 93),Z871,Z871⟩,⟨Z1897,(R (R Z5404 u26 26) u90 90),Z1897,Z1897⟩,⟨Z2735,(R Z6881 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),(R Z4014 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1028,(R Z4956 u78 78),Z1028,Z1028⟩,⟨(R u100 Z2073 100),(R Z5586 u93 93),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2948 57),Z7041,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R (R Z4292 u26 26) u90 90),Z493,Z493⟩,⟨(R u28 Z1347 28),Z5177,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2288 100),(R Z5810 u107 107),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3328,(R Z7263 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),(R Z4618 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1700 65),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),(R Z6227 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,(R Z7683 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z4867,Z940,Z940⟩,⟨Z1930,Z5454,Z1930,Z1930⟩,⟨(R u62 Z2786 62),Z6898,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4096 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1100 u30 30),(R Z5058 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2136,Z5744,Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z7076,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z540,(R (R Z4309 u26 26) u90 90),Z540,Z540⟩,⟨Z1393,(R (R (R Z5200 u26 26) u86 86) u90 90),Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z5836,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3405,Z7298,Z3405,Z3405⟩⟩,⟨⟨(R u7 Z720 7),Z4672,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1741 100),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2564,(R Z6593 u116 116),Z2564,Z2564⟩,⟨Z3642,Z7837,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3858,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z969,Z4892,Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z5479 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2846,Z6926,Z2846,Z2846⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4190 u26 26) u86 86) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R (R Z5085 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z5768,Z2196,Z2196⟩,⟨(R u28 Z3091 28),(R (R Z7172 u116 116) u119 119),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4392 u93 93),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1473,(R Z5261 u86 86),Z1473,Z1473⟩,⟨Z2437,Z5854,Z2437,Z2437⟩,⟨Z3469,Z7492,Z3469,Z3469⟩⟩,⟨⟨Z762,Z4758,Z762,Z762⟩,⟨Z1779,(R (R Z5372 u26 26) u90 90),Z1779,Z1779⟩,⟨Z2619,(R Z6729 u116 116),Z2619,Z2619⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37892 ok37892)
