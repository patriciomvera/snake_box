import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s38474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 6272631657866327261206) (lf 57349)) (node (lf 12148056227) (lf 1117010364661170262) (lf 12148056227) (lf 12148056227)) (node (lf 1663171) (lf 8633941019886220738618) (lf 1663171) (lf 1663171)) (node (lf 6510338129) (lf 1130531059885998102) (lf 6510338129) (lf 6510338129))) (node (node (lf 42333143965709) (lf 3244369) (lf 8560226090190170095654) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 116555749425176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829174300739) (lf 8486529204579442917448) (lf 58829174300739) (lf 58829174300739)) (node (lf 66528037642343) (lf 1130517866820010022) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 100064886702104) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 9150422824656682041388) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 1026943868799320160) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 1130534363923857512) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143888236557) (lf 1116991672963498036) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 1008905280094470196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430150857) (lf 1103472078054785036) (lf 14430150857) (lf 14430150857)) (node (lf 1941693) (lf 7010483400919983849484) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1335435) (lf 3244331) (lf 7453277321781414592534) (lf 1335435)) (node (lf 10847144907794593103878) (lf 123153758814219) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 1008908579568877626) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1130531060154433562) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046286980976582794) (lf 3473755) (lf 8781695136252470034526) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 136347898544152) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058124478226456714) (lf 1035940071998275660) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638241481) (lf 1130531061228175402) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 810733698323546123) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 8412697176895033917484) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 1053968764158951526) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056437) (lf 6493974564656153624584) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615939732) (lf 954865384912748602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559221) (lf 7379535399074901999670) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224275530) (lf 1130531059214909452) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 925761) (lf 7674728317161321299980) (lf 925761) (lf 925761)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 8781650060673777647638) (lf 9463472261)) (node (lf 15637815463) (lf 136347495825419) (lf 15637815463) (lf 15637815463)) (node (lf 126457663258818) (lf 9150503900445091135552) (lf 126457663258818) (lf 126457663258818)) (node (lf 128108474425541) (lf 1130517866417356832) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433739) (lf 3359083) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 918820093407363100) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 8634112170965712289876) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1130511271360757822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145171) (lf 85771236130844) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 8043600170231632674868) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602707) (lf 1130488177992351752) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269))) (node (node (lf 53330676293661) (lf 105561572507655) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608856825886) (lf 918834387058524214) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832853197) (lf 1103486372243030036) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 8781325800401094754324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760533807327459983364) (lf 3277119) (lf 8781695102167609573408) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1026919677798285336) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 8634112159970596012096) (lf 14027399305) (lf 14027399305)) (node (lf 135805726957799) (lf 1103496268921569316) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10805715085) (lf 3375481) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1116978477951549468) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1117010363386036310) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 1103496271471706186) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 50031738740763) (lf 94565516541963) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953510069) (lf 900818889976905780) (lf 12953510069) (lf 12953510069)) (node (lf 14967038163) (lf 1130514566271811592) (lf 14967038163) (lf 14967038163)) (node (lf 16577650871) (lf 6493929530858903093260) (lf 16577650871) (lf 16577650871))) (node (node (lf 2617548835) (lf 112157702848523) (lf 2617548835) (lf 2617548835)) (node (lf 12953575613) (lf 9150611981338590085174) (lf 12953575613) (lf 12953575613)) (node (lf 69825364451407) (lf 1130493676490096662) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 7010555462912068419604) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548869) (lf 3277089) (lf 8781388851895389683734) (lf 548869)) (node (lf 12148121765) (lf 1053962168901124186) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 8043699252721969889338) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 1130491477735243802) (lf 15101321425) (lf 15101321425))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 8781442906086034505770) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1117012562409111576) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1035937872975020104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 1130531060959739942) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161207443) (lf 116557561364504) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192777) (lf 123153758945376) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584161841) (lf 7453115184498247565320) (lf 7584161841) (lf 7584161841))) (node (node (lf 1279039888305635348) (lf 918834388870463542) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276715) (lf 9150611980239078457396) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711868617) (lf 1103475376589717516) (lf 16711868617) (lf 16711868617)) (node (lf 8523735103) (lf 8781388846397831544844) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1597603) (lf 3440941) (lf 7453340372176197894166) (lf 1597603)) (node (lf 15503515811) (lf 1117018061242564708) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 1035930176393625658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 1103473178908606496) (lf 15772475619) (lf 15772475619))) (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 774704905331245084) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 112158642667596) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098570) (lf 1103489672657010736) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 810733704834072708) (lf 864776894657298439) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 169328347856916) (lf 8634103141776224976940) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322158224) (lf 1117019159881777254) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056439) (lf 6494019600652427411464) (lf 2056439) (lf 2056439))) (node (node (lf 2214846491) (lf 1053944574500093959) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 837769593765707830) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350219) (lf 1130485979774369812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 6493974574551758274586) (lf 10000375941)) (node (lf 1450149) (lf 136347898544139) (lf 1450149) (lf 1450149)) (node (lf 1646665) (lf 963875880890449984) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 1130531060557086752) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187857) (lf 3539307) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 1053958868554301524) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 1130517868430622782) (lf 15906726093) (lf 15906726093))) (node (node (lf 14362787991) (lf 900814488306286603) (lf 14362787991) (lf 14362787991)) (node (lf 12282388631) (lf 9150404814656219037748) (lf 12282388631) (lf 12282388631)) (node (lf 8043744303020015894674) (lf 1130493675550572552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 87046200935750735069642768) (lf 1008916274136809483) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691372719) (lf 8412679167994082541622) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 1103496267847827476) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 7453178241490100633620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 109960827576452) (lf 3178821) (lf 7453250307880231714852) (lf 109960827576452)) (node (lf 90068884478223274941366282) (lf 981884780365135896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 1053947874377547840) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911075) (lf 1103509463061299236) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456905) (lf 3539321) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8043600165833586163756) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 1008926171754922074) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 1130531063375659082) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590957989897477251082) (lf 94566456066059) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2039991) (lf 8412670159695316156468) (lf 2039991) (lf 2039991)) (node (lf 16577716439) (lf 1130525561388253192) (lf 16577716439) (lf 16577716439)) (node (lf 2040055) (lf 8191029985643268849676) (lf 2040055) (lf 2040055))) (node (node (lf 11476967587) (lf 112158642372619) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 1035927978309894198) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424664121374) (lf 1130496975025029142) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 8781695095570539806740) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 8781397859094644441110) (lf 548883)) (node (lf 15369281669) (lf 119856096591962) (lf 15369281669) (lf 15369281669)) (node (lf 55531042054213) (lf 9150539925943575281722) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 1130500273828397082) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112710479126669) (lf 3539285) (lf 8560289142783976652842) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 1117018059967332376) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 1117002667207360584) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282160193960349040712) (lf 1130500274902138922) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220629) (lf 123151744958475) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 900814491930394668) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 9150621013826612281444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 7674512142180183867400) (lf 974947) (lf 974947))) (node (node (lf 88521223397525) (lf 1008906378532012043) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227824150620029098) (lf 1035926878798266420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711950537) (lf 1103486371706159116) (lf 16711950537) (lf 16711950537)) (node (lf 1040505) (lf 7453250294686092181516) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 7674728322658879438870) (lf 1409359877)) (node (lf 127005875298467) (lf 128650377510919) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503794371) (lf 1053944575842664506) (lf 15503794371) (lf 15503794371)) (node (lf 8634112179769926238370) (lf 1103478676466827296) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647179) (lf 3391845) (lf 647179) (lf 647179)) (node (lf 8707655931444491223180) (lf 810733703289798684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495239061920104516) (lf 9150566961834990714964) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407546245291) (lf 1103496269726875696) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 954862087519248516) (lf 954848892238331932) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170901) (lf 9150620983040286703660) (lf 12148170901) (lf 12148170901)) (node (lf 6107603027) (lf 136347898544240) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 7674728314962298044424) (lf 2056419) (lf 2056419))) (node (node (lf 2080595991) (lf 102263910432826) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956091) (lf 7527136373262611120182) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 1103472078591655956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 5903633724897170210836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 6272640667264605274138) (lf 13221666949)) (node (lf 15637717129) (lf 85769423388696) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 981890279399964736) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074083391570215076) (lf 1103475378200330276) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957261) (lf 3309935) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 981870489130188828) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 116556689178708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 1130534361105285182) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143619751945) (lf 963864884028997643) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282290327) (lf 9150422829054728552500) (lf 12282290327) (lf 12282290327)) (node (lf 186922681532436) (lf 1130496974085505032) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523800663) (lf 8191020978444014092300) (lf 8523800663) (lf 8523800663))) (node (node (lf 123705863938193) (lf 1117002666804314123) (lf 123705863938193) (lf 123705863938193)) (node (lf 105565935583406) (lf 8486484158687564480566) (lf 105565935583406) (lf 105565935583406)) (node (lf 1826911) (lf 1103509461987557396) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7231844334202947633172) (lf 3326221) (lf 3326221)))) (node (node (node (lf 352267) (lf 3244363) (lf 7010555471708161441828) (lf 352267)) (node (lf 102815948431523) (lf 105560632983576) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399305) (lf 918844282663174216) (lf 14027399305) (lf 14027399305)) (node (lf 135805726941351) (lf 1130496976098770982) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678124) (lf 9150404810258172526636) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1695947) (lf 1035947769519194202) (lf 1695947) (lf 1695947)) (node (lf 131407344877774) (lf 1103509466014089296) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 120409073885339) (lf 900818886352863243) (lf 120409073885339) (lf 120409073885339)) (node (lf 2040001) (lf 8043744285419708792884) (lf 2040001) (lf 2040001)) (node (lf 16577650839) (lf 1130534357481406472) (lf 16577650839) (lf 16577650839)) (node (lf 2056379) (lf 6051225687487578062860) (lf 2056379) (lf 2056379))) (node (node (lf 12013887651) (lf 116557561593940) (lf 12013887651) (lf 12013887651)) (node (lf 12953460897) (lf 1116992771199991862) (lf 12953460897) (lf 12953460897)) (node (lf 123710025195727) (lf 1103489670912180246) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 6125039690877872898070) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7674611229068567592982) (lf 1204357)) (node (lf 1368103) (lf 123152819290123) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 8634058113476532584506) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1103496268250480666) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 3490135) (lf 7674755369545411149892) (lf 112711552966797)) (node (lf 97318390292621) (lf 1117021358502264856) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 9150566957436944203852) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608659657) (lf 1103496269324222506) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 29138736029701) (lf 7516389387) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550856883) (lf 918828890439909420) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 1053967665586847844) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 7453160220494521352200) (lf 811059) (lf 811059))) (node (node (lf 121506572230797) (lf 1053942377691824182) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 1116991671688364084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354475966664) (lf 1103496267310956556) (lf 136354475966664) (lf 136354475966664)) (node (lf 991345) (lf 7010555458514021908492) (lf 991345) (lf 991345)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 8560199059796312801302) (lf 2483134469)) (node (lf 1368229) (lf 1117021359777448042) (lf 1368229) (lf 1368229)) (node (lf 15503843523) (lf 8043681241621995257920) (lf 15503843523) (lf 15503843523)) (node (lf 1603338648727339076) (lf 1103489671583268896) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81605370723245044590002182) (lf 3539301) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 8486529211176512684116) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 1103509463866605616) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84022336846697872777953286) (lf 1008892084880637963) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 1053936879261270060) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8781695088973470040072) (lf 1859763) (lf 1859763))) (node (node (lf 6375596055) (lf 981890277923356679) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 864791192469504054) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 1103475377126588436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 7010438369321756573716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3506491) (lf 8781397864592202580000) (lf 188423)) (node (lf 1908873) (lf 954857684640038936) (lf 1908873) (lf 1908873)) (node (lf 15638012101) (lf 9150593972437638709312) (lf 15638012101) (lf 15638012101)) (node (lf 61029808365607) (lf 1103486373316771876) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1053928082228723740) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898083468) (lf 981902374967394390) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929871) (lf 1130525565414785092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 1008900880973791243) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 864790092957876276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1130507969201946632) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 5903633720499123699724) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108116112) (lf 1008918473160097803) (lf 123156108116112) (lf 123156108116112)) (node (lf 35738356162593) (lf 981884782781349942) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701855) (lf 1130488178931875862) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 6272640663966070390804) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1400971) (lf 3457357) (lf 6494019617145101828134) (lf 1400971)) (node (lf 129205167022243) (lf 109959619084312) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174317131) (lf 963880278936961096) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 85771235328024) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333661712) (lf 7527109346167288709164) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1958095) (lf 1117012562409291866) (lf 1958095) (lf 1958095)) (node (lf 131407076245678) (lf 1103509466953613406) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 8043618171440365453450) (lf 963869282075574283) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 8634058110177997701172) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038103) (lf 1130485979237498892) (lf 14967038103) (lf 14967038103)) (node (lf 2007277) (lf 7010456379322219577356) (lf 2007277) (lf 2007277))) (node (node (lf 55528894341157) (lf 981902372551442443) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 7527136375461634375738) (lf 1614019) (lf 1614019)) (node (lf 123160269373646) (lf 1130517865746268182) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293467) (lf 7453205264187376533526) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 6493992586751244533782) (lf 90117)) (node (lf 15369281699) (lf 1008926169741606923) (lf 15369281699) (lf 15369281699)) (node (lf 1728707) (lf 864793390553235514) (lf 1728707) (lf 1728707)) (node (lf 53332689952801) (lf 1103512760656707606) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42333143932933) (lf 3293521) (lf 7010555475006696325162) (lf 42333143932933)) (node (lf 8633913991695749628042) (lf 1117009263874179096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 1026930673720262728) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243913) (lf 1103503965637296166) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 102263909990424) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 837764097147093036) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 1035951067114553440) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210993) (lf 5460866824533992112136) (lf 7584210993) (lf 7584210993))) (node (node (lf 15944730714125) (lf 98964502642699) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 1008905281033994292) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711868629) (lf 1130493675819008012) (lf 16711868629) (lf 16711868629)) (node (lf 1810621) (lf 6272631652368769122316) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597579) (lf 3260715) (lf 7674638250666331865110) (lf 1597579)) (node (lf 10847144912192639614982) (lf 125351842578443) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377182341) (lf 8634103149472806371386) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 1130534358689366042) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 6641602571436743295004) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058123378647646346) (lf 1035940072937799756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117020816129425608) (lf 1130534359763107882) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516339626117) (lf 810733704162213916) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 8634058105779951190060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322191048) (lf 9150639029324633423974) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 7231844327605877866504) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939724) (lf 963872584167505978) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559213) (lf 7527109351664846848054) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275482) (lf 1103512759985618956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 794689) (lf 8560172032700990390284) (lf 794689) (lf 794689)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 8781695096670051434518) (lf 10000343173)) (node (lf 1368201) (lf 136348770959472) (lf 1368201) (lf 1368201)) (node (lf 126458200129730) (lf 954868681635692608) (lf 126458200129730) (lf 126458200129730)) (node (lf 130307497681061) (lf 1103503965234642976) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1695883) (lf 3441003) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 9150503880653881835548) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1035944470044786772) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224435015574619766954) (lf 1103492972131467326) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12215050386) (lf 810742500255236140) (lf 12215050386) (lf 12215050386)) (node (lf 11437512780695877238806) (lf 8264961099116549947444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134419) (lf 1103469878763061256) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 6124985642184786214924) (lf 2007253) (lf 2007253))) (node (node (lf 35736342700049) (lf 105561572507659) (lf 35736342700049) (lf 35736342700049)) (node (lf 96114251522628260181950494) (lf 9150503894947532996662) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853149) (lf 1130507970007253012) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 6051225691885624573972) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205138888510980100) (lf 3309887) (lf 6272640672762163413028) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 98963563118616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1908937) (lf 1035933474928508992) (lf 1908937) (lf 1908937)) (node (lf 16040927463) (lf 1130517866685792292) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879456909) (lf 3408249) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 7822230229749414133804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989323) (lf 117656200806486) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567834670) (lf 1130517869235929162) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 50031738707987) (lf 1116987273641295883) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499317) (lf 918833287546896436) (lf 1499317) (lf 1499317)) (node (lf 1761491) (lf 1103496267042521096) (lf 1761491) (lf 1761491)) (node (lf 1117028512710705334) (lf 7231799293808627335180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2885984291) (lf 112159515082828) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 1026920779055136822) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451359) (lf 1103473178237517846) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 7674638249566820237332) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 6494001593950499291158) (lf 155659)) (node (lf 11611185285) (lf 119854284357643) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 8633995063081749282874) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 1130493676758532122) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 7453340383171314171946) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 119855223881752) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385855918090) (lf 9150620998433449492552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 1103512761730449446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013756563) (lf 117653515730955) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8633941012189639344172) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1117015861346893920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 7674476113383164837896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279039888305635340) (lf 954863182198259723) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276699) (lf 1026919679543509044) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101239497) (lf 1130496974353940492) (lf 15101239497) (lf 15101239497)) (node (lf 8523604031) (lf 6272640659568023879692) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 873787397950750852) (lf 3457325) (lf 7674701301061115166742) (lf 873787397950750852)) (node (lf 12282355879) (lf 125352782102539) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 1035930177333149754) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 1130494776672829472) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 8412526031313100505116) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 1117004866230616140) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098538) (lf 1130511270421233712) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 954848892909928580) (lf 900805692213133323) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 9150611975841031946284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229187940496) (lf 1117021358502314090) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 7453250292487068925960) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 1053944574500093963) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1130488178797658132) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 8191291194421656813580) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 6272631660065350516762) (lf 11074117765)) (node (lf 11879620745) (lf 136348771008632) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 963875881829974080) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041039229124) (lf 1130534359092019232) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140957193) (lf 3162479) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 954848891365916700) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 9150639019429028773972) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 1130525565012131902) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143619768341) (lf 918828887084204043) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292327) (lf 8043618184630142189620) (lf 12819292327) (lf 12819292327)) (node (lf 186922681647172) (lf 1103473177297993736) (lf 186922681647172) (lf 186922681647172)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 87046201075363972919820304) (lf 1026930672914726923) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309487) (lf 9150548930943806783542) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 1130517865612050452) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 6272613642368306118676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3195205) (lf 8191120070829955956772) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 981886979388424216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15638012101) (lf 1116998268758130752) (lf 15638012101) (lf 15638012101)) (node (lf 131407143526567) (lf 1130531060825522212) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 3187075) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 8412535047308448284716) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712335) (lf 9150612001129799385178) (lf 1712335) (lf 1712335)) (node (lf 110621361574202983892762670) (lf 1103512764146368586) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590957989897410068490) (lf 94567329153068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581237) (lf 954862084565925940) (lf 1581237) (lf 1581237)) (node (lf 14967038103) (lf 1103509461182251016) (lf 14967038103) (lf 14967038103)) (node (lf 2040041) (lf 8559964867118130970636) (lf 2040041) (lf 2040041))) (node (node (lf 12013838499) (lf 1008922871206674443) (lf 12013838499) (lf 12013838499)) (node (lf 12953559217) (lf 1053942375879884854) (lf 12953559217) (lf 12953559217)) (node (lf 105785658228184424395685918) (lf 1103478675795738646) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375385) (lf 6272586621870053474326) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 6494019608349008805910) (lf 548899)) (node (lf 125905692565637) (lf 1026943867054456843) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 8043744288718243676218) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 1130507970409906202) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552868493) (lf 3359063) (lf 8560226095687728234544) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 125352782102552) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 954875278705459276) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044872) (lf 1130507971483648042) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 29138736029715) (lf 125351036649483) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840787) (lf 8043699245025388494892) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461164236816) (lf 1035953267077333092) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 8559955857719852957704) (lf 974931) (lf 974931))) (node (node (lf 88521223397517) (lf 1008906381418037302) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 1053941276368257076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354475983060) (lf 1130507969470382092) (lf 136354475983060) (lf 136354475983060)) (node (lf 1040497) (lf 8191120057635816423436) (lf 1040497) (lf 1040497)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 8560172038198548529174) (lf 2483101701)) (node (lf 127005875364007) (lf 128650377510923) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503843529) (lf 1116994970223247418) (lf 15503843529) (lf 15503843529)) (node (lf 1876069) (lf 1130500274231050272) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3424613) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 7527091322972686172188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12248998395249496195084) (lf 981901275455766612) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307900137643) (lf 1130517867491098672) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1237015) (lf 963856087935844363) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1035922480751755308) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 1103458883646619656) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 8560172030501967134728) (lf 2056403) (lf 2056403))) (node (node (lf 4228112411) (lf 1116994971498381370) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 8043645207327418089526) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675210) (lf 1130493676355878932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 6051207677487115059220) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 6494019610548032061466) (lf 13221798021)) (node (lf 1450121) (lf 1116978477548142616) (lf 1450121) (lf 1450121)) (node (lf 1477237857751474244) (lf 9150566950839874437184) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9003074085041038983332) (lf 1130496975964553252) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2214731785) (lf 3342703) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1026906484464451612) (lf 12819243183) (lf 12819243183)) (node (lf 8707800064226900869260) (lf 1117009264277127252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 1130514570298343492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1261025489527685140) (lf 963864887586111532) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16577388711) (lf 7379562419573154644020) (lf 16577388711) (lf 16577388711)) (node (lf 14295916693) (lf 1103478674856214536) (lf 14295916693) (lf 14295916693)) (node (lf 8523800631) (lf 8559955859918876213260) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454621) (lf 954875276826345483) (lf 123708011454621) (lf 123708011454621)) (node (lf 105565935550638) (lf 8634058111277509328950) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701915) (lf 1130531059751780372) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 7674566191972782178324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 614411) (lf 3342667) (lf 7453340379872779288612) (lf 614411)) (node (lf 129205167038635) (lf 1116998268757737496) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 9150503904843137646664) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 1103478676869480486) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 819749698637578284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 1053962167089184858) (lf 14966972619) (lf 14966972619)) (node (lf 131407344877742) (lf 1130531063778312272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 837755303000948874) (lf 918833285130780683) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 136352328237236) (lf 963869283820683316) (lf 136352328237236) (lf 136352328237236)) (node (lf 14967038163) (lf 1103463281961631756) (lf 14967038163) (lf 14967038163)) (node (lf 2056429) (lf 6125012663782550487052) (lf 2056429) (lf 2056429))) (node (node (lf 15235113123) (lf 1117009263874179083) (lf 15235113123) (lf 15235113123)) (node (lf 869299194305052832) (lf 100064014762038) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025162959) (lf 1103492969447112726) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195163) (lf 6272613643467817746454) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 8560054944608236683286) (lf 1335429)) (node (lf 56628540137507) (lf 123154631360608) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840344261) (lf 981886980865081402) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 1130517866014703642) (lf 7181475939) (lf 7181475939))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 8191291225207982391364) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 128651317035032) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314768067) (lf 981896877409255500) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638257893) (lf 1130517867088445482) (lf 15638257893) (lf 15638257893))) (node (node (lf 46732801155093) (lf 136348770959384) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 9150539918246993887276) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 1117018059967430756) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 7674521149379438624776) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 100063074762763) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 98964503134260) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 1130517865075179532) (lf 1794139) (lf 1794139)) (node (lf 991329) (lf 7453277316283856453644) (lf 991329) (lf 991329)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 8781559988681230073878) (lf 4630618117)) (node (lf 11208532105) (lf 128651317035019) (lf 11208532105) (lf 11208532105)) (node (lf 15503909059) (lf 900825486107148352) (lf 15503909059) (lf 15503909059)) (node (lf 1603338648727339044) (lf 1103492970118201376) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1187979) (lf 3228009) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 8043645193033766928412) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301387) (lf 1026937270790029396) (lf 121510062301387) (lf 121510062301387)) (node (lf 129207851638955) (lf 1130531061630828592) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517438318590189256710) (lf 85769423388683) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307680295) (lf 1116987273641852972) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698586323) (lf 1103464381204840456) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 6375858207) (lf 1053947873035026443) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 8043681236124437119030) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 1130496974890811412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3162431) (lf 8781415878990712094752) (lf 319495)) (node (lf 1044931881714614408) (lf 94565516541976) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490495625) (lf 1008911878103760960) (lf 13490495625) (lf 13490495625)) (node (lf 65428391780391) (lf 1130507971080994852) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 9150638988642703196188) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1026938370301657174) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1103509465208782916) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 32437539397651) (lf 1008900883859898412) (lf 32437539397651) (lf 32437539397651)) (node (lf 135802505322663) (lf 8043681235024925491252) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672278) (lf 1103489669972656136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 6051207673089068548108) (lf 16712130743) (lf 16712130743))) (node (node (lf 123158188531868) (lf 1008918476045942860) (lf 123158188531868) (lf 123158188531868)) (node (lf 4362592305) (lf 8634085132875273601078) (lf 4362592305) (lf 4362592305)) (node (lf 52232909938767) (lf 1103469879702585366) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 8781397857995132813332) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1663115) (lf 3490125) (lf 7453250308979743342630) (lf 1663115)) (node (lf 6862972516324592599178) (lf 112157702848536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50032947060803) (lf 963880279876485192) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243941) (lf 1103489671985922086) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 94560952975371) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 8043618180232095678508) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 119855224062042) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 1130531064717836382) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983751221386) (lf 981883684142137396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814629418) (lf 981883682330198068) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068439) (lf 1130488178260787212) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261))) (node (node (lf 10773132750418740527108) (lf 1008923970718318603) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713411) (lf 7896071256936496496698) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340878) (lf 1103503964563554326) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326235) (lf 7674566193072293806102) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 7453223278585886048278) (lf 155653)) (node (lf 125905692565667) (lf 1008926172627337306) (lf 125905692565667) (lf 125905692565667)) (node (lf 1859779) (lf 864793391492759610) (lf 1859779) (lf 1859779)) (node (lf 6510338081) (lf 1130534358420930582) (lf 6510338081) (lf 6510338081))) (node (node (lf 42334217805837) (lf 3342673) (lf 7453277332776530870314) (lf 42334217805837)) (node (lf 1417261) (lf 116556688949272) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 9150611991234194735176) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755017) (lf 1130525563401519142) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 112155286503435) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 1053965466563592288) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 6272523563778688778248) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888187405) (lf 837769590141796359) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648939) (lf 8486529193584326639668) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101255881) (lf 1103473177566429196) (lf 15101255881) (lf 15101255881)) (node (lf 1126034063100707004) (lf 7010501415318493364236) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 1335443) (lf 3309867) (lf 8560081966206000955414) (lf 1335443)) (node (lf 10847144912193109417990) (lf 125353654616164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167502018) (lf 9150611983537613340730) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 1103472079396962336) (lf 15369789635) (lf 15369789635))) (node (node (lf 139275) (lf 3277151) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 6862963500321660567580) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 9150639015030982262860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 1103486374122078256) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670533) (lf 819740897712504843) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 9150566939844758159404) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1117019159479058534) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 7674566185375712411656) (lf 2007251) (lf 2007251))) (node (node (lf 8117414155484147122316) (lf 981886982677020730) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 8043618185729653817398) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224209946) (lf 1130534357749841932) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 8191264172823892541452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 6051252716781923729434) (lf 11074084997)) (node (lf 1908903) (lf 8456634379) (lf 1908903) (lf 1908903)) (node (lf 126458200178888) (lf 9150539929242110165056) (lf 126458200178888) (lf 126458200178888)) (node (lf 130307766132933) (lf 1130525562998865952) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8412670146501176623132) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 9150621005030519259220) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444022773874507946) (lf 1130514569895690302) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14362534034) (lf 819749699509993516) (lf 14362534034) (lf 14362534034)) (node (lf 12819292339) (lf 8633895980591412068404) (lf 12819292339) (lf 12819292339)) (node (lf 14698569923) (lf 1130491476527284232) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 6272559594774731063308) (lf 2007221) (lf 2007221))) (node (node (lf 53330676293657) (lf 918844280247222283) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405495) (lf 918834387998048310) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 1103489670777962516) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 6272586620770541846548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143287027277830) (lf 3350935) (lf 6494019616045590200356) (lf 9740205143287027277830)) (node (lf 58827831861283) (lf 1116991671687872536) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646729) (lf 1053947873438023744) (lf 1646729) (lf 1646729)) (node (lf 16577798375) (lf 1103503965503078436) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 810742498443296812) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1117010363788755030) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 1130525565817438282) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85231410240267290920763402) (lf 1116987274916986924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581239) (lf 9150503893848021368884) (lf 1581239) (lf 1581239)) (node (lf 14430134423) (lf 1130517864806744072) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 7453160222693544607756) (lf 2039929) (lf 2039929))) (node (node (lf 2886000675) (lf 1117004865827602443) (lf 2886000675) (lf 2886000675)) (node (lf 12953575601) (lf 8634112154473037873206) (lf 12953575601) (lf 12953575601)) (node (lf 69825364418639) (lf 1130494776001740822) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 7453232285785140805654) (lf 286731)) (node (lf 15369347237) (lf 1117012563684425818) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 918836586081779770) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 1130494776270176282) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017453136196747268) (lf 3473749) (lf 8560199070791429079082) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 1035953265466703896) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 1117002666804641864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 1130534359494672422) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161240211) (lf 119852807421963) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 864785693971841068) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 8634112179761805312100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7583965233) (lf 8190984947447971807240) (lf 7583965233) (lf 7583965233))) (node (node (lf 1279038238836817932) (lf 963870381587218443) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 1035926877858742324) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950549) (lf 1103478675124649996) (lf 16711950549) (lf 16711950549)) (node (lf 69826438225983) (lf 6494019602851450667020) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1089541) (lf 3506477) (lf 8781505945485701529622) (lf 1089541)) (node (lf 15503581351) (lf 126451354222603) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 1053944574903140410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 1103475377931894816) (lf 15772442819) (lf 15772442819))) (node (node (lf 253963) (lf 3514795) (lf 253963) (lf 253963)) (node (lf 6936768500368374268044) (lf 810733702350274588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 9150548947436481200212) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545428901930) (lf 1103492971191943216) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 954862087519248530) (lf 918820090991050763) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387137825643986964) (lf 8634112148975479734316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 128651317084266) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 8781415865796572561416) (lf 2023635) (lf 2023635))) (node (node (lf 4228128799) (lf 1053944576715079738) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 837769594705231926) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1103469879568367636) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 8560226075896518934540) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 6493992588950267789338) (lf 13221601413)) (node (lf 1351817) (lf 774704900767711256) (lf 1351817) (lf 1351817)) (node (lf 44535120437257) (lf 8265123235300205346880) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041039229092) (lf 1103473179177041956) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731789) (lf 3244399) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 9150548916650155622428) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 1053958869493825620) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 1103509464806129726) (lf 15906676941) (lf 15906676941))) (node (node (lf 13745439023113) (lf 954857684640038923) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292311) (lf 8633913994989921583156) (lf 12819292311) (lf 12819292311)) (node (lf 186922681647124) (lf 1130494775062216712) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 87046201075363972919787536) (lf 109958679560203) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 864796144299327662) (lf 963870384271835190) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832803997) (lf 1103503964429336596) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 6493974571253223391252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106507) (lf 3457353) (lf 8560054952304818077732) (lf 106507)) (node (lf 90068884532267569981440010) (lf 1053944574500093976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 105561572900928) (lf 13490495625) (lf 13490495625)) (node (lf 15504007335) (lf 1103512761596231716) (lf 15504007335) (lf 15504007335))) (node (node (lf 11879587985) (lf 3219847) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 8633895976193365557292) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966989007) (lf 8634112174264247173210) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994831) (lf 1130534361910591562) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102814874558611) (lf 819754097556504628) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688373) (lf 9150539922645040398388) (lf 16711688373) (lf 16711688373)) (node (lf 2023639) (lf 1130531058946473992) (lf 2023639) (lf 2023639)) (node (lf 2056427) (lf 8781325796003048243212) (lf 2056427) (lf 2056427))) (node (node (lf 15235063971) (lf 1053958868151468043) (lf 15235063971) (lf 15235063971)) (node (lf 12953559201) (lf 9150639002936354357302) (lf 12953559201) (lf 12953559201)) (node (lf 105785658223678075989245982) (lf 1130500273559961622) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408153) (lf 7674539171474529533974) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 7231889371298733047830) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1053965465221333003) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 9150548933142830039098) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 1130511268944838682) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 95118293049477) (lf 3408215) (lf 8560172060188781084734) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 126451354222616) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314784459) (lf 9150539935839179931724) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028488) (lf 1130511270018580522) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 29139004497941) (lf 125353654517784) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 8633995055385167888428) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 1053967664647323748) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 5903633718300100444168) (lf 974899) (lf 974899))) (node (node (lf 121506840682651) (lf 1026920779927552054) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150619963546) (lf 9150639001836842729524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136353804878024) (lf 1130511268005314572) (lf 136353804878024) (lf 136353804878024)) (node (lf 1040481) (lf 8560054939110678544396) (lf 1040481) (lf 1040481)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 8781532967083465801750) (lf 4630585349)) (node (lf 1035927981531652258) (lf 128652189499498) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909065) (lf 102263038017594) (lf 15503909065) (lf 15503909065)) (node (lf 57731139264581) (lf 1103486373048336416) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 647199) (lf 3457381) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 819740901605031964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495239061920104460) (lf 1008922872280514644) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962059) (lf 1103503966308384816) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 30238650343447) (lf 981870486713761803) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148056213) (lf 1053936878321745964) (lf 12148056213) (lf 12148056213)) (node (lf 6107586627) (lf 1130480481410842632) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 8781532959386884407304) (lf 2056371) (lf 2056371))) (node (node (lf 6375596059) (lf 102263910547514) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956063) (lf 8633941017687197483062) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956933029675162) (lf 1103473178103300116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 6272568606372032331796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 7010528444612839030810) (lf 7231862348606289805445)) (node (lf 1908913) (lf 85770362912792) (lf 1908913) (lf 1908913)) (node (lf 14027399365) (lf 981890280339488832) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 1103478676735262756) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3408241) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1026906485403975708) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 981902374027870294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929895) (lf 1103496271069052996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1261025489527685128) (lf 981879282806915079) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16577388695) (lf 8633941016587685855284) (lf 16577388695) (lf 16577388695)) (node (lf 14295802005) (lf 1130500272620437512) (lf 14295802005) (lf 14295802005)) (node (lf 7986798647) (lf 8781316788803793485836) (lf 7986798647) (lf 7986798647))) (node (node (lf 123708011454609) (lf 963882476215304203) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015844192430) (lf 981884781841825846) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825498701911) (lf 1130534358286712852) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 8560009907512451268628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155211) (lf 3375437) (lf 8191264186018032074788) (lf 1155211)) (node (lf 102816082649251) (lf 105561572507672) (lf 102816082649251) (lf 102816082649251)) (node (lf 15638012041) (lf 954873079682203720) (lf 15638012041) (lf 15638012041)) (node (lf 16577781927) (lf 1130500274633703462) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 136348770959367) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 7084387488397454164012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040714443) (lf 9150639022727563657306) (lf 16040714443) (lf 16040714443)) (node (lf 1076488969238724782) (lf 1103512764549021776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981870491076804746) (lf 954862082686615563) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1531963) (lf 9150548929844295155764) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 1130484879725854732) (lf 14430134423) (lf 14430134423)) (node (lf 2056413) (lf 6272586616372495335436) (lf 2056413) (lf 2056413))) (node (node (lf 8338730055520019054755) (lf 1117009265149542484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1116992771602710582) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 1130514567211335702) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244315) (lf 6493974572352735019030) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 8781415873493153955862) (lf 1597573)) (node (lf 56628540203047) (lf 1117015860944044043) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 981886981804605498) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 1130525562596212762) (lf 7181492323) (lf 7181492323))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 8781587038866296668234) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 136347495825432) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1026932872743518284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257865) (lf 1130525563669954602) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 774704900767711243) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 9150548925446248644652) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 125352782200932) (lf 114912724066449) (lf 114912724066449)) (node (lf 1666396739890462770) (lf 8559964864919107715080) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6936696433977169445004) (lf 1116992772475125814) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 1116991672091082804) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (node (lf 991297) (lf 7453340366678639755276) (lf 991297) (lf 991297)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 8560226081394077073430) (lf 2483200005)) (node (lf 1450151) (lf 128652189614186) (lf 1450151) (lf 1450151)) (node (lf 15503909071) (lf 900825487046672448) (lf 15503909071) (lf 15503909071)) (node (lf 1603336999258325028) (lf 1130514567882424352) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433745) (lf 3309929) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8633941003393546321948) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 9150611997831264501844) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234498250) (lf 1103512762401538096) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 84023517546408279848181766) (lf 1116978478823964700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 94566456623148) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1130485978969063432) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 5682263784414951669772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 1053947875249963072) (lf 1318945) (lf 1318945)) (node (lf 69823216705567) (lf 9150485880549023481910) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305051) (lf 1103478675661520916) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 7674521155976508391444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3211583) (lf 8560172043696106668064) (lf 1122313)) (node (lf 1400875) (lf 1116987273641295896) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 8634103152771341254720) (lf 1712329) (lf 1712329)) (node (lf 131407277777123) (lf 1103489671851704356) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219409) (lf 3506547) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 1116978477548830748) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 9150611998930776129622) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 1103512763743715396) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50029725442067) (lf 1053936877918584843) (lf 50029725442067) (lf 50029725442067)) (node (lf 135801968320663) (lf 900818889037381684) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540295949585891350) (lf 1130511267736879112) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16577781975) (lf 6124994649384040972300) (lf 16577781975) (lf 16577781975))) (node (node (lf 123158188531856) (lf 1053954470104891403) (lf 123158188531856) (lf 123158188531856)) (node (lf 4362592289) (lf 8634103147273783115830) (lf 4362592289) (lf 4362592289)) (node (lf 69825364451415) (lf 1130491477466808342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 6494019607249497178132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155085) (lf 3539277) (lf 7674638259462424887334) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1117004865827602456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 9150566955237920948296) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 94567328481304) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 8633913990591875072044) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1117012562812010586) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 1130534363252768862) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286173) (lf 98963563118603) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 9150566944242804670516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577650839) (lf 1103469879031496716) (lf 16577650839) (lf 16577650839)) (node (lf 2007229) (lf 7674539165976971395084) (lf 2007229) (lf 2007229))) (node (node (lf 10773348923200854310916) (lf 1026938369496236043) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 8043645209526441345082) (lf 14161584323) (lf 14161584323)) (node (lf 122610177982670) (lf 1130525562327777302) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440925) (lf 8560009908611962896406) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 7674584207470803320854) (lf 286725)) (node (lf 125906229436579) (lf 1053962166686400519) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 900822188511789114) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 1103469879971020826) (lf 6510223393) (lf 6510223393))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 8560081977201117233194) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 119854284357656) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1026930674659786824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 1103509463195516966) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 116553869885451) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 8043645201829859950636) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192781) (lf 1117015860944175200) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161873) (lf 7231754255613330292744) (lf 7584161873) (lf 7584161873))) (node (node (lf 10477894764999764770828) (lf 837769595577647158) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103916399583387) (lf 1026919678603984948) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950551) (lf 1130494775330652172) (lf 16711950551) (lf 16711950551)) (node (lf 8523735135) (lf 7453223273088327909388) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1597587) (lf 3375405) (lf 8781442895090918227990) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1117018059967332363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 8634112156672061128762) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 1130493677161185312) (lf 15369789603) (lf 15369789603))) (node (node (lf 253969) (lf 3293535) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 7822194192156302082076) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1117004865827897420) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 1130507971886301232) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136348821) (lf 837755301926486044) (lf 117110136348821) (lf 117110136348821)) (node (lf 169328347856932) (lf 981879285223211052) (lf 169328347856932) (lf 169328347856932)) (node (lf 941365585509941392) (lf 126452293828710) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 8560009900915381501960) (lf 2007219) (lf 2007219))) (node (node (lf 8117414157133615890572) (lf 1008908580441292858) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 8633913996089433210934) (lf 12685058205) (lf 12685058205)) (node (lf 1558295504352788506) (lf 1103464382010146836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 8560199054298754662412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 6272613645666841002010) (lf 13221568645)) (node (lf 15637733513) (lf 9329164400) (lf 15637733513) (lf 15637733513)) (node (lf 126458200178882) (lf 954868682575216704) (lf 126458200178882) (lf 126458200178882)) (node (lf 128108474179749) (lf 1103509462792863776) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113261375783050) (lf 3506539) (lf 113261375783050) (lf 113261375783050)) (node (lf 7449468971) (lf 954848890426392604) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 1035944470984310868) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726117) (lf 1103496270666399806) (lf 15906726117) (lf 15906726117))) (node (node (lf 117659959222418) (lf 837764092583575559) (lf 117659959222418) (lf 117659959222418)) (node (lf 12282388647) (lf 819754095744565300) (lf 12282388647) (lf 12282388647)) (node (lf 14698569875) (lf 1103472077786349576) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 6493920523659648335884) (lf 8523817079) (lf 8523817079))) (node (node (lf 87045020344130017658339344) (lf 954873077803057163) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405487) (lf 9150539923744552026166) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 1130514567077117972) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 6493947549655459119124) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490069641) (lf 3547567) (lf 7010528450110397169700) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 98964502642712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012041) (lf 9150639008433912496192) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 1130525563267301412) (lf 15638257831) (lf 15638257831))) (node (node (lf 10805715081) (lf 3473785) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9150395803058917769260) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 8634085152666482901082) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 1103509465611436106) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85232590831888008332066826) (lf 94566456066055) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688375) (lf 918833288486420532) (lf 16711688375) (lf 16711688375)) (node (lf 1827031) (lf 1103503963624030216) (lf 1827031) (lf 1827031)) (node (lf 206716307161192) (lf 7674521151578461880332) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11208532131) (lf 1117004867103031372) (lf 11208532131) (lf 11208532131)) (node (lf 12953575585) (lf 1035927977370370102) (lf 12953575585) (lf 12953575585)) (node (lf 105784551419033653416149022) (lf 1103475377260806166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 8191264177221939052564) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 7674593214670058078230) (lf 286739)) (node (lf 12148056197) (lf 119855223881735) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 9150503897146556252218) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305041) (lf 1130496975293464602) (lf 15101305041) (lf 15101305041))) (node (node (lf 95118293082253) (lf 3490133) (lf 8560226092389193351210) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 125351842578456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416455883) (lf 109959619412040) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044900) (lf 1103478677137915946) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7748434236364146507923) (lf 119856096296984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 864785694911365164) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298487312) (lf 1035953266137808996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488242360368) (lf 6493920521460625080328) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1279039888305586188) (lf 981884783653765174) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102816351084699) (lf 9150620987438333214772) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711852233) (lf 1130500272888872972) (lf 16711852233) (lf 16711852233)) (node (lf 14093884494345342271550) (lf 7010528436916257636364) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 872488965) (lf 3522861) (lf 7453367393773962166294) (lf 872488965)) (node (lf 15503646887) (lf 126452293746699) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167501956) (lf 9150639005135377612858) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 1130496975696117792) (lf 15772442787) (lf 15772442787))) (node (node (lf 385035) (lf 3375461) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 9150395794262824747036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 981901274516242516) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630361895557480490) (lf 1130514568956166192) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 954862087049461892) (lf 954848888546885643) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 169328347742228) (lf 1035922479812231212) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839167571) (lf 1117021358905032810) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 102262098051083) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244511) (lf 7379562420672666271798) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 1130491477332590612) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 5682272796012252938260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 7453223280784909303834) (lf 11074183301)) (node (lf 1908901) (lf 1026906483658555416) (lf 1908901) (lf 1908901)) (node (lf 57729259970569) (lf 8634058116775067467840) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003056068993060733092) (lf 1130494776941264932) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 1117009263874408532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 1130531062570352702) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768329) (lf 954857688331354156) (lf 18143619768329) (lf 18143619768329)) (node (lf 16577454263) (lf 837768494254080052) (lf 16577454263) (lf 16577454263)) (node (lf 1531270608053633044) (lf 1103475376321282056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679))) (node (node (lf 106113677893777) (lf 109960491827272) (lf 106113677893777) (lf 106113677893777)) (node (lf 105565935583414) (lf 8412697182392592056374) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832738461) (lf 1130525562193559572) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 7010483405318030360596) (lf 3293453) (lf 3293453)))) (node (node (node (lf 221195) (lf 3195211) (lf 8781415881189735350308) (lf 221195)) (node (lf 102816082665643) (lf 1116994970222805016) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638077641) (lf 1116998269160849472) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 819749697698054188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730831) (lf 1035947768579670106) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 1130525566220091472) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407060603027) (lf 837768496066019380) (lf 120407060603027) (lf 120407060603027)) (node (lf 2039989) (lf 954862085505450036) (lf 2039989) (lf 2039989)) (node (lf 1761431) (lf 1103512759717183496) (lf 1761431) (lf 1761431)) (node (lf 2056411) (lf 5903651734897633214476) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 116555749425163) (lf 11476983971) (lf 11476983971)) (node (lf 106115557105825) (lf 1053942376819408950) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195735) (lf 1130507970141470742) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490073) (lf 8781343815899115896854) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 7453250300183650320406) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1053965467436007520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 8265123232001670463546) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3424599) (lf 8560226103384309628990) (lf 112710479093893)) (node (lf 97318390292645) (lf 128650377510936) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 9150548943038434689100) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 1130514568553513002) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 128652189450264) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 9150503889449974857772) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 9150639028225121796196) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 6493929528659879837704) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 1053942375476805643) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224218816401005428890) (lf 1053941277307781172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136354475983048) (lf 1130514566540247052) (lf 136354475983048) (lf 136354475983048)) (node (lf 1040449) (lf 8781415867995595816972) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1409392645) (lf 3260721) (lf 7674755344256643710998) (lf 1409392645)) (node (lf 11879637157) (lf 1117021358502264843) (lf 11879637157) (lf 11879637157)) (node (lf 14430101699) (lf 1116994970625966138) (lf 14430101699) (lf 14430101699)) (node (lf 57731139018789) (lf 1130507970812559392) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 7527109337371195686940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495237412451287052) (lf 1008922873220038740) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962027) (lf 1130525564072607792) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 47832447000599) (lf 981870490002604060) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 9150638997438796218412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586579) (lf 1103463281693196296) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 7674755336560062316552) (lf 1859795) (lf 1859795))) (node (node (lf 4228112407) (lf 918839882200645643) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 864791191529979958) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1130494775867523092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 6493929535256949604372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 3473723) (lf 7453250302382673575962) (lf 73735)) (node (lf 15637815433) (lf 810742494416699416) (lf 15637815433) (lf 15637815433)) (node (lf 1646789) (lf 1008911877164236864) (lf 1646789) (lf 1646789)) (node (lf 61029942616103) (lf 1130500274499485732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1035913683719208988) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 9150566962934502342742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 1103503967650562116) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1261025489527668744) (lf 981879286095626284) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015642841255) (lf 864790092018352180) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1103486371437723656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 5682272791614206427148) (lf 7986667575) (lf 7986667575))) (node (node (lf 105563922071696) (lf 981896878281670732) (lf 105563922071696) (lf 105563922071696)) (node (lf 1581121) (lf 9150566945342316298294) (lf 1581121) (lf 1581121)) (node (lf 69825498701903) (lf 1103466581167652886) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 6272631656766815633428) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1269899) (lf 3440973) (lf 8781559996377811468324) (lf 1269899)) (node (lf 129205167055019) (lf 109958679560216) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1103486373450989606) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 85763786211339) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 7379535393577343860780) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1827023) (lf 1053962168028708954) (lf 1827023) (lf 1827023)) (node (lf 131407344681134) (lf 1130534362313244752) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 981886983818403978) (lf 954862086377865268) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 34638576050203) (lf 963869284760207412) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716439) (lf 1103464381473275916) (lf 16577716439) (lf 16577716439)) (node (lf 2056381) (lf 6493947545257412608012) (lf 2056381) (lf 2056381))) (node (node (lf 1351717) (lf 116556688949259) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 7379562422871689527354) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 1103496267982045206) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277083) (lf 7231844335302459260950) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 7231916392896497319958) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1117015862219309152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 8634085135074296856634) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 1103509462390210586) (lf 6913024067) (lf 6913024067))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 8560289160376162697290) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8456634392) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 9150611993433217990732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 1103509463463952426) (lf 16712016101) (lf 16712016101))) (node (node (lf 83417800140907063963435012) (lf 774704907143184412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 963864886713696300) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556881) (lf 1117018060370149476) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 8781325793804024987656) (lf 2023669) (lf 2023669))) (node (node (lf 8117288054694580748428) (lf 918836587893719098) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 7084387493895012302902) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 1103509461450686476) (lf 50033349713947) (lf 50033349713947)) (node (lf 925793) (lf 8560145011103226118156) (lf 925793) (lf 925793)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 8781587010278994346006) (lf 4630814725)) (node (lf 11879637129) (lf 136347495825415) (lf 11879637129) (lf 11879637129)) (node (lf 117661570236610) (lf 8265060184905422045248) (lf 117661570236610) (lf 117661570236610)) (node (lf 1603338648727093284) (lf 1103496268653133856) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695889) (lf 3342697) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 864776898818342940) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 1026937271729553492) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234498218) (lf 1130534360165761072) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 84023517546408279781031942) (lf 85770362912779) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 1116987274044571692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 1103466580228128776) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 5903624713299868942348) (lf 2040053) (lf 2040053))) (node (node (lf 53328528777241) (lf 105560632983563) (lf 53328528777241) (lf 53328528777241)) (node (lf 96111964126363120197550110) (lf 900819989488533558) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 1130500273425743892) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 8559964871516177481748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3244351) (lf 8781532972581023940640) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 94566456066072) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638077641) (lf 9150611986836148224064) (lf 15638077641) (lf 15638077641)) (node (lf 15638257891) (lf 1130514568150859812) (lf 15638257891) (lf 15638257891))) (node (node (lf 9731940489) (lf 3252619) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 85770363600924) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 9150639020528540401750) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 1130534361507938372) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 50031738724379) (lf 1053936880133685292) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 9150485879449511854132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540295950055694358) (lf 1103492968507588616) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 16577781943) (lf 6272568601973985820684) (lf 16577781943) (lf 16577781943))) (node (node (lf 1335331) (lf 1053954472319729740) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 1026920778115612726) (lf 4362477601) (lf 4362477601)) (node (lf 52232909938719) (lf 1103472078725873686) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178773) (lf 7010528441314304147476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 24740152582149) (lf 3178833) (lf 7674755353052736733222) (lf 24740152582149)) (node (lf 8633913991695816810634) (lf 1026937269984591896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50033081278531) (lf 981894678385999944) (lf 50033081278531) (lf 50033081278531)) (node (lf 57731273498697) (lf 1103496269055787046) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 98965375057944) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 837764096207568940) (lf 12953460911) (lf 12953460911)) (node (lf 44535523156041) (lf 9150612004428334268512) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 1103512766159634536) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236565) (lf 98965375549492) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 981883683269722164) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101255893) (lf 1130491476795719692) (lf 15101255893) (lf 15101255893)) (node (lf 1941725) (lf 6272613637970259607564) (lf 1941725) (lf 1941725))) (node (node (lf 11611185315) (lf 117655261069323) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 8265006138411358617658) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1103509462121775126) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 8781370837496880168982) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p38474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc19c834d0696388c7028e8d01f607948c04501857601c43b883d507a20d341a583d71c0a3a340a781e50a0145364aa916d1d4601c43b880bd01820ae416e82d31d1a3afc0f28287051239bc6d2804b013605f48a683cf07ae0f9c7259187231309346b851878a0205440a78dd51c0a461607e81428a0303648b3805b038e201440388090f4e1eb43d887d310221f0441b80b90442019402f82f70caa140401a8ef7218a3b7a8a6c0bd018245b4751895505a63afc1438e6f05123694025809b05ba3a340f282b906720d34702824d1ae2460c7258193033645328c1c05b043e20443d387bd01aa459c8c0814f000a017a8c0c05b029e04e48bdc21f22b71f9c4678816a29b388c07d81b100b637541268d71029a00c406a913f8272017c593c7e312cf23ac3de49558ede259c59389550f2e2c1a587c04121c925ae253848692ab1dc48b083d722da3a8c3b7877112ce2bec3b68b2304c6255c4aa915b00e245324b3d15b22da3a8c03887710eda44fc4b3896b16062ce41318b0f07ae45ec8a6c0bd018a0b4c75f914d22fb0f9c7254b0f8ee245b4751913f161e0f3c1b4879d167d45e647988d8a2df13ac063516d8ee21db403c916ca27f45bc1eb913f22b61dbc03891791dfa460405e80c1018a0ae416e82d31d1a3afc02d917ca30301c41eb915b0ee20f5419c83591d1a016c0f282c3043e204440a87a70f5a20c43eb91831d7e46041775183a2b60c1c1f48e4b2306031c26d84ed0172036c77b51839c961ddc3ba807500ee36940d18e230302247a8bcc07122de0f5c89f915b0ee245248bc83d506720d64746805b03ca0b0c10f88150f5a1f5c05c80c923020fa472580cd01b6369477b807522b2031c71184e90b3a3bb28c0c0c907ae3afc8a780cf01aa3bdc6d28d7100ea010403480c70a2a027a8bcd1490ede1db406080c505720b7416991591d1a3afc711805b22ae16748a780cf22f23bb28bfc4bf094145be89f8771079e0f4419c835905720b4c16c8e8d1d7e3a8c02d81e5043e20443d3883122dd45e62508ef7097e36928b7c7970f260bc289fd15b0ee21dbc702916f1dfa45fc1e880c505b217f4751855922f203d407d913ea2ff45bc77e8e0500b2456c3b783d722f602f406080c505720b4c16c8ebf1d4601c48bed14d229e392c8608ef6a2f71dc48b0516f9c0a01648ad87710ede45242ee914700e61674711807702f645bc07a8ea322f20f5c8b080770ede1dc40bb915b017a031415c82d31d7e45348ab8e4b019e064c6d2517980b21dc41e783d106720ae416e813f1d1a45de3f481e522eb087c8b9c7b51031451e3b7876d228d45c640c80b90f6a1f6a8acc7710ede45628b7c7710eda45b616c827ea2d71dc41a6916987ce0f3a8b3c7710ede06a40d58e231c0a459603b9158a2b71dc48ad916387a245861b283d4a2bf079410f515d8ad617f28adc7710ede0304062915b1dfa17f42fc915d1c4605ec0828e050356182c725515d836215ac702515b8ee21dbc0dc81b51c0a388c8acc10502f5455e17791558172454e418915191d61f4a8a7c76f0eda037417788310f4e1f4c05c84dd228d45363b8876f01b20bbc41888370f4e1ec43e988090172452477e85f90bfe072c0be914d02ee388a8a6c17d02fe06046ea8da52297012404d51498ede1db42719147a2023bb28a2c771228702f41ea513da27a45063c89136a27f44ec711513d967e1e4c59d513b8ee21dbc89cc07702f544de3cc8b3ca26344c44285119874a173c88c40918122136289ac15f031120fe477883ea26707b4015484991e62122898c8f3107944be298854ca25b04dc1a048db91b61c72895c7fd111723944455129821a042c39e47ef826e1ede2d1889d0f6e22542ad47bb8f761fba44dc887112f23cc44d47b9912e16843dc889ea24f221c449c8f31125449619488450f76223c2a65123865244863fe884191ca210288fc5330b4544762e7809103a2068a88dc1f305b609f288cc1cf0122068a88bc757222b04dc2ad50b78e621c8c85b5113874a1e12888c2d904f5443e16b827c8a57172c366841d099d148e29180bf0a554436297854aa21700640138426a21307ac0f48396a20f0e4c1cb910580f207a416c827c853b07a414e827aa20715e42b9810e86670ccc0808128a1931004864510180f613c420084a48003001c00082bd044243fe17990fd902243ee4758830872f1dc41cb485b91d6216a87cc3a30f0943de220875d087d43d60738068a1e7233c3f350f1888243be32f86650e7943b6061802a83db07ac0f6873ca1d713c421f50e9866a04a2873c76b0b31439607790e388e201a2870c0e703ad437e27d80c68a1f137428750dd81ce076286dc0e721b311b403450d78b36430486350d58b8e1362869c60d09da14a2868c76d0ee230c2867c0ed06114336475887ea1970b5437c50c980f613c424e46118c221e12863cd610b3a35a2862c4eb08aa430e1fc8440842b13ac10a50c18c1a13b42fc50bf89d61184220446981d611a403450bd89d6118421f421588c214a2103c215040e00aa85dc5cf07521e1285cc7330e4a42de1d290b58b9e1e12859c2db04fd42c60f7827aa15f11f435648b191de22c2856c5c70f0942ae23e85a6a15319cc85145218a32148406348f191e623c2853c10d02e9429629e853f0055428e0f782d70469) (ReplayFast.packedGroup 6 0x3243d891df22c63844748916b008245fc75980db1c6601a48ee8eb71cea47543b7876d0e621ca488084671d5e19dc353859d19d9475632b84671d7545fe02081e523be384416591d510261eac8bf8eb709da476a8eac2cb00b6088432b8ebb08e711cc034516b9aaa034c8b58e32a2ff01d48f4881f10de13ac8b48eaf0d4e1674134848b050a129c04f516980ea1dbc3b6917e8f63456406480a70792024c8be8e750596016c6f691631d2207948ea8d5501a638cc8d591691c22087c07d88170f621f9c09c814d1b7e0f9c0cd81d6a3ab0f248ac80c90082465a8dac261185145661e4807522fa39d404991e122c63a448d080c522b246d48ea515983ca0b2c02d876f0eda477c70891590442440475786a723b63adc2ce91eb99ee1b6c67951db8ede45728acd1df1c2247a4165805b102a1eb43eb80b922b206d471991db1d6d458e3b882d922c547863b8876d00de01c47088e9122760b648ecc025050547568f482cb00b61dc405c87d70f5a20548ec833922d20f5416c8e9103ca088432b8ebb049e09648ea51d980b61dc43b6821f22be077c74882d9050545a63b8833922d146d603a9159236a2c568d58e328793024c8f4917d1cea0b2c02d87710ede46646c7916d00da3a441e483cf162a476405c83d5018203148ac8e3323c237b48da81b9229a3adc0e985f8a2b306a40d58e1122b237b28f0c76f23be38440da915d1d6d47660f2806d0596016c3b7876d0faa1f5c3d587ad103e205411086571d76440475786a704d20a2c1278e569d5715bc0a44b15879245143b8919922da3a446c7917d0126033406880cb1c663acc6aa83d5018a476458a804521c92c566c78e570516363c3ba87730ede1db488090c51d5e3aac26b86a7095a2c528ecc7750ee61dbc3b687310e5219dc34e91010a4e135c0238068879345f404991e11d6639d48cc916d1d220794165805b0672087c40a87ad0fae363c03691e923b202e406683c91c6547a63b7876d09ca479e8808eae8793363c036876f218203bc75b84e70172032c6aa84eb23ca0f24063801721c9479607791e38c2607728ecc76f23b2477c70881b503523adc8608e32a3c339d48cc916d1d220794165805b0672087c40a87ad0fae363c03680d109c202e48ec91df1c2206d40d48eb723ba38ca8efc07722b1477627b91db8ede46328ecc7711bda0d940d581b907a238cc75b80bd23af182c0ee4b2f8eda2cbc59a86dd167947567198e571aaa46746f651d381ea03ec89d8e0ea3a3440470b51cf80be001409c42f581ba138417a51bba37613846b251cd810e0bbc8e5c7cb239323b441951c780f613a406351bda37a02e28e2c8df0fc9470e3b68c6d18ca1b7463151c18fca46fe46f87d6a37b1f648798138a3770b048db8d6505eb02e438287db05ea1ed63da8838a37301bc0388e0ea36f037406a8d64a2fb0b743b8917ca36b38440d88deca367383c0d88de8a29701d40cd914aa36321bc24451af91d61f8a8cec0590066034c0a7915180be02e48a887bc8a03233c3fb415b8ee21db48d840938eee1dcc3b8876d0a02467403a815b01260b748d782af236307bc14151af8126459e3b883e506960f3a049c15b1cde3a340f0805b0a020a143bb87730ee2024c05380b322ce392c1f48ebf055e0b641ea83d1235b0ce41eb91a4a35343f417740938a02024c75f82d30ee20c041e8409382b639bc74681e1233a01d428082850eee1dcc3b8876d05ca0abc16c82830036009489d8e2300de024c8d380d901ba03547258ef721ca35c2049c2d9233a01d404984db018d469e15e805b0ee202e48ab87d707ae1eb41e788150672087a8c1d15f07ae0ce41e7415b8ee2056c16e917d86960f520add17d02fa024c0ad8e4b07ce075a0add19d0a020a9475f824d1ae2035414f8ea31d1a079402d917d02fa4534711804b012601d404e82bb00e20a143b8916723060f3c1eb82ef229e20c477b87a7098e12fc3d2881d1dbe3bb4133803507ee056c00a496792ce20428c3c1b1027145f68d48339233a14041528ebf049a35c406a8057230e392c14f8ea30576024c3b8917d07a2075c16e819b1d1a37548af803110221e9c3de805f029a469a8bed18722f946ae0c9914ca353461c725877122d146262758ef6a30f46248ce8501053e3a8c8d082dd1d1a07941528ebf057601c43b89183079e0f5c8c35183a33a14041528ebf053e3a8c0f282bb0672460c8d3c34d1c09469617790fd043d468e4758810a3431dc48b1519f91da1fca8cec50123320b4c3b883d10a020c048ccc7770ee61dc43b682b3056e01e416c9198812714043bb87730ee21db405d80bd07a20c1404982b323370adc8ccc1e90505024e2808771017a0f441828ebf07ae451405f80bb050a1dbc3b6809301ca038406f84a11dee392c6b88eed22ce0d2c02b80731d1a0af48a7519788ca01a28cac76f0eda44028c9c167232302e43f9918f91da1f528c6c60b0bf10fa63b882d307d20f428bac0b922ea1f6a8c5c0b922a220128a6c7710ede01dc0bb4501a2da3a8c3b8914d12aa392c2808ebf07ca0f3c19c834d06963814746805903ca0b0c1248253043e39bc6b888110066034c0a791818f4e1ef402f49558ee20f9c1e84501a2da3a8c4aa82871cde0a246d2804b00ea0aec8a687710ede392c8b3824d1ae214040be809b228a)) (q (ReplayFast.packedGroup 6 0x383c05c87d50fae1eac3d687f30fca059c09f859d0ab217f474e5207a2da032406c80dd01aa033c7178e9b1aa2362c1f3804100d201d404f851b03b932868b69207035646cc6508e2ea40f016c16091a7119a078437f8e53049e3a82650d16d227603fc6dd914d02fa016c16087710eda0f9c8d583cf1b160ce401b80870f921f2c3d387ab102220cc11282f30daa1b6c59c4ad7a3d6118402d809309ca01cc17883c905821ddc3b9828523322b5c157824f049a3a846a886ff01aa23340d591b3235638ba56bd19900ea0a148f584610126139403983c922fa1dc43b7876d0e621ca416c828312aa00940ef913b240a469c06c80d51c12351412c86771c921bfc32b8cef15ae348423e8099194148160d581b11c1147ae230809309ca01cc17883c922fa1dc43b691eb1bd201e416c827f05062554142802503be377489d80d91bb206a48d351eb80e60b043bb87730eda097435381e523d609641278d3d1bc20abc06a82871db209a459c86db2407207c8e482f2a3d71db439887290cee38048f0c6ff0cae34828d8c2871b0545fe02190f4a2f31db45f78beb0db62f92744c03100bd1186049917d07920bc42308e710d4e1ddc3b9876d22f238ac1f38e89049e0abc727828716721e5c5854e898eda1cc439486771d121bfc6968797238545e6049917d07920bc42308e710d4e379402c84e500e60b043b680d9035645e474486ff119a0a1c727824d1a9a053c54b5179835609641278d4d233a393a230cde500b2139403982c10ee21db403c82d904fe0a0c142802503fe44ec7278e0d0362255471580d9233a353446682590dfe3a22178d17f22fa1dbc3b682f108c245568808e7c989f23b43e548cda2aa0bca230c09322fa233417891e107921dbc3b686572202313c7748287049e397a1bcc33922bd0bc68f091df237223341e4917d01261a9c1bc8e0d0cae38841788287049e382a178d1df0cae38840f2805b05821dc43b68269103a207c3d387ab1062204c8af8339079e0f5c17882ef0e0a1b6c06a8e1b1672350422f91b086f3024c8f0917d06f2118232dc76f01b2037471590c11d011186353876f0eda480c8ed8e8486f3024c8f086a709ca11dc8ef91b9119a0f24160876d00b60794902837908c2196c8bc87a710621c0c17b87971a5945e63e9881d0172058413650d78f2230ba32dc76f0eda47aa230c28523be1dbc3b680c901b2037406a80cf05d619642cf846119e5167e8ed8eee88c311842cf4659a3b636722cfd0d71a890de632b86590cb6079402d86a705821ddc3b987710ede1db4134881d103e1e9c3d588311026457c19c83cf07ae0bc436d8b3919ee4344157820d0b3e0de40fb8d190c7622be38e9179115d481604991e10d4e1dbc3b692038b3a47f63c38cf6a3c3477c8dc88cd01260f24160917d0ee21dbc3b68e711c1e016c88091db23c23a5c74e84e5036a167405c87d30faa1f5c3d387ab0f5a20c4437881523fa087c19c83cf07ae0bdc8ffc6db0daa33da8fec76d0ede440474b84e50026123436a86dd19f547de07291bf8096026a466d1df01260f24160917d0ede1db488091db119a45fc7388e9d1c1e3a5c273807323c2016c8ed8e9d0ee206d48df80b922ae1f5c1eb87ad079e205419c8224a3c3032406e80d5019e3a6c6a88a311b1546fe8ed8e9d0b3a06d4039805b23be0a148df80b90192037406a80cf1d3635446c58461a3e611848f751bf850a01cc02d87710faa1f5c3d587ad0fe621bc40a822504420ce40078013228a0f540b38487018205f425380850142362a8d8d199164701048fb48cda3b6477c04983c9058245f44668c4f0d4e3b647068b231d093b66038805b03ca1ec4676c2691026339e476881e9647024c8be83c9119a313c353825d0eee1dcc3b7876d0e621ca42ce8ced164619dc12782ae989f01c48ed876d0ede44048ef8e171cfa3b940da81e509ce469c06480dd01aa033c7718d611b2e28c602090e2919b01c48ed876d0ede44048ef82c1050a0a1c1448a310e0a1bfc17482eb119a385c73e8ee5036a016c3d884e722e1281e8df8814919b1dbc3b684e50d4e3b64466805b23fe281a466c4e50d4e3b6403891e1119a1eb440a87b11c9e093c74448cd80ea1dbc3b687d7119a02e437581b50bb206bc2f18e0b1c36339c7048c4f009603940e9809a9db301c46ce8e671d0a3bbc03a804b00b6039404f87b1094e131c4098ed90f560fdc8d84a31a3b6477c16091fd09ca1a9c37288cd0f5a20545188e852403016c3d84a318ede1db45188cf30f6247fe2ce8e0ca3fb0a24143828500e2476c3b6876f2202477c1608d971c2e39f472f8ee500b61ec402584e7036a204c40a87ab0f5a1fcc3eb88cd01721b9406e826123fa3b8a8edc4f723b547f603a876d0ede44048ef8e1705820394275809b23b605f477284e7036a02e40b280d901f238f48a58dc6a36b1dc43b691b51a4147ee73e8d610f62035487f4b2d8eda2cb459986d7165d47860388d871af636748f087b0a3f31f4c47587c8a3ef037c03451f5819e0a3417951f380ea010404d51f18ee21db461586d7184d2b5e3b8876f19de30a40af8ad6a3df01a48f6c7770eea010402181a4a2d313a48b451e1902a06d43d691dd8fae02e28bfc77105b245ae1a683d4a2b3077c14147b183ca08821e4d17d012639d41e49159014a) (q (ReplayFast.packedGroup 6 0x12c3e2883105ee1c2c70d80e5013e131c70a844f006a018a924ce0b050e3844923c7210e621dcc3b682550c9a491c5da8bdd03f22d12923c36506c62d540fc8c5ca48b1c8439887730eda2fbc9228e0b050e384412a8363172e19340fc8d18a48b1db412483651c2231a41748d2ca48749041d582850eee1c8439887730eda0ce41dd83ad147a31a49218239049e09241b58e0d1c220fcc5cb8a9b067a0a246ec8d7b02860384025914b004a027c6d582170236192c20e8ccca4871c8439887730eda382c1b58287172e38440fc8d1904aa1932920c3ab0eda1f841dd83ad18d2319c9204e6b83f21a1c73552418eda2a6c1b58b9723be01dc3bb87210ede1cc43b9877102f603fc68283f304aa193468c81f91b66389a682c25d07e246ac8d88d8f0516395a633c0770eee1dbc3b6877104920dc41f98d2f02ee074c3cd8d048fc30dfc1d8837f0eda1f845da83710f222fb23f0c76d06ca0da43c88c6686ff1db45f7836506d231a43ce8d2e86270df41bf831306220c3c12f87df8fc246843ef523d84a6093470882871c151f7e1428e131ab2477c6f7923d1b26037c8f981790326370c71b814b23be37bc06f91f3032638dc0d581791b86016409c87e30fce23ac46787df102e047c8af803d1cf208ec72d523d85160a2472d824b1d4d1f863b78771247a384c03b91df1bde490471b817b235603fc6c98dc3019605343f05241a3be37bc069814f0fc348fc02b805f0f7a1efc47588ed10221f848af8e79023e364c14582891cb608dc753411f80ee1dbc3b881791b86047c0be817682f301dc3b7877102f148fe03b876f0ee200bc0188d931b8605e607f819702f148f63b8923b07a21db45a2c36506d62d128d0d1a124770b8416982e6a4730c441dd837ca29703848a55237829e05346d791ab1ae948d63b682e1246713bc37b52318fc223b43df522f9c1e1a9c70b50c7a18e35022f1c4db09ea13bc27d85e322ae03747778ee30b3a386a2f1c1610bc63872916cb250bba2c72915c4fb0ded48a617092278eda489627c86f6a4471db437b522189de031a90fc2bb057a39c290ec6550de5486e27d85f8a433138c8aa516b8ee245aa90bc0ff2275485690a92171aea05fc6bd5217830a06046d552159b5e38240c18d7e9b6736cc0a58de0a4270b941735211869a050a596c30f165948169028dd903523772907c0b9231e207a8dac8eb103946c68da91b11b1548363b7876d22023a5a905c07905b21dc43b6827f05060a140ef91a6a4130f5c17b52078172281c8af51fb91be20528f5cde91b7635448f0c14d0271474e06a80cf1a6946d614682891ca546ce403918391be1f02744c05b1d11458e3538e7c9de7053c0e34b2f8ede1db4272915485e3016405c91c1027d0b9e8be876f0eda0b9c17891548f4f20c417b43c981ba02e2178c05b05ce0bc404983c9058245f439887290f4e093c1268677232a37d46b08ee90dfe195c54a814f1c7a255416c8e97236a47ea596c32722620df23d6c8f310a11eae38286ff1de51e9e17383c922fa024c3bb87730e621ca43d386770f5639ac8b186ff0cae0abc72991b516591eae39887210ee6193412d876f0eda440477491830dfe195c5978d0f233218dc06f804121b23b4a3d3c05b0f560b9c178809307920b043b7876d04b244046fa8e5f1ac2078406a8033230646cc3d682f305de1b541eb822110221e9c3de805f029e479471e47ad80b61dc441888350f4e1eb440887c1043e017c19c814f079e0f9c71e51b381aa016c1608ee309c21c141798831106a1e9c3d687d310221f04110821f00be1b7409a8a450171460e142828722da3a5a3d5c2e705e21dbc3b687ab15af44046fa47aba2fa0f241738ad723061dc41e7833901261dbc3b68059220201c4160876d0e621ca473e81e522be204c3d5881f04d20a1c72f824f0cee478477451838ee246546508e969a431dc41e84ca185b20f4256bcad705ce1dbc3b691010ee23a5c16c916095af0b9c1e4917d01261dbc3b687310e520f9c56b8677194247848808ee899431dbc3b6915495af0b9c8be876f0eda45541e4825908c2093c03882e701260b043b7876d23060a1c8808e5e88c3036406a8d4485cf0f248be809308c22b5c3538ca101b2035417383e7236609646a242e79942118456b81e501261a9c02d807307920b043b8876d079e0ce41b4915f10261eac40f826905ce319c3c88c689943024c56b86a723d61184272807307920b048be8ca1035606c48c182870512474c1f38d21049e382c8d58d829a431db439887290cee481c1748d210cae36848d58e20a40f1db463091c30db631a28e9d1b3049e389a8c1c1e500b61dc4134881d103e1e9c3d588311026460c17751b38eda1cc4394867723c23922650c05b05821dc405c87d30fae1e9c3d68831102a457c19c83cf07ae1c0c17b4ad7a3d6118402d809309ca01cc1e482c115ae45b49038ca11c5e06ac05c87d70f5a20548d98d5104b209347508e530cae078411051b380b606ac05c87d70f5a20543e987a70f7a46740a78e5300be093c0038ea10cae0882650c09307920bc403984e508c247ac56b9207194245b48e9805b058245f43b887310e5225541f380bd018a0f3c19c81d702fa46cc8d581911b1636ec1468e53049e093433b8ea11aa21bfc32b814d152946ce039876f2366) (ReplayFast.packedGroup 6 0xafc3bb87730226383c8dc86e1055e383412681e51a8209a406a8155903a43ec17741138eee0bec8d08e1312be178c1f981bd06d6044c70882bf023e1dbc3b6825d05ae0b6c7068e2300b628f44cb8a3b172e2a6c5f7830f07720cf41c082f510a2386c47990c10fd63874273915701aa05524cbc2bf0ede1db41dd83bd0f1a265c70e82f52182386a2f1c76d0ee2178a4afc11305f638448d08e13057e047c39a87290eda0ce41158e0d06be016c1b2895f05b6388c5368e0907b231a43c691db1c3929b67118e11057e1dbc3b68a3d07b631a41de878d1c3a430470d89bb05e928f67118e110ede1db43b890d10f1a38748608e1b137b1c1461649ab8eda1dc457e8b3907622c2a4afc05b1c1e46e40f28ced22bd044e8d082fb023e257c0898e0c92bf384c135876d0ee2056c370895f15fa2ce41d883651615257e3bb877315d91b8670987770ee62bb408c45e3976a300208cc76d0ee2318457e4113823e0bec13591a10eee086408983d707e60d941b8811884d71ddc3b9876d00f201d4159895e8233016c17d8e112342384c15f811f0ede1db408c826b17de265c5e98d21102223ac41882ef019203740638e1b0bc64304711878d1c3909ae08c82fb1c22468470982bf023e1ddc3b9876d0ee20eec19e8b391a5e37640a180250506383c1578ed9049e0834710867d1a31046617d8e112342384c15f811f0eee1dcc3b6877115fa2e9c617833d1bb2050c01282831c1e0abc76c824f041a388433e8c228227383402d82fb1c22468470982bf023e1ddc3b787730eda1dc43708e09137a434460c8afd135a26ac60083b3174e348440c881506c622a446f8b4d14da1ecc410826b1c1e0a0c01481df03d20adc07081d7033602646d584a3181604640898e1708f600524dec6e11c12468470682fb1c22384c08f89bd0192035406e80cf03ae07746a08e1b1af647bc03a8520937b2ed419c805b057e1db44de83b1075e28f4690881911521f6c7358a3b017139ae3b684db018e1bdc0778e2309c2386a690c05b0eda1dc469049bd80b61db43b889bd05de20d446f88151a43457c10f91591c1d1b868d08e0d00b60bec7088e13057e047c3b68771035a0f6406c8c01137631a41779157077620d426d88df102a089491186e11c45317640a821e95db08e415742fb823e0bec1f2811f05f626a691d8d2085f726a43b68c5d1c262bb41808bb505f60ec469687210e621dcc3b6824904aa0da4710864d1a5e1a1c68c42fb98ba095417d8e2095db317470989a90eda2ce41d883bb16160d945764c5d93521cd4394876d23be08f41af8c5d176a0c04630cb3907762bb25dac76d176a0eb41dd8c68976b1db45f783b11769317612a8ecf05f61db4594c7970f4234b217dc76d0e621c84124877304aa1934594823d0e522c2c62e82fb18ca19ec7358c6096530c041b88b3516521a1c59b49a98eda1dc457e830105f630b46008d211352477c3b8876d185a434439087350e621ca43b9823d049209541af864d174e308c1d98ecf0cf6309c735d2250ced26a686887210e621dcc3b687711c260ecc5d3824904aa0da4710864d185e1a1c611437f91be20548af411f86fe047c4d44d0587662e9a4d4d0d10e421cc43b9876d0ee2092412a864d18461e5c600837106d630bc5a68e6b18590dfe08f90d10e421cd439887290ee61db43b891a106fe477c4d48ea71a0a30041d98ba706be0d8c11c8245169a395c32681f91845341614292431d22477c6f68ea70eee1db43b8836507e62e9c682833d047239d24d4c76d0ee243444d48c0106e2435a4d4c76d0ee20ba4616437f9c22047c8d08e130eda1dc44d690d1050a1ddc3b7837f017a03144d48e0b050e0a347078d7b05020b6c00d8e2301361e3470e85f9185a0ba460081d307e526a608f91a11c2638441bf876d0ee226b41428239246238340628e131c220afc3b8876d135626a470782e303ca491e136882111be20543f0c7b10fbf1954378437f857e1dc43b6811f135626b44d4828504fe383c1438e0b0472093c7068e2103ca09b441088df102a1ec432a86570de6388a189c7991a59097e27c80c6823f468408f87e106fe097c75382491cb61e5c923425f823e1f8470991df1bde0a149218e9304be0c4c42888f3107a0a1c1448d9302f2370c07b87df247b0c3c193411f8fc20c4c42888f3107a0a1419c8311247a2d549218e9304be047c73c8239047a396c1438ea6823f0ce45aa828524863a4c038811f050e0a2c7538d9304a6356407191df1bde01dc3b7876d0ee205ec8d580271c6e06ac8ce84db018e129416a92459d8a1394768524380ee1db43b89242823f01dc142876d0ee2396c193824d04923564753811f1b260a24749923183d20a0208fc0d5247e477c6f781791b8603dc0a68e892462047a5aac77116a948f619c87e10ee2384c5aad23b07a91f86142876d0ee248f43f0833907760eb451e8c6916aa383c140802503de383419e81431bb12d563b68a3d07560a143b891df18ce0dac5cb8b5524870a04920c02522752d5639087310ee61db46f48e53067a07e47388d19048a19325a2c1df05010c4e189923d07020c44187837f07621db45a2876d16aa0d8c5da523d850a097c9209243248a0ec4924923d0472093c1248d411c1a3884708805701aa457c1448819102235ec45488eb00ea)))) (q (q (ReplayFast.packedGroup 6 0xf5c93c89551c7945ae0b0876d0ee245ac9578ecb05c20f541ac8e8524660b843b883d506720f4402b876d1dde035c95992b71dc94ace777806f09ba4ae49598e9ca5733bbc26e806f0eda1dc403c827f24160c0475b52af80de1db43b883771d3a01e444e82db255e0a0c7428ee503be0b2495c92331ddd4ae602b876d01ae137490e9170a56b13e437d516ba55a4a4c91a92ad25260b842ce816100de1db48b592b71dc6137c95a516ba55a16740b0916b2522137c9578ee2a56f13d437b52b580ae1dc47628ee305c2035c1ea833906b239f4959c2c3240d469e17086f6a2d7469c9578e9305c245aa8d3c06f0eda1dc474b8ec51dc601e416c889d04fe0f4406b82831cfa0a140ef91a706023aba956c59d02c201bc3b6877106ee4a4403c889d05b60a0c0ef92af24664ab2958c0e5056d4abe3b880790eda0b6c14180290ede13d425252ad80ae1db47718e7d09f2035c26f82c90df64aae32a9170a55313bc953c76d254b0b6c37b5287817200cc94352a38c2614a2950cecb253f47f4762529d9c0a3b4407d837702d54a6e6f78df5253349ec94052318f1a48c23eec7dd017149fe1bb876d0ee249fa94bcdfd0b3a37d293ed297058a0b1c93e8ed0a52f302c749927d239d4a5690684e51d454a368e7928ca5271dbc3b68ecb220216747625291a41a167474e528f8dae306a946ce93058e3b42945c78d07854a2605c92878fa623ac3de8062a50b015c0a7813aa507044c9178e22a5031a9c2464ad18ede1e342ce8ad0a39f0b148e74c238c06308a93fc6a70f1230c293ec76d246d49ee16283770022004c0b5848504d949e60a78a6c969b053c5a652778fa602e257ac3d906ee2bd293ad249057e3a4a939d1b91c1e07948b852718ede1db427191d0a4df02e41ec9153a2a60bda936c377182d49ae3b7876d09c649a68808ec4a4cf499c16582cd1cf1499e74682c91da149968808ee4a4c70f6462a525d8f7a49721eec78d06ee0f741e052618d4e30628b8d171044147f635391fca3031dbc3b684e52301497e3538e92a4bb11042248062a4b73b2c4aa8e4498bb237c62e518b8ede1dc48c583ad076630725d9c76f0ee22ecc62a83bb17f943a602790e8a49f015c927525986ee0efa92bd183106949561fc843ea4a7053c928c0d300cb015c032524f8066017a926c14f01a60af489f524b9d462f9473750fb80ae43ea924c2c505763a9a91bc6730df548c63538ee482f300bc0188d8702f236da90cc76f0eda48628e7c2cd1d4546fe1ec82f6a333180c288513f80ae463c4548819043e003c003913ea31f015c3e287e9239d45262739148940f281c112518b8ede1dc45ec83b1174946068808e3ca2b3233c43050fba3021f4a56bc76f0eda138c56b50d789c602e2868cea7067a37b2866c0150172463c3d44ed98fb6099c412c8a9104934866908e2297cb07a45f24e6b8ad60512690c3771d4534161678e7099db03f49084c6980ea1db43b8829904fd319e16a86f698c347e405c4c278faa02e2611c0b90a2243343e94c1f9d220ddc7534c0b80f222725f2c76d0ee201e414b828097bb46cc0e34bdb8f2234725e9cbe70776349a5dad1830f992d3607d8138967301c41334b0b90a202e2576d13b01fe069a54dc7770ee61db43b882b7056a23be1678282913b1db43b8889c90a723bc4294a6d80ae034c0d581c7027247144034a3d919e208a0bbc77700ee1dbc3b881770eea44ec07f81a700fa477c91b8da902a237723e8c88510ca1f424d5c79318d1265e03a80e3054a46fa4afc3e91c2122760f782d705051ece45487b29113462c0e54851919e1f6240ec8ef11391fae22f85268dc31f6c05c45e39c26477c6f7426b87d24662115c8ef1111047e187832882330c3c1be4113823e0bec8d0811323be04646f7822b1c6e06ac02c8ea704d61ddc3ba876f0eda1dc40bd8177004a009c07f81a70bc63a4c37092271da21fac26d84e5094a3b123f5c2bb00e2036405c88cd0faa1bfc4768ecf103e091413481e51cf11b867538e93057609ac3b7876d018a129476286e105be39e43ef8ed88dc33a9c74982bb00e2036476882e309ca233437f82451d9d178e8ef8def0356036402c876f0eda1dc49218283053e026406282b905b6396c2508ed11d8a01cc27288cd233a1bfc6ac82f584b23b3a115c26b0232477c6f780591d4e1dbc3b6877102f605dc8d58025004e03fc0be8d931b8601b40678037010e1f2c3e488ed11d61f54419881d04560a0c06282b905b612941798ed11d8a1c142728ec9017243040dc8eca8457364c0368ea71d260aec13481e503c639e411c8e5a82b73a9c3bb876f0eda1dc41eb83f302f605dc8d5802501fe05f46c98dc300da033c01b80870f9623b441982ef05720aec1418e928233477c13587770ede1cc439487730eda1dc417a815b0232178c1f9837102f605dc8d5802503a60acc15b82830472093c10680c505b619dc2fc8c6704561dbc3b683bb17a62fb45ed8bdd17ca45e42e9867d214108ae3b7876d0ee2434460c8c2f183e308c61385d30cfa3bea0adc26b0eee1cd4394877306be08ac0ad823906ca0abc4d542f584d61ddc39a87290ee60f5c4d582f506be08ac0ad8aec85eb0f5c3b6877105e9044e8d0876d0ee2384c4af811307ae0bd65da8d0521a1044e08f91a11c26257c08c82fb1c22) (ReplayFast.packedGroup 6 0x1ec2524c298ee230a28f8c705119930a68f88c28a5c70cf43538ba6a5c30b4406352df8ede38cc8608eb2a5bb1dbc96d90c11c5e11ec6bf52db9b3611ec74d52d99d4611ec6d2516b8eda13848b59146a5af01ec3b7876d094a0fec250877305a20f7406380e321a94b561ec8c00a5a71db48b552d185a2488a967d2c90de14b362cf8df8a593015c95547a9836601bc3d452c580ae002403152bf89da13ec77b52bd83be45c20aec15d25771dbc943c4f718d1492e166806f03661dbc73891db09ee37a42fe80fb067a156417852478c1217e2913c7d711be20547518079113a3a341d5926700ae1db43b8924b059e0784141821f004a0ce419e81431c0945ae16f86f69da31dbc27d8c698ace17f2633c33d227d317615f82c91ce930b627d88218eda319a3d4c0fb067a0bc20aec76f0eda44040ae41638dba30b20aed16b02c63bf40378ee502ba032406980d50196035c7228eb71b3a3bbc1f480751d9611ec74e86a706ee1ea4168916e8f531db43b88c3101aa3adc0658d9d08f63a740548efd1d0a0794136882111be20543d486db18591ea605480570f6111ee1678c6882bb45ac0b18efd1dca13940ae8ecb08f645f4742447ba2d6058c77e847b1d3a0b1c173806f00ae1dc416983e907aa391419c81a9240d11ee03780570eda1dc403c889d05b245b4742828307aa0f4414282cb03be0ce41eb821f1032204445488eb0fb620c405c82ef03523adc1f48e4482bb45ac0b18efd02ba302c93f8e9c82bb45ac0b18efd09ca01bc0d98057059a02e43ea88ed103e3a140ae8e9d0d4e0ddc0f2826c82bb058c8b58efd09ca01bc0d98057059a02e40ae8eb70e06086e16680b90fa623ac943415d80f21f5447687a90fa623ac3e4816300de015c3b68771059e31a413f82831b3a0a140ef802f0436021c23d815d00290f7603d83dc936b0fec07184d887bb13a407880c682c71db43b7910102c50f6e0498ed0843700bc04541638b3a0f74966859d02c63a5c1ee82b922d63bb48a481b500de015c1bb878d04360b4475780d501721f64467886107b60f0210dd16b0b3a3bb43c681631d2e0ddc1ee82b9036a39f40f2821b0672491a10dc0570786317442f416387ba0ae405e80c122d616747769149036a01bc02b82d9113a0b3c7628e7d1d5e1e3406a80b90faa1f6447688cf0fe621840b183c307820ce419e83d707b24a5c71e81d7028605f407a816482c745ac8a4806f036a0f7415c80570b3a0b3c75780d501721f5447687a90182227473e8eed05b23b143c680c5257e058c4da86550cae43147748ed308be00d422284410ab20fd400a821b0ade0bc494b49b581721f6c45488d10e061ba21eed2bf22d616747769149036a01bc02b92271d2e0b1c96289b51d8a4aec05c87d70fb2237c467881510c245f41ee52bb81a6035495e8e3c936b3a5c3b883770f1a26d406380f125754b1627592bea44f45ac2ce8eed229206d403792c5244e4972962c0d501963abc6348d96a57f45ac2ce9149036a01bc02b8ee301ae4b2415c80b90fb2233c43092bf1d2e4b14966d23b1d894b162ce8ee31dda1dc41bb878d258a0b4496752c58b3a4b1477652bfa29201bc0da8ee301ae015c15c80b90fa623ac4188eed05b20b3c7628eaf0e0a4afa964c59d1dc6035c8b58eed229206d403780572592497474b82c701721f5c3ec88df119e205443083dd259a45f476252cd9dc63bb43b883770f1a26d406392cd01da4b3e757870518694b3677187750ee2185471e860318410f7616387711cfa0f7476283d506724b321eec2c7036a1dc41bb878d07ba26d41e08e3d018e03b41ed8eaea4bb015c3b6877100f222741418e7d0052077c0f482cb1cbe02e401987d322e223ac32a925ca593167477180d722d63bb48a481b500de015c3b892271d2e0b1c05c87d70fb2237c467881510c24b2494983d506724b341a58e7ca59b015c8af52c98b3a3bb477183770f1a4b143b88c350e0a1bf475782411dd14b161bb81b5058e1e341e183390b3a39f4923c33d1d564a5a913c0c322d616747769149036a01bc02b876d0ee222741418e7d004a077c16580b90fae237c40a821f0672050c1ea9297067a3b128b5c76f0eda4404962916b00de015c3b68ee5244e13bc96482b905aa0b7c17082db1d6e3a147658e9d01aa07940d992cd0906491a966c4ef2597015c960c76d25814b269599227a58a3b9403780570eda3bbc06b84dd244e031415c82df05c20b6c7428ecb1d3a07940d992c0a50f20c495f50fd85ee43f48af4e6780ae1db43b8889d05063a140f482c9250e399a962d22705c24a4c913859d036a45ac037876f0eda440496252c781aa032c6c752c585b60b7c16a82b9018a015c74b8eaf1cfa035496247c18f82237c41a92bea58b07943b687710de219541109171102a178446f8c351042217c13382e907814b0e43f850ca5831f7c8b852bf87b60bda95ec3e91d5d4aee7578e9707561ddc3b9877101de039471e83f32563365c15992af85122bd2956c7770ee61db43b8807904fe0a0c06381e92561496e2ac8144a2d705840af816322d64ab492d82e1255e3b2a92dcdfd0ee24abc76583d507a20ce41eb927924b54ae626d86f6a56713bc91152ada55a4acc1709292a5674acc27a9222a5674ab42ce916b02c6057c3b892971d8a0b841ea83d10672)) (q (ReplayFast.packedGroup 6 0x49b41f483d107aa0f5c19c83592542488c0498a6d058e02e43eb88df0fca2d3407883dd018e01d450481a30d4e24dc71e81811b2d29b674d8e2f1bd203c40a780fb018e29b403a81811b154a8603780572602462416380b90fae237c3f284eb169b015c7208b4d1bf149b68b3880b05a2302c0ae931924464b44950926d26354b4676483db01e20f7496880c6a4db1dbc3b8926ca6371dbc7518e931d361e340788a11018d4c6627b84f926024624682926126271dbc3b883770f1a30728c4c4f923114c062758e9aa4db0ddc60e89a50f1a031c0788ef6a4bf13ec2778eeea2cf202c168876f24be459c0d981b1240a0fa48aed25d22ba37ba8b3d26d22ce202a936d25f101649b496992a125763b2a968d2311d894a86605927d82ba4aec930c76f0eda1dc474e8efd22020ddc9308ee4a4db01bc02b925f10160b4493e80b9181605743b7876d254249b474983db22024a7a936d25f10160b44605815d02b21dbc3b8926d01da031c4d28a110f1a3482936c7d9119e22942e8880b181605743b7877124da1e3460e85e906ee180c71752a1a4be4b4440549d78956275a92fc80b22ce497c27b925ca4bf202c60584f902ba1dbc3b6925f1d260f6c88084f72541497e4058c0b09f24a34037805701721f6446788a502ba1dbc3b6877126024c0c92f837725e730649478c1ca4bf13dc74e525d836606d4765480b8ee2202c913c2d307ca0f42503ca070171326e161915e90171dbc3b6880b1936136c41091fda202491264dcc9b10163b2403780570ede47f476592eb09da06a441085fd24ce156405c87d723b6237c6f787e525e547f664d880b1d9203c40ae876f0eda489c41083db22023b1491880c7059e47f2918c76f0eda01e492f8a08a44f326c4058d0589d63b22405c76f1016136c634876f0eda34148a48efd09ca4992682c4db1041202e95d8c9b02ba1dbc3b8880b1042489c7428e811d1a1e340788c1d1422031c1bb8d04a44f06cc03780571936202c410926701721f6446788a502ba1dbc3b687712202489c92e8377183248c460e525d8eda1dbc88081b300de4c5c989920d059e497298bceef1d3a4c5607892f6a62706cc0ae876f0f1a28442f485ff2626031c1678e9b262a1124294531582ba1dbc22e8c7ea62705643bb877501e2038c07692db1c82068c988c18115a1489e0d9806f00ae02e43ea88ed10de207c3f9815d0ede1dc477b9227228e03c41bb81e524f6121c4d2816904ce129c042817d050a02846d2480b8366326c0ae806f00ae1dbc3b687710186031427c926701721f4c47587c90f7a202c2758eef1dee1e3460e83771d364b6c5f2828304fe00bc731801b004a077c142924f03f6021c192811502fa04a46e5530f86ee4c363c58c1ca43b1db490e52ab91da21ba64dcc9b0ede4aac63452f780f20b3c06352c580f61282955c4f71935399e96284869937057403780570ede1db4733930519363b2c73c81b522023b14410926707b602e43e987d511d623b43de886f25ee0fd400992c508924aaa982c76f0eda137c26e9264993706cc733815d00de015c3b787711042499c05c87d9119e229464d8e851d1a1e3460e8a110bd20ddc3018e711c564bfe1678e9581da031a64dc76d0ede440403781b300ae02e43ea88ed10de05743b88e9525fe326c1bb8c1d260a06cc037815d0faa23b43f9837702d603d494e930b8ade051264dc7d9119e22943ea88ed10de06cc0ae806f1936489a97fc44900de06cc02b83f500264aae95584409d2b1f5447687f30fa623ac3de81b302ba01bc02b92ff1d2a0ddc983c16b000a018a982d281260d3a563b6876f22021f6446788a50faa23b443781b302ba01bc91393050f1a17a463f8e95059e4974243850719f53a56906848708ae12a474a52fba5f633da984c05701721f4c47587bd00c6001c8b84e6782ba01bc02b876f0eda030c06284db1cce3b2c0da910109f23b1493383db01721f4c3ea88eb11da1f2443792f700124c248fed1fd1d254c263b6877108f609fc6c982850956022a97bd281090e3a4c255847b1b25399e26d815d00de015c3b7876d0ee206cc27c926701721f543ec88ed119e21bc45291011cce4c0497b8c9b06ee4a0460e93078f1a3b9264dc4fd0eea1dbc3b993050f1a17a428184871936483423d84d4a60b3b9474e848708f612ac6ce52f780ae057427c84db00de06cc93380b926021f5447687f30fb2233c45293051cce11243eb88df102a0fd4008801302d60ddc97b85590886195411052f78366136c06280c30eda1dc43d485ed1bfa3a74141856f25ed4c063ea88ed103e1fcc0d9806f228e489c93d9300a60b06cc26d8e8526063a32733c76d0ede44043ec88cf114a1f54476886f0366136c0ae92ff2602399c981c78d0c0217a2733c1b309b60314061815d00de399a980c7d511da21bc3f981b309b602fc061815d00de451c913848706ee129c25484ab02d23b7c6d2817d009a0272733ce671dca4a0474e45ed8f1a17b297fc7d311d61ef496252fd99e24bee36a8cfaa4db13f43ba861502ba1dbc3b88efd1c96489c301926ca5f3364c23d8e92a5ef00940a252f589da031a979c0fb25094bc63b79246a5df02e48e0813aa5db1db48d352eb8ede3b248608e36a40b05643b881a9240a38dc1ac83d4a5d31dbc86083e91d914b9e3b7876d25cb) (q (ReplayFast.packedGroup 6 0x5ac0b4800f01f205f4133828505120a1c9598dcb1b36398c969804f017e026a4b5cc0b1d361f7e27792d2801314248aa893702ba01bc02b876f0eda1f7c93380b90fa61f543eb88eb11da237c41887f310de2054004896b1d9239e41ed91011d8a1ec4940865507ee4314760496b82ba499c3b7876d0ee20ddc60c919512d6458c746496b8a124554037815d06ee05ac07a87710ede307402b915f0f620ce48a3814325390026284915500de015c3ef926701721f6446788a50faa23b443787d311d61ef4049815d0ede1db40048ec91a0a39e47499101255a3b1405e896b218a3b0401a83f700c6121c22484a7088a14942ac85670bfe179c765496b81721f54476886f0e621ca432a867722e2117c4b540098a12455403780570fbe499c05c87d9119e2294049815d00123a3473892bb1d0213ac74292ad0f1a33bc2f440098a12455403780570fbe499c05c87d311d620c449b815d0ede1db48b38a1100f22d148ae80c50caa002497d91478ede1db43b886dd0db649b460c4009926e01bc02b80b90fa623ac3de91470012018c22492a1088928463ef89370a12024c0ae87770ede0b8c7519319249649843c68a11018e03bc1f992631c5d459e3b7876d1d363bdc8ae865523fe28228aec07901721f4c47588310eda1dc450391710672077c8c58281050a0bba5a2c079126e1db43b88b449ccf039404d4e4f85020a144664b4585062d1413f47df8a124554049806f0eda13e43ef92491cce393c9028e789c9f01bc02b80b90faa23b440f87f309f224dc0ae876f0ee20ddc4d2816b02d2003c0be8267050a0a2414392cb1c9d399e284915500de024c3ef924909f21db49028e808fbf13e43ef92a71d251f7e733850922aa13e449b82bf254e483473887df089201bc02b80b90faa23b443784f902ba1db437b86f1017a4b244b5c527002625aa8aac1b303524bac92e4e4f9b0e47dc72747e18eda1f8276fc4a70a4d399e49b85090eda1dc47408e9b1d920b2403c82db050609fc0d98b4583be0a1493d4937812624dc17389370a12024c91a8eb2926f14240498eb302ba01bc02b8ea70366306c75f82cd01721f543ec88ed119e1fcc40f886f114a2d1449b8c0b25323a4249bc4eb1d4e3afc0d9815d1cce3adc49b878d1d2217a49568cef8bfe02f43b7876d19ee13ac398872919f614a436a845f183f19dc6784c1b8a12024c75984ef1d4e05743b78771254e399c60f930d1d6d142628484db09c213748a3916b25da138426e9147260a136c0ae876f0e6a1ca43b687710dee0b6c906910123b63b1473e835f1bea2d361bb833d17492d163b7876d23cd1426049915505ce45540ae876f0a1249f45a28c0b19de2d349148c6924c12d368aa8b4518164a34037805702ba142467781b301721f54476886f103e1fcc3e988eb0f7a05643b7877116992d1693e876f22ba4554933850902ba01bc02b876d0ee2306c1ed8e7919de1c148b380790caa23348b882851689306e8aa926700de015c05c87d311d620c4284815d0ede1dc476f870519f6306c936c3b105ed3b7e936807922aa499c037805701721f4c47587bd0a1249f48a38e8d0012018c224844d1dbe0fe421f92a18ab215bc3d48e04801301bc02b80b90faa23b443787f302ba00b40048005000e00bc243816724f63694253817d050a028a936d15524ce142495d926ca4fb14248aa815d24fa302c9468cef03664a82677c76f0eda0f6c7498705220233ba950c06f00ae02e43ec88cf114a1f54476886f103e1fcc3e988eb0f7a302c8aa815d02b21dbc3b884f724c24c0c5a6527d89ee49743b6876f02ba4554284910124ce0314061806f00ae1dc493e83db1d8a1c1467988cd0d4e0a1413f8e92a4fb05748aa84f7018a030c3b6877124da0a0c13f81df050a49ec74692291d0949ee037805701721f5c46f881502ba455c10f8339231549b6037805701721f54476886f103e1fcc3e988eb0f7a45540ae81590ede1dc49309229169b451c7518d2124f62d3460d8505090d48a63b7870514db1e3467d4509812645540ae876f0eda3a9c75f8a6d22023abc9148e671d6e1e3497d85089ccf1dbc6344509836601bc02b82cd01721f6c45488d10fb2233c45287d511da21bc3e988eb0f7a05743c685e90dd214242838e66a453024c03c889d1cea0b340d9815d00de015c3b7876d0ee2031427b82831d6e077c3c692fb22e145569149155243f13e496951558ede13e48aa915d836606c48ae5155a43e13e4037876d22aa39e495382bd240a3a4a8aac06f00ae487c15f80b90faa23b443787f30fa623ac3de84f902ba1dbc3b687710de249b41bb8b4d02d6306c008800f0a0a4b242439154a4db13e43b686f10dee0b6c3ef866308a23a8290fc09300de1db475381b309f24a9c9698e911cea3174902c1e5259d459e3828a088fbf01bc3b68e710fbe4c22677cec50d4e33ca5a6c15d00de015c9834a6d8ede1db43b88c1f25e63afa504c76f0eda33ec67986dd19dd24de75393131d7d202e90f82c31ce9024e0ae876f0eda202c60582d10126136c49b922322922d341ed84e514da03c40638a110dbe28225a6d14924f929b63b78eef1dc64b5c2fc493789b6138426e92d3228d024e40582d122ce024c0d9920507d24ba492e4093a2ce202c1688c0b02ba01bc0ac80570eee1dd43b7876d0ee2) (ReplayFast.packedGroup 6 0x1e3419e814d02721f9c467881717e61b54113516b8ede1dc403b817b01fe03d48ef80090226015c03984e50d4e39c46dd8de9029a0cf409c87e7119e1f6405c80d3019638bc8d58d8a96970024008876f0ee201dc0bd80ff01ea477c02b8ea31dfa43f403891490fce233c3ec8b4b0171459e3b68771228e01e4167827f0606031a5a5c0d301962d2a1f4c7770eea1dbc3b883e8a28f00249414ea18012044c3b7876d1d42451c605918926021a9c88084eb1dc5458e6f492791c5d457600481131c36388c1ee922ea28f002475091470022031406189370ede1db43b8926722aa477c0bd802501ea03fc1419101015213ac44e515589d6386a8a3c0c501860024089876f0eda1dc427692bf09e6386c771817b0d4e00941418e9a9d4308f400484f7002224dc93380d7018a030c3b7876d0ee23a848ef817b004a03d407f8283220202a626d80090226015c054807101721f5c46f87e521fa1a9c73e8df51826371a87ec0571c0a37546098e8c8153136c06280c300ae01740548e711bd201cc19e80b9238247aa750c0d709b6031406180090226015c3b7876d0ee2388c880922f1c2e2f9423d827f00e6382c6bd8285017200cc25591f9011530760db8e051bea306e3538de898270cf48f04b4b9c9646ac6d24ad78eea1dbc3b9807700ea01ec6bd84d513ae385a4b5c2c91ce10fa603b914d02f603fc1f480c6926f1db416a9224913b002406980cb01ae39046cd91ab1c35208601887df829a017a1f4c0e301da069a0aec4ef1041024e004876f0eda1dc47098e9300ee024a054c0090ede1db43b88e171d2e024e8ec817a802306dc0dd8dfd23be3872004c0090192035406b801101264b1c759807505ce0b8491040938022002406b80cb01a6032416983e91c8235fc03a916e802302a40ae800901aa032c06b80110126034c3b7876d0fbe4bac6c983db1d9645a494f47df815209740ae800901aa032c06b80110126034c3b7876d0ee20ddc60c91010fbe4c4c3539261218238f23efc76f00121dc40ae80a906ee034c06b801101aa032c0498c1d1c9643043c58efc8153057400480d501ae0044069876f0eda02a496f8ea71d7e3adc3c68cf725fa002406a80a90022035c069815d0196024c96380751d2222742758e3301921cc4394867702d3117c95140a982ba002406a80cb01ae004404980d325ba4be40548c0b05a23a74275931a8153002406580d301ae4b7400892d902ba1dbc39887290eda02a498b878d19ee33ec36a8cf104aa19da054c15d0012035406580d7002213ac049c76f0eda1dc47598ec91dee4b6c1bb8c190d4e24da008c00901ae0354064815d0ede1dc404984ef104200449638ea700ea0ddc06382df1cea02a45d28eab21a102a604984ef1042002406b80d500223a9c1bb815d01924b1c03a80c705be39d40698e33014e02a403780570672457c1b291471031024e00480d7019603540648eb31b360b5403a825e8013024c0b482e702d2002426d92ec8bcb015c87e41698012024c0ae87770ede1db43b887df02d24524437896b0bca0ddc60c8c1d0dbe3bf486083f31c9629ae1ec8bfc8bcb00240b4876f0eda47f20b4c00902d2142616f876d257105a600484db0ede05a49358c691d9505a6284809302ba1ddc3b787350e523a840b445d7a3b60d7a0b4c5d70ee21dbc0ae87df06ee142460d80091d0a05a45d2833d1d5637f20b4c3770ee205743b78e85016a02dc03780570672457c1b2881917fa22a41ec87f91c8a05a4077817d03ad175e8ca87df06ee1dc40ae876f183a00242eb8c170bca304c271921901261ddc8aa8ba517660cf41f981d306d62b5c55c8a6b1696050c08a80fd1b8d455639a87290ade0d7a8a3c8a903ae1fe40be81688b3f0a2457d45098fbe002426d850902ba1dbc39a87290eda1dc476492d306ee3a048808ee309c64b342cf833d06be2e92750d0c123b60fcc1af8bb3a3162eca3efc00909b6024c0ae87770ede1cd4394876d0fbe4524437896b19de139494a8079113a398c86083f3230244048ed835f1d8a399e1ec8bb29cc71dbc3b6926499df1dbc9238efc92d70024284876f0eda3bdc2728937a2023b8a437d1e91d7d1f7e0048013241a138c7688e9c8027136c95340119d663a4416d92ac8013024c00482e70eda00241708509002248cc90f8e80802324dc00882bb00121dc417083d50672142403780570eda457c40c88a90fb602e40da925f0ded004649b850900120b8491a877107aa0ce41e883d700ae1db474d8079113a45b41418e81050a077c15e91a4801324dc284809302ba01bc02b876f0eda45540048c0b24ea02e43ea88ed0fe6207c43787df12d633bc76483db22023b1491886a72502122c0088013094e059c134817d050a0a246c980e5014133be93a915500de1dbc3b88377134a05ac0b48cef001e03e407d817d04ce0a141448287232a398c94d931323b64982731cdd51b4a39bc0278e6699df1dc43b78c1d0eda30649478ef692d71f7c284915500de015c49b80930012302c93a80b90fb2233c452815d0ede3a8c7498e9b263225ac2fe92610f1a28447508b458dfe33ea508c45f0cce11124b5cea302ba15642b385ed24c11f7e284915500de015c49b80930012302c93a80b90faa23b440f87f312d628443ef8ec894230b7c284815d00de1dbc3b88377134a))))) (q (q (q (ReplayFast.packedGroup 6 0x13544aa8ec525263b244eb8d9292ab1dbc3b6877106ee261c4d289ad133e4a5c23e833d1cf9129626a84a5099d24de39a872906be00243b787711a9a34f46ac90c7169922760ae82d50e6a1ca41af80090eea1dbc3b9876d1aa23a4c74b8e711bd203a419e84f9018e01d44cc898f1017135423e898886f30de449b880b25051f7e77e87750fbd208617f80c68fbf18543ef8ef69017094c28447df8ede1dc41bb9313182e180c725450980121dbc3b687711ab235846b883770d4e30648ed90c686ff0dfc42f44a58082436a250c59d00121dbc3b8930f1ab10fa60048d4501b635921bcc00904a635420bbc7d9119e22940bb91db1d3905de0048d511d2e3a8c2728e0f1d261e342ce85e90bfe437423291ee815302a416282c31cf102a64b58e928127099c00781e502d639f42ce8e84801300248be809280130fa4004809305ce024c3b682e1256d002600483e901260b9c049876d0ee20b841e883d512aa0f5c19c922b0ede1dc403b817b01ea45340be91df015205dc93c81b91c8905de6ee81af1bf900261f480a9014e02cc049800900ae1db43b88e0d1c2205dc03c916d05b20a0c14283d107aa077c8d6417781261db48a382e1244902a68ca809322fa024c0bb8379015212921bcc0d501a6024c004895f1c1105de049876f0eda1dc40bb82b907a20f541eb833906f201dc8ef914d02f625540be802501ea0f94141880b22c50de63b8809305720f440048e0d057a0f94708417787d2024c173817709b64bb4049417781260de491d876f0ee201dc0bd80f5004a45340be91df0126015c3b683d107aa255414183d7067205dc8b1807101721f4c3eb88eb11be20143f281c7027237721bcc3e90012384470b8e0d06f2136c27184dd1c3a4bc470d43798012385c039809300ae1dc405c920b0fae451c70788df05c220541bc83d487d3024c054c771244d024e3b7876d015249a400480a90bc6384c3b7877100ee05ec07f8dc3029a024c252923f022601cc1f48e7918163a4c25086a707b614243ef81b91d961f8e27d92d28fbf015c8a843e980e6002405485e31c261dbc3b8807702f603fc6e1814d229a05f404984a5247e3a243df88ed0f960fa40dc81ab1d9638dc97591ab1b2612ac04443e9812602a475380090bc6384c3b7877100ee05ec07f8dc3029a129474487bd11d61f8c3e982bd00e603d402b80b90276136c27185590bfa3b2a0bcc7050a1902a63b6876f2202002408983e90152302c8a391df183a0fa40548c0b228e1dbc3b8807702f603fc04984a523be473c02b81791bea371c74b8031029a01c487d80b909b645246348ee482f30fa40548c0b228e1dbc3b8807702f603fc04984a523be473c02b807302f202e426d84e309ca31a477e41798012044c60587b100ae1f4c47587bd02f21a9c4108dba82f31f4c47587bd00ae20846ea40a980121dbc0549287002102a604983e924ce22743b7877100ee05ec07f84a523be2d2c1f492670126227403b91df094a1dbc3b8817b004a03d407f80a90e6a1ca41af89b502f2138c27284dd19de3bda0bcd24300e61dbc3b8807702f603fc07a84a523be015c05c87d30fae23ac46f87bd0fca43f458a8c1302f237943ef8db6982701cc02b80b90fae237c40a87d311d620c43e482850012044c17991570daa462c8b8822508fa001c0f0833d0116378414f8d78962b015c6f68dbf182639d24dac76f0ee201dc0bd80ff01ea477c8b58e62913b002471191471c22385c706807309ca22740db801123b6376244ec0d500f2002408980570eda1dc405c87d30fae23ac46f87bd1062205444e8dd9067a281c10f86d503be393a44ec0d500f200243b687712616009407e8281050636ac14280bd1d120bcc17781510e0a0f5c70491e31c351ec660d8e0481531db43b880c5050602a21f4c4f925a613e40498dcb23be227404984f91b9601dc8ef84a50ede1dc40bd80ff24460b6c07a8c5d00ae2c542fe85590f6239c46f28db71cfa01c40a6813b0fc61f9c47588cf0f7a1f641f480b88f6313e43b686f109f21dbc58a85fd0ab2024c6e5807723be12943b8817b01fe488c16d80f518ba015c32a89b50f6201c40f28819259222a43e287e907d237d419e813e87d31cd4394835f0126002408987770ede137424183e9176643041f94b15812613e46e5807723be12943b7877102f603fc91182db18ba015c58a8e7102f237946db8e8500e2053490c9150962b024c27c8dcb00ee477c252876f0ee205ec07f922305b631744da8ea11b9e2c52750c76d0de1373e0f2807100ae195496487b109c620646fe8dcf11520cf40a6918e936b36ec4da8de89b973174004876f1c2e38346348009254e383c0f280731c2203543b680111c3a49c49674b4b9cfa2c566fa8dc7136b0cf40a6913e913b00243b781b7035a00448c68ddc894b034c06a8b15258d128692492751d210fa644e8e811bf2372c0a68e8881270024089876f0eda24dc1f483db01261a9c934409387d2024c1678e9287d324dc3ba876f0ee61db47508b4b18160b441f4915d228e13f403d84a1094a26d49704b4b8ede1db4880893724ce3a843b787350e52459c8ef83e906be31a45a54e6380ae38147518e8d036e0cf48bb90fc96970b3c3b7877100ee05ec07f80f523be0024089805700222d2c8b5920d1cc639f46fa8dc703ca) (ReplayFast.packedGroup 6 0x246b087770eea1dbc3b987710566365c14480cf15f6099c581881f11da1f5405c85e11dca430477184d515f213fc2578af708b63b4a3e4ce9706ee00246b08eaf0eee1dbc1f98e3d07b2128406f8041133e174e3b7877117fa30140048d611dca17742e98bfb12aa2ffa250ce971d5e1ddc3b987712561070603f876f03822ae486087c91462167c587876f218200242508d688b3f0ddc03f8c5d036601bc3bb876f0ee61db43b882b30b3e2adc14480cf15f6251c57e859d09063a1405c81e51db1167e004876f0ee2431c2cf8d3494630ddc3b790c100121ddc3b987711aaa3adc2ce824d055e395c57d828b161e363a3e4c0ef0ede430462e81b3001235447488e711d3a016c271859d146200246a880ef00de362c06780b90fa61f5447588ed0f921fcc57a861303b12bd6067806f02fa059c12680052362021a55cc1c109de1dbc9238a6a954b016c0d9806f0eee1dd43b9876d0ee20acc0d18b4b06ee07945528ab915ea35fc14480cf15fa099c241920e95eb2d341bb8ab90eea1dcc3b6877107b22bd460091b108fa01145fc846909ad2d3600487711a8a4abc69a4aa586ee00243b88d551c66363c0c08aa50516093472b4b4b836601bc3b7876d1d22362c7178181019e0f64585c1cb157a2aec404848316152c563ec80b894d71ddc03f83f310c226b402080eb21c526b63bb87750ee61dc415981a3135a0ddc5358ab90b3a39149578d9c95731dbc3b88bfd15f60f641448d7e94d71dbc3b88e331b1e3adc0c0859d157126b63b78e911b1638bc74e818107b2167455d486180121dbc3b88d511aaa3514863837714d5070603f87770ee621844d68e7106ee070458a8ad795ae09341574b159cea39c474087770eea1dcc3b882b309aa361c255828915f107064d68e7106ee01fc73a88610eee1dbc3b883f3038238ac06f804107b22ff42ce899f1d0926b603f88610ede26b44af8b1389f646321e4c4dd07912b5e020807501ce1dd43b9809f21b2133a4afc9d7008201d407387770eea1dcc12682af12be027a559c0f902c9275e3bb87750ede1dcc3b882b309aa275c1bb8ab715663acc77782890b3a2bea55bc7770ee60acc3b787711b1e36742ce89b515f52ace3b7877109562be460482890b3a3ada4ebc7770ee60acc3b78e911b163a7474d859d09562c4c4dac24d236126b603f886118ba1ddc3b783f30382037c020846d133f13ec4c2c5f90bfa25562c2806888db016c0d9806f10160ddc0f289550faa23b440f8267050a11b24aac9551d66390477780d921ad255626e80b901ba036c719446d8082037c03a87750ee647cc04f91ef08da133a405c7750c2a1dbc7488e2f1d3a3a6c1ec859d0c0631320e0c77700fe0fcc3ba876f0e6a1ca43b984d50346070427d856b8bfa15ac1af880a83831ddc3b982b30eea1dbc3b88615130a0ddc4aa859d1572302460b8bfd15f602140e08d7e930b1dd430a8e911b1638bc74e8e9b09560f643018c3e90c331740d9806f001235346b28d511aaa016c06e84dd06ee079405c87d50fb223b446787f3103e2184133828505120a1c69a8d4900ea012c4c2914b01c234e404d80f902fa05924c2c377036600243b78d450f620f6427d85fd24b20cf42b58d3c913b00243b78d4d1a7a35c48638d69067a227223dc0090eee1dd46b890c71ad235149898d5108f6068c4b5d3111a691f7e2ce93130fbd202e3bb87750ee61dc426a81a312d60ddc1258985067a3a04715880b1b0d26163b88ddd1bf2202c6bc496b9d3638bc7388d8b1bd212ac0c0833d1565257e86d84ce92ab1dc46ce8e451dde202e0c084ab156d1ec63ba861500121dbc3b890c71ad235946a28603182d092e3b7876d0ee22e9c5d2847d174501fe00487750ee601fc03c847b059e1ec41258e131c2e35047068e231af603a406392bb0fea095c40591551c3a135471084ab0f1a195c651424b8f6201fc03c82cf0012092c6ac83db01d2031c95d825710164a4c6828ecf0dfa2822125c06f0f621dc403f876d00f20b3c13f828508f62f940d987f504a6092a405c7310e52257a125c009049635823fac0f122dd092e0048d7109ca353402d824a8fcf1e6467d47b180fe13e43b682cf0ded092e0048d4d1aca352469a82c9007212ac0688c61011501fe03f824b250606cc0d8925d06f3476c6f7424b8496384c6168010849730b492e407fa37200241bc880b2506092c03f87af84a6356203fc7350e520d7c054876f0eda1dc41bb807f1cfa37d4776805b03ca03ec19e8bad174e1e3436e8ee5044e13dc2fe88190ab222a43f4813e80ff1cd4394835f01520ddc4aa80e900fe25ac19e927f1c0901fe1bb876f0eda1dc44c28987174a2e9c241859d0f621a9c24280fb1d1a3bf427b81e50bfa15643d4813f0fce1f9446788df0f5e208c3fa801504ce0594016807f050a05f404d8da492d749fc746495580121db43b88d4d1a7a4b8c6b8424b90164a0c39a872906f20d7c05480090ede35447498e711bd23a8c02d80fb067a255427b85fd0ab204fc3f388cf102e092c72981e1043d257e12b867692ab1dbc74e9291113b1e345ec480b8e6a1ca41bc835f00121dd43b982d502ba22740898e131c2e35047068dd91c3603a419e84f9018e01d44058ad6913b0de444e84f92576057416a87350e520d7c3ba876f0ee624dc07480c700ea)) (q (ReplayFast.packedGroup 6 0x7740be819b0bfe34e42f480f91156059c43287fa83871dbc50781c323a602f405c81dd0fb217fc46788a50bd10b8e0048d51218e4c4c6b4421b85c6086a3efcc5d036601bc00487350e5235c47468efd01ce016c8a4859d1766093419c835f1cde43840f081dd02fa087c2ff881911521fe445381670bce03d492d4509802601fc00487310e5214246b08e7d1d5e3bb4772878d04b21b7e33b8ee90dfe195c693450980fe024c00980090e621ca40bb85090dbe3534742859f84b219dc2cf46df8a120b8c39887290dbe09641b286770b3e3bec37f865717a630a236fc3651d56227232cc28d019e455a2cfc76f0eda16743c68a0919ee1b54678450985c60f5c62e81b300de0024390876f0e621ca43b98d711d1a3bf4126805b2292167427f8da5008209641b286770c9a3c042cf833d0a1238122cfcbd117aa19ec5e74509801235c403c876d0ee2050c0128281050a453c8728ef689ff39bc067828d03890b8e03c80090eda1dc46aa8ebf1d6e039c126859d0f1a0b8c00d804115360a02171c0091aaa3afc73a876f0e621ca4034825923aa307a0bbc07f0126002410d81771a9a39c44af8b0f0b3d05de03f80130126086c32c84e505c61cd4394817700ea038427f835f113a45bc4af44ff812613940bb80e100ea004c03f82e3018e13fc2848b0f12bd13fe0048d5109d6257a0bbc05b00fe024c10d801318ba06cc037800909fe167c6c58d51019e039c0bb80b88cb300243bb876f0ee61dc46b88ea31a423bf4126859d055e39bc2b5c28715f5086e0048d551d2228c44af41c59d1a016c8ab40938eee01fc1f9801318ba06cc03780090ede024c6b08e7d1d5e3bb471e805b07b203640e2821b1dca15ac02080df130a136c3ef456b9d5e38f406c806f0eee1dd43b7876d1b2e068c0e18181018a2afc55e85f90dbe17fc444421b8012358471e8eed036601bc3bb87750ede1dc48a4878d0172315460287d302be23ac55f880523da068c0e580df0c06438c77141c59d5e38f41ec8eed0eee0fcc3b687711d2e0ddc6008c0503831b5c60140938eee01fc1f9801318ba06cc03780090ede024c0e281c1043615ac7158d451c96010406f898500b6460403c876d0ee20314276827f1c820a1406e91f08ad73174004876f0cb215ac6a647c980b2476c6f2465981b20f640d9806f0ede196427287c90082037c4c287df80b601e43b68771018a09fc14291568f9306cc03780d900b613941ec80090ede1f242fe85590f52476c69e47c980f200243b68771018a13b413f8285237519661ec81b300de00243b78d710082037c4c285e180b601e43b68771018a4afc13f8285229d086e2e88c5d0eee1dd43b781a3038603142fc85fd0bfe156410d8e2b1c9646046bf80cf0f52476c6ee421b836601bc1ec80d90bc2361c0c08929043517860d9806f00b6086c0c08da509ca1ea432c8d7884371dbc3b68b0a83831ddc03f83f300261dbc2f087c90fbe0f6410d8e8d165e3a142ce89b903811f7e3b78e4b1c8a16743c68259168a392210dc0df00821ddc1f987df01b2016c272877707e6070487184e500b606cc0378eef0e0a086a3efc0d900b631740d9806f1dfa45242ce80b91cce1f5c19c88df102a093410f81e11cdd1f26004876f1ae235148638d6907b21e3462a45e18eee0fcc3ba81a30bc20f643ef87c900b627043c68e848bc31ddc3ba81a30bc20fcc39a87291c9639142ce8ad1176648541af804301fa0d8c09447df87b21f2427281c11b3a06043c48abe8f931dbc77e8da50b3a060455d45e1801235c46a2896b1ad107163bb83f318ba00243b78d551cea38cc4378ebf00b6070475b81c50ad7010406f84f71309099e02d8220838b1dbc6c780cd038603142fe85590f52476c6f641c380f21ddc3b9876d0ee2466c13f41c198ba06cc037876f0b3a1e3462a8a8b038a070c2f480b910a22292049c77700fe0fcc00982e301260704236826700ea037c27b80c684cf01fc009877707e6024c3ba87730ee20acc0d185e104ce07043bb807f07e631743b7856b09da17e42ff8aa48ad707043b787350e5213dc2b545e198ba39c47178d8b00b60f640c08b4b0f2a2afa236c0090eda1dc46b88d511a8a1a9c1bb92d4838301fc009877707e6070453589ad10c2317423687df1d09024e748927f1d7d004e3b9877700fe1db4049807905b61dc413f828303d20adc00980e104bd004e049877105b61db403c827f050a01fc62e81b300de178473e8eaf1c7a016c1ec80d90026455a2f0c07f01261dcc3bb876d00f20b6c3b8827f050607a415b828518ba06cc03780090026178427d80c701be1f246aa45e18eee0fcc62e81b300de17843e480df04bd1f260048d4d1a8a118402d83d922ad178600487750ede1dc46aa8e331d6e037c2ce80c709de18547598603189a305c1d88ce889ff01fc27f859f126e28c44eb44ff8eee1dcc15987350e520d7c004876f1aa23a447388e9d1bd2167419e89b515d1099e71592af1b0d07063bb807f07e629ac405409380fe31740d9806f00121ddc3b787730382358473e8e9700b607941bb87c904ce024c8608ad6812700246b0804106ee39f402d8eaf18ba06cc0378ee5012623b43ea845b1dc600248728d6088b7037426f80b8812700246b080e700de1fcc40f8093050a47cc8a5817d1566371a133ce971d5e) (q (ReplayFast.packedGroup 6 0x3792009c1590226477c03b80090eda1dc46a68d611a8a34f416481ad067a004c6b886a71aa20b3c9208282802701cc02d80090eda1dc416a815d1aca0fa426e80b90fae237c40a8013044e077c0f282831aa1004e16a921c80230024008801304863502009c0110012004c1218d5880270044121817706ee058c0098011181607040e18239001235543bb876f0ee61dc46a482af0ad5070e00487e3218d07060048d551ac21dbc6b882e3218207120bbc011181600241218d5082c708f4008407f805210b2009c0111816004c03f8ec51d26058c1ed86a707b6302c7498ea7001235643bb87730eda091c11d8ecf1cb60abc37f82871669058e3b682df246638dc3bb83f30eea1dbc76492d309f61854765859d0c0633a43cb8c4c80ff1ddc00983f30022302c004876d0ee201fc6b08eaf1c7a3a5c25083d906ee010406f8c051802174c3f181c11dd9024e075806880ff1ddc008801307e6090c60580091aaa21843f1846c8027004400480930022002403f8013002208fc60580091ae249fc6a8401380220b443b6922b002200240098093847e3562009c0110012004c03fc23f1ac1004e0088013047e11ea009c0111816057411f80091aa20ddc3d840118ede01fc0098e131c2e384462e807302c600448608e1b09ba03740498e230e0a388c706805b001235043988729049a096470586771c42078432b8d2722e20ef461440938ede2c4a008c1630026385c039807f1c2638740088e230f1a024c7118e110012350439087310ee6093417a821b1c1638843268e150dfe18dc68e40939c461e3470b8e110012350408987750ee6386c914870508fa129465440119c26024c22d8e0d1c2213bc70e9271002200246a08c5d0e421cc43b9824d05ea086c7058e210c9a385431b817705d6033c0e142eb83c2016c3b69171119a195414385090df505de70884ef0eee1dcc3b681770dee0bb417582db055e2c2222dce0d1c2238749388e13002200246a0805b18ba0f5c1268e0b0cb2070e5878d7a812738749388e130022383402d8c5d1c2200246a08e1b01ba116c3e988eb10fe024c17a8e210e16070a284c2db1c1d0bd600482591a81024e70980111c22016c70e845b0fa623ac41880dd001235041eb809305ed058e0098e0d00b6385c039807f1c26317470881130eee1db43b883f31c1206b41ec80d902c60bd49418e2300f2139405c87d311d620c48ab91bf050a1b5495e828085eb384c70681130e6a1ca417a84830bae399a17ac0d9035a01cc28482f502ee386a284c0d9035a016c937437980f242ca17ac4fb0eda1c2c37886631c41058e03f80131c261ddc1f98e0d18ba384470480d91c2e01cc0d6805b1c3a49c405c87d311d621fc41883d9001235040b191bf02ee388c12c86ff1c4105de02d876d09de1bdc37882db0caa49ca0b1ce1d1c1203640048d411c2e044c3ba876f1c3618543018c4d08fa143c049c70b04b23882009c07f00de004c7628e791d4e024c0de817707b649140b192eb01ba0bd40d8837885eb00246ac824d1cb6078415e805b22e2195c17a416382c605de3b78b1302ed11a60f080dd09ba0af402d92c082ef39e4037925d1d96138c2ce80091ab21c843988773049a05dc10d8ec10ca24aa472d8ea7001235643bb876f0ee63a4c1578287164218dc17a421b808e11a20bbcea7001235641268e5b03c20af402d876d1d9203748b8865502ee0b6c37941779d4e037472d80091ab23a4c14388cd0e160bd2049c01300fe3b143bb83f31c6e024c0bb800904b235620bbc3db1d4e1cc439486771d9e1bfc1ef91c282c700246ac8ecb0b3a09641ed8ea70e621ca433b8ecf0dfe2822049ce791da238dc0d4806f1d96138c04992a909de3a9c06c805b057a02e43eb88df102a3a4c15e805b0fc1024e71b8ea71d9616743bb83f30eea1dbc76486150c060f7c626401380de01fc004876f03663174009809302ee43040b18d611cfa3abc7768ee300b6138406e870501721f4c475883110fe086c0e1c0e703ae07748f685ff0385086e9048eae82c701bc0d9807f18ba004c049876f02ee43040b1859f09ca086c28485e101ce475a2f0c76f218200246b287050bc203848eb45e1801235943ba87730ee234d426a84ab181a0ec465445098e621ca428482590cee1eac8e1424b84960ec45e2459f98ba06cc0378ebf1d1a3bdc02d84dd01ba02e43e988eb10fe03740048d7101ce09640eb81dd1e0247b42ff870b038701a4224851082c71dbc8608c5d036601bc398872907ae070c272821b0a12096433b87ab02c6196c74082f7107222a43ed87c90791058e3988721049a1dcc12c864d06e20d940b18d311a3a349c5f9867d067a476c70041638eda1dc42cf83bb02c630a22cfcbe70dba45e2284c0091a9a46dc6b2805b09ff02e43829152843706f400487310e52355473a92df04b219dc75d86570dfa1e2469341c580121db43b88d511aca0ddc35389bc83870f5c3b790c1001235c475f8e8d1dee039c12684dd01ba39bc27f81c51b4a0a1414391f31d46074c2f085f882ef004c03f800902ee35847768ee50f1a09647768eaf1cfa1cc439486de82ef1424049801300fe00243ef821b02ee070c6b482591d0a1cc439486771df61bfc32b91c318520ec469341c389ca31740d987310e5216743c6859f00de00240e180e103ae) (ReplayFast.packedGroup 6 0x1b2c159485d80e20a1c0f1815490a30bcc3d082ee87ff2c9c02f43fd87fe0ff439e42a985560aa2426c849107920ae0678039051a20aa423c0fd21d119460a786509073339c42e482f8ade10fa009c05b0025055615d8154905701b48e6465980da196240fc05b22e1206602d8a068bcb0af42f2481583564672046c05b0119204626f9198901f0afc8df45ed89ce17b23d4c2c90f5120363b89106901706ac942480983564932031c05700c5017e02b805e80c3015c030416580de059210fc05b043d022e036808a84d301c4134416780de059a0b5c06f02d5021e0368086891301cc244422380b6088a113c05b044d089602d8224827f016409f413b80b204ea09ec059027904e602c8138890f01cc243448b80e6122a044c06d011109b6038826c891b01cc246480791ca236a401c8e51099200647288b28ff3237c45d47f791be203a3f9c8eb24ed005647580148fe323ac46547e590ce211a3f1c867105d1f8643388028fbf22b445147db915a22623ecc8ad111d1f5e456887a8fab22b440047d391ae23123e7c8d710f11f2e46b886c8f93235c45a46bd91e61af23d9c8f311811ec643288d28f5f219445f47ab90ca22aa3d2c86511091c7645488d08df722a445e46df919e2292362c8cf10111b0e476886a8d8323b440646bf91ba1c7235ec8d90e3900563d2801485f7034c02b82fa8cb7015c0d480d502a200c40bf82fa8ca7016c64d465181f601648c3464f89d62842326c0792235192e03c910e8bd301e48884333809e0cca14ec0790539085607582148bc703bc869449d80f61272051c0750145027e03a809e8bc31d0432643378e8a0cda24fc07b093d128e03d84a28baf1db435f428380f20a0a13dc07904f509f603c827c84ff01e413f45d380f242c2140c07905010e4e3b883928b6b1dbc2da45bb8eda1b0a2dbc76f0b6d16e63b785b88b671dbc2d9409d80ea027204dc0750135028603a80a08b3f1d04325456b8e82194a2abc7410c9d143e3a086508a131d0c2ab44a58eda1b02250c76d0d8912163b686bc87331dc41cc43958ee20e521c8c7710721120e03b90a682eb01dc0ba417380ee05ca240c76f0b75070603c81c088f71004875446d808e436a234c0091ae111860048d6888b700246b043e9801235721edc0091aa90f260048d50878700246a243bd801234f21bfc0091ad90aa6154878482ab055413442fb97ba017a17ac62d00550bb6364878485d7210c171c8d71055092e3c286cd06d6085a123c6cd0f09067e2bc8148833b067c3c1819c84770afc06c83d905dd08868e4881e843701140739196838b1e7c0e641c38caa11120adc06f02b505ee30581d882b705ac0ad826c82c7159c2fd415b947a1fda05cc8a910c502a6164805b03660dfc92c408d859206cc1bb915f0786205446f885e807b2194439403791d61fc2009d15f04c246a2008c0130022477c00480371ac23b147578df50486093462e80591cfa397c19e81e1043e206445487cf007a46ac8a68d9702fa01b4067828d0072021a01ec011002600dc0048d61048639f41268e5f03c23b1462e91df1bea016419e821f102223ac41887350e520d7c757815902261ddc3b883f31c7a03641ec8b9f05de098414292431d2d00de0ac811323be01dc3bb87210ede1cd439487730ee201cc0e2824304b209341af8163017246ac073914d02f60adc0be81910032490c19b8069015200dc01e91b1011a0f5c0e9815b00e61dbc0db81c322ae136c27184830bf23a1419e8ae883871cc439087730c9a03740678d871b3636846c1833d04362bac31b8d94811b07742c88372807b02a43b98777056e058c39a872906be01cc3b78e751b7e363c72b8e9121a200f414581e1043e2ba440c847d11521f3c046403782c637946f68e011bc235e46d491b103c2033c01b80870f9a1f2c46f88ed101e205441981fd044219ec17940b9a3be058c0e281590172178c73c8e371d4e3b3c72d81ab01b244ec0f082bd00e60564089802701ea03fc6e1803d047645c41108481038508ee03986550cae0f6c27c90bf08d23b2205cc77707e6477c39a872906be01cc0ac81131766120c24291df02c6317411d80770ede1dc40bd80f501fe02e47158e271b5e0cf40f0803d043e070e00a87b3103102e63b7877100ee05ec07f914d02fa06dc62e91df02c6070c06c83d90172455c3e9828511d6490c40281c7029636cc1438dba8387058c73a8dbf1cae43440f0917b038508ee8ef8ddd1bda37840d680d907b2455c1428287248637a20e2c0091ab2355411d82bf038908ee039914d032205f48d591df00121dbc6aa8d3d23a634d469c82bf00b206dc01b823b010e1f2c47687d5079202e46b284e3218235a211dc009050a0a249218d50838b477c0048d5508c234f46a281b707b2485c69c80f7029600248ef8d3d00b201cc3b7914d02fa071c403880911be233c3f287d9027602e42ac84db09c617f46b441c381ee052c09c40138022056400982fb047e004c60580091ac2354490f86a71ae10576013842c802700448ef80090e6a1ca41af80130f5e01dc3b7877102f600940e091ab02b2044c8ef83f104a605720e0c76d0ee223ba0bbc2d504bd05765d980090eea1dcc6a68d611a7a354419e847d0d4e05dc6b8815d09a9004e00487af0022094c009417784962ec20b1c05900b6)))) (q (q (ReplayFast.packedGroup 6 0x74c50749e788fa1aba4c0c11b2249259619484798fca22421bec075003e005c03b8a28841301d400f801700ee082449e83a506d6260423c837d12ca279c1f88a29957206724f3c07b00ea01e403b88f503f228a44758a3904c23dd4146905291eb01d403c80771ee2412c144904c88f30dac4c0899d03ee2cb41dd8a4a877314ec2dc437d874a01d403c8077055a0ad41f8877f03450826104837d02fa01d400f801700f201dc1b5891b0252260408a8f3d1f860a2c7e2437d82fa01d400f801700f201dc124836b123604a44c081151e7a3f1c1448fc484132674188896506fa0edc1dc896500ea01e4705891b12ca0e8c0be88f507ae01ec03a806b003e005c03c807704920824159812913021b2c36881151472279c79e8fc91f8e020423c915686fb01d403c837d10aa210418082ad03ee48f41b589809c170c041564a1f8ba2168a32ec65d0e79283e5078a1e9c131f2431c4e0180ea01e403b8f75208e06147e24dfd80f6255c581895a9bf31e6c50b4df58f36256a6eccdd91f9e060c7c049418f2225021d0c745074137be03d80770a8216e26f6c79b132537a63a683110652379642683409bc306140bf8f7c93631e644d84ddd8f36269a6ecc17f03023d22593cb2702713756026809e83e307c40f9873c9b9f1cf40f983969b9701c415d86e09b8f31341d4809c9b87182c2fd401580b6078400a4a3187f228c26dfc0fb1aa136ee24f92e50b8231a26dbc07309c61fca6d9c2c9037647720fdc1e103f536be1c681729b5713e42224da989d6149a6d2c2cf052e36860f4827a808b01140344d699ad236526cec7911b3932263458687191136763cc8d269b371a04342867d1905365e3cc8791191d36566c98d950f261e5c6354d959a621e846374d938f321e443ce8c6c9b1f15046064d8b8c3618f26c3c4ab09523d2a6c1c0ef01c23d3a6bfc7051af71a9c57c4d7987ce35926b8c04f025d35b633982349ad3161c0ee43cf87ce0ce41e7833907ce07746b2c0bd07a50f3e1e783170b0e0dca5dacbb5010d358635386e69abb01e416c80c69ab31b242eb4d5581ee03ec79e4d5180b24bba6a6c053005518ae3158d498ebe1cf2110c2bb05de088459c42698576078c14382689a8b1c1417b4d418ace13dc222442f89e210ba69ec38d05b20f3269cc38d0bd134d62bf8585084d34861538d0581c6027a678c3c506320e42677c5cf0132069a674c4fb2195328e30c863a993714bc2a64c698a8216d2098c0ff02e504b609880190259318616c83d298bb0b6c14e442f88021102212c425003a10ba626c0e5013d30fe02684c107f6109a517c7e5064d28b65178793145930b624a8b02985308ac45886390e2e152a60fc53b0a11307620e850887430e843c24c1ba262047a60cc6d70d59305e31184849827170c606c1710b69302e0378073175a14c4604c89f11161532602c1250a11300e31386250055300629d85b297ff0e743c24bf983a2031a5f3c127066d2f9608e818c97bb1f8c1494bd984e6175a5e9c27307212f463e788a0979f0c3c1c04bc583d209f2283c07300da141a5d9c07300e22ec2283c50709692ec630d86ae975b14c42d34ba785b20e341ea4ba580e613943f94ba380ea03840634b9f8b8216e22fbc3f908ae10fa2b9d2c525ca0fec86a448389ee15cc24185af03a217da5a6c0ef25e90efe15f83d9077d2d2e01a80d5168b113c0314b358c521212597c2bf07b21b8405c83be964317240d34b1385aa13bc37a4b0f820a050a585c5f50a8216ca241c5af090522ee05f80bd117618a437b4b0987b206b417d4b038a8216f42f785b295f703fc0c8817291d71b1c4754af9850e078c43d4af78f7a018a57ac06f00b60b240d9917495d715bc22e8147157e235a574c03300c50bd631782f495af19a4337873c95a317343c24abf86920d54201c40508061cf255ec96704cd0fbe1f78784957713ac2204ab9825e17340d14ab788ba1112559c45d087d2a96403889f0b412a6e171828e930b03b44c24a8b92ce087a535c2d5018d28f627b8446946311642204a11803e050a507c79f148528262b788d6940f0b4c1f2830893af0fac3c249c185aa0c224dec6c90b7526e6311859e92d70f441e9839f12d522b616181e500e2016c8ee86e123f6209445649b58c3218f24d6c59b02d5267e16987f4930b0fc40eb496b86320e5a4afc6f90dee18a42dd49558ade051a4a3c0fd028d24de2b78145004e10fa494c3d723ad23ce27d88ba91df0af432b86ff0dc923b617090de91d7188c2dd48e5a366072246fc56711bb13dc21f48db895e022246cc3390799235e275843e91a7195445948d189d61492467c567087d232e39f8784918b0af432b86ff21fe099a460c7f3258522fe0128216917b182429448bb85c21be245ac5bb0c4618bc10b48b387f2111a456c21f04da0ce41ba83cc91570dd41ea48a98ab2195422348a78b961e12452c1ed042d228e03189670ca522768c18062913313e4861488f8e8a1cfc1b948898d7a20f2442c04521c50ac606283d484bf0b8412f42ad85621e04156487b8576480c134487987f21164215487385c20f4a437c41b0d9a42dc2cf486d8fb61afa435c37507ae0f32433c0072306017a432c1a902fe00c417d44c781ca131c04f486387f210aa295c049026204a404d80a3004a0394295821690c3) (q (ReplayFast.packedGroup 6 0x2aae0d88dbe94370e7c50d4a7f882a1b0c3df4a618d9e1e12527c11b0aa1087692787bd043a1fca444c889064d291e48a8ca29473495c1794a35844e456c09f4a2f9e36052c7884a25875233ba50dc5c302e20682508c14f02a23ef2427c39b07e51f6e3ed884e941f170c3c2447988f2047a506c52f1402449c88b4a018236326a1dfc1ad077d27d615e881e93e30e741c949e383c20b2c133489d913a22024efc4f90881276e05f81dc939f13041fd849c8b5f16bc89c49b18136027c4d3c39f216926962ce816a934706ec166928a934301640dc86e0933b03840c9809a933316c486449958586089a2bac1090aea051a098c1970261264e0db813e931f075428f8614931313d435a8409093d261e5fc894093031f4c354497f8fa622824bdc7b3107925be1cd8cf08c6b20f43f286bd11d218d43b3496d92da25bc527811b158925be08a811d14fd25b65308aab022e2da24adc145003e031a4abc77107361e124a9c5390ec21cf24a7c411128b186c31c49438e261c5489249418b921852498c541085e16ca493c62311d63174242415d8032057248fc04d0145245e30d863b122b28bc45c490f957a018a484c8871126156a480c117193523fe088854c894b01ec03c84a50186030403d807912bd23f603d80770b8616da47cc8f91ece12a47b148f9895612b481848f58f221e6452347a780f601e447580750046005c36488fe86fb1afc104c7d90a9505fe2e784d480d728441b8820900d60df43d3894506d623d447c85cd02fd23e64a188fd0622007c00b807900ee253c097811b065220f442288490fb224c447c854c91eb0dac4a188fd062223d44a78901130123d647a817f9246255c1b5894311fa01dc48f817f022a057c7d7813712a61e6c2bf895a920301ec03b852d0a6216e44ab48ff89ae135428d842a91f314c44a9879b1bf923d60c18df48f4f0c041d1807500f20acc15686d10d961b3c0fb8799144a28d44f1861b06d625fc91e88430f9218ec31e879b0d16104c50d89cf0b1627c21f6c63b076f1f24421437d86e226c4104424b861a045419441d9861a0ca20bfc01f002e0dac094406b86e20824508806b02fe261a0c1c3a500ea01dc4fa417f8e9a01ec00f801700f20dac481896f061a05fc0948927022a0ca441e884511261f643cd89a70306268449189a50afe268c09b85330ab63ed47dd859d1571060e03d854d193614c44d18b03134905fe1d2837d03a63772035c37104122804508807500f201dc1b5817f074a0df41f883e703a6060c6f688ff06d60e941be83f107ce074c0c180c100f601d40358079004207641db824b07da0a347af833d1f150fb6809833d20f1092e12282350486092a1dbc07500f2420c1468f8e849719540d983b707760fb47c88f5f1f1a3e54782805901aa19cc7cb86ff04950fb632a828d0072404c7949087210a0164065867321122e9412587bd0d1a018a125c4e50dd21c7437041d986d60e941be83f107ce074c0c183d7018201ec03a807900420764833899d20023e0c834906503660edc122823500b2033c836867320de1bfc5d287a683b31e6c03d8079050a005c010821711d61d0411c83a506fa074c1f38075003e01dc0ec824b034a276c0978923132507662e785c31326276a0c1c28500f601d400b8079004209840ec83771452060c50241d984c20a1403d801700f2008450688f50307283c10b417f86d60a141b882091402284405d807b00ea007c00b8079004201dc094817f07e20f9c1f681d91282060c130890112122ae450688f911ea1d0c2e28239042e092c51c88eb010a277a484c01f002e04a403a815f06ee243c7a482891fc12406130828500f601d400b8079004225b44808999022a23ac55c8217132a0ddc0fc8a04830702ec0ec83ed07ce0fc400f801702520a1403a8079004201dc0c1896d120204546dc8fc51e8a3f740af8085051a263c4c48fd70b7a092a0c1c01f002e04a403a807900ee23fc0af8183121e3d141468908921f23e4491890f022a25ea484c9091fbe3f5c19e82391fb123fe7ba8feb20a6415419e828d20a208e4825417f86e208244a0801f002e0dac0948285142201ec03a8079004201dc0bf82611bf22ae46f78f571ede052c48b88ff11d6085c48a81f91ee137e61b5801f002e04a40bf80c100ea0ddc1ea8dd89bdf0a241458185209209248224ab980ea01dc79e828905163f1c1248fc294733d5c7b9833d1ef1060e03a80791f1a060c7ee4a2985160a1c7cc4a1787560fca507c8eb1bf1283603a807705160a1c7bb4a059f0a0a2483841818c3618ea0bfc0791c0205fc0c081831f9505fe700807500f23d140bf8f7e9403030403d83d5002127d62e481d30345264e03d80791326281451c8a16936711f4354499da0ce400419e906292ef186c13086aa927b11f42d04931862226ca491c07b00ee16fc1dc4909927a26741f38fb891f323e449188ff023a2422491c117022a25da47cc8f91246046c49849b38eae04dc49e8340933b3ebc79d81811f6124f67da83771f5d246e3ab912c841326cc1048a29127a057c506891b0b7a283a48dc9b3041228a449e815f141a267403d80771bde16dc2dc8a010ba214b429d89f512361d5c09b81170ab6449c2a64a2980ea01dc1d28ab91452068a55cc5c9141d28e6130847d2116405c19e907a9453) (ReplayFast.packedGroup 6 0xa4c41687d7096a209c3d68875135e1f5444b84a700de162c41480af1282282c30085a4815f01bc03680711276028c0c5804b0c0641aa052c29112fa230c253806f00e601b4038869714660a8c1c08fa51f223dec05289610da6185c42b8875135e0e347ce878b14890296036807100e63e4446180a5000602bc14286cf05420a6c5118f871f362ecc17988c7106a1f5c8c184b70c6e103c7d389cd00c611d47844381854625f414886971466230c253877f10fa258436986170ffe215c43a89af0c0a24ec1c0894122011816037806d0316063408e81bd022227bc4a684e90c2a286430286071f552536962849f0a760fec284438189e24b1424f8029080e303414042a392fa0a4434b877f07020a8c07280e10c2a252650c879514890a8e51982a31186129c3bf806f00e63754050809f00922584369861710ae228443a89af0a0e282c2d38bad0a5a14244f741c98f861b1430281c88a0f05c42db42a391861dfc3bc8773014a000c057807300da01c414286cf05520a9c1518a2320d242145d988c705e61f5c41a84b72306103c31b8063139a423423a8f2a870325f414886971466230c253806f00e2252405f92c5093e007428387e30702028a4a4ca331186129c037807110fa028404f801b003a128c24f80c504fa0e064a089610da626bc30b830f10ae0e024a0c7810efe244e0b885b50e760e5a43eca330a0f141c461487580de01c45e747e3817a02fc13e8029093d1a5e1488a3312fa0a4434b46af85b6031a34bc8c30a0e129c4b086970da5185e039806d00e20b8c3e787d3052612dc35781f70816185c30e85570d3628b234bc07300da01c43808a41122621d443e87b30fc61abc14986170c3a07dc51686970aae246627b85670bed244e3808a410ba201cc03684b7096a244c4f7840d139a16442c48a19123227fc3d18a0d137e0d9c4cd49138b1e16344e6850314311c063c88a448a0f01cc03686cf14462ecc46387d7096e104c20789ef139a162c2c78a190f362902148c97d0a0e0a443c98a3a8a0f1b1c365897d0a0e21f43f187931291141e4be88c30d8e01b403984b70522141c41484b50a0a250448987010f3227ca4a0c8c30522141c4a0882892971e4c3d089c29227104c489494980da01c44b48a2b03f20a4a489c07300da25244e58505081a12d443b888b0aa2046c48949498b2225224a0c291118601cc036858b0b1a250436389490d9625344ac8505081e12d443b8801129525663cc89d0929b1a2434389d0929718fc0fc89ba92931e6451349418f3228da414c8c30efe01cc0368071142a1b2c3638959142607e41498829104e20b442088970fae12dc205841313d625042848111065d250603780730a5a14ec2d38a029193074c4a046ad82e238ba148c8c3052201cc03886ad176630644b486cf14551ab6461807300da231c3eb84b50a0a12dc3cc850705221ab446489d1144e2874209858b13e52326039806d118e1f5c25a8505096e141c3808a131392104c2c789ea8e0316442c689cb0826271a356c6cf129225642c88962852301cc03680710e021ab446488c70fc61f5c72982908e0301b403887010e060a42380c07300da20b43eb87010969230e46186cd13c21e4c4f448c39186288c3c98a2a918701b403888c3129627843648a3312c22ecc0fc8bdd1191252e36889e0918726dc4a6894b0d961b444ee89c51766230c445895d0f3227924aec58913aa163c4e98a0112092536036807103f20a4c4148841129a1c6638c8326929b01c403681f90526209c3d98bb31052200431d8687129a1e841b88982929b28dc36489e4929726dc4a4894b0d9225745d988c3111625344ddc79912c525362c7894d0b12254450088fa936f26dc4dd86cb0d92252a4ddc9b70d121e643cf89bb0da227744ec89e51766230c400894f0b1a274a4ddc95d12c625645d988c31002253c2c6894c936f1a24036807103f20a4c414882710021ecc31f8bb308221e643cf89b70d9228dc4f6858d142926de4e989d90b1a27924c1c9bb0d9226da4bec98312f9394e38684b49c9f1e7c4be49838f26260a725c3e707a5392631186c70bc135a61f38d689c8b03940504e41850e08ea71ec4f505b61ae437a499583ca26526cdc4131b15344634486830d1a3442645c67b0d121a1c6454c81990a366c64045af821a16ba71bc0df11d938ce0f082c9043d38be29d85b49c570fe446b448787ee12a42434e278cc6277a325c6b91b7511ce0758472882b07bc325403f807e112c31b84148bf313cc2fc4e23820a4842379c6c90c5a124c24246f18de203143794e2184e60aba70ec5cf034d1f363e687f703f9386e3a1873f0b31385e2e585089c2b14c42a54e0d84aa3832709c5b102e90e0e3078784853b0e0c14e4e11867234f2707c5610e7920ae307852883f70a340f082bd1056383c1eb87cd0fee47ec0fd821f064a0ce41b94e0f851a021a706c2490bc1382e2e084d491cb034c4724e018b32165c2e585390a1137f619e880891cb053c472805e9bf30a340454df58caa1a8a6f7c1e1043d37b644887e5065d377606a82bd0fe635443de800500bd36fe0f2881e9b7307e419783b70c7d33c6161920099df47ec1334c679e6e12b478545f98b6217e262ec2c918cd3076017915096d3172c60e4b038da2026426c4ac583c227d255cc39f07a1))) (q (ReplayFast.packedGroup 6 0x1af41be863511c20c9c31b876691130c3444447ef8eae1fba749ce9310793b8e47f81a09b6736cc0634ed9882610446384ed3861a25926cdc1511e311ede29987b693d727ac6c54bd197a212c2104c2091b353b4636987849d9f14c445bc689116d395e1cf80251cad025e04b8e1c9d9710441be4ec9861a046c1944ec5861a1d5c4034ec182b20682175c04f117d0a4e0fc829305d60cba6e7c7711b9e3322248c491063d3afe26181a29d77107c20b831e9d6f1a241868e5f83f2245a28ec83f0fd9145628a851c92ff25fc35443b98b9a05c41dc49538822046c4a94c4382e2397a4e3c47d082638544e3888d02b21f4c621839692a707e44a945498ee233241cb80250a913ace20184468a9300a42a481f09b8f371c50a4e91803600947484eaf861a14c48924eab8342068c753c049025d3a8e08d8952921314bc4844ea1817e17ea74ec109028d3a6e27992c49d2f13a49624e93912e168a748c12f1ce93a3673a804d034931861cb8c610725259608d89649d1313cc24f4e8583d23882740c6210aad39f647187669cf31f3c4464e7583420694070809e9ce314c48554e6f808e096a6a4c7410c4235224aec5cf0d9a025c4ae44218b9e1b3400e8097084228a213ac1f504ea031a506c5d51419399e03b802119912fa63a3874d0e922fa2731c24907e5397e1cf8e369cb70e4c1ca8079063d395e0b68cc8863f0c7c190802a9ca701dc03a81a49c6f06840d280e103b928a651484d69c430b3c13e4df987f6127a313c7410ee20c7c313873c9b8f0dc44ac4db3839e0fca6c7c159215535b627c843e9a031d0436689a68eb71d6c18c839f07220e4c20a816d1a0135161938d0b907e225248ac3fb09451c5638a89149a0f0edc6514d01828a0d7a664c39707260b6413e4cc7861a0454891818c998304440ec4c898c4e080c2f04c6f8eba1cf2636cc0d1b1531a606c8ac498cb0c641cc494f8412251245bc411129e082610488b698b714bc66b40918b9e024262cc79b1a01269e3b889a698af014c2154c29882630a2629c085031d311e08b8a66988709745d84c19958a3d0a60bc30d0eaa1af2606c3b7065d25964b28a00980b1cfc4ab4bff861a07e41934bdd861a0c9a489c5c3073e244a594c329165221125d9c61d0dba1aa25c1c1f9010a0a4a5c0c39b06320f141c9484d867e21340ec4b59876e0cb25abc20d055d2ca63ec85508c6310243184b03823a104c2a84a5582b231a2523c4e9093d28ee209910c946f1004278849e946704746054a2b8ee22ffa4f9c3a313e528a697284e909b1107e2e5841f1809289e1d188ca9447288c3cb879118a5288e62a879d19f9286650b87930f22333a50bccd10f32334a50aca15142e1e4c3c88d06942f285468487991a1528563ca879f0f3634c2509ca1317021e4c5c14a138f2a1e7c5cd4a0b94161e6c3ce879118b5282e50587970f46342a505cc6f0f2a3162502c025004e0a0c06292e493ff009c00e812e8a3b147406349f386020ada4f7c40925c927b607781a293d71f6445b49e991c620fc11589e586521c6c2a649e181de14a24eec20d0ad52766180820d056d274e66486db1981274636b86dd1985273608e811b14a9272e01583211393150c39e49c78a622eb44e2c89b0a95230606e88c09387210444f49bb8e3e1e124dbc305056d26c697b83f2935f26bc6238793188526be3cb87a119a126ae36a8cc692b326ac3d087a312b126ae4d587950f26315a4d5cc6d0f3e316a4d2cb2913563192189c3130f261e446954313862634ba4c1c9830f261e845ac498397361e5c5ab49698f221e645cd4963973a1e4c5cc4961924e1e4c3cc8b9c92bb108426c49599a121e5c62b49539bda15424a0c689129d24ee0f782d70505249e5cd87911731236e0de8a16918f19ec52348c38ee226c20aac07102a9192e27a864a90fb28a4502486581ba351242bc05b1b6513b627685fa8bcb03542f2482d80ea38da414c6cb1c41209e01c8df890231e04493480f836a26923ffc74312a51f5e33e8c888f4f034446d478b85a63a52358c15110c91ab606d88108d2f036440745ed837617b2283c5c30a0d19362df86ac890f137424346178b9e2c0a303c5c70f4d1816082930a8c0319ec65145d385be35b21c0c0e51b8d0a8e2e18d8e853b01bc3b6876f00e6474214dc6c7182d0a4616c829c83171adc32640af85ae174a052c97d00de01cc03680710522029436586c712c2288c0fc8293104e1eb443a89af053602bc7c88f7b0d620e347d482a31f3902be14d80a505221b1c511897d118601b403980710d9625840fc8293105a1f5c25b840f139a104c4f788270f5a21d44d788970d4a129c037818b20ae41a4057804b0ba2028c2d281711415062e14d80a505221b1c511897d00da01cc03886cb12c207e414988270f5a21d44d7806f0d6209e40c59077209e0e3483982a38f12291214dc0a505221b1c511897d118601b403980710d9625840fc8293105a1f5c25b840f139a104c4f784b5104e225c352806f0d660a6c7ba82a30ba216c42d28a0a854701b4038858b1f261804414429b814a1acc14886c7144625f4461806d00e601c4365896103f20a4c41687d7096e103c4e6841313de209c3d68875135e225c352878100de02bc2e885a5141616c482591090317012c10b40af80e601b4461807112c2) (q (ReplayFast.packedGroup 6 0x351425847df8b16163435f861b0b1a15fc2c589b10f72226c3c98bf119c22a7418684b10a6621b23dccb3f1a623adc5fa46bf99f22c945eb8eb718f9168e0f981230b4517d63ab853308fa17743dc84b08b47371c248c58d12c1107e39d841f02e212422b4c7470e96338a2a5c7470e9a2fca2a4c67d0d0e2e32248c73b124612442dc452f83e6371c2c68d9489870fe4221437d8c361aa219bc73b073e394c75d420f8cfe3492100c47d192d048e0f9839f1b8e1d0c2e487710f0a1b4c1cf8317024e0cdc72b8e671b8e17240918201101a083a0f9c37d03e61d9418944b18bba12c21bec1f30f321e44261837d06ca2fca1bec1f30eca28643cc87911b8e130c0e985c9073e1dc4297873b0e4e0c5c3c28b9b0da60df41e5853119f514be0f9876514321e643c884c30a92152c5cd852f19f515260f9876514321e643c88dc7098617241cf877107421b4c2838cfb0a6215a42c28549191d15a654f81d30b92338c3f7855a8a9705c428389c48a931044345894e8a5f14c41bec61b06f9130e6c981f2896314cc88a42a388263bf20f9c1f305461c9c6e385c9073e1dc47688317096228641898dc704ea161426188ff0a6226c420888b7114207e459d44c3972a2e645be8ecf16bd12c618c872706161cec6e385c9073e1dc46ca81d30f0a28641e583131b8e074c2e4839f0c36152444d88951dca1af435f88870fbe15340888e1d034213240ac8a1f11910f2e1cf81711d7e16e2151c2a31df50db600b812f1ca50a8e6e3858706e226941b88dc706320c5c18589af09860a8c2988591096214bc1b683cb0f2e2cf2297c53103f2228420883cb191e0e463cb8c3a85470a8c2c883911e0a0db21c8c1f90a5e10446c588b90fca2ffc1c8452f98fe1e5c61c42a38b220a8a261c39f0b921dc4465873b02e2304c2dc84c30c16068a258c5310c3612c45b98b5d168e1d5c76544b18f4222dc5a94391977629a4208811b16b10a8e30d8b7116f62d045ad852f0eae22bc4a042098a661af20f9c2090a960c4c151820903e6152c1cf8391096215a44e38b1718e6104445081f906d62d922b4c39f054607cc104854b1b8e09d444a8a9a8963371c2c282088723371c13a839f1536288c4e3879718810a8e10481f30a96371c13a8b1b19963254658847d054613f4622858518ee103c25888771002362c0fc836b16d90a8e6228567119109d62f782a283e708242a58313072236540f98dc70c36286413a851b11fe14c44d88411116e228428fcb3b03f22e6213acdc703e6074c72b85c9073e23242e885690b0a39ac755851f02b209d45928b7d1512254c63e42758a62168c44f888b1c2a10446488bbd04ea2d7a28fc96f078a17d21c8cd9503e6286447f87451b8e074c1cf8e6713d6147c28b83911ddd27ae2988dc7073e23242e885610ad216146e781590b46227c4458e15082226c66488793191923fe44a8cfc914327ac70a454b8b0e371a1c8c3c713620e421b6cb07161a3b3c58242099b8e17241cf836d1df636540e988a111fe082466f8ca51a5e33d429784130bba152c44388970b4605645c08bed0ab62a62104c39f15360dac4e2815917aa271c2098b2519ae08245be4bd59932325c5b28ee50bba168c44f888b140229f254dcee919f927166e385c9073e3a4466448ff9b8e0db477d8d95073e17240b888fe91430db477d8d95195a334c6658c95138a05640b88cb11dca177423e90ab11421f4c5d8825d12de3c024e2cdc70b920e7c47fccc906d63a42104c52f03f208221b6c36d06263654283854911fe3b944e2879319c1271630d8dc703a617241cf87510bba28643c98b3b138a25840fc8bd517e225bc5c083c504ba05641f985a305ca2a6c4504bd59d8a0c3444f86bf0b461f640ac8ee2938b371c0e985c9073e0d8454e855b17e123fe28388958f2633e23f7c5d11192146c2ca45499b8e074c2e4839f19ca334c67e8d310a5e22dc648851b11921744550855b17ea0d845c08b9d02b21524500455b8a5e1d5c09b87ef0ab6056444a81a1045623fa44dc7510ea62f2a1b6c37106d91d6629987ee86db0db44d245499136168a1b6c36d1b8e26bc29885490eb216441e589c50f2e30ec77b8c62938b323c77b8d268a9326bc298859b1b8e0e7c39f854902b216441e58bd50f2e312461d85dd082227142d14bd58c362cf464784110a9622343e4836f0c7a2a1e0fc8b9a87971e843c988b718790db61e5850706ce371c1b68cf70f2633ca3adc0bf0bf90db63ad8c6117aa3354543836d1da62dea630c79319b214bc45b859118fd1d6e65787931965141e1cf817107260f1c28343cb98c21d6c1e5850718a131866308c5198a23c163cb87a119f5314662a879318a1141e1cf8e671b8e05c488e80c7091e17c42834c61873e05c46304f01978e1fbc5414efd882231ca77dcdc7073e17243b886d31195311662287a1199d3bde208867f129d3b9629885331959048e0918ee49ddf147c28b80c69d773aec2844b5983f22d646c54eed88d6096a38ac7150c750df63a6837c901b429420b8508900f09744f341f3873e399c0b8880d19920e5c20a81f28beb10541af420f8402083c0154275861a1d4c40341f3873e05c41cb81f30052170c15185410bea16e413a9119093d3ba64e38caa8a171f442854ee5841e0cda31ac0dd0e0a0b04466437d861a) (ReplayFast.packedGroup 6 0x8c7ba85870b2210fa511c39b144512de25a844b096d3de636890ba9bcb1d5c09b8de49eef14cc60b4f7594861e4c5254f739e8218dc7a54f718bf63dbe2de85b89eaf15542154f3780f201dc1b2806b07360e52795c42f15761352794c6cd0b3d2c1e1d48b069e4f123c2f885b29e3701e403d88ea905309cc1ce8829056a038c04e4ecb8e7e1d0c3a28b991d96333a780c44d1e0129c63cc8a709e33468c6784f178e4e1df478aca2300d53c4639f87430b292e163c88b9a8a9315245c28681170d3c3e06b80d51d6136ce9708676844707841114cb58f2632d2583cb071b65336625f80e519b13c2e06e82ee94cf298c3c98a669e033b6c0298ed09dfb0b2c15e8ebc9df7078477bc2bd04cd3ba6260842c9dcb07a45fd4ee3808e218a768c7410e86218a767c681151d2abe564811b155d331665e8ccf0cf6331265cc6810d0e32e2661ccbb0cfa330a765c11b153913fe06e84fe9d8b159c23d4407880e16b49724ebf83e209f275dc0490145178610686cf0bc12bb627d8aec9d6f06c40d48f149d231dfc3c081a299bf337c92740df8e861dbc2df87848083010406f437b87760c441bd4e678a6624f272bc4fb234d214614680cf23f620d44284e538d9a15aa717c4bf00923132081c0ff020616d270ec5cd0a1138563be877b034137e6164822494ff00d41fb84ad14fe377606580628f9b13ac2224639881e18e201cc039051a1f34413483783961b1441b4dcf804a04a26c5c79115252df63c88b7c9a8b1e443cc8ade9a170e940d14cf783e209ea657c1bd0b8a33cc65741c78356053c0e34cf38afe162c7154cdfa4ae0bba66cc4e90a4d13163c284c501e2149a66bc4551c55335601388d6996713a46fc4cb195421e4c54e4b7d8f322a7a57fcae5023e2bfa54ccb7d15323c3a62dc0530056106462d4caf9232185227fc2c109fd08860f18287044121767a38f4110ba3d12656c07105760a1c8ab4c91808e436263fc3a90d9621b263ec105028931ee021812e98f313c4200844698e7195c4f1881b0f5e1a425fec62117f92e7e27386ea8687016402d83428e2b12545cf47118e221c52631c0d51472018a03fc05300fe085a630c4dd0a19316e0298216988b045c2a84c438e6e16d42dc84091d113106279849c862b1d1418a4c3ba03a0a2c7b64c398ebe18a433b4bff8e2e15725fec69b0bc12fee029895297b3138c26f84e7213905e606e817897af015c9444bd58cce28c25e9c0dd05e614345ddc7a510752e86254803e972b03ac97a4b8d80f20b5c06343e387c61e125bfc6b925492df60a8814f1f6d2dde36586a10c4608342f04b718b7e38ba5afc0d500c52d763e1806096b7056408c4b538b86310a5a3c6b9093d071e06981c7236601825a0c5cd22252bde0a6814b1e4d0056019801515ed2cde1ce8bd2965f1b2c5ec49d987462762432c2c110c920a61ce8828904f033c41347b98b861ee2592c0fd028907ee06581fa843b016c10e4b1780b246f2269c1ad165d004e131801289a3134c3bf84d0961b113401a80609617205c3e1805f000e099a555c06f15552c1e18282fd018d2c160218068884f01442134af5a26a448408f4aed85aa3a524dbc08f136d2a6e03a807b09ad037e06f809e94f3170c53c4a9982a2052c78b46718ce21cf2544c3a503a62c8253ccb0b018d14fe29d853f227129de0d381a301fe35c253ac051025d18ae18e9138862b0c54315497b86aa1cf2147c261051d1aae4bd86aa94e71f94474876694d3106429ec53d0a11287e0578a1e944701dc03c839692a701ec4a94a1f866e11ea3dcc16f0f7127ae19b843e93930b3c16a85d6938f0b3c13d49c584c20dea3d3c03b0f4d26960f482808403335c1008cde92df2bb40d1495387f600aa312c4a30c4a0fec287494fa5ce00424a0c407093923fe2e1854702de23fc491ce890b7123fe2e187e70b6a127c0b790ec91973b9462d8cb0916f1d7c18d873c915f0ec45d048a182121cf244dc76113910c6e18d889a898f013426345718ae2159439e489b863a00aa44ac05b1bb9107e20f8b7e911302640bf488783c22bd243bcbfd0bba2fea436c5c91195203608081030e792006365876d0f091fbe3a3889a8fcf170c2d947df811e068a3dcc5470b691afe3c88c3483330ea431186cb04e6175c0cc86bf02e20e54170896a8d7f340431186cb04e6175c2dd84f5093a0fec106850e8b4f1d0436583a90eda168e2e48784883f2ddc29985a6833309cc31186cb0b76175c27a807b0e8209cc1d486cb083e141c1ca80c70eda0bf415981990f0914be365876d0b9243e2283c3c7018d107e1d4808f060a0aca1e5c3cb0f421e5c54f43cb94e21e4c53a436d803e0db219bc75d0ced0c2e53b879314f1082663c879318f507ce53987a11539048e6e385c9073e1dc40f987430f0a1b4c29783651b8e17240f9852f03a61dc43a1839f0f0a0c2c2bf8209024625a43b283130c361e443f39137066e1e645f9433783f21d3444487990a66338a185c53b079508263b88dc70b9207cc3a1839f0a5e1e142d186d306ca371c2c6857f0b161724283830b083e0cdc088820919ea2fb46978cdf15321d4c2588d0b0651082635f87b9113626c43c98b3b0c36397c1948689107a082467047b98f723242283cdc70b1a15fc28387df166e33d45f68d2f19be2a640fc8753061a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e3460c82508047237c2008f4d07f23d2c01184f7008a3cfc10a8f4f09a212b47ef84dd089635047c6865518e203a49708f9925ee3d0c15c8dbf1e8931c67a78f470e1631c210ac60904293f7e06b80db1fbd412600e8068a08f0cf4719504589ce138c7aa8f4d0802389a801d2a31e7d3b461658ed0935b0a0c972837513593fae22e842e9ee711447b94fe181b203547efcf3f008a3c0a371c2c10dc53f5e06a924e9ee7137c5eb4e01848a3d0a639c5c50a11310e27384e109ca3d447a78f4d08ba3b12477c0711e891b8e37f82f684bf2a6c0638d5d05720b741698f451e863d1c03881e504be099c06a89f510361b8c3d8845111de3d3c3538c431e99176616584db09ee13ac27886e91ea23d3c7a6845101ae37e42ec851093c719cc360c4f9088d1a3e54d82b90fe911b637e87051ea609047a3446785be4ad210dc4671ea5011612182591ea6039c7a1821b08da11947eb90f5008a3d1400e802d1e823dcc0f289df0caa33c440986c103fa0a1c292c2531e8d086e2368f551fbe3d2c12c8f531e86195c073821b1e823dcc63989e30892112c40d8f4f0f5e13ac309868f0a4a1d947004fdf84b23d4c37e8f4f0c260852639cf411ee631ca7eec07925fd3f66224844f08820fe47a54fd789f2039c03c86ae84bf2a6c32b825f1ea93f3e16b8f4500e20b447a382df1eaa016415c80c501ba138438287dd184e1ec48cf86e50dd21a9c3c68f4d1ea217f42cd85b11e7a35541bb816a905f3d5438284e101ba195415c80c50ab210d44178f3b00b206dc1138f4305ae3d146e5871d0dd21e347e34227836e016419e8a3523ba0bc48fd800f044d28d6005800d146920be21d882e9f9701c40f289f491831c144604fc99eaa139c7e3c5671ea107367d581cc9f8b06ac0d68fc39e760d647a448a1820e22827dcc96700c53ec64798f549f5f0f944394fab829e337e0a18f3a90d70aec1438cdf10d62ce2611c4df18453ea622e8f4e8b5b14842d68fa789c23d3a2d6c2c1089217fc2908f4f0e0a14442d686e49f4b1ae47b8cf710bf93e761c685af05b20f5427b8d751ae60d5c1ad873d0cda159c7594f9b801e099a7ccc0e9018d3e5e1ba8b4d82fa05ca576c0ab016a137426f84e11e9a3d447aa807b18f22bb45a68f469f2b259c1124f93857a0b0c7a393151e89353605580b51b0603b426e84df09c23d1c7a68f511eaa2d3463c43fd87fa35327c8cd751ae6493c02f8f41005a079c01a802b07fa3d2a7c7c3511e753e360d581a91e76306c79e425184a23d0260ccd410caa199c60c4f8b80663e1e06b80629f0b037438585109f070a1c1794f81817e0b6414b83089b7f01c46df4f7f9e8a370e69e8f3c996712e46594b958b624402371c0a70cae33c440d87b10dc61a943538f4d1b864402371c6ff0cae2a6c15e88ef0dc613842738f4f1ea23e0400381e51e8a0b645ca8f031efe018c11287c506721ed490483d29f031bfc32b82bd04ce206c8fd87af106a1a4c3ce82f69eff206c3d787910d2509fe37f8657057a0e24038806f001a3d1479e88c504ce0e3416c8285103609fc3d886a50dc90e2615e805b103e1b8456288cd03be079438e8f41050a3d1437282911a7217a4352838919913b4632b890f1da1370e05a85a909fa310c6c18f3f035206bc6e14c4389e21bfc32b82bd1aba3d140f28cf1118a206c8d182870f621ef47a086e50d4a28dc25c8f4b1696221478145a9816a3d3c6218f7f0b523d227bfc1bb0366370e7a885b11e79310e20084f10dfe432497284a70d4a143447785ad8e3a220a2d4cf4f0802195c05a8a9b057a35d46b98dc31e7a06c40da8f3b1ea215e42d685a918f205140a48019067222dc11286291036310c3d284a702f1370e2d88f510372388c79d45759e9e195415e890f153601741728d751ae64c2427084df1eaa3d445a68f3f01e623b47a48dfd1e7615e42ba847a921f000c006890e969b195427b86730cc63d0c7a982bd15363dfc5a680c71e9e039c78184511bf23d346e18ec49bf301cc26e93088aeb10c421a8a9b0cd219542ba83391bf2468c3de8063005a051408488b69b8710d427b8dc29eff198c7a986731e860af432a82db0dde3d1403881e519e2207c40d87a51efe178c7a784dd1d8a3d327bfc4f7089210d42fd85ff0c1a3d3c38584dd0a263d342538a369efb06dc79d8c1b8af231f22bac1470aea041c56b487b83ca0b2c23382511e820a1c13386530caa0ce42178f4d0d4e21ec7a790bf004e050a43dc70510f5267e54d86fd0dfe3d3c4cf8f46906f306c08c466184760f640d688368cbb198432e4f6188b2389a779c3a9011e069a4bfc61b12fd2b8e2b685630e7921ee06e887a954f377c1458d769547034c7794a85950a0a2c1438f60950b3d6c144900294b327345424a578afa1cf2526ca4d14ae2a9c08d8aa294af045408b8ae2949b2964526811d14ad12b67be8fe5095a3d3a7bec4af09523d3244ec0d7113a3182774c05308590fee02687410e860fec7744c6189523182768c2cb26111f463e8850c9ac3184c2cc4c47809a3b42558c2c71ac127364e68c47156130262988c090b413dee0758b04915f0ecc45743a187420e9409649b38c3a26ca637c53918dd172e36685ca9eeb14c408b854c953723d47ba45cb8b96107454d49d98d9e27624bfc47d12fe16827bacdc70186) (ReplayFast.packedGroup 6 0x3d2447680451eaa05067818d751ae6097c2bc8f5321de111a099c1051e7a04240838027003e35d46b982c71e8604cc06380c907ee3d540a08f4d05063cfc0778e951e8e0b340da8f510af2111c21f84490b5243bc7a942cd803e04cc06382831e7e360c1fb8f551d2a3d1c38284e101920b347a482c71e86041479e806f08520e22141c1411e9a0fdc7aa801f0266031c064802708520a0c27384e107ba0d647a88f4f1e8e1a942bc88d70b5a13b2141c1051e7a06a421481411e9a0fdc7aa801f0266031c06482c71e86016c037823701ea009c0128b150dc2140438e82831b7e1bac7a286a5135910a60a08f4d0caa15bc63c4283820a3cf40d4806f046e007c09980c701920b1c7a1805b0fba1e940a08f4d07ee3d5408380270506195432b86db18f211047a991030892117c7a886ad1e9d0a0e1638f4300b6041479e806f046e007c09980c701921b8438e8b150a0205047a683f71eaa0b347a48109020e03d40138d751ae620646df83391e8a0f541ba816b0b364b9435286bb0dca1cf44cf857d1ea61994223414187ee3d54272801f0266031c06482cd1e920b1c7a1805b020a3cf40378107046e03d4141814122060f547a88375036a4644407428387ee3d542728477003e04cc06380c9059a3d241638f43020a3cf4084823701ea009c223865505063dc47a843f782661be4182cd731aea041c0848ad68507016c03781b510322c5419c850110d1056e35a849e82670b1c7a1830505063d140f284db059a3d2402d81051e7a01bc0848133046e03d427b84f109f23d442408f4d1eaa06d42ce86a70dc21f7440f848d02b622b48b9803d0cae194c1fb8f5306d61a7c5bc8de919e90c167ef83048507041479e8283036a10a2141c4f1020a3cf4037823709b60b1c7a1805b162a140427c80f5004a3d34246828306ea203c214448d9e9a136c037823700b61f7401e86a505360fdc2ce842989ee3d421fbc4db004e0064246848b07ee129c7a5845708510b3616684f9059a04240838d751ae62b5c37c82cc893f4b9424f85c10b69145636087b114ad121e2bc86c0859b007c166846d81923f7c063830589d63d3a166cf55060a15bc0828f3d00de08dc0d982c71e86016c20a87dd007a1b8438e802708da3d4416686571ea631e422184ad1e9a11647a7859d090e3d2a166c78d046e2e7c35282cc88db009c51e4415820e041427384e51ea23d348818c78860b0c143ae875f02910b360828f3d03660eac1638f4300b6041c11b802505990c1632a8f55020a3cf40d983ab058e3d0c02d8109020e08dc0128d751ae61cf431482cd859a3d140f28377060a09b43538f4d1b7e0d660838105004e007c26d84e709c2127c7a88f4f0a2a440c46b430580de08dc07a882319ce1404613816b09ca166c8808f4c859b0a0c4f8827c858f041479e82c706b23d2408381091aea35cc1ae873d0282009c33686c118f2111c7aa8f4d09d613dc7a78f51090211b42ce8a6c858f042408380251aea35cc11a82418cda19d439e423784820c146ba8d73046e3d341ad8f55059a0b1c7a4435b804e00942e986730d6a0c7420a42c7803e0ae411b8f4d09e2031c1608f47058e0c1c6b242c7846e3d342788241058e3d1435d83051aea35cc18e835b113608bc7594237860a08dc2bd834b1e910ffe01983ff027115ee18e8241060a009c6ba8d73059a0b147aa8f450ce61adc20ac89b0d8108fe00f80eb22dd08de23b8241060a0ae40138019003e00946ba8d73046a174c3148b350cce19d47aa829b09421b243658f53059a0b0413d8f491e8e0c7c4cf87f5046e08fc39e8f4f1e823c0c8528451006622742168f4a84830c1415c80f5003e15ec7aa82cd058e0b047a48f451e8e24ec20a838d06ea0a5c79e8f4104820c0c11f8f53018e3c0c34780331e9e11447c387bd09ee13c401b86039ea2203c7a6457b89f215ea2f3c66b0ce115ee18282b9246d0c1615c8f4305963d5446f86f71e860b0c7a282c91e920c141c68027003e006418f88df05963d540128d751ae61adc2f38f510c06150c4e5857b021d180e7d285470bf9179e7a182c31e8a0b2c7aa86b91e9a1a941648f49060a0e3479e8375057a3d1c00f88df0f163cfc4558f4f016e02cc07a86030b3a203c3fd803d0f56122c2f38d870bd315642fb43059e860af47a3801f0572237c1648f49018e0b0c7a280250bd20c1465048df9e860b2c27c8f5491570b2c7aa84ef1f2521a6455880e8f6313d435a8dba8d8706bc61145d98cae0b2c133881b0f4a1ec42ec44ad88be235a010c02519be195401082291e8500862568fdf03be008416586c300e201cc7a28f4d059e07a42788f411f32031c78180ed1e7e099c0a791a30f7a493a361c2cb09c23f7c0ef881e895b00840dc81ab036e3d4479f8f4909ee1e2a1eec4e109ca3d3c1ee8f4c84af053c0d580f5000a35545a682fa84a308f47a34215863a04244bd403f857a011479f80d909f206ac02d8465042a1954220842f1a820fd41fc8f4d1ea23d2c6db8d8704b221a401f8f52842b0af406c81ab03c2099c409881722e61b0c36f82151ea2137c4d086031b7e01cc7a28f4d0d7211ec88085590b36179a10ac4f90ace35047628919087e198c7a68f4b07ea2e847a940e985aa4882011c8df00463d4c10a82571e8e10047a680731e9e13740228f3f01b2)) (q (ReplayFast.packedGroup 6 0x3d047a98ac504fe01bc7aa8f3d0cde19a489443058caa0b4c11682d91e8e3d0c7a28fe11f95008e1828f030126041479d802306b33d2419e806784863d0a011c3051e06136c013801f0046031c1708fc91eaa42f47d3402380ce03ac0118f4f09be3d42182c4db027e024c19c81051e76009c00c801f004a35d46b98305029e310c79f8f550ba619bc3348f43067a3d2417083e7018e0f344e58d4c860b0c1405580b509b604fc32a81051e7608dc07a802700ca112421f8559027643cc5858f430ce60c766218f54860b017405a84db01260ce40828f3b01ea1ef48d791a3027615641ac8f4f09ba13845768f4d1eaa0c747a1833d060a3d247d780f286b3009c26d80f5016a041479d87bd235e04ec2ac8ab2860b04fc32a8093020a3cec19e8cf102833d246ae8f44827f009c09f84411f52009c09f844702823f1a178c7051f610a0e01a8fdf113a14347a684a7133105067ef8027027e11040828f3b0372137c0a084651e050506013813f088211242238559020a3cec11b80f5028204ec6a890f300062d720a0c027027e110422484470a86024c19c81051e7608dc0a784571e7e3d2c01a82831e860cf40a08f491eaa2f5c1f383cf05c201c41e6810f071a3d12141c23721463d140388bd6827f024c19c81051e7608dc07a80270032009406280bf09b613dc27884eb09f208d47a88f4d1e9e3d547a181b900e63f7c19e8f49027e35440a0844300d235a4781814f1e7d050622484651e063b442318f52827f13ac7a78fdf020a3cec02c84db09ee3d440dc823709e23d3403987f30f7a024c0138559026e110c22b84651e962c347814093820a3cec02c823701ea009c04984db09ee13c427584f91ea23d347a78f55037201cc7ef87dd05e21e942ac813f0886112422b84631e963d4c37e8c60827f024c27b8f51020a3cec26d81b909d63d3c7ef80f5046e13c47a6807305e201643ee87a50dc21c748b984f91eaa02fc00c8655086601a4781813f1ea6199c1128f42827f114437e85110baa1ba2049c01902820c147a7813f01263c0a09fc2831e8e0c147a78027028210fc2a185590882041479d80f50ace3d440dc813f21e60d640a78f3f1b064a8a1accfe10caa041479d82371aea35cc5858f43048219cc0858f551e7a139c5554283860a3d3c0138141087e007c14180f101d23f22182c027028210fc7e38fdf004e05042208655087e150c2ac81051e7608dc07a8d751ae606e426f82f100de28d479e8f43021609020a0c35921e61f0c2328f03082a3d0c1828f4708ae118c0a08f4a86b72f547a9431d820a00946ba8d7309c2137c7aa8f510ba60d6c18e8b95080e043a182c01f1aea35cc14182d10fea0f741828f4e882b1194781835921e61f0c3f49173089208dc21484151e8e02ac1414415889208dc20a806288532d7c20ac007043d0d6622481051e76009c6ba8d73082a3d2421480a7016a06e40d581b11ea23cfc79e80450216043478183591e86159c223847315ae3d3c6c18f5508be097c7a9447385063d1c11b80271aea35cc223865515ae08947aa881b0e0a1e9428885ff0bf50d6616e8358885310547a48449020a3cec11b80f5004e007c09f81390ab211942238f030caa053c2fb845d08c63cfc7a58f4f1ea61e2c01a8fdf15da3d1c1fb870b1e862f5c1a5899a882b11240828f3b046e03d401381b7132604e42ac84470caa1194781814f0bee11742318f3f1e963d3c7a98aed006a3f7c14183f71e8e3d0c3858bd7045e266a1fbc90f10310a0e0828f3b00b208dc07a802707ee0b4416982cf1e863d247a281b700e20a0c8ee8fdf1e9e117421f84410ab219544c9915b13290fde0828f3b046e03d4013801f1aea35cc06387f51f3203240768f4f1e063cfc0a781ab02722c5c879806f00061f0c79e806102160434224845121e23d4a1acc01f018e041479d80271aea35cc0dc81ab03623d4479f8f3d0906042c1208567088d0c1626e8f551e9a19cc1ad86f4859b03b479f814f227d0a0e8e291fb027e22a44ca421b89ee13c47a8859d1e9905065a58f5282670cf410f4105846e03d40138d751ae6041408381091e7a01bc099828302823d5416a82e105b60b7c7a38f491e8a3d0c7f0837700b6086c2438f510a2a3d3440784e32321086e0a083051ea9050609981411e8e0b3c1688f451e86086c40982cd0caa33c2166c13302823d1c1688f4300b60a0c0828f3d00de08dc10d8415184e3f7c7a782d31e920b3c7a28377020e0e640628027088e1104881845f1ea23d4c3c686571855086e0828f3d026605047a382d31e920b3c7a2837705a23d0c0f28283018a08dc07a802719ce467c136816b0d4a1a9c2cd92e51e9905060a08f4302660314013822d0ade111a0a0cfe1050604cc06281051e7a01bc01381411ea2139c1668f0306b2195432b821b08810d667f08ac5049a3d02166c283020a3cf40378237026603141668449126d0b369848bd71da2195401a8f5314623d2a0a0cc4300b63f841418133020a3cf40378109020e08dc01380190dc21ed48b981411e920b3478180451e7e1a5c37f87051ea611cc7a742cd8506041479e806f046e04cc06280270af2111c21f8655058f112498441419fc2031405e82d904fe3d147a9887b02810a0e09980c5017a041479e8109020e009c00f80b5036a06a40d98f511e7e) (q (ReplayFast.packedGroup 6 0x847f080131e0609147a986ff060a3d0457c82d10d4a1a9c41a8f4d230632cc5a58f4a860b08841228f53021a08b4217410d83ce00840098f0304420ae406280c100463d340868b4b060a3d2a110c2211e9e13ac54d80c6876b0b0430991e507ae0bdc36a8523094e1222110c02105ca09147a98a9b018e0f340098f031ea600847f080230ce613dc278843d1eaa3d447a6822f0452051c11083be85a30aec7c1422183723cea010c0211e8d05de2b78f3a8043008412a8f5282773eac79f402188e6008454d865702ee3d52046c0331f7100861108f551536004c78180211e860b2c1da92f7018e3d1409d82d300e233c47a4881723f6456436f82d1011a3cec0db833d18860fda168c0131e06113c7a589191886215c7a8402188da08847aa8a9b25c2136c1688a9b00461fd421c843d08663d3c240802d21da08c4010448180263c0c1688a9b0fea3d3c22886fd1fbe3e1c3e287c70df61e9434985110eca17fc2cb446d88da11ce11e8f4288db08847aa8013076a4bdc7a2813b19e2468c3de80131e063f640098f0300c600d47a583f908ae11021dac2cb1536004c78180c5076a1fd427b84f11e9e3d447a686fd08a237e42ec81b50376079479e8f491e8a0e346d281e11e810ed6009813a84432a6c0bb4067805601161fc84011e963d342258c60807f0b048ee40138a4a09340098f55153600fc7a780eb09d6031c7a0806704b23d4c37f82b91fc2011479f865703c2099c46291fb050e20d47a2869705b23d22009ca9b007e3d3c07584eb018e3f8417280451e7e008c16f82db05c23d0c7a28f4907b20ed47a0885d0442004c214c339082b0cf466f43b5807e3d3c075888481630ed40b9403f80ce008c01f930b1e7500fe0228f3f03560af402d82591ea61c2c7f080b108ca105437087b50d2e3d2413f824d1eaa00fc7a0441589ba137c7a68ec51ea102c60398f4d00de3cf40388f450162011479f81ab057a3f84232847b085e156432a8a35044e0ce45d38f48880f008c98543cd9e8e1c2c7f084f909e23d547a683cd03ce07bc7a08d7b1e890f362788f4d09ee3d4427c8f551fc2008c11a83cd077e090c78143bf88a20efa1e6c1b903763f0a1dfc05700e60b0426d88c117ae361c01683f921d90d7648c835d0ace35047a58c7908c600d47a68f53047a3d1c385889c86bb1124228835d1ea50ed61ba83be86bb199c6a04257876a3f1419c8f471fc2008c1a58f4907b20f341ae835106a60d1c79d8f9104ae2c9a1e6cf491e8a01dc79e8c6506ee240a1aec3b51f8a0ce47f0802306ea0c641df885f0172460c8c78f9106ba3cea1dac14f1f1d0ece27e82bd1fc219546fc85751e990d667a986631ea905a6311850e820b3d4c082824f017a13bc237876b02c7198c5188e270dea1a8c20286c70a1d04fe0498f50820b3d4c7008f5302c63d1c12c824f1e063d0401982bd02d23cfc7f084ef004611bc29485ff0c123d4408281af027e3cec6fe881511ca3d24038806f02fa3d1411fcdaf1e7904fe277846f0a52149c02d80231aea35cc0a18145047e0d242b28f450cba0b6c09f416981de13bc0b4430580a60b1e1fc802a847f01c40118e6b02863d4419c8105035e481a11bc3f91ec104fe37a813f018d058e7a986631ea613bc0788b1308de149c29480e9027f3c6c303858d0d4502360118145028615642bc83391ea21e344d185ed011a0dd42cd810e82773c0c0698f3f1fc23d1c7ef8f4f02760bfc8f2413b9fbe3d3c54d8fe10fea3d1a087d1391e7904365c68f450f8a1ed43de87f100ae2a6c06392e105be0b747a38f551e923f8437f84e5174a1b8c1da8ab0820b117c82240e981e203a2053cc5d1e85024e26d860902c5016616f82e11e8637f47a44023820a3cec02c82371aea35cc049813f0caa008c0538f430ce6199c7aa8f53021a3cf403781b1021e1b843da871d02763d2411e8f470dfe1b8c1d986e88277041479d8059004635cc6ba813f014e3d0c0868f3d036208dc037810f0dc21c74613919f0cce3d4c3398f55045a19d4336865501260ce407a80270032007c012899f07aa0dd418f89cb0482151c0b586e504361a9488085fd0c05043e09f80a71e8608b400f846c821b042c0868240814f08fc781813f0caa024c19c81051e76009c19e810f1e92029c0dc81ab036204d47a88f3f1e7a13dc1f38d3d1e8a33c48d187bd00ca1124467410f804e007c00c81051e76024c19e8f49046e04fc32a8023047e3c0c182833902763d1c1f283cd063e1fd47a78fdf1b7e3d1469e8f3d021e01bc2a1881f261207842248f411f0210fa09dc1051e76024c19e8f49047e3c0c011813f0caa08dc07a80271fc20d6427c82c707ce3cfc0a78b0b21e604ec2ac843f0892243c98442c7827e0d64334866f09f208dc7f080230caa08fc7818dbf1e8a041479d8093067a3d241828339004e006400f80251aea35cc1e68d3d13963cf421f806f058d0d6611b8fe1004604fc32a8dbf1e8a041479d8093067a3d2418283391eaa09fc7a9840707120d6403783d71b85101e09f86650cbe3d540498339004e006400f80251aea35cc3828f4f095a272c1ea43599fc20e2417b800d19de20d2182c2d305b23d1c7a28fe11b7d08fe04981051e760d64033813f0046041479d80451e7e06ac182823f1e9e3f7c32a8d751ae6094c12682591e8e) (ReplayFast.packedGroup 6 0x1f04031405980263c0c0378f3d00e63d340058003080e3cec0db80210192008c0a783d91612493c0be87bd0f8605cc709885b235e1b141ba8f51101607342ea83c0807b101c79d8f49036e008406480131e06008c19c803d1e860164038807300163d147a681ef00c23d2c5fd8f410162360c79f814f07fd02c6010800b00060ce42038f3b017e019c3de91af0bd2264a033c0131e06008406480bf00ce018a030c0590016000c19c84071e7606dc01080c900263c0c0588f4701e203b47a78f3f089a053c5938060816301640378f3d00e63d340388f4500160ce42038f3b036e00840098f03004604146c18f3f029e0f6409c92790fd205f405c80b0820b0b9401080c9017e004c7818d751ae613f422680f3068e0d4c08287c50f8e1ed43d282451ea61c2c7c282f70a1a0bcc2ff83d7094e0a140ed87e3015e2d4c35d89410e79041600980931e05016619c84071e7606dc01080c900263c0c02b87f323ba1ef440291c5020a01640498f4a820b101c79d81b7004203240098f0300ae008c7a78d8301e23cfc7a3865107b2134c79e8f97154501662038f3b036e004c7818021019202fc05d80231aea35cc1a3835300b23d040198bd700cf11441ad405983ce0ff201ec4071e763d240db80210192004c7818c5d0672101c79d8f49036e008406480bf00263c0c0a78f3f1b0600f402a85f71e95015601a8093089a2f5c3de800d2346087a01ec0131e0600842038f3b04323d240db80c9017a02ec0118d751ae615643b087a9044e0d7c79e86550e760c640b991390b86159c3f389310802112422b831b005a01541058bd719ee23ba010c023020a008427b8f5103723cec08681448043041401e8f4f00ce3d0c01080131e06101c79d81b7036206e40d58f491e7a3d4479f8d5d00ee23b47a28f550e0a016406089290bc901660098f030042019c7a18105080e3cec0db8f4900b206c479e807703723d444768f5504be3d4c01e8f4f0e0a35747a282bd1fc2043c3e287b51f06093c7a0410f821a00f47a780131e0600847f0809300ca3d2c2249254821b04142b78f3b03723f1a082c03d1e9e016401080671e860af40098f031fc2008c0868f45020a3d2c01a844d01262f5c3de8073001a468c7a6821f09e20ce46ae84151e9104160868f4500f200f47a780590042019c7a182bd00263c0c7f0805707f204148ee80731e9a13c46ae80c71e920b6c7aa810f0caa20bc487844908f5043e0398f4d09e2019c7a18a31145a195c7a94105821a3d1403c803d1e9e0084082810f08823574063843f1e920b6c417410f820a47ec01e8f4f00b200840338f431fc213e42788f551e9a1c14039810f0886195409a83891e91043e0098f0300ae00847f0805900ce3d0c15e84f11e9a01cc613919f09ee3d446db8831007a3d3c27c8f550e0a0bdc1eb80c5021a3d142ac810f1e920f4c650833906ea0e3410f8f3d001e086c0b5410f8042019c7a182bd1fc2004c781805700b213c47a680730fba1eac27b8f511b6e20c401e8f4f09f23d5438282f707ae1e3434b85eb1e7e17fc4ed410d807a3d3c02c802100ce3d0c15e80131e063f8402b807103ca36fc6e591dd0caa209438e918301263d2c1fc8105085e277c2208f4d1eaa0314353870509fe09b437383d7076222b47a4410580263c0c01e8f4f2306024c22b8f4a812700d42268f86807b016401080671e860af40098f031fc2015c275803d020a2a6c06382db1e8a01c404991dd1b7e460c32a8b4b218a3d2a049c03d09d62a6c06382e11e9206ec0d98f511efa3cf201ec4eb00263c0c01080671e863f8422e803d021a35747a2810f0caa43147a58035012621c48c191fb00be0304329409388ba13ac087865508820fd40498f4d1eaa00f40868d5d1e8a1a9c02c8edf091105060d58f3e821f024c7a68f5509d6117401e810d1aba3d1435380671e86079402c8021057a008c678881319ce4aac13683750a4e129c245859b02c2043a01ec0931e9a01cc27580590042019c7a182bd1fc200f46df8135028100f601080671e860af47f080931e9a01cc0098f0300ae01643ee803d1eaa2e9441884eb08ba195486284410f9a3d2c1fa80350ade454479d814f076a3cfa09ac0590042019c7a182bd1fc2008c2148818821b3d240dd81ad1ea2178c79f40939fd6195422e806700423d540498f4900b23d0c15e8fe108f61564113817681271004275805900263c0c01080671e863f846ae825f1e8a3d4c22f84ad085e19547e5856f1d8a3cec0dc8f5080b3101c79d84db0042004c7818c431eaa024c7a884df09c63d3c7a6845d238e016480140939232159c7a5810d01263d3a086c0131e0602d401080671e8613742268f4d076631e2060c339004604d466f4067848a019c11082df1eaa00841828f4f05ba3d2416b8f4505723f840098f031ea61144134822d1e8210bc086406784420b7c7aa8021060a3d3c38284e105ae3d1403882dd1e920ae40608fe100263c0c011844904d23d040f384631ea6019c7a8835d0caa10d411981471e7606dc7e7406780263c0c02b802303763dcc3f9802d10fe019a182c22100420c1415c82df1eaa0b5c7a282dd1e92004c7818fe1089209a4168c2391e8109a6038805700660a1c0f180630f7a1f148da87b504d22ce416882ef075e1b643f9430584420b5c7a282df1eaa)))) (q (q (ReplayFast.packedGroup 6 0x13d42dd4005897e0282001c0031e8608f4002400380060b247a482cb1eaa0af47a38faf0006101c79d80131e06002c79f814f004203240068f41249e1ef48d191af05923d2405980bf1aea35cc19c834f068a04f411185590caa3aca006c003057a09247a3400b804203b4002cf4700060afc7a482bb1e8a0b047aa82bd1e860d2c85440038042000c0028d8315da137c7e340058006004c005802101e600347a68f3f080e3cec781800f1e8600143de91af2346117423d842f0ab219547cd880a801b138c09f40059e7e003c7a184071e76004c781814f00160084079800d0192017c02c845d000a3d2c8628e2b0caa156458590f31015003e0068003001e3d040f385d30639003e2038f3b00263c0c0a7800b1e8e003401080c9017a493c3de87c5236a1ed40078f451c8201147a4400f8f8a1ed40058f47001a008406490a32152199c7aa8f530dfe1b8c34b83d71aca3d22005c00d000602d42038f3b0042032405e80131e0603c407683dd1e9e3cfc7aa800b029e3d0c7d78c5d1e91003600180b5080e3cec01080c900263c0c19c800d1e860b340018339001a3d0c00784df1ea213f4010801301e6159c576400f880e3cec01080131e063d3c6c180f11e7e20247a3400d867202d42038f3b004203240098f0304723d040058f4f1b0603c479f814f249e0ffc8c782570f7a35543da91af027a15643278f53001a3d54339845d1b550036010800b1e9e03c47a38d831e7e1bfc27386971ea23e747a4400b80263c0c26f84e11ea23d54339835c800700347a1800f080e3cec01080131e06000c0a78f3f069635e2001c4071e76002c0a0800b001e00347a1800306ae00846c184071e7606e47a881b11e7a004c7818d751ae60d7424182408007008400580b10f7a46d42038f3b03623cf4007800d1e86000c01e8f47019202f40098f03004601547a2804505a101566d781cf1a7901160f1886a8017003c0068f430006008406480131e06015c8a8802d006a00cc0338f4a8007101c79d8021019202f40098f03004635d46b9807100e601bc056800300163d147a68f3d00be07bc1c68daf0f7a34e449d9139235e1b2c2d581391de60f8c46c400d801e101c79d8021019202f40098f03004601147a081e100ca1ef43e191b523461b1410f8339001a01547a3886b1e8a01841eb83e71e7e06ac551881502fa01bc11f406180263c0c0228f4103c2008406480bd001e01943de91a3043e0ce400691b500aa3d1c4358f4504ce101c79d80611a7a08740d88f3c801b101c79d80451e82078403287bd2346087c00780210192004c7818057029e030479f87f307ce0032032c0451e8207840098f030066003c2038f3b0042032405f8d751ae6017c031814f08923cfc6c180ed012611447a38f4b1ea6029c2fb83f9146215642b1865521e227d41e78a34808b101c79d802100263c0c0118065029e3cfc6c180b90f7a024c7a5804522e6041403880731e8a3b947a6410580263c0c01084071e76053c79f8d8301263d2c06489a112323d42022c021080e3cec0098f0300ca053c79f8d8301721ef40498f4b00a6041443f80ed1e8e003c0648267043e1954060824f1ea609fc385804508ae277c7aa410580263c0c0498f4b004202ec01181df058d02e600780131e06101c79d8065029e3cfc1f380210192015c0118d751ae6468c00687f3018206c410f86531e7a077c7a28daf1a720a440ca82a10f090036038806f001a3d1479e8e11043d019600784071e76008406480551e8e02e41eb80650f861f141f386c50f6a3cfc17b81ab0389019601080c900263c0c02f80b10006019205cc0551e8e003c030806501621ef43e391a30f4a00842038f3b03563cfc6c181b91ea206c479e800f017e02ec0098f03004635d46b98483014e02e47a582830e161c141ac82f08173014c1fc802b03be07b4133857711a5029e01084071e7606ac79f8d8303723d440098f03089a029a058c021080e3cec0d58f3f1b0606e47a880c900263c0c58680a792323d2a032c0551e8e101c79d8021019202fc0098f0300ae1fcc8ee9151112a1ef48fd80070ab201941338449038501862038f3b004203240098f0300e201bc0568f451e7a384489f4055801e101c79d80210192004c78180ed1e7e06ac89f833907ca00f4038806f1efd00f62038f3b004203b479f81ab019202fc0098f0300ae454400280351aa217a47a5400f880e3cec01080c900263c0c7a481b7001e3d1c0768f3f029e029c128800f804203240098f0300ae101c79d8f49036e01548ee91fb238a1fcc3de803d017e01647a580611e860cf440c81330caa003c4c985591165018601e84071e763d240db80131e06015c01080c900aa1fcc3de80591e960184016803300cf3d040f380210176008c1634061807a101c79d8f49036e004c78180570042032402a87f30f7a01647a5802322a23eac79f80671b0501660098f03006a016202ac03d1e92101c79d802300e201cc001800d1e8a3d3402a8f4103d22fec7a580590f7a468c09982391e85016601080c900263c0c011809300be360c09d405580e63d3400582e5007a101c79d8f49036e008406480131e0607dc02c8f3f1b0601847a1833d1c66015440b825b1e9643cc23589930ab211ea030c0211e9200f402c8f3f1b06004c7818003019209147a9870b08a2) (ReplayFast.packedGroup 6 0x3a22379c08502be331a375c1f105011ba63a18b408dcf057c74946e5821e291a371c0bf03ad1b7e17a84a08417082c63384a9095e3c2229cc5390a11165e89c8d0a8a7314e42cb4671875219c236cc98717f2031c0728b20854f2c8c153825a8d830c1c41041d583aa031a10fc305043e048a35dc34d02911ade6148e7c8d5f214c5ad81a08d1f1b44513467f83f204746f6912e8ceb01f426846718da2026415a466d8146247c02485088cd7028c48f804b02d119960fc88c6854731dc1518c8487431e041d042719226304c138854687ff03541ff465f804a09c489c465391420512105c20b1e0d1946186832a8c9f053c0a58d368c73021414a46358b7e307a315d1a30f7a2d7a313c8b11289181e1d480990da20ada301c60b1435073e0e787de84f31cec2a38279072d0e3e39e838f19ed1806188830f168517ee3a087710c4e272a2fcc79118b117b604280028bd717ac3c988f5148517ae47a8a4a8bd32b8456785dd159910563a584148bcf429428445e59a3e1e4c68d45e38f221e6465445d98ede1cf42a3c5470a8a00aa0f7c8f903de3d9425790368bab1e5c67145af89c21c1428844898c46122414845ad8aaa04b22d5c457085d16a685185d68afb0e741398860858f0534163457b89ea2d1a2bcc06f232515de06a8a39169515d63a188a68acb18b424d84a08ac30434528811d14c5150e570879315b914f6670879319c914968478fad0512424a28ecd291a6219ec68f451596622cec33d8b2a8a0318a457144ff8062034c0a8805e859b01c415d91dc85970b3416544ed8e5e1ce433b44e9821e253226cc67f0c3218e2269ca73023d12c641391cb23e912b64578c06891b13d424e448b939a2964565811516dd007e00f812889131bbc59a448780a6191c43c448388be389a240c7d5226911e623c912e88db0e8c2368d9488e711cc5578117022a2db2239ca8314a604745324105820a2a72236c58707462562233cfd515ee3ff221cc159247110a6121835e882b1d343a38bcc880f1fbc3ab8bf482670b2409944038e8631ba0bcc4e102f10ebe01283ae87fb0e944db41238c66048a1fbc4511f1504fe391813e858703c4161431d8da20c721fac67308cd0f8e07889c087bb16f479343d38eda31fa1e8c02f1bb90f3e27a8b7e879b171c4c743bf8b7e30021dac6c713710ece3b684f90ede44048d380108763138431a43af803223fa1d3c77712dd0e263a884b086f70fe429e436388f638ac26a435d890a16ec27c86ae86b70e6c72d435989e210bc23d8563048243c44f54357809e44ca1a9c2db0d722f1209fc72b0e721cc409f434f88c6389a1a3c31112350cb60888ec0863b106c35089dc86371a84107431994ee0ada18acb930f262e5a182c6d114550bc62098a3b1c12223216bc6cf07460c045ab42d199f6057c56f42cd859a349436e8d2a859b1b5c36d8d22859734a469886d51a5d0b1e036805701963072161c4ef0a510a8653c8499018d0a462dd848505b61be2141c55503cd09fe0288f5683bf077c5428f5e84d30d8c096425f817e02f437c86f70eda179a0eec0ed03b9095e0288555221604ba128c30f065908ce6068600844f0b7411a421f8d92269a0b4c6c702d108761dd8b00843707e4458883f0e3218ea0fac2270e861de43a2821b05c2087410f81f5074a069c07f807709f608cc12882570bf229d426b42578e821d0c3bc87451dde16140f384d884a301dc2fd875b1dde16c47054233844e1de410d821d03ea0e940d382e1043e13ec12882330bf2257c1b28ba684a30b8411fc75b02e24582119c7430ef21d1407f82e109f617bc89c838d12be27fc24e422784360b8410e821f03ea0e940d3921709f6089c1ea8171071617f4479875d1176383a118ced918ea103c649422784360b8410e821f03ea0e940d39217078a16bc479875f11760d1439e42238eca2852110c5fd02e20f520fac8f3043621cc27d82e1043a087c1e881710bfa1d843b8831903ea1de445d873d043a0b8410f83d102e213ec2b085fc83eb0b8410e821f07a205c490d887309f617f41cf81a7071a05b43b8831900ee395c31487ff0b76088477784d900a2254c11881c503e908864a0849d062a27fa10fc1a31a162ae210ec5c30b92486a10dc2e109f623b46ae807712d6342c0c185c32435083e20d8e5284173cc42558f2e83df23e481741e780a227fc21541df80fa2a14800828d2025076e201843e8257006c012812a839b02f40eb41c5866a35c20e1c0e10141065626c85c125ca13420bbc3ad077630f20bac4e9093905ce0d18049034105ae027804b0349058602b82bd22a1054e07f8174828304540a9851d03b104fe2018442827b16ec15a84f5139d00360068d11027a1a2c3428d0e827b344468d86331a22083a09dc02904f60a0416d86f28273300c2ab41358d9609cc1ce82b4821f009c00e8128821b043408b811b15590436563811516d5041656e8115173103ce28d90d481830c6431540b98e822982059c6290c461a8a058c6d10a4d02b623e8bd11ccd029e1618dbe81370e9c5f3406784c20dea032c49513790186072809a80b30e7c3b8874315a101563688888808b1b3c1068bfc807f137c0dd87f2807b012c4ce402389822452010c0d9007d004e1d283f2801f12fc626801d148d003664087d719163232005c6f10df2)) (q (ReplayFast.packedGroup 6 0x4744a189e90ecd208e491839d86de1e642a587650f22258456f8bf30ece238c41f824b16f904f61ce8273027904d6411804d026900e60f0803892632b945548aef0496296a494c46f11911ade3c886b6924719e4724809a922b16f42da46b78f32334435b85e29227023c4f6487b8b82091a0b5c16b1ce90a9602582a48d331a6443d490f8f3e33fa481cb1d010a325a408c495102123fe33c83b5013505d628d8174851f1bfc14748fd817a14a2340d12b120102ee05d806885471a0415148b7916e329a21bc4371a2d23e658d8c95010a2b2247aca11145d23be2c5800c91cb2a647e68f21029a3fd246fc58b1b2d15d6364857482a7054c66448a18c52356405786768fe33394550813717e9119e23388a11e2510de612826116550a4621b829086df0dac1b7449b82e2170c2a2849b0b7108c611887f091b323644e889d289273e7c84b84af212904ee316813b09250dbe1b78d9491b333444d58ccc84ef09dc24948cf999e1b5c66946818d02233c65e48d39986333a467c40d0822327a340c40f0822325228ec6810a39231e28d86c921a9231633d8a9c91131e843cb8c8e8d0b1a1444448c1826e3382176c76d05d91e363b7878c8d0b1a343458a8e8aeb1db42ba46818d0a1a043438d1289e313c42504493892626f245dc6b3072d13a636a84e8916f104c667458f8b1e2852459c58314291fc63f88cba915f2cac3448b3a915b1e7c61043db8ee21bdc1ed8871242522ae54784111501119e2338151029e3efa14dc42f13be0a6a454cf6720320a2481148a7a0ba3ccc0a7903291432bdc78e489d89ee185244dc47b1b560a6a44ac85717e1223664b8cab0bba3262444ca9d0d122a42442d22d167d1b7e2e290f88187149c27791c701861b7a43fc00b0bad21ee23d8663053510ae16d827a80a301442154879a286149a439c2b110e227aa14bc2971d0921c617083d490d700c4017800290d321a422684511f4521a67d6844f1f411a9e85090910d4e427a430c7931955217e6708cf90bba34c242ec0bf00d119860f086611ded216e366857490af1e4c5fa48518fea1852414c76f105120be310869b1e5120a63678741141d20963b78a0e8f3b14ec4918b708807188420147758f3a29c22b0c1250242300a02ac61712a60152086c561021a2a023a5c5851b2d07360e68ba284e323f4138421f8b9e087a0e7c3a3039d16be06e85ae880f1d2c203415b8e6e056a1d7c44910490e863bb83a0874f009c1d742b58eea0e9a0e0c7770ee60adc0e082b486b310041ac4661857a214209ec13d0bad10263b889ca83f700bc0fd416181aa05820b1c4f902c5036606c866082b710240ad482588a23c02411c6cb1051207e34d880490371a6c740442d80a210b240cc3bb068d203e0e985c9151203fc68547ff861a246a152c2a51a09026e6c9836b12d2088c04d858b0ffd2026671853319f51ffe3cc809b0446161439587e98f222fcc6688ce31da62a7a3a3cbdf19762a3c7698cda8d0b1d1c33e8d1c8c7b1d2c3a68bc889d31b5c68944b7861a2ea218bc11515e90c46298893c85a31c5c31e4207823a2ca204dcd970d0a1a343a3809b1b2d04e60ac818c8137026c02287fe824f1b442ba409b9b261fa411185c50e862a6c40482d10736255c369831103a604e418b8127013629a40d0816d040d04e639587e90d1a088c40482d10622202c2bf8139062a2d8c5318b9b16e60cac2fa8b7a82731fa411182d110121d0c2e289570da615fc18881d307361cac346854b0eca0c343c88313153e32a4671832b026e33ec23e8533027229a40d081a709462c3c5918ff91b363eea09cc139107a224c2ae432b946e0ee209cc111024a0cac0fb8138862320243f4822306d61a34395876510161e444b0831315be2a7c6548b3d049602144218cc70f9e056427484b719f50b461b5868d0f222e6c33c87e90d1a088c40482d10d162f6c407857f0f22074c1d285c5186a2a7c67183110756004c73183071d0237542aa8a88902f038c1ea86f6901f1a34395880b8f222fca168c36b0fd21a3411188090e561d943c8896117e62b7c59e8ca9010a2a7c663815909d20b4461a48098cf21fa43ff88058c421f8a3ffc68d0d162f6a3fdc79b0f223422033c31515ca2d3c0338b9a896f11f425b44e98b8a14ec5b885b90be213a23f4c7d71b260dac3f447f3825a000a3f4cd970fe607dc3f486210eca19e434689610f221fec7518a9e8ff7102c2068f2919511fce6cb87e90d1a19e4740840b0e561d944b0879117e60c34594811b153d1fc62068c9c8fd31e443f48c870d1a34723f4c6870d16323a09cca9b0cf215540908138818303041af47e78096013c0d3434b8696096a3f1c41d1e511f7e3b2858b14291f7623b8bb28faf1d9450c47c18b92444a3d8c6cf21f11eae108820300550fbe1f786148f53108c601478d8b7a1e123c5c019013d1d860b9809f1a151d7e74b80108ebb1d0c85288b68eaf014c737475189d6076a3a3c7911a4d1cae1b28d928dcf1b9c08f44978f322f6a1eec5f10b660f7446484970932291a301c6030c991c761a3884b10a648e2357ccaf03110c461888137123637a442581110d5d1c661d480990b9e068a37bc1d300251bb66cb89b0875b1bb437780c682ef0eb45d783ad02ee2fda256c6ed09e22cd21d6c4ad075a22bc5df44e989d2) (q (ReplayFast.packedGroup 6 0x28941dc81a28437085c0f488b48303364c089c36f00b3088c02c868b1b2e16142c5874a80b30e7402c82790e86044c04c86d10446074c15a86de82270e7408981d30445044e13c8743073a01642e783a50c66088c2c581810816105c2bf827f082a2a240d08767099a056447187c10c4e044a0c0c279073a1d0c02c821f074a0c5413c82230afe105413c839d0e86016410f8111074a15d43b388e3116220fc10d81810f322bfc3c88a86812302440344097824a025a18ac5cf034214fc70b421b862a086c2698afc877303fc53a432d93fe29d4514409181d6024217ac729137509e63b2827914290b6607e8eaa84f30e7402c85cf04f2026436881d3074a29dc4f9427992d209e4471821b228109e63c887670e9a18f4579425f823e0cb408c40598eca016450a40c382e2170c609817304f101662b2805906021adc061825f073a0c0437b83c705b2060c0e986090c4a13dc28342d98b9205c40e7871084bf0e7435b8d97119215fc27e84150ece239c3e58453081e178a061c829073a172437b83ab056219fc3c883d505b215fc20a85fd0ece14ec47188b110a618b40fb82ad0186122420085b8818705640cb86350816251418a8119186102ce6768e23034101662b2863301661b4c1ce8183074a1adc374805901be030c74d80110562451440440c3919219fc3af40b38aca0e74059830703060bfc06387f509ee2322059c4990eda0e740c183a50d6e1ba405980bf04be24ec061425f8c0605c424d83b9024a0c7c45d40c38afe10543b388e3107e02fc1ce876d0e86126437b83c707560e940c181d30b921d94464864d0db2039407581110242154c0928d0b05ea05641c5838d0e7a1d8c06184770942197412f87990f22096c5f98b9b03ee1942061c4150ece238442488e3103a1e4420f821b15e62c7c3ff8a5e816712641ce86f70d6e0f1c0c187650a0e1d6c0b6838d0166232427d84f30f2212843148be909b102ce27791c70186128400d81250e6e18a405982270eae31ca24cc4990acb162c35b4499873a060c3b28565060e0bfc35f80c70c5e12642ca47118a7624da35fc183054218be3c5875a8acb0e740c186f7056219fc1ea86b7017a0b64170875b101216c435f856502de1284092862f005519fe1588879119118b6458883f03022fbc5ee8314873b364c1b787650c5a0e74343868b013619fc6cb8a1507460a14364876d07ae129c2ff85c71052146c3c2812d021a37241808dbd01ba0be45dd85128cff19fc1ce86870ff519fe1ce868b11be0e74343879115be1c445cd8b3d19f619fc668471181361a1c3168c2d0fd22e6a31ec1f90e2118b61b785e30eca2854316879d0c7a1a1c2ac81f70eca1e445f98bdd108a1f64581874714311e7631e8687114918f631e8d928c7f013c45f81288c7b1e444b4863d044512de18784b68c7b1e742ac81f70eca18fa316c7910c5a1a1c56f462d8c7a18b2405ca7317b918f62ac81f70c7a0c343a68a73064d18f63cc8ab48c5b1e64556454f8826153a2accd9304460d942ac44d989b239f22acc36f0ab218b431e87478d16237a316c62d00ce202c40b87990e8d202e2ac862d0e971a1c3f48687170918b6316863d80ce125a316c5590d161d2a2acc0670ab215fc1b7880b0f3218f4539862c901715643cec79906de202c41488a50a961d9c47188b1107e22e44a289310b161e72498ca7b1782092c56048b9952e2b641258bea914b0dbc5c2480b8a962e1473e883f043624c23cec40f1b2d1e0e1b789688c5b2a3c5698b8704962f7a2dfc0eb0a4d1566033836f0d6e202a27acf3703aa0fca244c5bf0f39101e363848884ef18b413b43a18ab2101a0adc4f502b50aae3c183a0854f0aac15346c386de22921c7d243071d036e06d86c28913031424444d99162136410d88b889b32d9c5c884d916c122e659988b9162124ee2bf85fc9173136458c480b8f22202c65f48178f322e1a31fca19064a104c31f88b90fca205a49bc1830b920f74063491f974e3a4235bc7990a961ada414c743105121c63658273165e0eb443f48298eda1b2c36f481789160cba407c91f1c8a070c75d80a10c6a1892405cad5126e2e2a404c75b0a0e1e2a24cc5f109320efa033c0671b25158639b85611c3903068b280c08f1744e43c585968ec313ac464475b83a617241d287608c4b171430a857f0eb510ee21d802a8b2f074c2e4880f0b2d0cae1d2882480cf0d940338799101508ae0b68e8c80cf1d9450a88230b921d0403386cf04560cac6c9862521f2255c00888710b4f0c04173432b80ce169c411422b9052019e3cc8067104608ac4a08d9303a60e94491874d0ece238c1b7832b0f22207441f85c91a5a33ec65481d9022215fc0d088091b1d0cae5bd8b6317360c5453185f50afe2dca033c22b1282248c3a6876711c61e644118d9303a6214c41f836f00ce0cac66086bf8a76387440b8a888657330450d40678656019a115c8231282364c0e989230e9a1d9c471881d0456172435f87991b260e943b287d70f220c4c2f1893b19f51afe491836f0e9a1d9c4a088231b260e940e9893d0b92238c3cc885300ce214c41f81d9022206840ac86bf24722f3c69682611679205e6ea80bd102d250636388230e821db43e08d929053208c1d48828927b371c0e985c9074a0e9c0b88eaa927739c4196912e926f) (ReplayFast.packedGroup 6 0x1b341954117822e1ff4420888b030e04744f2418794ce24044bc411780de01b45f2818d022e299a083c7491481037e06f83710ae1037e06f8a1d140628841b3836f1322284c08389fb0b06130c488811b1815041e03785dd0eb2244206fc107030e24440c3839d06de1cfc06f874b06561e5449f40df8736029460280df0b82393c0df879513ed06fe037806d023a2f943fe888b0aa2326c0df8589121506fe1858904830f0e741b783670e7e01bc0368601014a301419585c10e9a1d1c2c484b3037e045c0c387fd1082222c622854d0e360ca44b8840d12e512ce039806d124224ac496811b0a0610342a88e7909651d1e3a3893f124224cc50689248e8f01bc03681bf022e061c3fe888b193625e43a3898c8e9b01bc0368a131322331c49c4601873a0dbc1cd86010e9a130a300c39d06de0d9c1cd873f0c021d3605280de8c0301b44ba898b014a1d1c195892e873b0dbc4a4839d12921cfc30080a50656284c037806d10ea21643ea8be50f2624fa300c3650e9a284c51084c31322180443a8583077621544fd89111006246a3a6c79f12911d2e1b780a48e931e4c52445718f2a2922083ca490f2a287200fc1070ae1005e00b801e888723d422145bb849a0dfa193c327124d12362eb848d0b751b8e2bf88b2862f0c5c56145e38c6e178a1d0c7ef07423392367c85700b10d1e74e81470e7909e61a3827910950ab615b891f05590c5e53e8b6519320c5c6074153804a048408081528d0f40d479a814f20bd19f6247836f062a046c006858f0d9d17e6247836f062a046c367800d0bf20034343867d0f36162c68145f98b1617e2367c8d319723312247c48f152a2a3435fc6870df119967fb8f23029a3f42315cd690d7514de186884c839b07340c986e286e70dbc1b9430b881a0c2a1eec30d0cc909962de83dc84c70ea4489400581ca00120a3c107028d06b6019862b0d150156106805500cd020e3c98198810311f40af8af5106e047c0d68843107a21143e988970f5a1f5485585a5179e063438b85350a6e098c132808301021aa427390cc8d3f031424e4671861e07e491e8843107a1f4c3d689770f12271232ec30d1bca076215ac9031599034606882b48c2f1cac18a86170cba1be232fca5d15ce046c58d465d8236123a30bc72b198907360c981cc8c23305453781371755180e3018af08bd30e8c400458f8b16163a1a4c36517e10c162e38304828f0d240a342099936293c20682088a1f17a444280851119101655d90c5080a143a301c60317c117861b789608b97242450045618fc610742e585608b4f11cc3f94173834605cc058c0e50161168e591865c826b083409a45498e821ec2137c39b04de0f1c1ca4217809203fc0cb8128803b00a400e8216862b152418a44c3996a32da22cc459098515ce3a486be8a17367437c4501817a0b546d943818ade35b204ec4eb0162234404e83810b4502c626480b118990de635c837889ab0ea440044cb8c26278218ec4eb0fd5010e07e80430639123e2478ecf1521123e33e88c488db03443e88088865b129c2ac431d86de04ba166c057035e137c166918324a10ad6257850b0f4d09ae08086b6848f17dc28085aa8383374c6e8878480ab0114106831d0382394c02a846d098501563a086cf004608340e08e5300aa15d44ac405587460c0402a41c1863a008c34f8247074615d40e042478d3e36520e0c85b0b3105fe29685b9119501563c284cb056d008e36787330eda1ca439887350ede1ddc022820d0bc21bc436f80550022008c12a82b680ab169c4d4402b8e82026401582b51ef100ae2e783a90e820bb46e3802b0052009c00e861300a900ae1b78dc701320ea436787410056145c308826b129d00ae106802b004a02643a083a90382091a015c0990d9e05fc6e3895d0b9e13542b9848f0c2e10741d4802b21da0cb4338865f034915ce1d486cf0e8220942b94747822a092c0df841e89a71d0426946f99a521e4c69246df8e82143c3b9873c8db725b40c084728db31bc416f90a310fd1afe3aa874f17e916c62d88c408d6f155453a4315862a2e22355c01b1b9d0ffe7ff81511f810e463b2872b02260dca0fac82d03e901d6476807503e901665f8805917bd09ce1da863c81ef03dc1ff42138b92074c37b8d391a15066610986ec827b14cc2ee8aa4826b1b3c311819904e605a409e80650269084e64783710721081613086ab023d02ee00b80ba8057084c102802a843b1e445a883bb169107b610e8af080bf21ac02f410b8e7a07b40858bfa8d170af46f7467f8caa198232ec1a7034603fc63d44d580ea01ec26a463d83d20dbc10b462d8dae2fd2203c8eb080e3682128c11d02be09444e18bac8c4f11ec3e684c3099d180e0fc86028c4b07e44da45758e8215d2301c36f1691178e6418793190d076e0ed8751113915d636690ac88873f4c792814d1ff50dee1bd84428acb13bc37c44a18d8e12822a1cd450a8513ee0128019042d13ce1d5801086330ea418c44f18e82091a26cc861194d134e3b686c70f811286311887e89331ea42b042478b9e091a229c6db1a31107e890818e882f18a41d684f1018d0dee087837a8233057c08c43b9986e1e4c619439d8f2622b21b1c43d0d810c565cc867b171d09fe23d836309ad04362458793021909e641f885304bd087e04c83a90b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x514084419d8ade31e42238ee1004e2afc4aa41458ade31f40de82d5050a0f8c004895b164a05240f680e3033a0da40a88de10eea294a084c28507c615bc0a382d512b605240a280ed06aa042471f8ad71d6507b65928c7d029205147f28dc902b608520ebc45d0ade11ec6b68ead004e2baa0e4c40108ba28220c2c56f08f503360668185035e072427f41bfa046117429141bb84e62f120dac8c100b1069e239872b0db50586162826d10720f02098c4b7064d04061b786550d3a1a6c098903f04aa09141278259204e40448048f1f01ba0af433081e11eda099c8d187bd249e024c81a828312320ffc070810082630954813869d0caa091412782592022402478f86611eda039427588bd020301b482082bd01aa0784019805703ee1dac0b081310dc227d45eb91730caa1124345833906e60f5c32c8f6d0d46069c080903e834f112418e84c90809058626f84e3207e40ec237842f0caa198466c8f6c826306bc0d38ffe820304c478f8449085e40ec7018e0509ba035c2268451206a410c1fc84591462040448c856d0ac6031405f904104aa093c3b5902720120584122901082c301b47e0803100ae380c70282bd02c20ffc0d386e122e61a2c19c837307ae455c6568285203a1a8c0f8829b04f9069e0dd81b5205a3fbc1f381cd03ae3db40be81fa82c301b40b081bb035e40b46b48ffe826311240989035030e40fc22582592085061e55d80eb209104c61fc804710ba1102080c36f0aaa0a0c12b86b7025a191434d86410b9e04045718626814b138c217903a812f32f46758b891d5e2f8200cc019186623241b58927030e193467c857f19c232c40e98d31014a004c0788096814b0eac1e28bf1061a0e243ed891a812f006461988c906d6249c0c3864d0afe074c0c1885f19f2338465885c90026208428b81ef1a1605640f940198032061c05240199192074c1d285c9012e07b40888b210342039400c40978afe23240e9801301e2025c00c83010eb500662c5857f06ea232404b80190a7e069a00cc3750b2e04c489c8025003223241ba859701ca217c67c8d3119c213f40c185c9012e329c31781bf1052179c695840b015907be6708cb103a60e942e481ef0342286c0ac8cf910be07ce3ac834883df23240728ca719c232c40248197013e2e041388bf11a6233e42fa81bf105234aa0dfc8c901ca060c0e985950a3206fc61985071042004a0dfc595119214646708cb103a60e942e48187124e06fc1b081a117e205641dd871c837f2324072818303a6044402481ed013e004c17e8b06834f099429340979a6223240e983a50b920f3428d836b0b2a249c04b8069037e069c685811102b20d9441b83bb17e106fe66c84c9077e1ba442f8460830f333c0c3811b1961061e667832503a60e940c38c3306ca047c23c8bf1107a33e43d681bf087234c20c3cccf030e338419281d3074a07bc67c912f11163abc44f8bf11702217c0ac911e83df05c40df41ed83da0dac49341ed8756061c67081d3074a17241b28bf104f232c20dfc7b90b923aaa0c3c5c90afe333c1b58927030e0eac0df8c3308f220dc52a8cf8837f0dac493836517e215fc66782751d5e33e20c3c57f199e061c619827519f244bc44887e506ca0dac49381d917e1061e46481d3002603c41b589270afe333c23c8cf905fe150449b415395ba2b6c36b8ae082530264544410f851e081200bc1bf049e0cd409680170aaa0ed200bc3350d56013c3108017025a043c2c5824d049e061c3ae82390b8a0dcc2a481290666100c07f88d702a644141f0839710e5054e19a812d0b16093c4028333021e09340c38403009e04a43108153013603fc24486ab002e1d741b9835b1362128c2e290a50a9219b42d6859f0f02237473181ed037a082c18b41ed90d21144227850f2135061e11c811682a706fc19a85ad076a04b42bf858b0b761714027812901fe1aac00b90a5108e0ccc08781f7022220146a4862109120dcc2cf84a30a92092411c87810a56054c0c3828110e6398c0de8613062e07bc24986110fe20eec0f68bf1177a141429241bf866a04b42e2858b0afe0dea0c3c799124e15a4539832e824f049c096809914ed045e3b687290e620dfc1d9809b0cee0b2c23441078eea07ca06fc781099a3a440d380ff0d6d01ce04d876680db01cc380806c814b0dbc49340738f3201b6039806d12962912039c79700da26fc036894a80e312fc626406f9d2e291c2a2891480db037c08385910b1a0dac03683a503a617242d181bf00e601c41e9839d0ee21dbc14e83c908b6281489d406d81be041c1b5818712fa082408b859106d6161c03683a306ce0294185406d80de01b448e88fb05262542104d14d0539029639f80a50f1a082447b8a3312190826037806d0236302c104893511221f845f243678b8e1a3a185c06f00da24b448289d505271a045f2418781be041c2c6836b00de01b44ba8293120d045e1b5858d00de01b408b8975120e061c149c92f06ce331c4c541878b220dac2c682850965045e1b5897d0b0e16441b58117050a16340c384b311ed061e2c3859106d6045c142858d00da01c408d8293030e22443f28ec9061612ce1d281d30b92168c0dfc1bf073b0294436430b86ce24920c3c11b181616442c3873f0412326c0c341bf80e20a7492183c8830f27e44fe893313aa) (ReplayFast.packedGroup 6 0x1c43a1857f101a0d5c16181df01530b6c0a24071850a38bc22e847b0802120c03880a9097612f4794812b02060b6c35c83790c964404085827c8257071419a82ea82070a140ef83e313ae2a9c6f340a9850a38bc22e840100f612742bd852301d2183c0ef8103038901c625c8426807b007c00484e309be139c05580b709b60a142e88071206e40fc200803d1f7a04ac054802f006a3d9c81884c108ae1554213412b88020d3c03d8df7050a31e421785ab0ada158c2c085890256203457183570662401c753812f1ece006c145828d2032408c35c8e20825740c481e807b1bee062c4c486b502b627bc80c809b01fe0d5c8038e530c6e18c421b810b82e204aa054c401069e40f46fb80090caa19bc3348673101a403c0f691a30f7a018c224844f08f640c457183310d6d00f626f84e7207e138c81b8401069e40f46fb8009015602dc26d82850ba200c4054810b1ff600f432a86690ce62b8c807847b03da11247dc403d88020d3c63c842f0b562b8c2c489890d6a056c33e820f0c8600f40ca410ba06e10041a7903d1bee00240a8814718f210bc57185890d6a026c65840a98222137c273903f09c640dc200834f207a017405580b709b60a142e880a902163fec221814718f210bc2d58589196223fc2fc41478caa19cc80784ff12ce07b2085c7390e5e1cec0188401069e40f46fb8009050a051c32a8673201e07b48d187bd00c6113c818810b200e058451b84c11ece0a3414590231fba40620b0c07b0d720eb407680e103bd051e39c8401069e40f463c842f0b5616240a38a371e5219f20a3c161207902a639d84011fda127c35c90190d623fec054816318f102a63398147201e0ce41a280a92055058e200834f207a10bc2d5858902c30ed433e41478d4a195433986ef201e0794678881319ce09b41bb8e4b205501c600484e309be136c038856f030a111421f8bd91dc219bc3348abf068d051635c8ebe80e301c422b856f0892002427184df015602dc26d819d0caa19bc3348673028a3b8484c907f068e00d419c8f9500c5051626d84df09c600240ce84310cd219bc2b78c7d0ba205140a3849e828b01ec26d84df09c600240ce86690cde15bc35286b90dde05140a3c7250ca505162b786bb18fa051c1cc84db09be138c0ce8673016a174456b87430e7e1dec7638e191d3239fc2c985b503ca0ddc0b0861503aa21da038c00909c6137c27384db0ba23bd45ec819d0ade10042318c7d028e051424f82411872052200fc00909c6137c27384db0ba20f5c00f80711dea40fc5ec819d0ade10040c28c7d028e118c0a2849f048218a461c81ee828b1cb439b8e9d06a219da038c01f00e2117400484e309ce061477581098ade33545754071803e002427184e709b60a1481d8e0308ba10bc0389009021205142638cb3048e3db4276828d047a409a0a2d043201240d4740820a82130404217407189ce138c81d845d08f6158c20084db21ee10bc080807100f309248134071a0860a140388f6d00f60ba4144901d00f218f431085fb143d01e602981992069007e27184df0212051400f80ab050a01e4810845d080210bc1a786550ce64094805816306a6404c67891a30f7a06fc80f8035168906fe810845d08f6100425c80531a6a06fa0b1d021085e19cc02e825a80f3136c14282e903ae117403c8f65098e08248028287202e062c16d82150ed6058a10ad005205e155c81c820b889e178a104c4c7205e11741278199207101e622e8df3050a0a341449005202e07a403c818b0856093c104805303e5082681c8199205d07ce1fc8cd721ee10220ebc2e908ba10046b6834f04121ae466c81df03e606640eb84b900a634d4291420988022aec33982e900ba0a140078cb304b60d4c0eb819903e7406c1448f6a83af3d8c1449014827f11741c04071809601c2066c1510199007e0a28109003e1174334856f027d007e1eb91e50012138c00f845d0ade1f3423d81470cde38ec3a8401f8012138c0f983d7003e11740eb866f0ade35b41ec820908f63b0c55f41f388ba15bc6d541ef84121da41b9401f869a0524908888f003d051608484e309be02dc26d85d1028a07bc004819c83df002405580b709b607bc770856f0cde19a432941ef8caa0f5c004856f0ce619bc33186690bee11ec22481ef006a018c3de87c523461bec104833903e60894174907c8413223c1a341f386720894840872b0d2507be76a8652828b0f5c1429023206e0ba4200834f207a051432a8673201e07b48d187bd03de2d2c2fb903083df19a4337867308020d3c81e800900ba158c21a81992062096c6fb828506a6042c4548c3f16e2273a0f6c26719e2078480c8353200d06662278198828b10041a7903d1bee408c00482850b5610bc63c9031089216242b6856316960dcc3e2872b0df61a543198637200e0d4c361804b115104261eb84e309be02ac05b84db050a0f8c084903703de07b42d5842f047a40c42248589201e00d41b9814500c60ce454541ed87c607bc2b18401069e40f46fb82d50012017432a867315ae403c0f9844f206207b48d187bd0492401c927836f219e09ac221414583ca05120f9c249200e2ba40f08abc83df10042fb89e308f631e4818900f0892195401a80630f7a468c0f6c26719e205160f09019200e1ae414b41098012138c26f84db0ba2)) (q (ReplayFast.packedGroup 6 0x1dec3bc80ff032e1adc6be80f31c720f44065863714fe1ef43df8e3b2346313c2d88133010e185471a828501e2281a0b4c77b0efa36b40d0814d18fa376a061c04301da04ec3bd877d029e054406181a118fa369a061c04301da053c069817d04a6009c124823d089204ec3be873f0e861de43a289ff027e377c2c9803315d217fc3de87bf0f8600dc62786c502d203fc0cb86b7025e35dc0798df10036021c31b87a714fe0a145538df71be6379c3048a4702ea030c4e341699bc6034c0be877b0e3e1c9c3be873f0e861d1475581a31bae009407a81a902ca072c1ba83d706e60ce41af88a305a6379c14c827a827f1dec3be87430e8a31f416c402782761dec3be87430ef21d147238d6b02ee05446ff81c118fa009a076c73f19621d143a083911b15009e07e8026808703b4391873f0ef20fc41b9898503ba04fc4e48042827f261409f816908662fe209fc73f030a1be411e85ff07e20dcc19c8253049211240b18613033206540c58d4b0cae04fc8658d6e832b393432b81951cd9062e06b83f70f7a1f1c8d187a50315066673f86571dea065616a92b48317062c26d80b709c2432c6f78e8a83171c1c28841858e7e0fc4395837280872fe4256830910fe21c46508042830330dc61986d7185d04ee0b08365027505de0a782531ad504ee09d843d02c21c9c3be8f150d8103060bb844f018105de3328d5b02a237120b4c7230e3e03142804107829e041a0adc7410e7e1d0c3a281a71b4d04ee09d873f0e82118c351413b85ca1d0439f87430ef21d140ad86f902c204ec0068315060219f428a8177065e210c3e482e3052a01f40b4867b0c4a102c45b80f3142905a609d815b02d105de3a287410e7e04ec18a815b02c20c0428a81f902d31cfc3a08d1b001a1614487413b82c2056c3bd87410efa1cfc3a187790e8a0f941f88ecd1c8e0c041b2813b047a094c3018e871ad632c419e81511bfe070407e8b0f004d058e39f86f105963bfa0b0c73f1b29056e3a08147828e125a0a2c1450dba1b5468e41478e5606020a2c4531a2904fe27c8d6e8277092473441319de235ac0418899089a3b6a060cd3b0c9e350a021c6cb094a1c9c59b8131008608f43938b370e461b2c4e4877b0e3e1df43a1874506be03f475583030181010e25283390e4627243a0871f0e4e1cfc3a1819b17f22bec26d84ad10fe369411e835f164a010c12a8585001a3b346b58e691d0e367c70f80cb110d04c636584a50e4e2cdc39189c90ef61df409881d117f212b443f8299034a08f4060c71f0e4e0d7c06082a118f904c636584a50e4627243bd877d16423bcc14c841710fd020e0418131111230f2098c3710dd9042e5918b051641033e067828d05dd042624d831f0bb1040e44981370ab904065e58ce1163a0f7466e40ef810a107a074c76711c620fc3cc876501d1004e0098f370d8103a6098896881b70a940718dd50ad5020641f811f0222173c42983a50aea2a240e984c109e6097a011c0230a9101b60368080819b01b4634402180da008201fc06d007d02d603680da816301b45eb401580da0052055c06d076102a60368ac4814b01b44d0407b80da27d203cc06d119901c60368814809f044c24b403d8f26003e67d800f0f3233f2007cf0506e23152004c00905160a3474740099ca20a2472a4005807a0014004800e80971df41f9888e8013002400f40279d5604b200fc45d0ade04fc0138f1115d5003e273803d000a138c00481c91dd611740844005807a002427184e709b60a142e880052076380c22e840108f643dc2b1801f001e28dc6dd84bd00961bac0f8838704fa0e0c47e404b9eda407461d828900f2402200fc4e7000a138c81d803d08ba136c052801f1c061174004862906b211ec2b1840121ee01ec1428cd91eda012c8048249204e0a2480e804f017a03bc1c78cf71ffe3fbc19083570cb63f02027c6b31c0611743148359080243dc294852707060e1408088a0809733647b6840121ee380c142828d1876409c35981f101e20b3c18489c71056255a002c03d09c602ac26d8285000a117403890210096013c802828d050e3d9480b84c7031605a410a876b00c3198c351404f850a136c22e8061049e2a6c05484e3050a136c0389021153637cc07780e51ff23d9406682891f76405c027818b03d209ec0f981ba8153117403085291dde149a030c0bd0dde110429382770275012e142845d00e240846f980a9049e40e405a80bd05b60b8416f9017205240341448f65098e012c8178061016200d422785290dee228c19c88c302ed02d6142845d00e24084054824f20722f1480b82891eca131c81783f516961bd480687bd0caa3c62054c45d050a401414682871eca405c263818b05b609f410a8029069d01c66f9800907c603c41f5882b0a4e095412482ed098a2c4c3348214800b00f47f5803d09b6117423d856309960a1400f803d0ba2136c00480710ce619bc32a8401090602d405480051ff902a6018803d003e002405a8285000a376c7f880e901523fca074c0ab050a33c48d187bd00c6113c7fb84c71eb203a41448ff4800b0544018800909fe033417d87bd02fa468c0028d771eba33c40548f5e81d301ec074407180f611740388cd90006040c0748fb682070a14144828d1f6a0d4c7d9407188ba11ec2b186690cde100403d82851c5e) (q (ReplayFast.packedGroup 6 0x1cfc3a1874500c2185c24780491bd636f40a7812d032238c2024c7410e7e1d0c3a2870b1a3631ac28f8e591b620f6409681911c4900961428245001201ec01287410e7e1d0c3a2848f0cfa36c48a58049025e389407e814f1bbd009603087450e821cfc18a874303f2346c385802506a2185c060848e804b009c030873f0e821d1418a81f91a361c2c37e8ebd05be08d401280270e821cfc3a187450cfa3a9c6de407b804e3ae473482871d3d002e1228239004e00740148f0f00e21df43bc800b07ae0d9485182af00f23ae47348e9f00660aec0f181551e161a9441a87f703fa044c0b1400b848a08e4013801d00523c3c03887410efa1cfc3a187790e8a002c851834b06a201ec03080790c2e123c15b80c10e1602ac6358db11cb20f64134819b1c49030601387431b7a37ac134819b029e38c2055c3f70f8e1e943e287b5006611443858c6305f202dc3d18f8480f7009c00e8f0f00ae3ae47348ecd1bfe00cc15f81b701563bfc71e81311dce112426e80b08017091411c8027003a00a478780710efa1de415780791d7239a474f800b089204c42178eff1afe3b9a005c245004e01c43be877904720abc03c800b005101e63a0873f00c21452005c0270e461de475c8e69019a3bfc16f800a805308e403882451ad6018439f8741004e354c00e8d630e16346c51f8745062a03743be87791a8e00a428f81f9056e0abc1fd90a31abe0d2c1a884dd1aae34ec15f81b700f101c603d8071003a030433386731de23bfc06982391cd1034e38282c10e821d0c0668449089a3b6c2128c47094e12c46cf40cd80661cfc3a28705124e0b043a08c6316be07e43e38d1b0f4a1e6c2d740c180e209146b5407b80e2009c3338eb880e308e403d802700e2354c00e8eb108a2195472a83f70f8a1bec066407b804e01c400e87071d6101c600e80710dfe1c2c3398ef480e301c432a801d00f6112406082c1047203340138f0f0f5e1f1c57486731cd9030632a8071003a01ec1178449004e3c3c39f80c1019b1a4c3488745072103063fc883505ee0f5c1b940978472398203dc7410e86020c06184511daa218c3398425188e014c77a84a71b3201ec7304071803a1d043a18d630e1601c404180c31ab6109462388630ce6129c69980531ade351c03dc2c1096101c6117874100e2125c089888e80e300746b1870b0e821cfc68d823908ae00a2030c7230ef21cac04d86d90b51008633d86be803b008454d8679003a009c3a0871f0e7e1d0c3a2872508ba020c00680d704b608bc114822d0196018427586730d0a1664025888f01821824088812d00e2149c28389370c0e228404d80970d120062038c0270e821c8c39f877901ca0ff410985d70012026c457406188ba008433c801d004e096c3a08743084a1cfc006822d15363bbc2cc40299a8e18dc6ad4009804e00246c68d81050e3622010c45d01a6007401387410e7e0084351834b04b6089c0148aba8043018407180cd01ae007432a80f101ae009c12280cb004239547188ebd1ce637ac2738efd00e1008602b80d501f638947368e4d1bbe06bc273802100f6053c43340fb81f6139c2718e8b1dd6198466c8da281f7035407d8e291bb606e405440fb81aa06bc0548e8b1bc60b0403840f1804e3ae47348e471dfe032c16084e700e237fa030c0d3003a009c030834b09de009c12d86730ba600a422040e381a6033400e80d7004e1d0439f80e31df2399475a8e430d46091432a8e831df6468c3de8fd709fe053c6e68ced1bf5038e39f87430c121662066c0d71ad6350c70d86091ace09140d787410e7e35ac3518655003a351c0138d531a9619840668d3309c633646af40d78e7e1d0c6b040d388ba1cfc3a185990c26009c3be83f302c1032e39f87430ade165200fc8cf19950076069845d049e038c06b8d6b049e009c75c80d500ae13ac04187410e461c7c3a187790e8a08e474382bd003e3bfc33b842f156e2aec6a084851dce15bc00e8ef909ca37fc14288d9037201e420880ca803f020c3a087210e7e1d0c00f8dff0b32184c723814f19621e6445540d789d61c8406b801f01061dec3a0877d0e421cfc3a187450d0a166430980c1038a04ac096812701fe098c29340e3849e020c3a087210e7e1d0c6ad8edb01ae007c6f886850b32053c3098e3881af1d04391871f0e7e19e400682390ced034e02987410e86115443140d1857a3e545af40cb828a13a468640618e821cfc22f80608187113c2258d62804f009c09d8f10804f2a6c231802680871e646584027889204ec3bd87410e7e1d0c3a28043047a092412980ed004e04b40d38db11b6a36b469b803301a6053c031815b0f7a1aec2c991a31b8238cc19c819f010f117430a40278086094c076844902761dec39f87430ef21d140be80271a86021c63e8d3b0c9e03fc0cb85930d6e34cc07985ff08ba356c6b1861501a2266426e8d5e810f08f4021813b0ef61c8c38f877d0e7e1d0c3a28e15034627fc071859308ba185451e867709ee29aa013c17d0086094c0768027049208f4224813b0ef61df43a18745018638947148169027e376c0438e071d56068c01280cb01ae117471f40cb81f606c401981e10e7e2ba43de80372346059409983751c6a0f941b98339114638b414c89c6810f04ec39f87430b2604fc6ed874513fe00cc0f0817d0892) (ReplayFast.packedGroup 6 0x3664823833b0326386407c81b3002a02c40b3861f08fe001429a8aa4805f0074005802d1cfe0004012808300921cfc3a18655086a00a401a8dc9005e164a01ac0271e1e1d043a18745025a04ac0be819b050a00ec6cc402f8e821cfc3a187450062034419c837303a61b6a016c0490e1a001e01f873f0e8a249c013801d00023c3c012804900161d043be8743005a0af401783d706ca0fcc17b8059075620d4186918323f62ba40318007006200d477b86510eaa20f4424834124a638946d68e3913fe04b4095821f1dd100be024801d00160094000803f005a0af439f888f067206b401783df0e5631aa017c77b0e821df439087430e8a38941278e470e563b2c6d689ff02560a1409385771dd238e2016c0271e1e39fc714802f005a018c3e287b50d2e39dc39f888f069a041c6f1402f9c52020c013877d07ae0d941f98f17005a018c3e287c70f6a1e9417b88650d5a02dc7458e830a2223b447985ff086a3a82016c7410e861d140168031006a00bc0198db51cf63614726812f025a085c095871902b900fe013801d00023c3c012804900161d0439f874502c20f5c1b283e700b200fc14280571cee0afc17b883523060f44031803100a5015e3a08745057a0bdc41a918323f62ba41e88063000e00c402d8db11b8213ec19e81431b4d00fe0138f0f00ae0be441a8831230647ec1e88063000e00c402982bd00b637246e0833d007e369c0cf8dcc80b71d0c3a2812d230a066c6bb81331b21014e3a187451b0a01e46da403b805e2ed41e8400180a634dc04480011ab601240058d4b057a016c00e8d6301ba00943a1874513fe04b40be803b1ace01d46b784e100e2129c25484af1abe34cc62085b11d4e066c2cd8d3f01ea03f475b857880eb009400e8d630016352c02d8049057a00046ad808900a634dc3a18745025a00ec6b3817d0106009c3bd87410e7e1de4231856704b6164c09585ff0c160a1418c808f1a86036403a8d5680e3014c69b80890092002c6a582bd003a358c06e80250e821d0c5e9850d050a2204441812b23f61ed46a382f70d160f5c19c888e807705f426f80b51a86066c69984af007611b2029c73f0e8a022449387431d961e4454f811b19a101461c88d1c800300746b1804900021c2c03d8d6a80030124028805300e234cc046800b1a960af400e8d6301ba00943a0874305e620ec3d2807f03fe000425384ab02ba2fec6af40018efa009c3bc8071004a00746b1804901ba01446998053011a002c6a582bd05e620cc627883b0f4a01fc1598bd3011605e426e80011ade357c32a8e3c80ff1cfc3a287410e8601fc59d84a70f36144a046c741050a0a2431e8d4e80f70094235808280e30144038807b003a358c1fd8d5f09ba0144024800b1a960af401287410e861c2c5e984a707f23ba2044c01d00921c346b1407b87f6014402987410ef21d14142821b09f600746b180490e861d146b88d37049e35ac385809b1d95014600580250106009c77640258092002c01387410e7e11240128d4b00a2356c03d825b1a8e1a8c32a8661188e34ca03dc4490e821d0c01280511ab60fe462b4071849e35aa028c01d004a358c2258d6b049e00740128d63089635ac3a0873f08921a8c3318d6f09c2195402480dd0016352c3a18d47019602a469d81b90356359c6a1860b21cd009622480490016007401387410e7e1d0c3a28f0f00a239fc0388ed501863bc43518655049e032c7308df71df619848d18d990f7a493c0a6814f004a372203cc19b025901c602884490e821d0c212801d001639fc024877b0ef20fe46238c571e56366433f8e6080a31124024800b0e821d0c226845100a23a1c73d8425188e121c11b84a71b0a393474582c10e0a12c2028c051049e0eba028c049057a1134224800b003a009c3a0873f0e86096c35180711cba0fe462382371232032c0288d811cda39946ef8db109c206e416340718caa0af422680271e1e112439f87431df6204c8d19173189e1ef492780710cc616540658edd0ace37c427080a51dad01c63a08743084a129c41387430e8a1d040f384250ef61de4623827f000615bc0a68d76809300740138eb11aa63c3c0058e73009203b2030c46304b5017e3a187450259012602487bf189e1ef402b80270ef61df402f8dbd02a205347188deb0c0a0184070862b1d4a0b2401f8eb5033e05ec30583651c6d01860138dbd0ef61d043be873f0e861d140d281a680bf009c3a087430e8a27fc096817d00be363401787a701123aa4253842c80bf1d0c3a2812d004e3a9c0cd80fd1c62053c6f54049804e1d043a1874501263aa40248ae907a2018c72a8d8d006236f409589ff025a02642164049804e024c754877b0e821d0c3bc8449084a0fe4623805104fe36f402f856f029a37aa014c00b003a009c6b18e7f1d623984787808d1df5002e038801d004e1d0439f874500163ac41228ef1062a018404b802903f20a1c68d8e9905d2428c1b28c5e8053009c00e80291e1e01c43a0873f00160914778800d0892025c57487c50f6a08e4758877d0e861de43a28079056e0abc851834b0c2e3b1c6e4823b004b04b40cd8e3e8017009c01480710ef61c9c3be87790e8a08e4122800b050a009485180af06720d941a583510726012475c8e691d9a37fc14681b71b3e085c0e681c108ce03da024c0270e82)))) (q (q (ReplayFast.packedGroup 6 0x11f40158d3100b2249c670830d027900ae282802a807f1d84002402b881e1e4c0568ce4800b0dc40e98365005a1794658808300021b8c1d285c906021bdc059836f004e014c00280bd039e3bcc047914301fe08845d382ad00ca469c00c824d049e4b1435b8689114e103c652888d0d4d0016041837103a60d9401685e5074a1724013836f06021bdc1d580010dc632c40c185070076103c08580b300a60a141ed91a70a4e00fc4648d5d018e17f415c82dd000a2a240158df5054d00ee64b8c0f178609e45b24005804e014c1d3836f0d6e0444464837103a60d9401685e51962020c00083a50b920c0437b80b307561a1c002818103460ab40ac824f106e229c344892680570f5c47284431e1620d48fd803b005633c482c8fdb0296404201dc3a503021c1402c892704f23382002c53b0c6a085c7628f6e80030e942e481d306021bdc1b8836506de009c027802d084a168c15183e900760ab404780950002149c00288c880030e942e4836f03a6168c212837105460fa42ca85f300022322027c365009e074c1b283a50b920dbc180846507b600ec37b82ad011e01a40c180710be2031c16e806080e30dc42f28cb103a60d942e4836f00d217440298027000e1614465807500e2046c4b140759996325400f897e80e3001c1d28c090402156c36740698b92074c1b78365060211941ed803b0dee060c46480679252096c16e852080cb0e7c0b885c30f72193475540638da2171c01f405f83f20cba01dc3a9007629da02ecc490f26312a000c0010139016e000875080af00040ed4053800214ba028c0010f19012e00082ec809300043e0404780020fba021c00113ad00fe00090f8807b00044ab403b80020aa201cc0010f0900de000873c806b00042f4401d9a6230dc5ce8d1f167e0074697403383f208ca017c10116e900ae796905b029e407200ec61b023e210c171830f03f2043c72f401b8002188c78d887b00ca20441c381e90a8e1c5200bc001005a00c400b82230b8a364c10686c712ae101c2bf847a802f1d9450a85c5006200b410182111b26006c3b2801d002e31cc2f3873b005d00762bf8001006200b46c985c50c92255c1b7809b03ee1054074401b805a00d4363802b00620dbc01b8039074a00cc3238c890846106478d85cd18b6048400e816b02de006a019c001005600b401a803909a61b1c3118f1b0eda1734018836f0eca0ed429c8125024200cc2b18ae30ada07ac191810906ae10ec864829080731d941b94037800200d42e684d4806b0dbc018809b03ee1d943c8879912c2152c4058bf280570004018802d0eca1b3420e802b0f221e6468080351b2634b44d286e9065644f461a8261084202441e440358d9a1db401a86e9141500d62b0857f00671a6444d40319b2600b4018836f074a019c2e786cd12461d943c8879912c2285468084f105ea42dc85c854b186a1cd436f87670102238a018c823005900be511806a805b013c6c9402980021f040e980de804f00040e981291ef2485c38c4007800e3142012c683010500761cf82030b9a429453485e716d208ac3d5401b8c461b1c2468da10d3e101a00ac5050105003e2088082801700041824007807a001a004c41305a2153a003c37119f21e4400740058ace1652000c00900021c8c39f8743000a001c238859504860cdc0c3400784b20002002c00104b2002400087230e3e001400382430ced001e00380830012009c3bc877b0e821cfc3a1800d085e3bfc75c8ef11db6133c38282308013000423280090106002c00080270ef61d043be873f0e861de43a2824d1646168c15b847300be169c6d88dbd051a096445781c08013002c00080270e461df439f87430ef21d14073824d22fe01a405d8b230036011c12c82b7002a197c00482db04fa1ae41ae40158ef2009c3be82b70ef61d0439f81c11b6236f46e280030c6e0a34595400b801606f43c88743000201743a087450e560e4465f8a9317162f8c08d81570fda20fc764400b8e861dec3be87450016007408887910916068460d8014803b00740418001004e1dec3be87430ef21d14591824d0b460cb402f8dbd000636c412c8243038236d434682bd0961007600580010e861d1423884750f2200740968c7b01fa005200ec0270ef21dec3a0877d0e8a36f46e481c10e16014200ac001004e1c7c39381f50852012a005c0051c361d0c00080270ef61df43bc87450c2a03ac2388b05049a09641218b230216324415b8559065a135c1e78009149a36f46e281c11b6236d400186370071001e00087410e863b8a002c4650003001c00e800100921cfc002800b0e1a38fc0a88042801700140038027003a000478780250092002c00a824f00521c2477840298ef61d043be87430ef21d1438587051c8e07047438eff025a35c4095836d14ee03f414f808f1bfe3a7c6fe814f059a3b344768ef8802b0014003801d00020094024800b0e1a009c3bd877d0e7e1d0c3a28e7f1c7e3724730812d006606b40be833906e6012c1eb80b3038e37da002c001004a0124005801d0e7e1d0c3a2802d1cfe00146e4812d006a05f40cd8e6103f63662002c02f00920074005802d1cfe0af401380011e1e00943a0873f0e861d14018867d00c63bc43de87c5049e00dc8d187b51cc200a40d683390eaa0dcc36d83d707ce05f417780cf1d8e) (q (ReplayFast.packedGroup 6 0x3c05480ad007e02ea006c3e51e6e0d8c00640298b8e0bfc1b885eb00523bbc1f8861480530dc42f584f70d810096061801d12c20c4c89e8671013900862998102801b0c041b8800d004200a4012800f006644f2012c6790a16171c01780250636106c079886f132d00ce1b880a50602008433c8029001a036c1b8836f008600cc3b88049015202142a140338602008433c8029001a0dc4644850b05fe00444e384a10626024c30e8205013900a61b88301227a0dc428583650ae600841b7800d00861b3436383130c3a00a44b0850b06ca15cc019850b0d8e0c4c30e80930d9a1dfc00881d9061a210c41e86bd0fa614b43548477008e009c29889b3011d011e3638773009900a61b78371016a00444938a1900aa07641868ed3107a1af404880290a620372021ca9b0cf2142c1b780110b8a162c012892700f21d3c01786c70d9a0c4c04980890c3a0d9402a81d9061a210c41e86bd0fa614b435489b308ee009c06f86c0805f0c0403f836f124e142c17f8011007a322403489c709420c4c049861d04090086006837105fe00842e2802f008e010c049404786e202d4008825507e2094c7f48f3920c2053c2bf8b252085010e3b686c7008500be3788ce90aca1db436380468043003401086c70c463832010c00d00421dcc3988e0c80430dc404986f106020c4c285800d001e0084017913d009b142c189861d01260044102809d0a160c4c30e809300220e6c1b285750ae6029406081d9061a210c41e86bd0fa61aa44d9847701ae037406f80a300ee1b02019c79300e100be30e800f06020b941b783710022235489e8205013a0e6c2ba80290f261c3c03a84fd002a2324350812d1fd100a61808371227a0c1c1b780190112150c05080850151008641f802100221e4c0ec836500a9008600881d906ca01c2007c3710bc100361b8850b06020b941b780c3001a2584180836f06e2004400780211086017c89e40218f92328c3c9809a801b23bc061850b0022003401480bf062a147401081f900be03b404c88430816146c17187d3052a01f446384d10fba0c4a014c01112c2030c89e81f91a0e017a007c07b006601e2006c0c3001a00a40078a188053030c4b08db922790046014836f00220432009c0d5004d00460888a890b92074c009861501ca0044024802f099216146d44011a2d2468400840418b92074c30a818307ca0dc40338594805f00a41b885950b92074c043801383a60d9401784f7002500be1d5836f0222074c2e483a503420004544802916aa2c3c1b880b5009a01043048443005e1614029811b1431014e4938015011500be08881d30b922d541b880b500022a241d5804d07ca00a42ca8111074a068400b83c709ee088200bc04107560dbc8a183d5002e027c16e87e704b619e4350869d0186142c017861905e22862026c11106e202d41b78001005202ac0e985c9074a06840ac802b0aea0144061896103f2046c5968060805300a42c680b506de074c0294029805204442c5804d18e61cec2bf85c50c2a1cb4399805a809b00a42e28cf30c2900a62bf802906ca0522014c1110b1615fc2e2802918e61cb4399873b00ad00a6088858d016a162c1b7802916462a240294029822215fc2c680b506de171407a8a89074a068401483c302960ef2014c04d0002171437480291a42027c37b80bd047d014e029809481eb163405a80f5022a16342a140f586de1242029c79300b2045402940f183f244f2076c05f076e1892075c01b004d020e227808281d31a2404140e78b364b12003c5b7000d038e2dc800681c3125400340df8be2001a06ec5ef000d03660b8800681af16f400340d58a82001a069c76f000d034619a863e819b1e0406640cf80021d6a066c77f02e5032e2c780830cf21a243f180c2818f11dc25a4081942e02041dd8060818b103c0414065861e0c34032403b8c36201a00bc0170075007e00b801e8187005c2f2401d802e0072017c017005d030600b8894817f005c28a4019802e006205dc01711f102de00b8152816b005c65840b1802e06d2057c017074102b600b82b48157005c32f40a9802e169a052c01709b1028e00b817e813b005c1dc409b802e147a04cc017116d025e00b87f0812b005c0824093802e0b2a048c01719c1023e00b8c94811b005c5e1408b802e2d92044c017194d020600b8bc680ff005c59d407b802e2cfa03cc0171a6101d600b8caa80e7005c6724071802e2fd2034c0171865019600b8baa80c3005c6084059802e2e7202ac01717e1014e00b8ae080a3005c0918d010bc9013e00b8bed0c5a2fc201fc0171da62252018c53d002f005c6c9401b8a76001a00bc01b00620d9400b40318fbe006e00d8055028d006e11187910036026c3c187650f3236541b2803117e6152c0fb880a8037006c3eb81470f061d9436387991b2a00fc01e8365023a16f45f98eaf000d00fe3b287991b2a134c56f401b8f321cac01881f70f06152c5f98bdd0fca23a40398147186a2cf43958031042207dc3eb87830eda1b1c20384771b26134c56f811d04a2001c00d80511952028c15585ec805b171c01e402b874a173c02540278b66001a011cb71000d00162068082800300042e48022800300042c5837106ca00b400086e306de009c0298005018a02fc3888007007e174418984d9005a179430d83a10106) (ReplayFast.packedGroup 6 0xdbc02380a8803b0d941b786150b8a035c4b080170037092c060401980a6005e50c88450fb23dd2002c00906e2001400c84d301860004015800d0dee23241b2818306de004400b83c70a4203a43c9805900f601d40628db8802f1bdc0e985c922860ac40174005801a00244648365074a074c000836f06e2004400c8005079a014428d810b07b613c43c9801c800b002446484eb0b92005c00488c90306003437b83c70a4248cc01e877106e2000400d801906260eac1b283a503a602cc1b780110a0e16fc06680c901ca056406c816d071a0e2c54480e704ae00142bf8553093200dc3b18655014a11f43c980af00b201c403980970a6e1edc2ed85df014e405a002c0b506de29dc40d80930d0e1e4c03a8005142d005e1b88009001a0d9437b88c9074a074c2e48001016a0dbc8a182b10a4e162c23885850082005c53b401b86ca1bdc06186d30246012415891a705cd002e1b885428003002c1b880010a85002e1b7837112c2004400581d90085002e00584a706e200d441483130b8a0dbc4b080010746002400680b50022210c41e88450fa621243ea801f013a1dc405c80c3003611f4014837d07560f14027857f061a00fa00dc5c500120dbc00880230036056401381890d5e06f428486e50c29007e42287d5107a1eb400f802302b220dc46d818880170dc41b78961001a00e41b7837112c20044005403586de0dc44b0800d002200d401d800b83b20ca4022800b06ca0232022c36f12c20d94032403b86de258401cc8450faa20f43d683a300220294031800b01a6007c04e403586ca0dc41b78961002200d441e8044806b0dc405a800d06de25841d18011008a211401d87d901a6035c05c80c3006a286438d896500721614018404583b2030201dc7b30f5a0e8c42287d5003e027401d80c300d200d201dc2d7026a011412e8313012642ba01ac8450fb2153c50c402987460fcc0de818f031201f40ac89d90afa0e54061803b0625007e08c88db226900261b8836f12c20dc401480a506e20dbc05a800d06ca0024060830d00020e8c00880350626007c06980d701be037405c80af0186186c0ec8843107a21143e988490d7a1f54296803f0a860eac1f984f5037a06240ac80e304de11dc04e83771761007e1b88365018200440ec8371016a00241b78365018200d4189847d00020c341d185d10022210c41e87d3112e212418885a50b42056438b871313ce1aa41a1825d016e007c036809d072a0eac2bf803e806b0044414803501ae076442287d9143214c401c854f16ee030a00ac1f907da017a004c37106de25841b88029009a02942a183710012013405a800d06ca00a4060801103b220f4478801500b6213c1d5913d10920c3448d8897010a01541b8836f0d8e19ac01e85c5015101561d585d10626395c02a806a80b7076442287d5037a029489e8c530a8500fe030891b00e5005600881d910861f3c41e8365014a44f42a1809d010a1bcc66380d701ba056402d807900e600fc50c858b0036005406380e2809b00240148365001a0dc405a804d01820c3437b84d31cae0c4c1d585d10022076441e88f1112e212402a807500d701cc06e831100cf15fc50c40558ea61e3c3c9833f0126024410c86210d360cda026c6f70756004432e80c080130dbc1b88961009a0eac1b78371018600a41b280b50022029489e81f900be210c42287c90fb2002450c858b018a36e4074807900aa15fc030404d809a0dbc1b880c30052003400886f7109e06f44b080a5227a150c077805e809b0dc4061802906ca00341b7801100ce0134035821d00b101ae0298843108a029489e8543013a0b8c3ea808517060ddc0c6404d86e20dbc00683650052019c03580c300222584029804d10862114052913d0a8602743e482e30faa1f640428b8303f2057c0c780090c72037403b81bd1432203c6ec863f10f901de89e8543014a021405a9143014223b400191850c7e3d6c7c487030161019e00886f70756450c067815912c2013641b809c805300341b78371002200a41d280010056014437b91a109e20092014c37106ca0304014837106ca00341b7801100ce0e8c0058961009a014c1f98845037a150c240809c80cf0dbc1b8802906ca17440088067005a2584029883d0f5a00442a1809d0dce057c2988533247228642bf807280cf0dbc1b8896106e21b2418986cd0186186c1b787810052003405a8011061a0764078883d122e00cc03c875300ce1af42bf80698a622862019c0e90e0e1c242c7851b025a3f8a014c37106ca1744006836f016a034c06e8063015e00a43c086cd0d92030c189803300b201ec03c8071012e01cc18685cb1cbe285c2c780e880670c4c069806301ba258401980678c36004403083ab07e606f430681d900ce210c3c484771301019e0ec80f1108a150c63687d5031e102c33a40618f26258432e809080530d9406e85d106de0dc4008802d12c2030405a8053107a018402d802880c3014c41e8893015e025c2af807280b7212440c80578f260242029c065065101362e38063006a395c1734047a27a0214052404386ca030201cc0050aa100ce3c9805480531e4c034400d87ca0fc479b800d0efe00a2017c61508ba149a014c2ff0d8213dc428400d801a094c1b8823d04aa045c1f58365060200a418380b506de012401c80a10b8a))) (q (ReplayFast.packedGroup 4 0x1b3425e80c30c2a186c00a8b59037a00a40ab858501050036009800106e20014001831300120dbc00883650182076442187d3227a002c2e38019001a007c36680c30c3603c400a837d006601e43c3907501a23f9a009c00106e20014001831300120dbc00883650182076489e800b0b8e006441e830d001a11dc00f86cd0186186c00a803300f21d4c35e852d004e14cc009401f86260dbc00880c103b244f441e87ad061a00760168025013a207c41789c50102102c10340198022076441e83130a16187460b852d10861f4c04986a908ee009c7bb80138a62019c018400386de0dc44b0800306ca171c025839b000a002c0008371001202d4008805300ca210c41e87c91092224c0608013015e006428586290062259409b891b0102207c06180f1013a0eec03c80cb17fe18ea00cc01d0061004e00885c700960e6c2bf801901c2004a00ec573109201944b2891b0102008407080ea80070d941b8801d01820dc400080051c8a003c005801103b221143ea80a5008e063c1b78371016a001400881d910861f3c27e800b0012331c0548003096a05642bf858b128e008c7bd859d1e1a053c7b4401d86e20dbc4b08009003e0d942bf8371016a0014005801d037a0304014c0b50282025c09b8056803f00040028371016a0024005801d0386) (q (ReplayFast.packedGroup 3 0x371a007c793001d000e00183ca80030da4000401180060172007c003176d00360018bb88017000c4c140098b1a0002003c587000100164d7800386e2000650a8d95001e0dc4001800d062600140058001001202d41b2801300360dc4001800d000a002c1b780010012004442287d5008e04e400340138036029423e88450faa210c3e78011008e12d40c784fd037a18542e28016800f035c0118007015201bc0e18614801b0dc41b789610012171c1b8800306260014005836f000200441b280c103b20c3441e87ad003244f400e800d00020dc405a800500060c4c004801106ca03040ec913d0016171c42287bb061a) (ReplayFast.packedGroup 2 0x60dbc004800b0002046c002400180020dbc0054001800200340088007001d00463cb800d800e0044000800c8023001c3d0800117e5001e1868007001200144b28010800f002400281d9108a1f6450080070f421752004c0091b8d00460088007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38474 : (runProg 6 (evenMask 217) (s38474,get4 s38474 0) p38474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h92 h99 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7203,(R u1 Z3 1)⟩,⟨(R u84 Z892 84),Z4616,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5517,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u64 Z2462 64),Z6228,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z262,Z3691,Z7625,Z262⟩,⟨Z1074,(R (R Z4865 u76 76) u120 120),Z1074,Z1074⟩,⟨Z1883,Z5693,Z1883,Z1883⟩,⟨Z2671,Z6432,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),(R Z3992 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z5233,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,(R Z5842 u127 127),Z2036,Z2036⟩,⟨(R u64 Z2886 64),Z6712,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z654,Z4308,Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5400 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2270 108),Z6046,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z3208 126),Z6937,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z7242,(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z4671 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,(R Z5571 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6288,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z297,Z3738,Z7852,Z297⟩,⟨Z1109,(R (R Z4903 u76 76) u127 127),Z1109,Z1109⟩,⟨Z1921,(R Z5744 u120 120),Z1921,Z1921⟩,⟨(R u84 Z2708 84),Z6488,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z473,Z4059,Z473,Z473⟩,⟨(R u121 Z1280 121),Z5286,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2074,(R Z5863 u120 120),Z2074,Z2074⟩,⟨(R u121 Z2950 121),Z6782,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z701,Z4384,Z701,Z701⟩,⟨(R u126 Z1539 126),Z5419,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6096,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7011,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z7291,(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),(R Z4723 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5606,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2589,Z6332,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z325 71),Z3801,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5009 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z5779,Z1957,Z1957⟩,⟨Z2769,Z6572,Z2769,Z2769⟩⟩,⟨⟨Z535,(R Z4120 u127 127),Z535,Z535⟩,⟨(R Z1364 u28 28),Z5319,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2121 121),Z5968,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6887,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z774,(R Z4465 u127 127),Z774,Z774⟩,⟨Z1577,(R Z5461 u120 120),Z1577,Z1577⟩,⟨(R u126 Z2382 126),Z6134,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,Z7052,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z163,Z3610,Z7488,Z163⟩,⟨Z1032,(R Z4793 u76 76),Z1032,Z1032⟩,⟨(R u99 Z1851 99),Z5643,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2644,Z6382,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z362 71),Z3858,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5056 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R Z5814 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z6654,Z2842,Z2842⟩⟩,⟨⟨Z615,(R Z4243 u120 120),Z615,Z615⟩,⟨(R u92 Z1421 92),(R Z5362 u127 127),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u108 Z2216 108),Z6008,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3060 121),Z6906,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4543 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u92 Z1633 92),Z5497,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2415,Z6180,Z2415,Z2415⟩,⟨Z3413,Z7119,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3472,Z7214,(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z4636,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),Z5534,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2485 108),Z6236,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z269,Z3708,Z7642,Z269⟩,⟨Z1079,(R Z4881 u76 76),Z1079,Z1079⟩,⟨Z1894,(R Z5699 u120 120),Z1894,Z1894⟩,⟨Z2678,Z6444,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z428 65),(R Z4012 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),Z5241,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2047,(R (R Z5851 u120 120) u127 127),Z2047,Z2047⟩,⟨(R u64 Z2896 64),Z6725,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4328,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1484,Z5406,Z1484,Z1484⟩,⟨(R u108 Z2276 108),Z6054,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 Z3220 64),Z6958,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3530,Z7259,(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z4688,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1761,(R Z5578 u120 120),Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z6298,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3756,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R Z4934 u120 120),Z1119,Z1119⟩,⟨Z1925,(R (R Z5751 u120 120) u127 127),Z1925,Z1925⟩,⟨(R (R Z2740 u54 54) u61 61),Z6502,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),Z4069,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5299,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R Z5868 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2954 121),Z6818,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4405,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R Z5428 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2323,Z6104,Z2323,Z2323⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7296,(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4731 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1818,(R Z5622 u120 120),Z1818,Z1818⟩,⟨Z2605,Z6344,Z2605,Z2605⟩⟩,⟨⟨Z334,Z3809,Z334,Z334⟩,⟨(R u7 Z1146 7),Z5019,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,(R Z5783 u120 120),Z1966,Z1966⟩,⟨(R u126 Z2806 126),Z6584,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z4207,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u92 Z1370 92),Z5325,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2131,Z5976,Z2131,Z2131⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z780,Z4487,Z780,Z780⟩,⟨Z1584,Z5475,Z1584,Z1584⟩,⟨(R u126 Z2390 126),Z6150,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,Z7062,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3632,Z7506,(R (R Z189 u67 67) u76 76)⟩,⟨Z1046,(R Z4805 u76 76),Z1046,Z1046⟩,⟨Z1857,(R Z5649 u127 127),Z1857,Z1857⟩,⟨(R u99 Z2651 99),Z6394,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z366 71),Z3864,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5214,Z1197,Z1197⟩,⟨(R u71 Z2007 71),(R Z5822 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,Z6668,Z2850,Z2850⟩⟩,⟨⟨Z623,(R Z4251 u127 127),Z623,Z623⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5376,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u108 Z2221 108),Z6020,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6914,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4551 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R Z5502 u127 127),Z1640,Z1640⟩,⟨Z2425,Z6188,Z2425,Z2425⟩,⟨Z3428,Z7172,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7226,(R u1 Z16 1)⟩,⟨(R u84 Z906 84),(R Z4648 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1726,Z5549,Z1726,Z1726⟩,⟨Z2495,Z6252,Z2495,Z2495⟩⟩,⟨⟨Z288,Z3715,Z7685,Z288⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4892 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,(R Z5707 u127 127),Z1902,Z1902⟩,⟨(R Z2689 u20 20),Z6452,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z440,(R Z4023 u76 76),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5257 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z5855,Z2055,Z2055⟩,⟨(R u57 Z2939 57),Z6743,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z679,Z4343,Z679,Z679⟩,⟨Z1495,(R Z5411 u127 127),Z1495,Z1495⟩,⟨(R u108 Z2285 108),Z6066,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6976,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,Z7267,(R u1 Z37 1)⟩,⟨Z958,(R Z4709 u120 120),Z958,Z958⟩,⟨(R u99 Z1794 99),(R Z5583 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2556,Z6306,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z310 7),Z3776,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1125,(R Z4951 u127 127),Z1125,Z1125⟩,⟨(R (R Z1945 u46 46) u54 54),Z5766,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2749,Z6514,Z2749,Z2749⟩⟩,⟨⟨(R Z492 u76 76),Z4084,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u92 Z1317 92),Z5305,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u57 Z2089 57),(R (R Z5872 u120 120) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z6858,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4412 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1557,Z5432,Z1557,Z1557⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨Z3324,Z7038,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7320,(R u65 Z70 65)⟩,⟨(R u84 Z1012 84),(R (R Z4748 u76 76) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1837,(R Z5629 u120 120),Z1837,Z1837⟩,⟨Z2611,Z6354,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z338 7),Z3824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5035 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1972,(R (R Z5787 u120 120) u127 127),Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z6600,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z557,Z4219,Z557,Z557⟩,⟨(R u92 Z1375 92),Z5338,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5984,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6898,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z799,Z4507,Z799,Z799⟩,⟨(R (R Z1603 u79 79) u127 127),Z5483,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3380,Z7074,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3665,Z7513,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R Z4835 u76 76) u120 120),Z1054,Z1054⟩,⟨(R u108 Z1862 108),(R Z5660 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2657,Z6404,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1204 u20 20),Z5220,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5831 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6682,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z635,Z4267,Z635,Z635⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5382,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u108 Z2225 108),Z6028,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6918,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4580 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u92 Z1649 92),(R Z5506 u120 120),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2429,Z6202,Z2429,Z2429⟩,⟨Z3441,Z7189,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7233,(R u65 Z21 65)⟩,⟨Z917,(R Z4663 u120 120),Z917,Z917⟩,⟨Z1746,Z5562,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6274,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,Z3722,Z7803,Z293⟩,⟨Z1105,(R Z4899 u76 76),Z1105,Z1105⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨Z2695,Z6474,Z2695,Z2695⟩⟩,⟨⟨Z454,(R (R Z4039 u76 76) u120 120),Z454,Z454⟩,⟨(R u121 Z1274 121),(R Z5267 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,(R Z5859 u127 127),Z2061,Z2061⟩,⟨(R u57 Z2946 57),Z6758,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z687,Z4356,Z687,Z687⟩,⟨Z1499,(R Z5415 u120 120),Z1499,Z1499⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6082,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6983,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,Z7281,(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4716,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u99 Z1803 99),Z5590,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6318,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3783,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨Z1951,Z5774,Z1951,Z1951⟩,⟨Z2761,Z6526,Z2761,Z2761⟩⟩,⟨⟨Z514,Z4095,Z514,Z514⟩,⟨Z1341,(R Z5309 u127 127),Z1341,Z1341⟩,⟨(R u121 Z2112 121),Z5960,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z6883,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4437,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,(R Z5442 u127 127),Z1565,Z1565⟩,⟨Z2346,Z6122,Z2346,Z2346⟩,⟨Z3333,Z7044,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3595,Z7422,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4774 u76 76),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u99 Z1847 99),Z5636,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2626,Z6366,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5051 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1976,(R Z5795 u127 127),Z1976,Z1976⟩,⟨Z2828,Z6620,Z2828,Z2828⟩⟩,⟨⟨Z599,Z4227,Z599,Z599⟩,⟨Z1384,(R Z5351 u127 127),Z1384,Z1384⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z6902,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4527,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1614,(R Z5487 u127 127),Z1614,Z1614⟩,⟨Z2411,Z6172,Z2411,Z2411⟩,⟨Z3386,Z7095,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,Z7567,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R (R Z4848 u76 76) u127 127),Z1067,Z1067⟩,⟨Z1874,(R Z5677 u120 120),Z1874,Z1874⟩,⟨Z2666,Z6416,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),(R Z3976 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1208 u20 20),Z5224,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5835 u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6702,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z650,Z4279,Z650,Z650⟩,⟨Z1464,Z5393,Z1464,Z1464⟩,⟨(R u99 Z2233 99),Z6036,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3204 126),Z6923,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z882,Z4591,Z882,Z882⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5510,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6216,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3447,Z7196,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z7204,(R u1 Z4 1)⟩,⟨(R u84 Z894 84),Z4623,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5518 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2463,Z6230,Z2463,Z2463⟩⟩,⟨⟨Z265,Z3694,Z7634,Z265⟩,⟨Z1075,(R Z4866 u76 76),Z1075,Z1075⟩,⟨Z1885,(R Z5695 u120 120),Z1885,Z1885⟩,⟨Z2672,Z6438,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z422 65),(R Z3996 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5234 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,(R Z5844 u120 120),Z2041,Z2041⟩,⟨(R u64 Z2887 64),Z6713,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z657,(R Z4311 u127 127),Z657,Z657⟩,⟨Z1475,(R Z5402 u127 127),Z1475,Z1475⟩,⟨(R u108 Z2271 108),Z6048,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3209 126),Z6947,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,Z7243,(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z4683 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1758,Z5573,Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z6292,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z298,Z3739,Z298,Z298⟩,⟨Z1112,Z4921,Z1112,Z1112⟩,⟨Z1922,(R Z5746 u127 127),Z1922,Z1922⟩,⟨(R Z2713 u120 120),Z6492,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z483,Z4060,Z483,Z483⟩,⟨Z1282,Z5288,Z1282,Z1282⟩,⟨(R Z2077 u120 120),Z5864,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2951 121),Z6785,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z702,Z4388,Z702,Z702⟩,⟨(R u126 Z1541 126),Z5420,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6098,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7014,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,Z7292,(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4724 u120 120),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5614 u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2593,Z6338,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z326 71),Z3805,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5010,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R Z5780 u120 120),Z1960,Z1960⟩,⟨Z2770,Z6578,Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z4192,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1365 u28 28),Z5320,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2125 121),Z5970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6888,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z775,(R Z4467 u127 127),Z775,Z775⟩,⟨Z1579,Z5462,Z1579,Z1579⟩,⟨(R u126 Z2384 126),Z6136,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,Z7054,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3611,Z7489,(R Z164 u20 20)⟩,⟨Z1038,(R (R Z4796 u76 76) u120 120),Z1038,Z1038⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5644 u120 120),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u99 Z2645 99),Z6384,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u71 Z363 71),Z3859,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,Z5198,Z1177,Z1177⟩,⟨(R u7 Z1992 7),(R (R Z5815 u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2847,Z6656,Z2847,Z2847⟩⟩,⟨⟨Z618,Z4247,Z618,Z618⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5370 u120 120),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z6010,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R Z3069 u127 127),Z6909,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4544 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,(R Z5498 u127 127),Z1635,Z1635⟩,⟨Z2417,Z6182,Z2417,Z2417⟩,⟨Z3422,Z7123,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7216,(R u1 Z12 1)⟩,⟨(R u84 Z902 84),(R Z4639 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u108 Z2487 108),Z6240,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z270,Z3710,Z7654,Z270⟩,⟨Z1082,(R (R Z4882 u76 76) u127 127),Z1082,Z1082⟩,⟨Z1895,Z5700,Z1895,Z1895⟩,⟨Z2680,Z6446,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z430 65),(R Z4015 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5243,Z1235,Z1235⟩,⟨Z2052,(R Z5852 u127 127),Z2052,Z2052⟩,⟨Z2897,Z6726,Z2897,Z2897⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4331,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1485,(R Z5407 u127 127),Z1485,Z1485⟩,⟨(R u108 Z2279 108),Z6056,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 Z3221 64),Z6959,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3531,Z7260,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z948 84),(R Z4691 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1762,(R Z5580 u127 127),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6300,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3757,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z4946,Z1121,Z1121⟩,⟨Z1928,(R Z5752 u127 127),Z1928,Z1928⟩,⟨(R (R Z2741 u54 54) u61 61),Z6504,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z488 u76 76),Z4075,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5301,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2082 u120 120),(R Z5869 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2955 121),Z6823,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4407,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨Z2330,Z6108,Z2330,Z2330⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z7308,(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z4732 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1830,(R Z5624 u127 127),Z1830,Z1830⟩,⟨Z2607,Z6348,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z335 7),Z3818,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5020 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z5784,Z1968,Z1968⟩,⟨(R u126 Z2807 126),Z6592,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z547,Z4211,Z547,Z547⟩,⟨(R u92 Z1372 92),Z5332,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5978,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z782,Z4491,Z782,Z782⟩,⟨Z1590,Z5479,Z1590,Z1590⟩,⟨(R u126 Z2391 126),Z6152,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,Z7070,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3633,Z7509,Z194⟩,⟨Z1047,(R Z4818 u76 76),Z1047,Z1047⟩,⟨(R u108 Z1858 108),(R Z5650 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2652,Z6396,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z3866,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,Z5216,Z1198,Z1198⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5826,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2851,Z6670,Z2851,Z2851⟩⟩,⟨⟨Z625,(R Z4252 u127 127),Z625,Z625⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5379 u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u108 Z2222 108),Z6022,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6915,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u65 Z845 65),Z4563,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u92 Z1643 92),(R Z5503 u120 120),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2426,Z6190,Z2426,Z2426⟩,⟨Z3432,Z7176,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,Z7227,(R u1 Z17 1)⟩,⟨Z909,Z4651,Z909,Z909⟩,⟨Z1729,Z5551,Z1729,Z1729⟩,⟨(R u108 Z2498 108),Z6260,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z289,Z3716,Z7725,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4893 u76 76) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,(R Z5714 u120 120),Z1903,Z1903⟩,⟨(R Z2691 u20 20),Z6460,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z443,(R Z4027 u76 76),Z443,Z443⟩,⟨(R u57 Z1254 57),Z5260,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2056,(R Z5856 u127 127),Z2056,Z2056⟩,⟨(R u57 Z2940 57),Z6746,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z680,Z4344,Z680,Z680⟩,⟨Z1496,(R Z5412 u120 120),Z1496,Z1496⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6068,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6979,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,Z7270,(R u1 Z38 1)⟩,⟨Z961,(R Z4711 u120 120),Z961,Z961⟩,⟨(R u99 Z1797 99),(R Z5584 u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2560,Z6308,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3778,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,Z4955,Z1126,Z1126⟩,⟨(R Z1946 u46 46),(R Z5767 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2755,Z6516,Z2755,Z2755⟩⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,⟨Z1322,(R Z5306 u127 127),Z1322,Z1322⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),Z6861,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4416,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,Z5435,Z1560,Z1560⟩,⟨Z2342,Z6116,Z2342,Z2342⟩,⟨Z3325,Z7039,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7332,(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4749 u76 76),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5630,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2612,Z6356,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z339 7),Z3825,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5044 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1973,(R Z5788 u127 127),Z1973,Z1973⟩,⟨(R Z2821 u120 120),Z6608,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4220,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1376 92),Z5340,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u108 Z2166 108),Z5986,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3031 57),Z6899,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z800,Z4515,Z800,Z800⟩,⟨(R (R Z1604 u79 79) u127 127),Z5484,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2404,Z6164,Z2404,Z2404⟩,⟨Z3382,Z7077,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3670,Z7533,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z4836 u76 76),Z1058,Z1058⟩,⟨Z1863,Z5661,Z1863,Z1863⟩,⟨(R u99 Z2658 99),Z6406,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨(R Z1205 u20 20),(R Z5221 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5832 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6684,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z646 u79 79),Z4271,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5387 u120 120),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u99 Z2226 99),Z6030,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3197 126),Z6919,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4583,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1656 u128 128),(R (R Z5507 u120 120) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2432,Z6210,Z2432,Z2432⟩,⟨Z3443,Z7190,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z7236,(R u65 Z22 65)⟩,⟨Z932,(R Z4664 u120 120),Z932,Z932⟩,⟨Z1750,(R Z5563 u120 120),Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6276,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z294,Z3733,Z7809,Z294⟩,⟨Z1106,(R (R Z4900 u76 76) u127 127),Z1106,Z1106⟩,⟨Z1914,(R Z5731 u127 127),Z1914,Z1914⟩,⟨(R u84 Z2696 84),Z6476,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z456,(R Z4044 u76 76),Z456,Z456⟩,⟨(R u121 Z1276 121),Z5275,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R Z5860 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2947 57),Z6759,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,(R Z4359 u120 120),Z689,Z689⟩,⟨(R u126 Z1530 126),(R (R Z5416 u120 120) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,Z6084,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6986,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,Z7282,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z4719 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1805 99),(R Z5595 u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6326,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3795,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z4983,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1952,(R Z5776 u120 120),Z1952,Z1952⟩,⟨Z2764,Z6528,Z2764,Z2764⟩⟩,⟨⟨Z515,(R Z4111 u120 120),Z515,Z515⟩,⟨Z1352,(R Z5310 u120 120),Z1352,Z1352⟩,⟨(R u121 Z2115 121),Z5962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4455,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,Z5446,Z1566,Z1566⟩,⟨Z2347,Z6124,Z2347,Z2347⟩,⟨Z3337,Z7047,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,Z7433,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z4781 u76 76) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1848 99),(R Z5637 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2631,Z6368,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z343 7),Z3837,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5052,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z5804 u120 120),Z1977,Z1977⟩,⟨Z2830,Z6622,Z2830,Z2830⟩⟩,⟨⟨Z605,Z4228,Z605,Z605⟩,⟨Z1385,Z5355,Z1385,Z1385⟩,⟨(R Z2212 u44 44),Z5998,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3048 121),Z6903,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4528,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u64 Z1615 64),Z5490,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2412,Z6174,Z2412,Z2412⟩,⟨Z3388,Z7106,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3677,Z7572,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R Z4856 u76 76) u120 120),Z1070,Z1070⟩,⟨Z1876,(R Z5679 u127 127),Z1876,Z1876⟩,⟨Z2667,Z6418,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),(R Z3983 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),Z5227,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),(R (R Z5836 u120 120) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u127 127),Z6704,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z651 u79 79),Z4284,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5394 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2234,Z6040,Z2234,Z2234⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z885 u20 20),Z4595,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1692 65),Z5512,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6222,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3449,Z7197,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7209,(R u1 Z5 1)⟩,⟨Z897,Z4624,Z897,Z897⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5520 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u64 Z2464 64),Z6232,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z267,Z3696,Z7637,Z267⟩,⟨Z1076,(R (R Z4867 u76 76) u127 127),Z1076,Z1076⟩,⟨Z1888,Z5696,Z1888,Z1888⟩,⟨Z2674,Z6440,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z424 65),(R Z4007 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5235,Z1222,Z1222⟩,⟨Z2042,(R Z5849 u127 127),Z2042,Z2042⟩,⟨Z2888,Z6719,Z2888,Z2888⟩⟩,⟨⟨Z663,Z4313,Z663,Z663⟩,⟨Z1478,Z5403,Z1478,Z1478⟩,⟨(R u108 Z2273 108),Z6050,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6950,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z7246,(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R Z4684 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1759,Z5575,Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z6294,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3754,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,Z4923,Z1114,Z1114⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨Z2719,Z6498,Z2719,Z2719⟩⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,⟨Z1288,Z5290,Z1288,Z1288⟩,⟨Z2078,(R Z5866 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2952 121),Z6788,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z703,Z4392,Z703,Z703⟩,⟨(R u126 Z1542 126),Z5423,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6100,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,Z7293,(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z4727 u120 120) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5615,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2598,Z6340,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z332 71),Z3806,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5015,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,Z5781,Z1962,Z1962⟩,⟨Z2771,Z6580,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z4196,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u92 Z1368 92),Z5323,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u121 Z2126 121),Z5972,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6889,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z777,Z4471,Z777,Z777⟩,⟨Z1580,(R Z5463 u127 127),Z1580,Z1580⟩,⟨(R u126 Z2386 126),Z6138,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,Z7056,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3613,Z7501,(R Z166 u20 20)⟩,⟨Z1041,(R Z4797 u76 76),Z1041,Z1041⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5647 u120 120),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u99 Z2647 99),Z6390,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u71 Z364 71),Z3861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5205 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z5816 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6664,Z2848,Z2848⟩⟩,⟨⟨Z620,Z4248,Z620,Z620⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5371,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u108 Z2219 108),Z6012,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3071,Z6911,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z823 1),Z4547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u92 Z1637 92),Z5499,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2418,Z6184,Z2418,Z2418⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,Z7221,(R u1 Z13 1)⟩,⟨(R u84 Z903 84),Z4644,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1723,(R Z5539 u120 120),Z1723,Z1723⟩,⟨Z2489,Z6244,Z2489,Z2489⟩⟩,⟨⟨Z272,Z3712,Z7676,Z272⟩,⟨Z1088,(R Z4889 u76 76),Z1088,Z1088⟩,⟨Z1897,(R Z5705 u120 120),Z1897,Z1897⟩,⟨Z2683,Z6448,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z431 65),(R Z4019 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5244 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z5853,Z2053,Z2053⟩,⟨(R u64 Z2898 64),Z6728,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4335,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R Z5409 u120 120),Z1487,Z1487⟩,⟨(R u108 Z2280 108),Z6058,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3231,Z6971,Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z35,Z3533,Z7264,Z35⟩,⟨(R u84 Z950 84),(R Z4699 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,(R Z5581 u120 120),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6302,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3763,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1123,(R Z4949 u120 120),Z1123,Z1123⟩,⟨Z1931,Z5759,Z1931,Z1931⟩,⟨(R (R Z2743 u54 54) u61 61),Z6510,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z489 u76 76),Z4079,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5303,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2083,(R (R Z5870 u120 120) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6828,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4408,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5430 u127 127),Z1554,Z1554⟩,⟨Z2332,Z6110,Z2332,Z2332⟩,⟨Z3322,Z7029,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,Z7309,(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4734 u76 76),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1831,Z5625,Z1831,Z1831⟩,⟨Z2608,Z6350,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z336 7),Z3821,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5027,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,(R Z5785 u127 127),Z1969,Z1969⟩,⟨(R u126 Z2815 126),Z6594,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z548,Z4215,Z548,Z548⟩,⟨(R u92 Z1373 92),Z5336,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5980,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z783,(R Z4503 u120 120),Z783,Z783⟩,⟨(R Z1600 u79 79),(R Z5480 u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2393 126),Z6158,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,Z7071,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3656,Z7510,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z4822 u76 76),Z1049,Z1049⟩,⟨(R u108 Z1859 108),(R (R Z5651 u120 120) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u99 Z2655 99),Z6398,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z368 71),Z3868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,Z5218,Z1202,Z1202⟩,⟨(R u71 Z2012 71),Z5828,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2863,Z6672,Z2863,Z2863⟩⟩,⟨⟨Z631,Z4256,Z631,Z631⟩,⟨(R u92 Z1433 92),Z5380,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6024,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6916,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4575,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u92 Z1644 92),Z5504,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2427,Z6192,Z2427,Z2427⟩,⟨Z3433,Z7183,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7230,(R u1 Z18 1)⟩,⟨Z910,Z4659,Z910,Z910⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R Z2504 u128 128),Z6264,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z290,Z3718,Z7774,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4895 u76 76) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1905,Z5715,Z1905,Z1905⟩,⟨(R Z2692 u20 20),Z6464,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z452,(R Z4028 u76 76),Z452,Z452⟩,⟨(R u121 Z1265 121),Z5264,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,(R Z5857 u120 120),Z2057,Z2057⟩,⟨(R u57 Z2941 57),Z6749,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z682,Z4348,Z682,Z682⟩,⟨Z1497,Z5413,Z1497,Z1497⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6072,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6980,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z7271,(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R Z4712 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1799 99),(R (R Z5585 u120 120) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2563,Z6314,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z315 7),Z3780,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,(R Z4963 u120 120),Z1127,Z1127⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5771 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2757,Z6522,Z2757,Z2757⟩⟩,⟨⟨Z499,Z4091,Z499,Z499⟩,⟨(R u92 Z1328 92),(R Z5307 u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u57 Z2100 57),Z5956,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2960 121),Z6862,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4420 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1563,Z5439,Z1563,Z1563⟩,⟨Z2344,Z6118,Z2344,Z2344⟩,⟨Z3326,Z7041,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3593,Z7334,Z87⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z4750 u76 76) u127 127),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u99 Z1845 99),(R Z5631 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2613,Z6358,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z340 7),Z3827,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5046 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1974,(R Z5793 u120 120),Z1974,Z1974⟩,⟨Z2826,Z6610,Z2826,Z2826⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4221,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1377 92),Z5348,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u108 Z2177 108),Z5988,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3033 57),Z6900,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z804,Z4519,Z804,Z804⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5485 u120 120),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2407,Z6168,Z2407,Z2407⟩,⟨Z3384,Z7080,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3671,Z7554,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R Z4837 u76 76) u127 127),Z1060,Z1060⟩,⟨(R u108 Z1864 108),(R Z5669 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u99 Z2659 99),Z6408,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z387,Z3966,Z387,Z387⟩,⟨Z1206,Z5222,Z1206,Z1206⟩,⟨(R u71 Z2019 71),Z5833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2874 u120 120),Z6686,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z647 u79 79),Z4275,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨(R u99 Z2230 99),Z6032,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3198 126),Z6920,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z859,Z4584,Z859,Z859⟩,⟨Z1659,(R Z5508 u127 127),Z1659,Z1659⟩,⟨Z2438,Z6212,Z2438,Z2438⟩,⟨Z3445,Z7191,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,Z7237,(R u65 Z23 65)⟩,⟨Z935,Z4667,Z935,Z935⟩,⟨Z1755,(R Z5565 u127 127),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6284,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z295,Z3735,Z7836,Z295⟩,⟨Z1107,(R (R Z4901 u76 76) u120 120),Z1107,Z1107⟩,⟨Z1919,(R Z5740 u120 120),Z1919,Z1919⟩,⟨(R u84 Z2702 84),Z6484,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,⟨(R u121 Z1277 121),Z5283,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,(R (R Z5861 u120 120) u127 127),Z2069,Z2069⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6762,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z699,Z4364,Z699,Z699⟩,⟨(R u126 Z1535 126),(R Z5417 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7003,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,Z7285,(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4720 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u99 Z1808 99),(R Z5597 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6328,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3799,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z4987,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,⟨Z2766,Z6530,Z2766,Z2766⟩⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,⟨Z1358,(R (R Z5311 u120 120) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2964 121),Z6885,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z758,Z4456,Z758,Z758⟩,⟨Z1569,Z5452,Z1569,Z1569⟩,⟨(R u126 Z2377 126),Z6126,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3608,Z7466,Z141⟩,⟨Z1023,(R Z4782 u76 76),Z1023,Z1023⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5639,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2640,Z6370,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z344 7),Z3840,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5054 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z5805,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z6626,Z2836,Z2836⟩⟩,⟨⟨Z606,Z4239,Z606,Z606⟩,⟨Z1387,(R Z5360 u120 120),Z1387,Z1387⟩,⟨(R (R Z2213 u35 35) u44 44),Z6000,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u121 Z3058 121),Z6904,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4539,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u64 Z1616 64),Z5495,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2413,Z6176,Z2413,Z2413⟩,⟨Z3390,Z7107,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z247,Z3679,Z7583,Z247⟩,⟨Z1072,(R Z4857 u76 76),Z1072,Z1072⟩,⟨Z1879,Z5685,Z1879,Z1879⟩,⟨Z2668,Z6428,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),(R Z3984 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,Z5231,Z1210,Z1210⟩,⟨Z2030,(R Z5837 u127 127),Z2030,Z2030⟩,⟨Z2884,Z6708,Z2884,Z2884⟩⟩,⟨⟨Z652,(R Z4303 u120 120),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z5395,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u99 Z2235 99),Z6042,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3206 126),Z6927,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z887 u20 20),Z4599,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),Z5513,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6224,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3454,Z7200,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z7210,(R u1 Z6 1)⟩,⟨Z899,Z4633,Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5531 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),Z6234,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z268,Z3707,Z7641,Z268⟩,⟨Z1077,(R (R Z4880 u76 76) u120 120),Z1077,Z1077⟩,⟨Z1893,(R Z5697 u127 127),Z1893,Z1893⟩,⟨Z2677,Z6442,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z427 65),(R Z4011 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z5239,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2044,(R Z5850 u120 120),Z2044,Z2044⟩,⟨(R u64 Z2895 64),Z6723,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z674 u46 46),Z4316,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1481,(R Z5405 u120 120),Z1481,Z1481⟩,⟨(R u108 Z2274 108),Z6052,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 Z3219 64),Z6953,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z7247,(R u65 Z32 65)⟩,⟨Z943,Z4687,Z943,Z943⟩,⟨Z1760,Z5577,Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6296,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3755,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z4927,Z1118,Z1118⟩,⟨Z1924,(R Z5750 u120 120),Z1924,Z1924⟩,⟨Z2735,Z6500,Z2735,Z2735⟩⟩,⟨⟨Z485,Z4068,Z485,Z485⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5291 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R (R Z5867 u120 120) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2953 121),Z6791,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z704,Z4396,Z704,Z704⟩,⟨(R u126 Z1545 126),Z5427,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6102,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,Z7025,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,Z7295,(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R (R Z4728 u120 120) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5616 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2602,Z6342,Z2602,Z2602⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z3808,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u7 Z1145 7),(R Z5018 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R Z5782 u127 127),Z1963,Z1963⟩,⟨(R u126 Z2803 126),Z6582,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4197,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u92 Z1369 92),(R Z5324 u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),Z6890,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z779,Z4475,Z779,Z779⟩,⟨Z1581,Z5471,Z1581,Z1581⟩,⟨(R u126 Z2388 126),Z6148,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z7057,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3620,Z7503,(R u84 Z186 84)⟩,⟨Z1044,(R (R Z4798 u76 76) u127 127),Z1044,Z1044⟩,⟨(R u99 Z1854 99),Z5648,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u99 Z2649 99),Z6392,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u71 Z365 71),Z3862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5206,Z1196,Z1196⟩,⟨(R u7 Z1997 7),Z5819,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,Z6666,Z2849,Z2849⟩⟩,⟨⟨Z621,(R Z4249 u127 127),Z621,Z621⟩,⟨(R u92 Z1427 92),(R Z5372 u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z6018,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),Z6912,(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z840 65),Z4548,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u92 Z1638 92),(R Z5500 u120 120),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2423,Z6186,Z2423,Z2423⟩,⟨Z3427,Z7160,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,Z7222,(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z4645 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,Z5540,Z1724,Z1724⟩,⟨(R u108 Z2491 108),Z6248,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z287,Z3713,Z7680,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4891 u76 76) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1899,(R (R Z5706 u120 120) u127 127),Z1899,Z1899⟩,⟨(R Z2688 u20 20),Z6450,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z436,(R Z4020 u76 76),Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5246 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2054,(R Z5854 u120 120),Z2054,Z2054⟩,⟨(R Z2901 u54 54),Z6737,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4340,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1490,Z5410,Z1490,Z1490⟩,⟨(R u108 Z2282 108),Z6060,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3237 u61 61),Z6973,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,Z7266,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z4707 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1764,Z5582,Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6304,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3775,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,Z4950,Z1124,Z1124⟩,⟨Z1937,(R Z5765 u120 120),Z1937,Z1937⟩,⟨(R (R Z2744 u54 54) u61 61),Z6512,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z490 u76 76),Z4083,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5304 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5871 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4411 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1556,Z5431,Z1556,Z1556⟩,⟨Z2334,Z6112,Z2334,Z2334⟩,⟨Z3323,Z7037,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,Z7314,(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4745 u76 76),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1834,Z5628,Z1834,Z1834⟩,⟨Z2610,Z6352,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z337 7),Z3823,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,(R Z5786 u120 120),Z1971,Z1971⟩,⟨(R u126 Z2816 126),Z6596,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z551,Z4216,Z551,Z551⟩,⟨(R u92 Z1374 92),(R Z5337 u120 120),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5982,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6896,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z798,(R Z4504 u120 120),Z798,Z798⟩,⟨(R (R Z1602 u79 79) u127 127),Z5482,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2394 126),Z6160,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,Z7073,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,Z7511,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z4824 u76 76),Z1051,Z1051⟩,⟨(R u108 Z1861 108),(R Z5652 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u99 Z2656 99),Z6400,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z369 71),Z3875,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z5219 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5829 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2864,Z6680,Z2864,Z2864⟩⟩,⟨⟨Z632,Z4260,Z632,Z632⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5381 u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6026,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6917,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4579 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1646,(R Z5505 u127 127),Z1646,Z1646⟩,⟨Z2428,Z6200,Z2428,Z2428⟩,⟨Z3437,Z7187,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7232,(R u65 Z20 65)⟩,⟨Z915,Z4660,Z915,Z915⟩,⟨Z1743,Z5559,Z1743,Z1743⟩,⟨Z2507,Z6272,Z2507,Z2507⟩⟩,⟨⟨Z291,Z3719,Z7789,Z291⟩,⟨Z1103,(R (R Z4898 u76 76) u120 120),Z1103,Z1103⟩,⟨Z1908,Z5723,Z1908,Z1908⟩,⟨Z2694,Z6472,Z2694,Z2694⟩⟩,⟨⟨Z453,(R Z4036 u76 76),Z453,Z453⟩,⟨(R u121 Z1268 121),Z5266,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,Z5858,Z2058,Z2058⟩,⟨(R u57 Z2945 57),Z6753,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z683,Z4355,Z683,Z683⟩,⟨Z1498,(R Z5414 u127 127),Z1498,Z1498⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6080,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6981,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3548,Z7278,(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z4715,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1802 99),(R Z5586 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2576,Z6316,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z316 7),Z3782,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,Z4968,Z1128,Z1128⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5773 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2758,Z6524,Z2758,Z2758⟩⟩,⟨⟨Z503,Z4092,Z503,Z503⟩,⟨Z1339,Z5308,Z1339,Z1339⟩,⟨(R u57 Z2102 57),Z5958,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),Z6869,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4427,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,(R Z5440 u120 120),Z1564,Z1564⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨Z3331,Z7042,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3594,Z7337,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),(R Z4768 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z5635 u120 120),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2620,Z6360,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),Z3830,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5048 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z5794,Z1975,Z1975⟩,⟨Z2827,Z6618,Z2827,Z2827⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4224,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1378,(R Z5349 u120 120),Z1378,Z1378⟩,⟨Z2187,Z5994,Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z6901,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4524,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨Z2409,Z6170,Z2409,Z2409⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3674,Z7556,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,(R (R Z4846 u76 76) u120 120),Z1064,Z1064⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨Z2661,Z6414,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),(R Z3975 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5223,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5834 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6688,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z649 u79 79),Z4276,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1461,(R Z5389 u127 127),Z1461,Z1461⟩,⟨(R u99 Z2232 99),Z6034,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3199 126),Z6921,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z864,(R Z4587 u127 127),Z864,Z864⟩,⟨(R u1 Z1666 1),Z5509,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u79 79),Z6214,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3446,Z7194,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,Z7240,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z4668,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1756,Z5568,Z1756,Z1756⟩,⟨(R u57 Z2521 57),Z6286,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z296,Z3737,Z7840,Z296⟩,⟨Z1108,(R (R (R Z4902 u76 76) u120 120) u127 127),Z1108,Z1108⟩,⟨Z1920,Z5741,Z1920,Z1920⟩,⟨(R u84 Z2707 84),Z6486,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z461,Z4056,Z461,Z461⟩,⟨(R u121 Z1279 121),(R Z5284 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2071,(R Z5862 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z6763,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z700,Z4380,Z700,Z700⟩,⟨(R u126 Z1536 126),Z5418,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2313,Z6094,Z2313,Z2313⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7007,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z7286,(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z4721 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5601,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6330,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3800,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z4990 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,(R Z5778 u127 127),Z1954,Z1954⟩,⟨Z2767,Z6532,Z2767,Z2767⟩⟩,⟨⟨Z519,(R Z4119 u127 127),Z519,Z519⟩,⟨(R Z1363 u28 28),(R Z5312 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z5966,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6886,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z771,(R Z4459 u120 120),Z771,Z771⟩,⟨Z1574,(R Z5453 u127 127),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z6128,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,Z7051,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3609,Z7467,(R Z162 u20 20)⟩,⟨Z1025,(R (R Z4783 u76 76) u127 127),Z1025,Z1025⟩,⟨(R u99 Z1850 99),Z5641,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u99 Z2642 99),Z6380,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u71 Z361 71),Z3854,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5055 u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z5812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6628,Z2839,Z2839⟩⟩,⟨⟨Z609,Z4240,Z609,Z609⟩,⟨Z1393,Z5361,Z1393,Z1393⟩,⟨(R (R Z2214 u35 35) u44 44),Z6006,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u121 Z3059 121),Z6905,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z811,Z4540,Z811,Z811⟩,⟨(R u64 Z1626 64),(R Z5496 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2414,Z6178,Z2414,Z2414⟩,⟨Z3412,Z7109,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z259,Z3689,Z7618,Z259⟩,⟨Z1073,(R Z4862 u76 76),Z1073,Z1073⟩,⟨Z1882,(R Z5686 u127 127),Z1882,Z1882⟩,⟨Z2669,Z6430,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),(R Z3988 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z5232 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2031,Z5841,Z2031,Z2031⟩,⟨Z2885,Z6710,Z2885,Z2885⟩⟩,⟨⟨Z653,(R Z4304 u120 120),Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2269 108),Z6044,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3207 126),Z6934,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u84 Z891 84),(R Z4611 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),Z5514,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6226,Z2454,Z2454⟩,⟨Z3455,Z7201,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38474 ok38474)
