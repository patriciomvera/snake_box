import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s27544 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987276057215004) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 1103472077786349576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 828744804203675660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007277)) (node (node (lf 112160656171140) (lf 8043744281021662281772) (lf 112160656171140) (lf 112160656171140)) (node (lf 103916265447573) (lf 137998776467478) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 909831588266197012) (lf 14430036119) (lf 14430036119)) (lf 3211553)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (node (lf 139650796044470) (lf 138002266783818) (lf 139650796044470) (lf 139650796044470)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 237593) (lf 8634031101774372962380) (lf 237593) (lf 237593)) (node (lf 126458200129735) (lf 828752500516749320) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040943847) (lf 111063426596938) (lf 16040943847) (lf 16040943847)) (lf 14362001419))) (node (node (node (lf 1089541) (lf 8412616103305648078876) (lf 1089541) (lf 1089541)) (node (lf 1351104630041640972) (lf 1130525561388253192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 828753600296828940) (lf 1712209) (lf 1712209)) (lf 3187075)) (node (node (lf 5435957257) (lf 7822239241346715402292) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 1130494776941264932) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117010369560772760) (lf 738672809240461334) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3375405)) (node (node (lf 10268876937) (lf 1117019163639726134) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 138004682752110) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 936838889426518052) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342687)) (node (node (lf 8338730055520019054755) (lf 125358553464916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 909823890879496200) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 936856487383924804) (lf 811091) (lf 811091)) (lf 6641602569237720039448))) (node (node (node (lf 11074117765) (lf 1117012564825030684) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 1130525561656688652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 891817189219811340) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 46731190542357) (lf 1117004869854134324) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 138001461329958) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 7453367393773962166294) (lf 120410684874907) (lf 120410684874907)) (lf 3440955)) (node (node (lf 120407060603027) (lf 1117012566838296634) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747322053) (lf 1130534362313244752) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 7453367402570055188518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)) (node (node (lf 15369281669) (lf 17047404630) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 8191237149027105013768) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 909834883848290372) (lf 1859795) (lf 1859795)) (lf 1116992773347000344))) (node (node (node (lf 13490004101) (lf 1116991675177533484) (lf 13490004101) (lf 13490004101)) (node (lf 12550856883) (lf 1130494776001740822) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 7231817312605183361044) (lf 117112149942421) (lf 117112149942421)) (lf 3211543)) (node (node (lf 99516339626117) (lf 17047126068) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150620029098) (lf 1130534359763107882) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 192420910907470) (lf 7453250302382673575962) (lf 192420910907470) (lf 192420910907470)) (lf 3490121)) (node (node (lf 121506572230797) (lf 116561655005256) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 6272568599774962565128) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234498218) (lf 111063023878218) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3383707)) (node (node (lf 12416508041) (lf 128658296356966) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104516) (lf 5682263784414951669772) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 17114783975) (lf 119856968712216)))) (node (node (node (node (lf 286731) (lf 8412526031313100505116) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 1130496974085505032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 7674521151578461880332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941693)) (node (node (lf 139275) (lf 8486484153190006341676) (lf 139275) (lf 139275)) (node (lf 9002857885867424759956) (lf 1130494776270176282) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868629) (lf 7674728321559367811092) (lf 16711868629) (lf 16711868629)) (lf 3195173)) (node (node (lf 963870386017198226) (lf 117659958689846) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 5033746499) (lf 16443179112) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 7305676355290286866468) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 828753600028393480) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017663206) (lf 107764488405060) (lf 139654017663206) (lf 139654017663206)) (lf 15704342539))) (node (node (node (lf 4630585349) (lf 1117004868243521564) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1103463281961631756) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252525584) (lf 7231889365801174908940) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3260675)) (node (node (lf 1812111379) (lf 8043618184630142189620) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 134702523777060) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 747680008495218710) (lf 52232909905947) (lf 52232909905947)) (lf 3522861)) (node (node (lf 1269787) (lf 8043681238323460374586) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1130514570432561222) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 909823892892762150) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 10773132750418740527108) (lf 17047388244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399365) (lf 909828288926007304) (lf 14027399365) (lf 14027399365)) (node (lf 2023669) (lf 108864402686022) (lf 2023669) (lf 2023669)) (lf 7895981166252251250712))) (node (node (node (lf 13221798021) (lf 128653330300956) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 134702523645972) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 7453367388276404027404) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 83418980732527781374738436) (lf 1117009267900710964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116994424628740248) (lf 1130514568285077542) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224362949183415074970) (lf 7674755344256643710998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 14698373275) (lf 128655343566906) (lf 14698373275) (lf 14698373275)) (node (lf 117111478853765) (lf 5682227753418909384712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 909818391173873702) (lf 1925227) (lf 1925227)) (lf 3482023)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 8191246156226359771144) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040053) (lf 8191264204709729747014) (lf 2040053) (lf 2040053)) (lf 7822320290746845429784))) (node (node (node (lf 221195) (lf 102266124582956) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 134702523662358) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 7453223277486374420500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231)) (node (node (lf 6641530511650192507012) (lf 1144042960293019700) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227823600260169882) (lf 134703463399494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587351) (lf 909828290133966874) (lf 17114587351) (lf 17114587351)) (lf 3342667)) (node (node (lf 990878240020267148) (lf 1117009269242888264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687948871) (lf 7674521149379438624776) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726117) (lf 909834888680128580) (lf 15906726117) (lf 15906726117)) (lf 918828887084204043)) (node (node (lf 12416589961) (lf 17047568490) (lf 12416589961) (lf 12416589961)) (node (lf 121510062301387) (lf 792714907673067532) (lf 121510062301387) (lf 121510062301387)) (lf 16577781943) (lf 128653061865496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822239228152575868956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 134702926200840) (lf 102266125508770) (lf 102266125508770)) (node (lf 6376005711) (lf 828747003226963980) (lf 6376005711) (lf 6376005711)) (lf 140204310388927)) (node (node (lf 647179) (lf 17047060524) (lf 647179) (lf 647179)) (node (lf 1499191) (lf 134702926348314) (lf 1499191) (lf 1499191)) (node (lf 16711868569) (lf 8191264177221939052564) (lf 16711868569) (lf 16711868569)) (lf 3227943)) (node (node (lf 1677910025) (lf 8634058111277509328950) (lf 1677910025) (lf 1677910025)) (node (lf 14161584323) (lf 134703463514182) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 96768029949988) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835)) (node (node (lf 11476967587) (lf 17047322700) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 747672311913824264) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906513073) (lf 1071965575314260038) (lf 15906513073) (lf 15906513073)) (lf 6346382606463792283672))) (node (node (node (lf 2483200005) (lf 8412670146501176623132) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 1130488178260787212) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027423944) (lf 765688909446594572) (lf 14027423944) (lf 14027423944)) (lf 3514795)) (node (node (lf 10134659219) (lf 7822320306140008218676) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1130514568150859812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224209946) (lf 909823891819020310) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473717)) (node (node (lf 50031738707987) (lf 8633995063081749282874) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681115941660810297348) (lf 138001997692998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 909828290939273254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231)) (node (node (lf 15369281699) (lf 1117021364676280404) (lf 15369281699) (lf 15369281699)) (node (lf 936859236700815496) (lf 891817188951375880) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007219) (lf 111063425941578) (lf 2007219) (lf 2007219)) (lf 7527082313574408159256))) (node (node (node (lf 581639) (lf 1117018062383251484) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1130514567077117972) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 828744804740546580) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 99516339626131) (lf 1117010367412355124) (lf 99516339626131) (lf 99516339626131)) (node (lf 172627285393434) (lf 134701986955306) (lf 172627285393434) (lf 172627285393434)) (node (lf 14832853149) (lf 936831192845123606) (lf 14832853149) (lf 14832853149)) (lf 3342661)) (node (node (lf 1946378261) (lf 1117019163908161594) (lf 1946378261) (lf 1946378261)) (node (lf 125907840311429) (lf 5682263782215928414216) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545428901930) (lf 96768432603178) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473779)) (node (node (lf 10847144912192639614982) (lf 17047437402) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128657491853515) (lf 8191264170624869285896) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023543) (lf 936857581124190278) (lf 2023543) (lf 2023543)) (lf 8412634115505134338072))) (node (node (node (lf 42334217805837) (lf 7822338316140471222316) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 1130511268676403222) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672278) (lf 792727002838024212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244315)) (node (node (lf 7822230220957683957892) (lf 7822320307239519846454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058221) (lf 16443113576) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 7305793443383040573466) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 990895282651824268) (lf 126457259802696) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 7231817306008113594376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941709) (lf 936857585956028486) (lf 1941709) (lf 1941709)) (lf 12214255627)) (node (node (lf 101166211170440) (lf 1144042963514245220) (lf 101166211170440) (lf 101166211170440)) (node (lf 121509793849485) (lf 7305577262904345001996) (lf 121509793849485) (lf 121509793849485)) (lf 136905708437688) (lf 1117019161626460184)))) (node (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (node (lf 128655344099490) (lf 1130514566271811592) (lf 128655344099490) (lf 128655344099490)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (lf 1148555360443678910)) (node (node (lf 1140957193) (lf 1117021361991925804) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759362289702) (lf 1130514567479771162) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711753881) (lf 7453178242589612261398) (lf 16711753881) (lf 16711753881)) (lf 3162411)) (node (node (lf 101715094462613) (lf 128655075131446) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 138002669486160) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260036) (lf 7453376408669798318116) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539291)) (node (node (lf 12013854883) (lf 117661971955796) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 7305676339897124077576) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973613744) (lf 1071967774337515594) (lf 15973613744) (lf 15973613744)) (lf 8412417942723020161048))) (node (node (node (lf 10000343173) (lf 8043744272225569259548) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 138000521592844) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 882806691430170636) (lf 6107619411) (lf 6107619411)) (lf 3227913)) (node (node (lf 14161207443) (lf 8633977045384704884788) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 138000521805862) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733439179) (lf 101165136936982) (lf 121510733439179) (lf 121510733439179)) (lf 3408183)) (node (node (lf 10537361555) (lf 117660227125306) (lf 10537361555) (lf 10537361555)) (node (lf 125907571876035) (lf 1130534361910591562) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 1071957877524906022) (lf 131407143297191) (lf 131407143297191)) (lf 3309929)) (node (node (lf 11611185285) (lf 125358687682646) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1071961174046523400) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 7453376426261984362564) (lf 2023603) (lf 2023603)) (lf 1116991673835356184))) (node (node (node (lf 9740205138888510980100) (lf 1144042958682406940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 1130488178931875862) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 6051225691885624573972) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178773)) (node (node (lf 117108525703317) (lf 125356405981236) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916399583387) (lf 1130511270018580522) (lf 103916399583387) (lf 103916399583387)) (node (lf 995415378645057692) (lf 828753601236353050) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260743)) (node (node (lf 1279038238836817932) (lf 112163608428616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 7305577260705321746440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962059) (lf 7453367404769078444074) (lf 131407411962059) (lf 131407411962059)) (lf 3449251)) (node (node (lf 11879637157) (lf 1144042962843156570) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 936823496263729160) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 1071967769371410506) (lf 17114800375) (lf 17114800375)) (lf 8412670144302153367576))) (node (node (node (lf 95118293049477) (lf 7896161321232462676012) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 1130517865746268182) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134423) (lf 909828289731313684) (lf 14430134423) (lf 14430134423)) (lf 3440925)) (node (node (lf 10256632912558071889926) (lf 7822338321638029361206) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819325111) (lf 16845881528) (lf 12819325111) (lf 12819325111)) (node (lf 15772459235) (lf 891797395594592282) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 1564823) (lf 1117018065336041544) (lf 1564823) (lf 1564823)) (node (lf 127008023044291) (lf 693629116385280008) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 111062486417482) (lf 15906480301) (lf 15906480301)) (lf 13690830859)) (node (node (lf 32438747504683) (lf 1130480481410842632) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 666609717644263436) (lf 114912724033677) (lf 114912724033677)) (lf 2056379) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 155653) (lf 6715425576528734748700) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1130493675550572552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 855766401967898636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007261)) (node (node (lf 112161729912964) (lf 117659287601196) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973625493) (lf 1103512760656707606) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650839) (lf 104463537602580) (lf 16577650839) (lf 16577650839)) (lf 3244321)) (node (node (lf 12282175639) (lf 8634031089679745056822) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 134704134553680) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7305658340891777351716) (lf 15772442819) (lf 15772442819)) (lf 3424597)) (node (node (lf 204817) (lf 1117009269511323724) (lf 204817) (lf 204817)) (node (lf 126458200121538) (lf 7453223270889304653832) (lf 126458200121538) (lf 126458200121538)) (node (lf 17114718443) (lf 12752191592) (lf 17114718443) (lf 17114718443)) (lf 14630469643))) (node (node (node (lf 872488965) (lf 1117002669220233244) (lf 872488965) (lf 872488965)) (node (lf 164929764360204) (lf 134699302060040) (lf 164929764360204) (lf 164929764360204)) (node (lf 44535523156041) (lf 7453232280287582666764) (lf 44535523156041) (lf 44535523156041)) (lf 3195139)) (node (node (lf 663569) (lf 8043600170231632674868) (lf 663569) (lf 663569)) (node (lf 101717107957911) (lf 1130496975964553252) (lf 101717107957911) (lf 101717107957911)) (node (lf 136353804779672) (lf 828753600967917590) (lf 136353804779672) (lf 136353804779672)) (lf 3440941)) (node (node (lf 12416393365) (lf 1117021362663014454) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 1103496271069052996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 828755801064947750) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 96766150901768) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 107764891058244) (lf 811059) (lf 811059)) (lf 6715389545532692463640))) (node (node (node (lf 13221601413) (lf 1144034162589253660) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1130534357749841932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 909831587729326092) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 1130511269750145062) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 7674728322658879438870) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473723)) (node (node (lf 120409073885339) (lf 1144034164602519610) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840344261) (lf 138003608305758) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 7453376409769309945894) (lf 57731273498697) (lf 57731273498697)) (lf 3539307)) (node (node (lf 125905692565637) (lf 1117018066275565654) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 882780300735184904) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 936856481612562500) (lf 1859763) (lf 1859763)) (lf 102264782405656))) (node (node (node (lf 13490135177) (lf 8043600165833586163756) (lf 13490135177) (lf 13490135177)) (node (lf 12282388643) (lf 1130496975025029142) (lf 12282388643) (lf 12282388643)) (node (lf 14832804037) (lf 7305604288900155785236) (lf 14832804037) (lf 14832804037)) (lf 3227927)) (node (node (lf 117108525670533) (lf 8634103146174271488052) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 16443179184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 8191120065332397817882) (lf 140202699612375) (lf 140202699612375)) (lf 3162443)) (node (node (lf 103914386137229) (lf 8412670170690432434248) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630151028807) (lf 828744803935240200) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234301610) (lf 111063426531402) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10200743947)) (node (node (lf 12416589989) (lf 16644882534) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104460) (lf 6051198665889813790732) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17114783959) (lf 1117012564556595224)))) (node (node (node (node (lf 286739) (lf 8486313007608072929308) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 134701986676744) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 6051225687487578062860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1810621)) (node (node (lf 385041) (lf 125355869110316) (lf 385041) (lf 385041)) (node (lf 9002839869819446395028) (lf 1130496975293464602) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150809) (lf 7674737328758622568468) (lf 14430150809) (lf 14430150809)) (lf 3309861)) (node (node (lf 1253401) (lf 1117010367546572854) (lf 1253401) (lf 1253401)) (node (lf 6644359235) (lf 134706147819630) (lf 6644359235) (lf 6644359235)) (node (lf 57731139264549) (lf 7453250307880231714852) (lf 57731139264549) (lf 57731139264549)) (lf 3359063)) (node (node (lf 2885984291) (lf 125358016593996) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 7305658325498614562824) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960209) (lf 909835988728627270) (lf 16040960209) (lf 16040960209)) (lf 2031627))) (node (node (node (lf 1409392645) (lf 7896161312436369653788) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059301) (lf 1130484879725854732) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 7305676342096147333132) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3293443)) (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 134702926430244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 792727002972241942) (lf 52232909840411) (lf 52232909840411)) (lf 3375413)) (node (node (lf 32437539397651) (lf 109963645616186) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412128261) (lf 1130517868967493702) (lf 46734412128261) (lf 46734412128261)) (node (lf 56631493189671) (lf 104465954029606) (lf 56631493189671) (lf 56631493189671)) (lf 3506533)) (node (node (lf 10773348923200854310916) (lf 8634103163766457532500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 936849886690279432) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056437) (lf 1071965575716913222) (lf 2056437) (lf 2056437)) (lf 8043555118842196099096))) (node (node (node (lf 73735) (lf 16644276252) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 138001058529300) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 7453376395475658784780) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 86321931657363) (lf 8043744285419708792884) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 1130517866820010022) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 8191264178321450680342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567)) (node (node (lf 120409073868947) (lf 16644522042) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907571875973) (lf 792710509358055432) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 8781559997477323096102) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)) (node (node (lf 56628540203047) (lf 126458467762266) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 891787499989942280) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 909835983359918150) (lf 2007269) (lf 2007269)) (lf 109961363914776))) (node (node (node (lf 352267) (lf 1116994973712465964) (lf 352267) (lf 352267)) (node (lf 6863008549520194945170) (lf 138001058545686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 6272640663966070390804) (lf 1761367) (lf 1761367)) (lf 3522841)) (node (node (lf 7822122132367603810436) (lf 8043618185729653817398) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685107381) (lf 138001998282822) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790294) (lf 936849887898239002) (lf 139652943790294) (lf 139652943790294)) (lf 3375437)) (node (node (lf 990895282651873428) (lf 117661166649416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98530627489893313900199942) (lf 675614717875765256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726093) (lf 936856486444400708) (lf 15906726093) (lf 15906726093)) (lf 11543085067)) (node (node (lf 828759099600830600) (lf 2081016) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082829) (lf 828743704692031500) (lf 114912724082829) (lf 114912724082829)) (lf 16577650871) (lf 16644243480)))) (node (node (node (node (lf 1204357) (lf 7896026204447548293148) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 138001461084168) (lf 128654404575394) (lf 128654404575394)) (node (lf 7449747535) (lf 855768600991186956) (lf 7449747535) (lf 7449747535)) (lf 140204310257855)) (node (node (lf 385031) (lf 1117018063456993324) (lf 385031) (lf 385031)) (node (lf 30239992635415) (lf 138001461231642) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711852233) (lf 909808495569223700) (lf 16711852233) (lf 16711852233)) (lf 3260711)) (node (node (lf 1677893641) (lf 1117012566569861174) (lf 1677893641) (lf 1677893641)) (node (lf 15235326147) (lf 138001998397510) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 909828290805055524) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987)) (node (node (lf 12013838499) (lf 1117018065604477004) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 8781397851398063046664) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973843152) (lf 936859785516154954) (lf 15973843152) (lf 15973843152)) (lf 6715317487938654404632))) (node (node (node (lf 4630683653) (lf 8486457122796149047324) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 1130494775330652172) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 8781415867995595816972) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1130525563267301412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 882806692101259286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506485)) (node (node (lf 10404224881745549475850) (lf 1117004870256787514) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97926681115943860034904068) (lf 1130534361642156102) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214755541699262988326) (lf 936849888703545382) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)) (node (node (lf 125905692565667) (lf 119861129461846) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 909831587460890632) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1071967774740168778) (lf 2056439) (lf 2056439)) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 8634112140179386712092) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 134700107366420) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 7453160227091591118868) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 117108525670547) (lf 119858847760436) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 138000521838634) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 7231862351899992031258) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 1946378253) (lf 1117021362931449914) (lf 1946378253) (lf 1946378253)) (node (lf 125908377182341) (lf 6124985639985762959368) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 909828291207708714) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 1117018066544001114) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173263995074) (lf 909801898499457032) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7986798679) (lf 999907975907491910) (lf 7986798679) (lf 7986798679)) (lf 8633995044390051610648))) (node (node (node (lf 80999653353768227677749252) (lf 112161729380396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 1130512368188047382) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419007622332438) (lf 7453250299084138692628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277083)) (node (node (lf 7822230220957885309060) (lf 109963377180726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058205) (lf 16845766760) (lf 12685058205) (lf 12685058205)) (node (lf 6778806339) (lf 7674728324857902694426) (lf 6778806339) (lf 6778806339)) (lf 3539277)) (node (node (lf 1269911) (lf 128656283091016) (lf 1269911) (lf 1269911)) (node (lf 118210990497987) (lf 7305604282303086018568) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941677) (lf 108863463161926) (lf 1941677) (lf 1941677)) (lf 981886979388424203)) (node (node (lf 101166882275464) (lf 139654621593700) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871693) (lf 7453151215494289850380) (lf 130305886871693) (lf 130305886871693)) (lf 2089211) (lf 1117021360649748504)))) (node (node (node (node (lf 1597587) (lf 1116994972638724124) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1103496267042521096) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (lf 1148555360443547838)) (node (node (lf 139277) (lf 1144042959756148780) (lf 139277) (lf 139277)) (node (lf 1396180759362289686) (lf 1130525562596212762) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136353804878024) (lf 693636812966674454) (lf 136353804878024) (lf 136353804878024)) (lf 3195179)) (node (node (lf 10268893333) (lf 16644489270) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 138003609010270) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 7674737337554715590692) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162463)) (node (node (lf 15235080355) (lf 1117010369559838804) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530700077023300) (lf 7453250292487068925960) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15839396016) (lf 114361558171728) (lf 15839396016) (lf 15839396016)) (lf 8486204919017992585240))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 138001461116940) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 891813890684928012) (lf 5839151171) (lf 5839151171)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 1144024268595068980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 134702523793446) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 909831588400414742) (lf 121510733373595) (lf 121510733373595)) (lf 3522871)) (node (node (lf 12550643867) (lf 1117010367815008314) (lf 12550643867) (lf 12550643867)) (node (lf 117111747289283) (lf 1130525566220091472) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 891817190964641830) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342697)) (node (node (lf 15369347237) (lf 126458199326806) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 7305793433487435923464) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 7674737355146901635140) (lf 2056419) (lf 2056419)) (lf 7527091320773662916632))) (node (node (node (lf 9740205143286557491204) (lf 7822230229749414133804) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550840499) (lf 1103472078725873686) (lf 12550840499) (lf 12550840499)) (node (lf 186922681532436) (lf 6125012668180596998164) (lf 186922681532436) (lf 186922681532436)) (lf 3195157)) (node (node (lf 99516071190661) (lf 126455917625396) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276715) (lf 1130512369530224682) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 7453232287984164061210) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 86322065875085) (lf 1117004871196311624) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 7453151213295266594824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411962027) (lf 7453376411968333201450) (lf 131407411962027) (lf 131407411962027)) (lf 3187075)) (node (node (lf 12416508069) (lf 128658162139236) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 999873891047030792) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 999913473465630800) (lf 16712130791) (lf 16712130791)) (lf 8486457120597125791768))) (node (node (node (lf 112710479093893) (lf 116559775957036) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915996995749) (lf 1103503964563554326) (lf 103915996995749) (lf 103915996995749)) (node (lf 14967038151) (lf 936849887495585812) (lf 14967038151) (lf 14967038151)) (lf 3490077)) (node (node (lf 10256777027746147745798) (lf 7896125297933001785398) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200551866551) (lf 134703329247300) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 7674755346455666966554) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 1826967) (lf 8634112164368642523208) (lf 1826967) (lf 1826967)) (node (lf 117661167575234) (lf 6125057697579801018376) (lf 117661167575234) (lf 117661167575234)) (node (lf 1957999) (lf 114361021300816) (lf 1957999) (lf 1957999)) (lf 1026932871938015243)) (node (node (lf 58827831877675) (lf 1103464381204840456) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 8781316788803793485836) (lf 121510062301325) (lf 121510062301325)) (lf 2056429) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 286725) (lf 7822230220953321111580) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 1103473177297993736) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707800064226900869260) (lf 7231799293808627335180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007229)) (node (node (lf 112161730035853) (lf 1117010366875484204) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915996881045) (lf 1130534358420930582) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 7305793440084505690132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277089)) (node (node (lf 118209782161559) (lf 1117009268034928694) (lf 118209782161559) (lf 118209782161559)) (node (lf 4765294659) (lf 134705074077790) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 7453232293481722200100) (lf 15772442787) (lf 15772442787)) (lf 3473749)) (node (node (lf 158331553644560) (lf 117661435084876) (lf 158331553644560) (lf 158331553644560)) (node (lf 1646665) (lf 7674584199774221926408) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 909834889216999492) (lf 17114718439) (lf 17114718439)) (lf 15301640203))) (node (node (node (lf 1409359877) (lf 112160655638556) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 1103512759717183496) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 747674510937079820) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227907)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 134701986906148) (lf 105015777091751) (lf 105015777091751)) (node (lf 136353670561944) (lf 7231871356900223533078) (lf 136353670561944) (lf 136353670561944)) (lf 3457325)) (node (node (lf 12416393353) (lf 1144042960427237430) (lf 12416393353) (lf 12416393353)) (node (lf 55530505183301) (lf 134703328591940) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 7453250308979743342630) (lf 61029942616135) (lf 61029942616135)) (lf 3375461)) (node (node (lf 55528894275619) (lf 128657088397396) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614601) (lf 882806691161735176) (lf 114912455614601) (lf 114912455614601)) (node (lf 679987) (lf 909835989131280454) (lf 679987) (lf 679987)) (lf 7527046284777389129752))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1130485979774369812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 999903580276899852) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 46732801187861) (lf 8412670159695316156468) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614280857) (lf 1130512369261789222) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675162) (lf 7453376400973216923670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506491)) (node (node (lf 12550627475) (lf 125356808634426) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 1130534363252768862) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059760200) (lf 891803992664358950) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3244399)) (node (node (lf 125906229436549) (lf 1117019165787209814) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 7453376393276635529224) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 999906876395864132) (lf 1728691) (lf 1728691)) (lf 1116994972370288664))) (node (node (node (lf 109961364447364) (lf 100067101294636) (lf 109961364447364) (lf 109961364447364)) (node (lf 12282388627) (lf 134701986791446) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 7674539170375017906196) (lf 14832803989) (lf 14832803989)) (lf 3277079)) (node (node (lf 117110136348821) (lf 8634112153373526245428) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150619963546) (lf 16845881520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070935) (lf 909823892087455770) (lf 14967070935) (lf 14967070935)) (lf 3195211)) (node (node (lf 121506572181645) (lf 8486457146985404858440) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 7305586267904576503816) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224435015574619766954) (lf 12752126056) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 10469212171)) (node (node (lf 11879620745) (lf 17047535718) (lf 11879620745) (lf 11879620745)) (node (lf 1495237412451287052) (lf 6124985642184786214924) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17114783927) (lf 125354526933016)))) (node (node (node (node (lf 548883) (lf 1116991674103791644) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 138000521560072) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 6125012663782550487052) (lf 5436465227) (lf 5436465227)) (lf 1126034063100707004)) (node (node (lf 647185) (lf 128654404042796) (lf 647185) (lf 647185)) (node (lf 9002857884217955877012) (lf 138000521707546) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868617) (lf 891794097059708948) (lf 16711868617) (lf 16711868617)) (lf 3162407)) (node (node (lf 1677910037) (lf 119858981978166) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 138004682702958) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 7674611236765148987428) (lf 57731139018789) (lf 57731139018789)) (lf 3408215)) (node (node (lf 2886000675) (lf 128656551526476) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 7453232278088559411208) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960177) (lf 936857586492899398) (lf 16040960177) (lf 16040960177)) (lf 2080779))) (node (node (node (lf 2483134469) (lf 8043735265026314502172) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1103464381473275916) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010118275088) (lf 7453250294686092181516) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3318163)) (node (node (lf 3422740499) (lf 8486340042399976734772) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 138001461313572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 828755799991205910) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391797)) (node (node (lf 50029725442067) (lf 8633977048683239768122) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926090784102505085681668) (lf 1130525565549002822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 882806693175001126) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 11611185315) (lf 1117018066141347924) (lf 11611185315) (lf 11611185315)) (node (lf 13490495625) (lf 101164197412872) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 936859785918808138) (lf 2007267) (lf 2007267)) (lf 94568200896536))) (node (node (node (lf 188423) (lf 17046929436) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 138001461182484) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 891789699013197836) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 1130525563401519142) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 909809595080851478) (lf 14832853205) (lf 14832853205)) (lf 3195205)) (node (node (lf 981886983818403986) (lf 17047175226) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377247941) (lf 828739306377019400) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 936839988938145830) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391859)) (node (node (lf 10846928735012479320070) (lf 128657491050586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119860459299010) (lf 8781541966586139164680) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007253) (lf 8781560015069509140550) (lf 2007253) (lf 2007253)) (lf 1117002668951797784))) (node (node (node (lf 614411) (lf 7822320301741961707564) (lf 614411) (lf 614411)) (node (lf 169328347856932) (lf 134702926315542) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 828753600833699860) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 7822230220957885309074) (lf 102266795671606) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107373) (lf 134705074012254) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 909831588668850202) (lf 1859683) (lf 1859683)) (lf 3440973)) (node (node (lf 990895282651873420) (lf 119860189937736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 6125012661583527231496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 107763951534148) (lf 15906726061) (lf 15906726061)) (lf 12080021515)) (node (node (lf 101166882275492) (lf 1117019166726733924) (lf 101166882275492) (lf 101166882275492)) (node (lf 121509793849541) (lf 855765302456254476) (lf 121509793849541) (lf 121509793849541)) (lf 9372063017957162926262) (lf 17046896664)))) (node (node (node (node (lf 1335429) (lf 8633895967397272535068) (lf 1335429) (lf 1335429)) (node (lf 128655344107691) (lf 1103489669972656136) (lf 128655344107691) (lf 128655344107691)) (node (lf 5302214727) (lf 7231817308207136849932) (lf 5302214727) (lf 5302214727)) (lf 140203773386943)) (node (node (lf 647215) (lf 1144039661221216300) (lf 647215) (lf 647215)) (node (lf 65424633159703) (lf 1130511268944838682) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295834777) (lf 8781559987581718446100) (lf 14295834777) (lf 14295834777)) (lf 3309863)) (node (node (lf 1261021641035644936) (lf 125356540198966) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13624729795) (lf 134703731949642) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 909831589339938852) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473755)) (node (node (lf 15235063971) (lf 1117019165116121164) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 792727002032717832) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973843120) (lf 999910180299456586) (lf 15973843120) (lf 15973843120)) (lf 6862891440528599253016))) (node (node (node (lf 4630814725) (lf 8634031075386093895708) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1130496974353940492) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 909823891147931660) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 12013707411) (lf 8412616116499787612212) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 134701181108260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 909828289865531414) (lf 122610379350219) (lf 122610379350219)) (lf 3522869)) (node (node (lf 10404368996933625331722) (lf 116560715481146) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 112713432342723) (lf 1130525565817438282) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526599) (lf 999900283486847014) (lf 131407143526599) (lf 131407143526599)) (lf 3211625)) (node (node (lf 125906229436579) (lf 1117012568717344854) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 936853185225162760) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 114361960824912) (lf 2023651) (lf 2023651)) (lf 8412526029114077249560))) (node (node (node (lf 9739988966106397196292) (lf 1117019161894895644) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959857203) (lf 137998642249748) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 7674521155976508391444) (lf 186922681647172) (lf 186922681647172)) (lf 3293455)) (node (node (lf 117110136283283) (lf 8486484157588052852788) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 134702523826218) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 7453223280784909303834) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 15944730714125) (lf 1144042960695672890) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 6272559592575707807752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13355938164155175485482) (lf 909831589742592042) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539315)) (node (node (lf 15503646887) (lf 8634112174264247173210) (lf 15503646887) (lf 15503646887)) (node (lf 128657491845314) (lf 8781559980984648679432) (lf 128657491845314) (lf 128657491845314)) (node (lf 7986798647) (lf 8191291228506517274698) (lf 7986798647) (lf 7986798647)) (lf 1117004867975086104))) (node (node (node (lf 81000833945388945089052676) (lf 1117004869317263404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 169328347742228) (lf 1130514567211335702) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967038163) (lf 765693307493105684) (lf 14967038163) (lf 14967038163)) (lf 3326235)) (node (node (lf 1237015) (lf 8412616117599299239990) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 138004682637422) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 882790196339834906) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 1564827) (lf 16644636744) (lf 1564827) (lf 1564827)) (node (lf 127007083520195) (lf 7453178234893030866952) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676941) (lf 936859784979284042) (lf 15906676941) (lf 15906676941)) (lf 13422362635)) (node (node (lf 101166882259080) (lf 1117021365884239974) (lf 101166882259080) (lf 101166882259080)) (node (lf 121510062301381) (lf 7674512144379207122956) (lf 121510062301381) (lf 121510062301381)) (lf 2056427) (lf 1144042958413971480)))) (node (node (node (node (lf 1597603) (lf 7822320292945868685340) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1130517864806744072) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 6272631652368769122316) (lf 7449731143) (lf 7449731143)) (lf 1148555359906676926)) (node (node (lf 5435957261) (lf 139654621134892) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759362191382) (lf 137999044902938) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 117661972889752) (lf 792723704437309462) (lf 117661972889752) (lf 117661972889752)) (lf 3244331)) (node (node (lf 10268893321) (lf 17047142454) (lf 10268893321) (lf 10268893321)) (node (lf 15235375299) (lf 16443228264) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 7674755351953225105444) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277151)) (node (node (lf 12013887651) (lf 119860995244116) (lf 12013887651) (lf 12013887651)) (node (lf 12101532530700077006856) (lf 7674611221371986198536) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 974931) (lf 130854232637544) (lf 974931) (lf 974931)) (lf 8633778871607937433624))) (node (node (node (lf 13221568645) (lf 1117010365801742364) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1130512367516958732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 909828289194442764) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 1220629) (lf 112162266251316) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 138001058676774) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 104463671820310) (lf 122610245066955) (lf 122610245066955)) (lf 3359035)) (node (node (lf 14698127515) (lf 119859250413626) (lf 14698127515) (lf 14698127515)) (node (lf 125907840311491) (lf 134704133898320) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 909831589474156582) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 12148056197) (lf 128657222615126) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 7453367386077380771848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 8191246189211708604484) (lf 2056403) (lf 2056403)) (lf 7822239225953552613400))) (node (node (node (lf 9740205143287027277830) (lf 98967589650476) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148170915) (lf 1130493676490096662) (lf 12148170915) (lf 12148170915)) (node (lf 14295916741) (lf 828747003763834900) (lf 14295916741) (lf 14295916741)) (lf 3227925)) (node (node (lf 117108257235077) (lf 128654940913716) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276699) (lf 1130514568553513002) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312102422495310) (lf 828755800259641370) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3342663)) (node (node (lf 121506572230805) (lf 7896161336625625464904) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 7674512142180183867400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411765419) (lf 891806191687614506) (lf 131407411765419) (lf 131407411765419)) (lf 3219847)) (node (node (lf 12416589991) (lf 16644866148) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 1071931485487693832) (lf 42336231399437) (lf 42336231399437)) (lf 16712130775) (lf 1117009266021662744))) (node (node (node (lf 112711552966797) (lf 8634031084182186917932) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996995733) (lf 1130525562327777302) (lf 103915996995733) (lf 103915996995733)) (node (lf 14967038103) (lf 999900282278887444) (lf 14967038103) (lf 14967038103)) (lf 3522845)) (node (node (lf 10256777044238889312262) (lf 112162400469046) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325179) (lf 134703463465030) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 8191264180520473935898) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 1827007) (lf 139654621364296) (lf 1827007) (lf 1827007)) (node (lf 126457260597442) (lf 6272631650169745866760) (lf 126457260597442) (lf 126457260597442)) (node (lf 61030076833839) (lf 107764891713604) (lf 61030076833839) (lf 61030076833839)) (lf 1053954470104891403)) (node (node (lf 58827026554915) (lf 1103466580228128776) (lf 58827026554915) (lf 58827026554915)) (node (lf 130306155323533) (lf 5682272791614206427148) (lf 130306155323533) (lf 130306155323533)) (lf 2056413) (lf 94568469331996))))) (node (node (node (node (node (lf 548869) (lf 98966515908636) (lf 548869) (lf 548869)) (node (lf 90068884532266470469812234) (lf 1130494775062216712) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854109071898132620) (lf 7453160222693544607756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941725)) (node (node (lf 918828892453707908) (lf 119858310889516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 1130493676758532122) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150857) (lf 7453367392674450538516) (lf 14430150857) (lf 14430150857)) (lf 3326241)) (node (node (lf 14429905047) (lf 8043744286519220420662) (lf 14429905047) (lf 14429905047)) (node (lf 5033730115) (lf 138003608961118) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 7674593222366639472676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133)) (node (node (lf 1335331) (lf 1144031966787190860) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 738665112659066888) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485287) (lf 936856486981271620) (lf 140203773485287) (lf 140203773485287)) (lf 15435874315))) (node (node (node (lf 2483101701) (lf 8633995046589074866204) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 1130534357481406472) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 855777397084340236) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3252619)) (node (node (lf 1543675923) (lf 1116992775226048564) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 138000521789476) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 7453232285785140805654) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 828746454143238280) (lf 7822320309438543102010) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042054213) (lf 1130534361507938372) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 101166882275366) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)) (node (node (lf 55528894341157) (lf 16644735060) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 891813890416492552) (lf 13490512009) (lf 13490512009)) (node (lf 1666396739890462770) (lf 936857586895552582) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 7822194189957278826520))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 134701986775060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 104463000731660) (lf 14430134467) (lf 14430134467)) (lf 3260685)) (node (node (lf 83417800140907063963435012) (lf 8486457135990288580660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 1103492970520854566) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 891795196571336726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522875)) (node (node (lf 14698111123) (lf 126456320278586) (lf 14698111123) (lf 14698111123)) (node (lf 125908377215173) (lf 5460866824533992112136) (lf 125908377215173) (lf 125908377215173)) (node (lf 197919140249672) (lf 8191264187117543702566) (lf 197919140249672) (lf 197919140249672)) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 1117021364810498134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206375243971) (lf 7674737322161552801800) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224480056518695862450) (lf 7674755370644922777670) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7527172385566955733016))) (node (node (node (lf 106507) (lf 1116992774689177644) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 138000521674774) (lf 12550824099) (lf 12550824099)) (node (lf 14295802005) (lf 792723704303091732) (lf 14295802005) (lf 14295802005)) (lf 3293463)) (node (node (lf 117110136283269) (lf 1117021362528796724) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224218816401005428890) (lf 134703329181764) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587355) (lf 104465953931290) (lf 17114587355) (lf 17114587355)) (lf 3260747)) (node (node (lf 846763051944411276) (lf 8634031099575349706824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151012419) (lf 7453160220494521352200) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941739) (lf 891820490170613828) (lf 1941739) (lf 1941739)) (lf 900814488306286603)) (node (node (lf 12416491657) (lf 16644915306) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082885) (lf 6272559594774731063308) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 126454038577176)))) (node (node (node (node (lf 548899) (lf 7527091322972686172188) (lf 548899) (lf 548899)) (node (lf 129205167022243) (lf 134702523547656) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 6272586616372495335436) (lf 5436465223) (lf 5436465223)) (lf 140204310388959)) (node (node (lf 385035) (lf 16644407340) (lf 385035) (lf 385035)) (node (lf 9002857885867424645268) (lf 134702523695130) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430052505) (lf 7674755343157132083220) (lf 14430052505) (lf 14430052505)) (lf 3211559)) (node (node (lf 13745439023113) (lf 8486484158687564480566) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 138001864179780) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 909823892758544420) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359067)) (node (node (lf 11208532131) (lf 16644669516) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 7674593206973476683784) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040730801) (lf 108864000032838) (lf 16040730801) (lf 16040730801)) (lf 139653278367755))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 1130485979237498892) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432137) (lf 7674611223571009454092) (lf 14027432137) (lf 14027432137)) (lf 3326211)) (node (node (lf 5570224147) (lf 1116994974249336884) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 1130512369127571492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 7453250300183650320406) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424565)) (node (node (lf 50031738724379) (lf 112162668904506) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 134703462809670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 891813892429758502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)) (node (node (lf 12148056227) (lf 1117019165652992084) (lf 12148056227) (lf 12148056227)) (node (lf 14027399305) (lf 882809989696618504) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 999910180702109770) (lf 2007251) (lf 2007251)) (lf 6715425574329711493144))) (node (node (node (lf 319495) (lf 8634103132980131954716) (lf 319495) (lf 319495)) (node (lf 1450157) (lf 1130512368053829652) (lf 1450157) (lf 1450157)) (node (lf 8043744303020015894674) (lf 1071933684510949388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 117108257235091) (lf 8634040095779488186420) (lf 117108257235091) (lf 117108257235091)) (node (lf 172627285393450) (lf 1130534359494672422) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832853197) (lf 8781559988681230073878) (lf 14832853197) (lf 14832853197)) (lf 3227973)) (node (node (lf 1286173) (lf 1117018064396517434) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 7453115184498247565320) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 909823893161197610) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424627)) (node (node (lf 10847144907794593103878) (lf 16644784218) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128656552321218) (lf 7674755336560062316552) (lf 128656552321218) (lf 128656552321218)) (node (lf 2007221) (lf 8191291226307494019142) (lf 2007221) (lf 2007221)) (lf 112160387203096))) (node (node (node (lf 1155085) (lf 109962706092076) (lf 1155085) (lf 1155085)) (node (lf 169328347856916) (lf 138001461198870) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672326) (lf 7453232284685629177876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195163)) (node (node (lf 7822230218758660702340) (lf 1116994974383554614) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107357) (lf 138003608895582) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 104463940255770) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 828747002958528520) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941733) (lf 909835988191756358) (lf 1941733) (lf 1941733)) (lf 981884780365135883)) (node (node (lf 96768164659336) (lf 1117021365750022244) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (lf 16712130745) (lf 1117018062114816024)))) (node (node (node (node (lf 1597573) (lf 1116992773615435804) (lf 1597573) (lf 1597573)) (node (lf 1053944578930204834) (lf 1103492968507588616) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989323) (lf 7305604284502109274124) (lf 6375989323) (lf 6375989323)) (lf 1148555360443678942)) (node (node (lf 9961593105863934033926) (lf 1117019162968637484) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1396146124410372118) (lf 1130512368456482842) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16711852185) (lf 936830093333495828) (lf 16711852185) (lf 16711852185)) (lf 3326247)) (node (node (lf 84122774184073) (lf 126456051843126) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 138002266832970) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 7453367401470543560740) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 11476983971) (lf 1117021364139409484) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 828755799051681800) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723101360) (lf 111063023288394) (lf 130857723101360) (lf 130857723101360)) (lf 85772107743256))) (node (node (node (lf 9463472261) (lf 1117009266290098204) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 134701986709516) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 96766419337228) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 14161191059) (lf 8486403092794760036404) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 1130534359360454692) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 936849887629803542) (lf 122610379350171) (lf 122610379350171)) (lf 3359031)) (node (node (lf 10404369013426299748362) (lf 1117009268303364154) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 117111478853827) (lf 134703731245130) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941383) (lf 101166210678822) (lf 135805726941383) (lf 135805726941383)) (lf 3228009)) (node (node (lf 12148121765) (lf 1144034166481567830) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 104462732296200) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 130854635290728) (lf 2023635) (lf 2023635)) (lf 8486313005409049673752))) (node (node (node (lf 79791760533807327459983364) (lf 1117021360918183964) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 1130534358286712852) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647124) (lf 675621314945531924) (lf 186922681647124) (lf 186922681647124)) (lf 3326223)) (node (node (lf 99516339658901) (lf 1117012566435643444) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916399648939) (lf 138001461362730) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738461) (lf 738675008263716890) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 1946329101) (lf 8043699260418551283784) (lf 1946329101) (lf 1946329101)) (node (lf 7822338331541218279556) (lf 828743704423596040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407546245323) (lf 104465013997610) (lf 131407546245323) (lf 131407546245323)) (lf 3252619)) (node (node (lf 126456052375714) (lf 1117019166055645274) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 8191291192222633558024) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 936859780147445834) (lf 7986667575) (lf 7986667575)) (lf 116558433779736))) (node (node (node (lf 81000834017446539126980612) (lf 1144026467081486380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 1103496267982045206) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134471) (lf 882806691967041556) (lf 14430134471) (lf 14430134471)) (lf 3375389)) (node (node (lf 47832447000599) (lf 8633977046484216512566) (lf 47832447000599) (lf 47832447000599)) (node (lf 851282596235411612) (lf 16443228344) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15504023779) (lf 7674737332057157451802) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 1826971) (lf 17047289928) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 7674539163777948139528) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 999910179762585674) (lf 15906676909) (lf 15906676909)) (lf 1026930672914726923)) (node (node (lf 1400875) (lf 139654621642858) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 8191020978444014092300) (lf 130306155323589) (lf 130306155323589)) (lf 2056411) (lf 6641602571436743295004)))) (node (node (node (node (lf 106663500726404) (lf 109961632350236) (lf 106663500726404) (lf 106663500726404)) (node (lf 164929764409380) (lf 1103503963624030216) (lf 164929764409380) (lf 164929764409380)) (node (lf 7449862223) (lf 7453223273088327909388) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 139273) (lf 7379517383576880857140) (lf 139273) (lf 139273)) (node (lf 105015777091763) (lf 1130534358689366042) (lf 105015777091763) (lf 105015777091763)) (node (lf 136353804877976) (lf 828752501456273430) (lf 136353804877976) (lf 136353804877976)) (lf 3309867)) (node (node (lf 12416393367) (lf 1117018064128081974) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 16845881448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 909817291662245924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 15235113123) (lf 1117012568583127124) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 765686710423339016) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 891820491110137924) (lf 974899) (lf 974899)) (lf 1116978479695626264))) (node (node (node (lf 10000375941) (lf 119857237147676) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 1130514566540247052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 936849886958714892) (lf 14698586323) (lf 14698586323)) (lf 3326217)) (node (node (lf 29139004497941) (lf 8633995059783214399540) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297241) (lf 134702926446630) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 7305793441184017317910) (lf 122610245001371) (lf 122610245001371)) (lf 3391803)) (node (node (lf 102814874558611) (lf 8486484160886587736122) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182403) (lf 138002668781648) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 104464745562150) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441003)) (node (node (lf 15369412773) (lf 16644751446) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 7674728314962298044424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 891820485338775620) (lf 2056371) (lf 2056371)) (lf 100065759117336))) (node (node (node (lf 10268778629) (lf 8633886968994110799916) (lf 10268778629) (lf 10268778629)) (node (lf 12148170899) (lf 1103473178237517846) (lf 12148170899) (lf 12148170899)) (node (lf 14295916693) (lf 855768601528057876) (lf 14295916693) (lf 14295916693)) (lf 3162391)) (node (node (lf 117110136316053) (lf 16644472884) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 1130525563669954602) (lf 105015911211163) (lf 105015911211163)) (node (lf 192420910940238) (lf 7231889373497756303386) (lf 192420910940238) (lf 192420910940238)) (lf 3408201)) (node (node (lf 103914386186381) (lf 8043735289215570313288) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670172896167501956) (lf 666607518621007880) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023324234498250) (lf 936842187961401386) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3416479)) (node (node (lf 11879637129) (lf 17047519332) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 5534689831825006821388) (lf 44535388872717) (lf 44535388872717)) (lf 16712130743) (lf 1117010365533306904))) (node (node (node (lf 94568470126724) (lf 1117009267363840044) (lf 94568470126724) (lf 94568470126724)) (node (lf 99517816152213) (lf 134700241584150) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650887) (lf 882809990501924884) (lf 16577650887) (lf 16577650887)) (lf 3178785)) (node (node (lf 10256777044238822162438) (lf 1117004869988352054) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 134703731900490) (lf 17114325175) (lf 17114325175)) (node (lf 15772475619) (lf 8781559990880253329434) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 122058542629014) (lf 116561923440716) (lf 122058542629014) (lf 122058542629014)) (node (lf 1035945575462789314) (lf 792723703497785352) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1648378493627121710) (lf 108864403341382) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 14227767307)) (node (node (lf 58827831894059) (lf 1130488177992351752) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 792716007184711692) (lf 130305886822541) (lf 130305886822541)) (lf 2056381) (lf 8633850931400998748188))))))
set_option maxRecDepth 524288 in
private def p27544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107c7244e6d829e0612047c08f12ab05d44aa46438bee17d420b841b14ea3844539408f82ea012c2fb85f50bf23afc04f811100aa18d431b875b0eba193432f86431cda023c1248ae515ae396476a8219043628ec00c8073029e0532736c1750222027c0bb8b1b009617dc2fa8e6d149a029c07d846d1626384458b806d082e025a736c175013e05dc58d804b0bee17e475e80b314760534033814f012e105c208841b1d5a2c5a569c011012e39b4311469f8e3e1a7a553c5f50bf22a9c7388ad29d9f064476746cf8eae1b3a36ec6c90db93b562fa85f904520852769c64f012d37ee04b842b1bf61932768c33903693b3e2fa85f9044a085a765cea70c893b1605580f88d7f1d7c35f4ec38dfa1b2432546498d3e1c7c3244eb3846a3a62388c75f0e213a8632a809693ef2a4c4aac17314dd1c063af8700924b095413745ab84aa0b420fcc1f90b562b923fac3d5162d17ee10c8ad68b5707e40ba8a8c83f307e42f985f5049e226a0fcc95513ee05d42fa85f303f224944fb87f50b7e16cc75b85ff0b5616fc2dd85f30bf617d475981d91d8a2a1a3fac9f70be617d4750817902ea296476189ff02221fd2763c25504d927de0fc8a9302e627da0fcc21b1d8e05d472c8ad703f205d410d8e5915ae01ac0b98a6f15f23b2c10e8ae503d2284c0bb8b1b1ce6105c20d84111d462c5a766cb1708322c82765caf9155a078c5724ec98322085a763c2910be617e41808a929d8b0a1c474851b034e27c24fbc5bf0b6617cc2fa8925055e0af44fb4ec383d22a32760c1d915c93af62fb85f91d793afe2fb85f90046009451d8a4d1d7b02cc0ad814c9d770fe40414eb99516152c54c4a21944227fa75bc17905613ad629f85889d6739ac2f985f9060207547224ea584aa3a9234cc75b0d313ac608880549d5f17dc2fa8add1c222b6a756c5f70bea0f4475183d71d57008c03a4ea98eae1a42753c7570c713a961368e3d05a11af63b086bc9d4717dc2fa8e1107a228f41f58b2a9d4317e42f982bb06013a7e3ae86429d3b17dc2fa8a89153214b47088a969d37193404b4e5b8b4e396c3924e99808201fa74bc06b009e063474782030d1e3a563ae869a9d07013c747468d806e01fa316c419083a2ca2310c68d0d2a188431686350db63a0a749c651012d189e04b864d0ca2188431386350dae3a0e74180589d231d5c36b4e8f831a073a72bc5f70bea395a746c30908da0dc2745c54b061212ac1e14e89815605d45454e8780aa000c07c4e858eae198a741c00706d93a062a58a749cff01a40358a8a9cfb1d6c32f4e7b809a399a739c04d004e027c0888e4d80aa025c72686348ce71d1c3394b278bf217d4586c19704310a9e15382a516192bd60c5806b07f20fac5938b39006a0c1c0084acf8a460dc2152c5f90be60a9418042a7959e2bd473e82a71ce608a4570824900d6013c2fc85f302fa2d1472480970ca2189c3488e7a9cfb2bd42fc85f3013e289c0bc83010b7e16cc0f482b09cf7393c73cc2910601397672e868c9ceb1d6c3464e7394860a9c739809b00ce17fc2fd8e7515c209140be817902ea2d145428a9f02a639ec0888e789cf701347248e65012e09240ec8ace9cf307945134e778eba19ba73aca43054e39cc04d8067043617e42fb85f5044a086455b801d005a05d454f815300e61904310866d02fa05e41ea8b45150a2ce405584ab026939ce2ff85fb0bf217d412182471ce3064410c4e6f8eb61b4a736c75d0c9d39ae2fd8594854f0a9c5864e698bf217cc18042a79cb22b842fc85f315ea0c0414882a7054a2a14567804d031a09240f181e9039a2adc513868d004e027c08886210c6a0152733c0971ccb19343108e638cfe0612730c0f900aa397e32f8e5d8eb618d232dc75d0cb5396e3b0874a9cb317e42fa82149caf0fac1e84e558c5a1a52729c695012e18b432a4e518bf217cc15383009c9f06340e64e4d8eb6193252bc14f02a2054c52b8a431c9700fc03f4e498bee17d420d84171c8f2ccc7088b389c8b17d42f985888d77161430c46338c661aea71ece3d0d79390e0cc819b0b8d041608282b08d5b1d7c3564e418b9e09641444e3f832a007a35bc7610d6d38f63b086aa9c77173412d80df051138e621b84569c6f03dc14d474f8e9e169a381c7590e0538d62f985d90c3138ce2ec85f18b9217c2718c4af05a238be38b87230d8938b637f870f8ec21c3a715c5a70e261d643a7446f88de1bfc385c7610e1538a606284569c4f17e417182e51c4b099c1094e2384de18c635986310e0e115a357c7590d5d388600c801b0a0d387e0cf82129c3b10d422a4e1b8026006c1ab4e199c1e385e0c882129c2b064411582109c270c541e64e11862a0f52173c5f905da0b9a707c5f905cd38361be85e706f5382e36c8e098e8e1992703c2eb04b60a1a0cac193032a171a702c5d90bba13aa701c3af00c938064f585e3137d37fe20684289bfb104421484e10dea1c6e3ad871a92ab17cc2fa85f912a937ee3ad86f4944328642558a209bf3173c0df85209be30c3c6f84df7873e37d6186837c874b0e941be4df3875601926f8c3e7079937be1d2837a836b07140da801e9bdb15e42de85af1bd7135c17a860c9bd3135c3064de7832e08426f2c3b70965378e2208443003d378612b82ce9bbf065c0eb4ddd887212b21cdc3650735) (q (ReplayFast.packedGroup 6 0x16cc2fc85bd06de07e45498a8b153a05e40be8391090a296454d846d0c4e07fc49c436f93ee17d42f9858f0b12148c36b8b1f167e05e40be838f15020dbc5a146d7872217d42f985890a46012c2fb86d709b605f42fd811101561fd41b686d90e8e199451c47f5800e003c73246d7839a1b5c58d82a5160d1b5e1c889f70bea17cc2c785890a46012c36b817914ce0dbe055836e8daf17dc2fa8b1908561be43ab86d706da0c0c18487f494cf0734047817f14670a945354a319d4e1be21b7c04b02220dba4fbc1cd011e012c2f985f5151a2b940bc817d1cd6299c57785890ebe0444055852315e62bac1c8841b06df11b407d8e0b06dd1d7e2f985f5159d189e02586268d2b384459a4643839a2c9c56b808f1cfe012c2fb85f5004e062c00882030606152c3fa462d8c5a2ccc20a8b388bf72c6c0bd8a6e839b190c0bc81cd158107461cc842a839b1a542f985f503a21624291864302f23aac0e6804b13ee17ec58d8069013e19542fb85f5082e106c58b8e1116251a562fa864302f217e455c864302f22b020e8c64302f20744590824d1581074632181791642190c0bc8eab1636190c0e8817915c9074620f809f011e012c2fb85f503a207e454486951cfe2a2c75c80970a9638441ea86511d3a2a5c181830f0eae2a5436b8e868d2b023c02585f50bf2086476a801d030e28c40338023012e195432685230a5a1d6c54b86350ebd074620f809f009601a404b86950c9a1d6c320864302f201a42fa85f915ae085476a821b03a228ea34ac41f013e012c03480970ca21d5c348864d0eb6190432181790bee17d434a8e1107a20f541eb8eb1061e108472b8a331d1e28f40a98eac946701a45618a330052054c03a4e8f809614b47474eb18c8617d42fb8179083e012c03480970d2a0f441eb8e110c9a1d6c37a8b1916260e3c21246958bee17cc2fa8ebf162d190e0e685f50bf2190c5318215049e299a32ace53039d190e0e68eab14fa190c5308e8d011e2964034804b0be617d41248eb1150a162429181cf0d2a1c7c32a80970142299c2c78a789d63073453082491d5629f4321808f14b217dc2f985f51d6229d475fc4ab0a962762758ce8d009617dc2fa8e1107aa29cc181830f0a5a29c41c5836d0db61c7c34a81ce9d5707340bd817d14dd3a362fa85f9030e063410c8a628ebf0df41c280588e9b1d7c3a685a6957309245728ad7049e0852543c21b04011a4e02586928da702ac0348a87026507362f985f9039a0a4418086d315722b2c2fd8e650046009c51d8aad1d662b92732c08f152602ac0348111013e012c2fb85f500ae18d43ad861f0cbe004407d830308d60f5458b830706122c3c5898acd87420dea2fdc5f50bf2061c0c685fa959703d4047817f0bee17cc1c28acb16322b34587838b162611ec2754acb871e2b2c23d8b12959b023c54980ab00d203d40bf8111013e012c56680fb0cbe1d6c3208e6508620f5c1fc8eab147539960a88153149a28ec01f8e6187f20202566c5f70be62552565c385071e0e545898b0f158b0c341bd4ab98bfe17f4047816d0bf217cc1488301152602ac07a817f0222012c2fb84eb08d603ec32f875b0c6a2ae41c2847b16260e2c1c78b0f16320fe42184ab982222a9e04f8aa180960172543c5f70be619c43ab8663147303ec4aac46b09d51b4e2fc85f3039a0a441808ac08ccf048c0b541cd8222027c047804b0da607345448ec50cbe1d6c31a866715421a4e01380548ccf027c0258055004628cc7598ab883a3008c56641cd8222027c0478693151a07345438ecf154e2a2a0e6c111013e023c02585f30bea06240e68667049a1c7c54f869503a11a4e4aa8111013e012c762865f0eb618d43498a3900460152349c04b02223b1433287470d26197c3ad8635013e17cc2fa8ac5039a01541268005004e2b2c0e8c1d11c93148c2c44acd82a601ca565cae11d9e2ada562c111013e2a9e12481cc8da71b4c2ff85fd011e05b44aac04b02222554762865f0eb618d433287470d26044404f804b0be617d40e68055049209340028027154e074476a85230b122b824aac111013e023c0e68249151a3b5454546d38bfe17f4047816d029e044404f804b0bee17d4544806901563b1432f86630eb61d5c31a8671026a1b4c5648e1107a2395c1f78ac515962b0c1c7802900ad1b4e2558acd02fa2b02047c175011e2b044aa817702ea05cc2f985f5164e3a3473086d3083e106c7248ed70b1139862fb85b30bea16f4035806d15ba3abc708846d090a1e02369cb2702ea2b5c4aa811102ea3afc04f86d312aa012c2fb85f91cca05340528e609ccb053c7468955025207e40bb817502e6012c2d985f30bea17e42de809f1cca025c12581ff1642162429c8485162611b449c4e8d82ee05d458d46d382ee05d43698b1a968b17cc2fa841508322cb45a28acf8a721622369c08f02ea2b042f985f50da6107c208841b1c92162429c8b2b0b1e2baa369ce8d004e2b3c369875b0c6a2554025809f1d613a360ba8aad02ea3b02567c29112aa05d40258e8d0bee17d458b8e1107aa2c4c00e830308da2b3c0eb4e8d964e04a40fc81751d1a152c56b4ed99ce62a8a746c95502ea17cc2fa8b210b12012c2918e8d1daf14e45894e8787160db20e6c04b0cce1c7c34a81cd001600147304667809618f43338e869d7b) (ReplayFast.packedGroup 6 0x7440be817b0266092c09682011c220a94337875d0c9e3b3404b42a5826a02ac537412d849607440be812b0bee17d409682a51c223b32152cb330c5a104c0a98ea2825b053c096824b039a04ac0e8817d026605ec02e808f164e39fc02585f70bea025c326864f0eb61d7431a86e516422c4c7088a6f162e2b2c08883c3000e015a096c12d03a1092e0e681d10ebe08020e8c05d0256023c0e68b271cfe012c2f985f903a20a940998179054e092c5318e8902220dbc09a86710eae198c538436f839a2c9c15281d1025604cc153824b02f2298c08889f7009617cc2fc814f02a628d47598aa3004e015431a875b0cbe29c2152c1d1039a27dc095864300ba023c5938e7f009617dc2fa80970c9e1d7433786e506de0a940bc82a7078204d400680ab14e6298c70886268783023c0e68b271cfe012c04b864f0eba1b9402e89f70bee17d41e085bd1c2217ec00680ab0c4f0f0c53a45fb8b7a27dc1e085f50bee38440a7808f039a2c9c73f804b012e19443ab86630c9e1d74372864d0eb618d402e89f702a629ac3fa811108d617ec1e18a3f1d6639cc55845fb80960c0c003837b070a015a2dec14f025627dc04781cd164e39fc53981530b790f060a7808f039a2c9c73f8a6302a61b4c51a436f8c9e1d74372866f1cfe17dc2fa836f026a003456b8b13164238441e18b16876b0e8c218436f8bee17d40a78ad716422c4c708815102a62c5c5268a3b0a9600fc1e083d7010107460e689f70256190c0478b271cfe012c0e886650dfa05e436481330cae025a102ca7d095629d202ec12b039a17dc2fa836f02fa04cc02e82011c221d7c766420182fa04ac58941338dae092c589875f1641017602e836f02f605f4095808f039a2c9c73f804b0bee17d404b864f0eba19bc34d8b131c221d7c09682010266002c05582091d022a12100c36f0ca21d5c331817d09b617dc2f981310bf504b60be894280bb0dbc0bd812f0d2a025402e81cd164e04ac4aa8095025a04bc0a789f7011e39fc025815102a6081420984191d4629d45288a3f165204447598e4b1562086c013818b04021a743ab86250c72198c00880570fea0c0c1c2846b06f508160a98095025a04bc2fa85f90c4e295c521840d07720ed410d8235168224c41028ab715ea1a743ab862492ab3abc20c8ae080bb04ac4fb808f039a2c9c73f804b0ebe163c5988a7315b62cac1cc8111136e1a743ab805c8d2b0dbc0be81cd164e1a5454d836f011e07345938e7f0096025c32786510eba1d5c34d8663025a04bc0a7817b13ee023c0e68b271cfe17dc2f9815102a625545228a2f1d6629724dbc14f02a2054c5278a3d1d66392c51c8aae9287073436bcb2715ad1b4e7598ed88d2b04ac0e6875f162516f651e8eb31ce62aba1b7c12b13ee023c0e68b271cfe012c2f985f906de190c2de817f0cca0a9c12580970ca21d5c3318695152629f234ac695039a2c9c095836f011e16f40bf8665054e092c4fb86431cfe17dc2fa84ab0dae38443698a748daf04ac04781cd164e39fc53986d3822239ea34ac12f0be617e44a6466593ee0734095864300961d7c0e8858f14e62cc437c8b2b02221d5c1cc805d8c7201722dec12b02f216f2321c5f70bea190c75e8b2d168a1a52321c75f0b1e2cb42088b2a8c4f17dc2fa8e4683a304ac4fb81cd0ebe163c59881d1165516f62fb85f516262c6c70884ab162d0dbe75784ab15bd04ae04781cd164e39fc025836f0da604ac54f8a8b150e092c04b412b8bee04ac2fc85bd0be6250a2dec12b151a012c2de864302fa189c5374643951a1b4c1b7808f039a2c9c73f804b02fe0a9c36b8097049619940558a628b7b2a34369836f025a190c0be8665148104ae0958a8d0da60dbc04781cd164e39fc0258a951466025c54e83610bee16cc2f985bd090a05fc4db82a694672a3404781cd164e39fc327875d0cde04d40558a3314dd2a5654686d306de023c0e68b271cfe012c0988a95012e199454ec17d15372b5c1258b208ccb0734593808f009617dc2fa817f054e092c5318adf08da12ac3fa8add0cca0f543a38303061e1b641b5838b15b12a562fb85f30ca21d5c33186d709b605f42fdc5fb12ab25543fa46d78ca21d5c3318a8d011e012c2f985f902fe1b5c549c11114e339e476246d7951a17dc2fa8a7d095629d41ea86d7061e29c2546c6d306de023c0e68b271cfe012c07a81790bf62b5c590824b012e193c3ae86e5151a3a2c58b4a8d811e07345938e7f0da6012c1b78b2115ae092c04b85f70bea0f5436b830f161d04ae097812b0c8605f41b78643054e05e41b081cd164e17dc2d985f30b7a121452089b78496298c56f846d136d2906321817913ee0734152814f0da6023c5938e7f0096025c32887570cc6054c53587f508da29047598e731565190e0a786d306de27dc04781cd164e39fc0258ad71642092c0a88153012e293451d864f1d66392c3ae8aad0436188c34d86429513025c326875b0c6a0162543c36f011e17dc2fa81f907aa1b5c1878a9494cf119c08d84a494bb298c5178a5d1c9628e60c58a868feb012c08880fa83f30734593808f03f23ae454f43c38a960f0a36bc64d0eb618d4025802907160162369c36f083a0a9c590462782221b4a1b7c9f70b1e0dbc20d840f167605f458c436f8bea17cc2c48523039a0d840478b271cfe))) (q (q (ReplayFast.packedGroup 6 0xc141b54a578ae21832528c1e906cf0d9c6b04681830a01d474f8680949b0ffc1ad4a4589f21592498c5670ac917f60c6806b074e0ebc4a18d8b1262364a1b3cd630bfa34a46728d4f186a01a404d8a4d17422914011817906ce32c2527ca2f0c75293661a8d29049233940a9809b005a079c687402d843a00b2501c255059d0da6088818d009e015431a8e7d1cea1b8c30f87f51d060c0c23583691405290e1ef8074945f1a140c245fd9ac628bc6948ce51a9e2e8452285fd1aea291404f8069149a290c034836781560d9a526c249031a013c01080291ad20fe4041821b04061cec34e8e950a463a9c7698df715420d8c6b743678492063402780550c6a39f473a86e30c3e03ec1b38e82948b044452145fd813e17f4521c179196117f605580690bfa00a46b48a430c6a2a841cc8d78948709240278e7d1cea1b8c07d8e83081e11ac2918a071add17f6124818d009e015431a8e7d1cea1b8c30f80fb1d06103c18185fc948303ec7048628947f058c3064a3d82ca0fec0404a3b861a0d5a51cc01d06b128d6089811118a528ce2e4860c945f28bc01b81251c0528be6b18d291aea04945178ce500d2353c124804f006e01941c280a31466086c04183d7025928ce124818d009e080c74a8ed3145f05f42088d76944f1b1c2d34a21882228760be8bd09433323c208817d1921284e0bc8b66941b00dc7014a098c12166a503c30d0705280e2918383189527fe269860c93f306540e349f79d4e01624ecc3f9191d26de2e785c90591255631786aa9287365c2948d8a9263103c32a4843860a0db23b0c57f17a91d761fe80828eb72c0457f860c8483178c30b423d8482182411e4759885e166a3abc16302ca18323aacea715411d4e31985a68c930c341ad41338316009c101813300a900b6016818b00e619241014751847618321ffc3130622171a11dc04104760ffc041474f80aa397c07c474b832a171c3a381c68e9310dc19184548e8f13ec00f42b3822203e2155c2ab0b720aca32ac04f0ca91d0601c8e028c43014431041d18142074239ec4110855073603381cc8e77092474b40598096016202ac04b00a9016e025805a80af012c02b407780ce01da103c06b040d080e0358202826b01a409a413780d204da1b6c05106d901ce0338072877f01b41df436b80a20daa1b8c05106e103fe02680fe81f7013407d40fd809a03f21dec06d077901d60338074841301ac10445bd8be616f239bc7590e9d1c9e3ac87268c4b1d5c31247238eae1cda32ec7570cb91b8e3ad8e9a8c3f1d6c30f46cb8eb61b8a363c6cb0d8d1ad636586b48d531b2c354467d8d9619f2335c6cb0cd51c5e39187168e0f1c8c38346f18e461bc2370c7230dc119ee391867a8e731d243a047338e921cca377c7490ddd1ca63a487288c5f1d8431747318ec21cf2397c7610e5d1b26364873a8e431b2439046fd8d921bf2368c6c90da11c7e38f87388d171c7c345471d8e8e1c72342c7470d09188e3ae86228d9b1d7436646898eba1a222d3c7550b4d1ba63a985a68dcb1d442d3462f8e96169a008c62f002118ae31580108c5318a400846258c4a0042311c6230021187e30f8010854f013c15340f98156013407c46d78086398235dc5f30d751b4e1758e3a8a37172c28d428b8b9e0a2a146c5cf051915862fa85608c3b17cc30e46198be61862171c5f905c5185e2f986168c3717cc30d44c58bee13122b2c5f50ac9131e2fb84c6899317dc26444c38bee130a28cc5cb0a3114862e585208a3b172c28e451f8b96147a234c5cd08d1158e2fa85628abf17d42af42898b9e0a22147c5cf051d0a1e2e7828685d317e417442e58bf20b92170c5f905c1132e2fb84ca812f0ecc04b46a58b9e381a34dc31506f51a5602e8a188d230174506466f9b6214a42408da48cdb140c00f46658ad61832331c6b10cbf1d2435246578ace166a0b4c5750c19059e0b4860b02cd18b60a9815117e50d9e18183670bfb11ac29183831add16f62c1861c812f18e40ba8639012e39a22a5c6c90dd1025e31c85b30b7e3adc0f4809683a710bc20040978522025c31c85f302fa01742fb85f51442276204bc1d30c7205f403680971d9e3b5472c821b03d201744ff8a21140627e4055802d02a6026c03981350c8208163ad866c812f07a402e8a07141209242a58097144d074e31c85f302fa394431685f70bea298452c8e8d14fa081420b85bd03a627622dec6391ca217cc0be8a59040a17fc2fe85f71daa05b451781531085074e03685f30bea298c2de82490b1e162453c85230146394c0e9465180360d72316c04d009e298204bc06d009e01742fa85f90b1e2874316840d012e19443ab86910cae074c0c3818d0432282232bc5f30bea3922329c03d1be518e631c8ae4839f013c0e7464f8ca6025a326c47b0701190e186848106f518e602e8a1303d22be2316c05d014628722dec5bd1509189e1d1859a8bf710842c945bd8a96298a1e1ce6f0c6904b604b812d0c990f06297836f8e9a1cc2153c2491c9d0a9636a824b8eba1b92100c04b012e19343ad863500b2001432a41f987ae109a0e8c39508490736011807682673a9c34e412d8eb604ae37a8426811f17e42fa8219003a17dc1ea405d813e073404785f70bea04ac02e8a971c221d7c0fc405d80ba04ac04781cd164e39fc02585f70bea) (ReplayFast.packedGroup 6 0x15e4204402d8ad22912010c367004200b43a88b9b022232bc0bc8d5481eb18d402c405d846a020a016c02d013e00b4010836700ba03d41018ba90042042c3a0420383d2026c5a7803f047228f40f48a170d2a28fc11c820300fd03d63b081e9075e042c03280370afd0176016836701462f3c0f48d92805b0084016805d022232640bc8cec80bb00b43ae802106ce03d402e817d02f209240c6806b0222332c6668a210caa149c50e42378a4e195202ec0210eba00b407a8a3500ba0924027806b021608dc0bf80b11b0236bc1518ea11caa0a9c74182910cde0422151cb15083e106c6d98da509020e8c084838106f60aa415185350c5519b601380588a57008c254c15300e908de010802d02f62942104c5050cd903d6124804f00d603d40bc817d0222332411b8ccb0dc61bd466683990e7903d651a8249031a013c035810b14a203d4058817b1b5a36bc2088ea10c9e395434f871d04120b341538e830522175414d81090d7211ac24084dd1b4a12a4295874c94c7298c208841b1b8d298e6ea840f1b91298600d80b5016e0e0c29a85370b8d29460888cba946b28d40bc81131901288620f8a1d8b1e333a509c5070b8d27662c6860c8bfb18242c9423799921044665402d8eba00841b385fd0ec22dd40168bb317a609240c6806b13b21954293823693b3163c5ea841f1439250e26a860c846f163c5ea4203846e1832016cba9179e2ecc124802d14e2285c34a8249031a013c0358a211da63a54101821b00fe020c0b2816314ad00b601f8045169e00b45c1476196b604345098bb28bfb0d9c010875d02161d8401c806503d209242fe402d82a600b23b0ca6103ca09240f487610c5a30f40168d128ec3092408580370bfa01923aec02114a22e340888ca702f234f23adc3190c570c5c2e3462585e60a1a0d4c68b0c55008601081a90c4a027c5cd46899cba073a312c1a90ea20d9a279ca27059d06a6010809f0351081e1ff835683530d9c5428021040e0d9c531862503521a240bc8b6701462f3c055808b02fa2f442798e851d5203ec741846b08da148c5e2874587460e02344c179011607a405186891b251a7611b81630d191a260f4803f147a08e40be818d196a365405586890d3a080c10d868d02c61d6a344ce851d5203ec741846b08da148c6c583af070108e611c875c8c4b04cc0f4857f813630f20d4c1a916b62ea404480a3179e02a40c6804f02f2078c5b38b83006205f45e884f31d0a189407d830308d611b45e283a306f513ce046808b0e8a163c3b0443b8e6e1c4c25641a983d205e4044808d0116028c6c981e51a2632d40558c79006206a43a2858f0afe36620d4c18d009e3aa43128e830606148c1d289428267026c5a74021840e0d9c01089d90266354c6708a7903522a5c61641a998e605e465780ab00d2013c0f1803f1a16062401386930e9e18d431b863b052a0a4c73e861f0d121a1407d843b030a053c03f821b035206ac13784f312a929e65468ce093b300844ec8366943316d42f849d997361d460f48d528e7709641434369874e0192099cd550043081c1b3873b0266008467481e319aa0924035804f0d2618d43718a7d14f1008601083688d331044371436986d21a6431d8685152630f234cc055004630f21b4c17903c606341248a8704060da434c863b0d0a2a6c0c24369849201ac013821d180e02ac1b446998d2601540118c1e8043008431a8e7504923a0c0c686990406086c31d8685009e01ac37189d9151a1d424ecce6d1c951d466498a190a4e163c64a40218d2601545508021005200945518d131d6608d404184d713b2058c02e8aad1b822cdc3a84aad8732364c1fc8d8493b3324c643839913b12a8e1c281e31546345c6348d1f061a0e6468e846707f20d5a551c1e31a320e4468f4133826633b254fc023072a0f7c02b8a9d9d9601d254dc153183d04ce39d813318862a5e01180550c761a14549c15303092a1e124806b009e1a7474a8ea71d523b4c02a8aa11d0600a4011838506c6148c6248df5189504ce1b382070e7636041248133151a320401f807f029e2a4c5434a958ad61592549ca4f0d252a36012815114b92a1e0f18d148267086c11a81331a291cee103836714c61cec542ca6116e929f620f841119fe163c67d4a7982fa33f2530c1e919d11cee39d8a61142529d62b3860c94c32ea41248a6114e32d3c0a9802d03c62e0a530c24900d629840be8bd11cf6107c2088bd50b1e2f3a530ca170d2a09240c6806b009e29840a8821b047208dc5ad8203007e3a547698a21179e28f4306473b8e7609240f48153005a29c2539c4f90a3129c60f28d128e7705e439d4a6b8ace160c2b1473b8e7607a461e473b83d20924035804f0e7629c4733817d1996107c2088a6b199d29c60f4824900d605f46ca8e7b083e10446cc8a6b8b1e364a39dc1e914c2086c39d8a6b02a2048463c4a6b806e01941d3894294c70d9c5d981e91b0129860a7868d00fe00fc0a88b5a840f336c5288b8d040e308c0a98099149e1d5e04c802300a904de2538136840f0d9c5288b8d19b62b246928ac7040e29840138029004a34146a08c6f04773acc11d875694c3027c52eca4f00a9081e04f814f02a23acc6378d05007e062c013807f00aa086c31a81330d321c6c04a82071a7a04bc0be84df1a8d29465288d3094b3)) (q (ReplayFast.packedGroup 6 0xf5c74dc213003a0f3a639c52d0a6929763b68ead0ae61da41eb8083007e00dc042814f01120004036806b1d362e6c639811314b93ab63b6876907ae15cc0418eab802e0f3a754c6090c0e3a860a184c50b8a383a74ec06900d61d023c4c7891d3a3a82751c04101053a86034806d00d605dc6704e9d8eda15cc3c48e9d00ce01b4034817718313a763b48e9b87ae020c00a82128f131db43b4857307ae01a4033806b079e0f4400e8017097e084c0418c0e8eff11ec298477b8b720b82110c1a704411a9e3b4806d00ce01ac3c4856d0ad21dac3c281a704421a9c37883e5064a1dec3c5477d82863a0a3bdc7850eea0ca4249877e8ed315bc3b485710ef51da62b8857300ce01ac3b48567034e1df411086a10e393a5e13082ac9d2b13e42b4851a8c43096c17582e28a6b14d43104e8f89c603ca746c04501e13a2e1948af89d130e3c6dd4e87916a258c0628820941b0474506488b91160ca443d4e83887e1312740c55d162d39fe01a83930a1a0cba73dc56b0a060f1c2af4e79831e075a739c04300fd39ae2e685c9094939a626984689ccf16bc2d484849ccb10dc22a468180561a02347c68f039d3986242849a9847019c0368c229cbb0e2c6e14e57889e171a729c3d706ad394623680fa9b7736ec1ca83971ba1393e0f1851a9c9b133c2034e0b813e382a724c1571c91188e035818d0c45392604d80748d03055c3404e478b8211a271dc4d3069a11a42e08518977f0e345df4e0b822229726dfc63500a936ee6dd83991b7d381e2b78c9489bb137439086689b6736cc5ac4e0383f637826f9c7090d6a09d26f4c5c50b7212126eac18d0ca937261248e828d2b027c011874e812f025c34a4db3873232325dfc389177d36c627b851a9b5f03ac6a7c5cf1a9d36b60118e4c996704446594d9982ae054460b4d978b9630d26cac3c90abd362e091846709490ef618483bc96a3362c5a3815316a1362e0ab8151169114560d385149b030af45664535801e001429a4d798ade14626bbc32f1aeb1b3431b4d6f89de143a6b4c38f071a2f6a6b1c5770c193586061845a854f0c141534d558d9a0cb25b1c10d16c53146088811318a12da65b4810d16b93156088811318a9354e175860c9a9f0bcc6f446338c660a6a6a3c4d10c1935060618d1f1a7b2cdc4924d29858e38ca692c4f70a7d347e0618ad8800f18ec36c838f06d6001c02b46218c42073a0d0c5c10b8a068268bc2190426098468ac2ed05c5343e0c4824d039d27de4fb86f89a1700dc0324d0587de33fe18783cc99fb02a40aa813499f7179430c4ced80fe020c66dc2ef1bd103fe05580fe99ab111c667c31d0b8d065e0cb8212918b171c2acc55910130c741e747d98e721c523dac7310d551e663da87d90f32030c41847d9817e03143ec47b58f6a202406088c499971e8c038879299931614661c5e10c2d32ee193845b0e0a1c2439486b50a26168c1384cb1864e167e278850e8b3b16742cf8e22995f0ae456e4ca7888a130c565848499330f242044c9589ee1462649c6f10e552b0e28d851900922b0a564c4f115921532648c4f10e4a1cc42a64c8185ea15e403e824298df0ce41a5801e8ca3004c3284c69971234b41c58d2e98bf13c42888ab995721cb2344c68900b11aee2f086ba981317742f84c0598be30241ec8c0498bf0f6c1ee8cc298bb176c2f84c538652312e3748c498e0e115261ac56f0c19307e26b8406980f31740a98bea97ab14445e8c7290d612ece12980bf04dd2e86129826e9707054c5f14b7589e214425adc3b70a992d3e27881fb0a9d2d161db84ac9687175c71b4b4189e207ec1db8552967f10dc59dc0c31c452ce61378b378d6a1c2259ac1fb05a6153c361c7390d852cce394850e9657111427184ca96532ca459546bf8d7e1ae2598c44509912cb60ab815118352cae62f815718252ca60a8815317d92c9e2f1861a9643010c0414b1f833a067c2e34b1b8b8e067c7074b1981060bd4040461f809e062430f4b17879e0f5426780f2962b036c1474b138452020a587c225160f06441084b018076019257fc44515092be6278851285470f6c1ec8bee853b0a8c1b54297852e167c14e4af589560ef2579c04501dd2bbe29c81d695d728c42134ae5814e02ac5f043fd87fa15cc0414ae18092007a56fc41d0a4a0db256ec25905e60a2216fc2df04210b16162828895b713bc2884ad9886a115a56bc72f0e492b3e06b8288959b177c2f840f3888a1312076c0f3002603b2565c31506f92b2628787270e7d0d7e2b7859a86ab0d5400b835e958f010c1f78ac3861e0d5a560c5b50a352ae635a826c956f10fc2344ab3828605ba558c1bf05152abe2e0851b0a3201241888356955b096414546a18e621a82551c34d0a3d2a6e71e8924952f13e42af4a8d899e0f242614a8789a22a160a184c494fb13f400f4a7980d201b433784370e261c0c22b4a7181c611a23a3c4fd0e8d294621f84c2948b0bb43064a35827a1312510c5e3143b05d430d4a1781ca0a323b0c0c502b11d760df82868cef1af433b4751841a15823a0c25505a51c76036806b0d3f13c42a9466f886e12ca315c4cf099114c61868acc86df0dbc298457f8086020229ac36d078601621b3ce7d0c810aa627f855e854f00a41c5836d05470f0c02b4133813e04ca11cc037010108d622284c28407) (ReplayFast.packedGroup 6 0xecc25d8cc91db60b6c42f8e01117f0bf460e48b99a2e1ac242fccc907663a8445f885f11c62394194807109de0f9437687270e06143c2a188e71172123470e88ce9d430ecc46c84f1117a0ca442e807107ca1bac398854d0af63a6e17e861c9a2f1ce4667c6170af6153263fc3e51926167a44ac4210af6165a25dc9a91d3621dc25d884c90ef13441778ea0897712ec4f446f38636333a25dcef509760ecc470899100e2345c4ef44bb85b63a6c47080c510ee1bcc30584bb1c1e094444a832911391bce37988e0913b3bdc13746f389720b6c43b80c5029e17e444e889514660ca41e7801706360c3c07884c505aa31fa33ec0c507ca1bb437987030cfa11643b084330252131268bc1a70652345a77bcedd0d653bd674483ce9de71314762c5af0c193a6e16d8e9a9c93010404042db85da08ac72482db079e005c0408ec49dc3094c7704ef197a209ca700c0c513c6246c27a85d504a62e8435886ab0e7218bc2a684350af6380430b4eef8e561cb435a87071dc73b8c1394eed849e08fa773c24f037608fa771c5a508b117ee2bd85fa9dbb1c1c22d4d179d16324c1f242db84560bb468b89a705b626a268bc22b1c920bb42fc8edd14660b6c25d8ee313d2238442680c5076607dc4ef869f0e7e1abc68b8ee59742247268bc20b05f2345a76ec9e71dce08ac76e8e49076607dc4f588df1db6212c06289e3123613d41298ee50aa53bae12781ec9dcf07dc72483b313d63b6c4f388df1dce3ba6062884a9dcf246c4ee82530d3e3b963da826e9dc73b7466182251012146a770c1a304d93b7e11c82469dbb13dc28c88c5861e0f3a25cc44d0296131216dc5f90b92176460e8a330c2e0b6c25c88c49db70bec76cc5e50c353b5e127859a9dab0ca470e4ed38bce14ea767c315079d392626881431c913b362c48592845708ac1768ecd04563b3c17e82ed0bf228cc4f54ecf85da0b842d88a451d9b0fc4762477b8ef6186a762c24f048519de3b086771d393af60628a78948b17e45224eb58be6178c2e345418bb61502756c1810fc929c6069801e8ecf007c074876689e7134c1a78a7087db02cc074422b84560fb47568e2885a738bc16943ed9c520fb44d484f3134d0fb60fb8eb51d7a27a44f582ed0bf20ecc51983ed13a2213421b80c508ae1c1439c869f0aa6277c27685189d83213475fc1810fd93af60fb83b309e6332475c85d10bca279c4e789e3123610dc27a825311593ae617e861a9d6b238427988de9d63006c00b80ee9d5f111c00f4ead80fa0bd426b813b02d93aae383872a9d130c7418785189c5b067c0c8851a9c53086400e83d49bdb06ec2904c2b8bb614ea279c5c907aa0c6c18e84f2961b007c13489bb8892171a2a8c4370cde38b422a44f38bb217e42e382db0c3508be2fc82fd0c3616a4306422b845604f4267822e898338f4763422f9bda1312115c4cf098213142db8e8904560ecc4d481f70c2e15ec4d288c30aa21d0c3638a03126908ae2608e89099e13142e085b70b5e03cc279822b045d22b639b873f0aa508be26785f7045e08640c8860d044e3aaa117c5f7099e2c341e2860d044e08bc615842f06f63ad42ca45558322147a115ce8904560ecc26784c5086616dc0fb86170af6154439f87430e061b1c5018e29103108ae1d985f7099e03cc26284330b5e16dc2e08e8903ee33243068617044e08ac2bd89bb0a3e0c8422a87050dfe1ce435e85550b4613d416788ac937707dc2a8873f0e4e1c0c46c89bb0eb222ca279c4c11d12133c26280f309e627a2755c59b07ce147a279c8dd0b8216dc2d78433099e17dc0fb860d0c2e08ac2c2851b137a25244f089db04aa174c27784f29857102c3ac8c2b06b53a262678e49898a16bc2fb8a449c3f01242054ced868a102a657c42f06860ec23a0c7370e7d130626785f7029213042e5860d044e08ac2cd83e70a4113060ba83b3098207dc0948173161a32bc4f489df09e2154c3a186c70e822532618c24f0eb113060ba84c1099e17dc30d85a90bc61834113859b085e126a4ddc327196238742a189ba898305d460e85f7099e13042e4860d044e30c42ed8cc38b121652657c8ab11b2237427885530e861b1c169825104ae229415a85df11bd326606180c50f2d310e1938af8986737cc22d4c318b9230be58f82189857005410c4c1d8bb2186a5dfc5f919d91a0604d8680800f02840034aff88423a22311c04f0c452b3e1c88bbe953f133c64c4a43813a290a3acc5710eb12a6604e8a9e8e7b028c39e477d899a1df254bc2f3159d2a2e0158e48950b134457f41cd81320732047c06900da2a64035808f151529760ba8638947b15a454b479981ae32ba3c7c03f14791e262ad8e1e8d4f159c35347878082071a353ca5d0d4e1dde033806d00d230640ba8c428ed30f441e7843f0ecf0c3c23446a794ba01ac03380690c0e1db43b483d70f1215cc353871d181e04f41e8471d87a20f3c00e831b150a085a353c56f14ba1db43c486a70ed20f5c036806700d63ab43b384210b160f8c6198c31079e1bac18a873118561c74292878f19861e1a3b3c76d0ed20f5c7558a5d0eda15cc3b483d700ce01ac6178069181e15bc3b6860707a20f3c260801d00360c3c18a81c7185230ac60e83870ece0ec40318c3101d214345f384690f311d9e3bb81a70ecd3ab63b685730ed2)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec26d87fe817302e40844f3f888e3ad279ec44706e60c7a768c2ef04b60714784856f0e9635e4768851a8ebb0b0c3ae4ed1827e3b4279dce19050d071607081c505193ce62e58ef70ade0574557828d0b8e13ec0da4f378be2177424e4f17828613441778f169e533ca4021816e9e6b0edc6f284b10b42136c2a6857b0ffd3cce16385f09e6331bc28c4f2b8b7217c2413c0c3104d3c5e2e2844d1d52005478b4c3585de050c7778a868e9312343a489728d431a842688c348d431a8446f4ccf89b6333a700c57b0c2d1a8676e8e010d413b4e19085509c0327ac782891b04a63be4177856f0e9604a409f8f2b0e261abc13681a31c02146c27e8c6e8e9715bc791874b04ce09a46374e2b8e96146409484ed1c5637921bbc3771da53cbe2b78db09e5b15bc29046a191be3cb476e8f031df2246c4c789751e2a273c4f38253064627ac732898f076e1bfc38784ad09b6332435089e29e5b3be44d34f2b931e3c544e78de513cd3ca6041816e9e4f005400e83569e070bbc78189ea9e4b00f40f74f239e32386428d4f218382148278fc991064625da784c4fd09f63c2278ec4e315093c6e1a185189e33170c27e8ea89e2f03bc7874f15939e10dc4d34f138032113c77d4f11837e0a32772cee508d13c3e177816a9e1b3c041714f0b887a3ad2784c2ef1e02007c783c13f1d513c161778f038276336a780c26704d2007a77fc3d508113bf60bb8eee9df7172c2fc826709fa171a77cc4d5186b0bbc2e585f918693bde2b78a328e9714643a585209de70dec29f4eef82fa389a76ec5cb0aea216274dc1290965336e13082fb05c51d9e0fb826105f60b82386c68d07610c7618e851884571ab4386422399b60f4466d822304561d9c4f349ed8ae62912111c2230456336c1e887678b9a15c4269885907aa007400d80170636125c3b3422399b6088c1e846ef89ea27b2111c8df19b608ac111844107a9088e66d822b13d615c42e684d3148a1bbc1d98edb13ba3a6c2b8888f1236069c1114e9b99b608ac4f584d30dde0ecc76d89dd09e237c474d84690af602f42a6873f0d5e3b72772c0d909453b765d0891a9d7f065c1704ea98426383a750c5c305c138062b781a30a41345e27e81b10a35336e1158c49887e13340a484c4959b069c4484ab9899a10fc53ec049117f0114234422f8ade3a22115c22f045622fc4d449f18ade164a43ec5c90bf209842ef85c68aab15541094879887221e2117c22b134d088e43e8222845708ac45f822f13cd26ae21b8902930310d4481c3271962312439548f9865222e2474c43711cb10d44da46ef8ade1bba471c56f1de90f8e1918550845f08ac45f88df04560f8c76d8cc9076608bc700884a845f15c417784d7045d0afe194855084570afc115857107a1233e06184568aab13f42aa422b93d6172411583e310b2213244dc0bd04e521662fc8cda901f01241ad44558652238c3828454845727a415f822b0ddf3a241ea422b87c6203c15f822b07a119f62ee85c687c70f4415fc2bf0c02181c2b9856f0ae219f444d8edb10b20f8c41b88c9120a260c43f86ef1359226e33e89a890fb2f442fd467d8cfa0afc303887090b317e42ec8c1d0c2e0f3c2ac831b098a0b742e3469f83ee1a7a33ec2bf0ae215cc1d983e310fa21642b8860711d2226c467867d1319233e2b789f0913715cc44d487d857e15cc2b883e311c221f446788e5034e0ca445c884c91cb0afc2b789de919f0afc2b88990917303147778af890fb0afc2b9889090ef3b7439543e38c0e1c7475442bf87c6133c15f887182920bf426285b70c351a8627a86a090bf078c2cd42d59d1e0b5430d48538baa094c4aa8ba0906b094c350c5d50c5d0b6e290851b06a229f215fc9a907c60b6c35082bf109a0bbc2678143098a17042e28e190a3e0fbc0b6474b8b86386215fc5f905b60f8c26784b90d421d2c4f588e1057e124475f42bf818a270415f84350c623b9215fcacd057e12723a5c343085e14642e185cb0686102c28c85210b8216d4020874a8d430f8c26788350d422132427c91b102a223a350c5f905de050c779422389e22be4190840b0b2601bc2bd854d0d42088a41ac9e905b60f8c407c8e10766277c4188891034e13c40628ee50d621ca439c8af90a9a0c9c2bd880e906336044f548279672347a407c593085e25da402c5c505d11fe60c087b2897710bc2c943e385b60ecc25d8cc91db621dc77a87f907c61fec41a8833102220c440281a709ea17ec35887390a9a15ec41b87ff8bb2185a1f1c2db09763bd43fc8edb0ffe0f8c43e8981120626ac377c1a700e217ec358865f8cbe088a1f1cedb07662684407887b034e01c41f186b1120217ee129826c87c713c437787390bf60f8a40ac253034e09b2407c4f110e223e445c89828fff3bd446187f985b612ec43b8edb1992217c46787f9104e1ffc4298815109e0ca40d384ef04a62ae428947f987663b6c43b880f09e21fe419488e30ffa069c74587250e6215342bd86170ba217642f18817107a094c21a86e4901f21dc42247f989e21fe440788291173069c12985d9117209b2467c80710ef134438e887690bf12ec16d885f119e2392649c3e51926144a472c3b31db603144ed898d0652223403883e50dda24643578ba08cfb0ca4038867c91c713c4377873907c217ee2fd854c919f) (ReplayFast.packedGroup 6 0xb0454b42dd8ae2216214dced115f10a662eb82530dd108de1298826845708ac24482370d4217e41778f431316276c1158a8513920edc246896f13be0f44782891513420d5421b8323053223641298d8516760b1c3f2422b846e1a842fc82ef1e86262c4ef8f05122a26e411584d50532236416e89c9092e10e412986a10bae276c3f280f705361ae4356871104de3d9c6f242dd846e1a844ef82e5045708dc35089b90bf20bbc7a1898b13be3c1448a89db134208ac4e483d1076e0a6446c8253104e1f9424c896f06aa0c8c1638d84845708dc35089b91342277c782891505de050c26882990cce08aa14cc2370d423bdc4ef42379dfa0b744c889e9046e2a144e8877d11c212244d48acd05310b7611b8a850efa3bf43508f0507a2122416e888d12aa269216ec48909e20b741f0885d110e222c43d8865076e10dc129848d06aa361416387ad0186167462543e189120b741f081a7091a108c22a872d0d6a0a643ae44559d163db2211cef912190f8624482dd05de234c4618437076e0ca4248869f0aa2115413481290c0e3d4a16ec8731d7e25fc45e848d034e1ac4543872915f10a661948e8b08e21caa11bc77d1dfa08dc38e89e91b023da211bc2dd0efa3c1411b888d137a237448c85d7034e094c2fd86ab0d6e125c71b423785ba3bf42fc85c905de135430684931e0a1df435384f11dba23f4319885d110e220c432886f04a60edc2eb8439064a1cdc3a6862f0dda1cfc35c872507ca0f842a9854d05322be42cf809d084609240c582368c673bf43be8f0509e23b7447e82dd09aa124c319890d114a23cc1db81a7064a2be464987250e5a01bc398874b0d6a154c09481f7113518ce77e877d1e0a13c476e88fd05ba0bbc26a84931df218cc0d385fb0d621aac32f874b00de04a40b646339dfa1df42e48f0509e23b7447e83b705de0b7424b8ea907a21a842fc85d90926233445987b30c660c9407b82511982333471283ff06b204a401e86eb07322d9a77cc8d31eca069c2fd898597a22be247ec8731d7e261447e89891ebe22f276ec2e505bb1df477e82ef05ba1c744f489a9132227447b482610d3d0b763be8efd1e0a0b7444689a50e3a25564c688dd1232273419481a70bf61acc238c7071cc90b7677e8edd08e2221c16e887288e31df478284f11dba3d8477e8ef905ba255448642dd85de3b743be8f0509e211c416e8f6092ab26cc4aa88d29df3261447e895511793b763be8edc950f0ca477c4955834e25523bec25b05de2a1c3be8ef713d11df612d8efd05de1df477b8f6a9df30c9c4ac495584a613c421a89549d573aac57c4a8781ca3be23bec2ef02862a1a172c4e70ef90b7634f82dd05c93b76177814309a2199c76e4efd85de17e47a14a8784b60b0c79d44719dfa3072115c6a111b2094c21a85d702863c5c78787e5150e02f407b84db04de08ac2384e379c6e1fa2789c3b71e253db657c832512c13afe45e881511f91d763ae88c29d2f098475f8e969ed727444c8869f13513da64e88f6911213c1e17780191e0d3da6278891d13823d8c4704f67817a04a47874f6593120c944b64f63834e094c21c89558bae25542fd4f61933a230c4cc89010eba3d7e21c8f5d8bae3d6e12989548c67234c45288cd0f66169e21c85d701ee18cc2d34e258b920bbc2ec8b1b09aa117c787475d90f6205448042e58b920bbc2ec875d1c4a0bf41724f5983ae07ba542c4e515093d3612985d70e6d3aa60b98109003209a47544f4389ae3bba79cc0e505113cd6190840891370bbc707816f04a2226a791c3210a253bbe2b88a328e3b30d42e2871c963717e458d8ea88e3b050c1778e0f1dde1c7278bc43f1e2d3c7e0d38c5e9e331bcc1ea4f138cde3c463ec854c9e1300742274ef985860a22375c3b70e961bac1f04adb8a862b6a77bc2c31c651a7e1db83291cca154438281290e721a7c7074edd9e2e139c543475d8bf23aa470780190eb93b4e0a182fd0c413b4638787249c57166c0f283b09c471d6c1c1475d803a113c58f474b8e1e1cc479a46a18d4227ac3508edd1df20bbc2fc89e913523bdc26889d113220edc3a5875d02523c7c2a8475d8e960bbc79185b91eb217c23a5c6a113d217e41778ef709a2274476e89911df226a4768874b0252126421b8de50e261c0c470845701861fb23a5cf191e4616e43a4c85f0be11a8617787490d42096c2fc8d971e46057478847498e923be42ec8f05120217e41778d9709a21d2c719813b1eb11d2e77c8edd1e72230c129899d0ade25fc4d282ef091a1d2c4cc8f13027e10e42eb8c6f1c551d26694875d1e9a3c1476e87490f9e22f44c48f0911f92ce612984371c451d267a1875d1c663c147ac81291df212747a68f5b1da623743f489190e92094c0618b389eb7243446987e112da094c061832311393d662b78edd05de3c6428d8f5783c63d56218859a9ea705ac7a8c16d1e9f00fc0774f13803a3c4a7a6cef905de050c2688e8f1e9a1274333c6671c653d363ae8ef909323c5c61a475d85de096c3ae4f0984a62cfa769c56f1e120edc7698f209e97030c44e4f49858e12727a3c5d31e8b10d46254f439c66217c2e18f4290bf15bc6bc851b0752217a7a1c2ef02763c8a38ec4d10e3a131a79cc2ef04b63c8c09f85f91da23ce2784c3b70ade15441908f090a313c8e2b78f229e83)) (q (ReplayFast.packedGroup 6 0xd0c65781e50a4111be70e843508dd3f8621c8b449e0f13fc7834fdf8aea14827eec4d508d11cee15b873a855316041544fdb8c0a180c0b54fd382ae3f4a606c15702a230327eccd7f0a5234aa7ebc5cf051217fc2e34c73883a31ca6bbc029060e0f746bb8dcc9bb308741ee88729b9b026402c4d4b864a143a239c5a508e535266a58d491b9614b46ec4d4b9b9a350c2928d4a9b9b14a42938dcc9fab05440ab8c1498c7318c5f84c5b98b62f92630c15318c1318e0a98c6298b7054c62d4fd382a230421b1c05106c61b8a7e8c0ab01f53f3e0558134992f325c1c78c8c9f9b2c7c10845358a5214d21cfc39f15893f2e184841506d93f2601180569f8b004c7e242d184ae0b427e3c06b00d2303a311c2490c453f1600d83589f87007400d826b07fd3f06368864a9f2f00e40774d0f8212004c0324697862a0e0a2a2c5271a1e1a5c36485449013202426488c50a391a3e2b48f968c47188c3474fbf879218aa08cc1191f7b02c40844fbb818a2e827dcc40d084d3ede02481c695830b0c0df8f2b050e18245604fb185823ec27dacb67003e03341444fb385d60a327d8c56f037e345c6fc851b05160c4c02380cd003d20262e0880909913ebe2fb84d114653eb62fa856b1465333e28c8cc107ce333a7d5c4ff0a792b0656085f09f530f2c2614fa7895633627d2c52d0a4e363a544c04b15113d7601280a902a2027c09a8f5d00ad3e8e1ec8e7e9f431054184836a9f3f02a409a4f9d842a08440cf855e9f370ebc2184f9987d6020400b83cc9f2f13e42b04f958b0616527c9c5830ac13a0e2668e829f23068c0f74f8f93da08aa7c6c3471af1187e22284e3090903d6013861f01e93e2e23680029f13160c51e4f878102091a3a8c56d0ea13e161a38c94800f103c0034f83821a3aea75bc4db1d6d3c1e2b38f06840701f4101495b85e6256a42cc4d110b1074e26981d29f0315bc79041c585e607127bfc5f31b2d3df62ae8e289e7715dc6f64aa38aea2a8a54fc56b153d3be62688ef89da715dc79d440585d63b4a201c4050c0e100a14ec3950052015a001c111000e0e3c70487f5001a000c14e439d82220e727bdc0471c3603aa7bcc03900c93dde17881b7050d167e2cf86ba9eeb146468b8c6e9ee703144924f7185e218327b7c04706ad3db615781db05693dae2db85b901753da62b783511e413d9e27d833f0a313d96290851b09f60d5a7b0c56f06a63c827afc06503e13d7673b86369eb7059c0b98126855704741554ccf8ade13e45618cce9ea705dc2644e0189aa380400f4f3b89fa06cc28d4f23808e03ba78bc5bb0c193c4e27e8f04827f007c09f8f0c8203040405d424584320912628c1fb043d2d8e6288b6316ad1ed63da854e9e1f0cfc22084689e0f16042b049bb8bce26ea782c56f0a353c0e0bb817d05c53be60a088789de307ec1674edd80921462521c02f14853b4e12d82889d870c3c00f4ebf87a613ec187851e967f095459f4ebb814e03ea75bc41714c5239e47388609d570c6c1e6477d8b8a170c3be4ea9886e312a158c107056104e609c816a9c6f13e42b78e2d8aca0644660484f89a211340a0884e9c4b0f3c44d48e58aa623944cf4e0181a604fc7874de58ade330410b48e7915e07ec4734ddb9ba635a46ed4d13871a0e645d34cd58a36170c1434ccf8ade13e42b28e2d198308442b24c938a36170c27d84fd051a30d6068801e96cf097412f801e9677010c75d42ad9d6e0ab24dcc17502d5262e072828e930b04e42f5c0cb02cd04162f5810492b7035c147495589a204f42644915816a02dc2e348fd8ada17d4306420389ae080a44dc4d10985222e12a825311d921e622684c490b3050c264484f879e13223ecc4ef0d411df618f8f008ecf0c341bf475d89e215323a5c1f3160207b239bc69f050d1c9e2238cd5063d1bb619486ec8e3b3aac73246ed864e256a350c5d71eb62052211c13b084518ce21b88788aa710dc21c899a845708ac31943e18fb23792115c22b07c2279a258c98504d90f8611586ed139e12c412d88df111e069c1f084d504c2099c2d885c50d42213c2a986b105ba122c394898f07a20b2457c83b71a260c8445f81c68ddb1bb41f04715834e3bc457c46eb864a263a258c22b13ce13c41f086ed0dd613542e6822b05de223c0d389cf13d60b744c783b70aa610f42f18b1b025212c22a9c9cf09e226fc78184390aa5074e2b8834103a51bae1f0822b0dd6237a2d1c33b08d112c62d187130e7e333c258471189b638022d1c7270d5e09d413680bd0b463c8c23446ed887e30d2375c22b05de0394146828909aa3c1c2fc89eb058206f40d785cf0d3e378c23483ff066e178c251469f835e06f400f43e184560f844f546678ae2102a32fc32910ee3a2a1f0c3e10c671a8411589dc8b3b3b0c21243e18b3a3c742f1822b134e273c78a83e10456279c27882ef0c66237c30c861b0af6136c7138129095e1c4c38a86af0e72213c3b3854e8c67173c31081290c320b742bd8f13131d0f8611589e709e2167478e8f1505f6246c1f088df109e094c355862f0baa167c4f144718ae211c22cfc17d1991167611583e113ce269c46f84f11e0a26fc21a855392363d7442745518bae312a238c585097511562d8814308470bbc17e82e287c308ac17785cf04b63b4c4f382dd131e269c34f89ce85cb) (ReplayFast.packedGroup 6 0x2a6c2d5475f8bca0bec17586190b063a5a039c53900e61d7c1c186970f391d7e3d0848d0ebd1e86039853915960df43cec01d0632075c49882ff0b111d7e039875f05fe27aa3afc37300e605f40bc85390f62178c3af8791887a3ffa3afcaef033606643af87910b9e11fa3cac573049e3b2a3c8c48f074e2bbc00c801501de01cc3d882c906e605d40be8583162e0bf429c819b033205e43af87150b1a163c1278d170f223f6c23f479185922d8c1b9846b00fe1e441ae83d70f423f4c63d8c7d014637f23c8c38516ae11fc3ce87910f2a07ec56a47b180e605d4577819903361d7c1808e0f0c0a11fa3d2cfd3180d1e865b1879688ff11fc23b85c68e2b39e40fa40738a7201cc34b8fef199e2b2a34acc9d043a2ffa150c2a10d2a1fec06187f68d2b02fc060885a85431e9c3c880c50f4104ce2688a3480e714e47028383063224c47028539070600740eb8d810702281c18c8d79002e16242f2861b02f60a84039806305760abc0938259017a0e8c24a859b049e04cc201869513cd1c0621c8dea8d2b237c4d3898f13ba223c313c1a70cbd01ce702853907060a8400b8381140e01cc31381338b1e093c041807f09ae1002039ce050a720a841c0807303b2189a039ce050a7216241c1801d03ae179430d82a10702189c29c8e05070600740eb81770b1205ec2f28d8105220e0450383191af2005c00d83850b1e077412781df08060abc1288259191202f4074814f00e604cc34a8111195a300464f8dd919691a560bb8ba90d2a2dba099ccb3174901ce201817702f60e1409987011b0a01cc60280ab01f2198473b8135076e279a380c7d30fa21ec438a87a480e7337c6698b7119e63054013821d00e504ce201817702f60e14099869519d6304454c8b6e8d2b1a545c08b971bb22d3234ac17b00521c0461f8695196d04ce0998ce9175232d4014874e9913059c5b18b290f2d31e61518c8898ef31dc64783dd17e931de1ef83d917e52d5e7e98b5718f631dc63c80290e010a8629c8383003a075c2c485e50702281c18c8d79002e1d7c30085730b1a388c1508259038e0e9c0fa4e058a7238142b389f79fde1622380c0a113ee1c02702c5391fde16242b2831906fa333e24689ea959b00740cd8f0506b901ce04e83db081a16740394833860a2b7a405c481021e29a23cdc04701e11c061ec8fb88403093410046df82ea02ea310c1490c4116962ed85811f551506006836a873b1e6c41980c310150a066e18ffd0bea159c2e482810c1a15041ce8ec08a8340a42678430873b3d0c21842819c623ff44d485a5159a38146e18e310be20b1c24e847b0a8211f4161828108423ff41ce45a59c0a370c71885f1058e127423a85670bea172474a84f914e6070468b81bb0b8e333c58682d7061e15921cec9df073a1fb406188e0873b169436f87ed13ca25dc2a18327073a315a2d2c6ad0e02115c22d85a5064e09bc45d45418b0213fc2a04acd9c0a17c42b38acd197707742ca4acd8be238c42fa8581159a11d47a44acd8b92390c6c081d68503360470285f102460a0471880ed05de17d42e48acd008e3c8c7e1891509f20d6a566c56714e638142f881231c620a0407682f5017a3ff44bb89a913be23845668cba9c0b38146e14e319b863ff424484eb086205dc7f44e058b6e381421881771f7d373e0978e309b87370c7fe89769b87159c2cd8ffd1b86373c01e902d00c9373e2b385930b0219346e7902f07220e340be8bb4a05f159c2c985810c9a373c817838f02fa2eda817c17d1b691a5608886949b87159c2c985810c9a373c8178acf1786370c1c58bd897870e3c1c38bc2a05f159c2cd85930b0219346e781e902fa40bc6da83871b1140be1c4838d1b0d373e6e7817d1b5140b68148177205d373e2b3859b1b9e05f4816502f83ca3a540f485f10b6e125c7df8354a05b07a46bf5029892213aa6e7cdcf205140ae799849ca05305f45d84dcf873205f46d34bd797ae0e446e74b5b89ea2d6a3bfc4f70b0a33242f0877f0a753d667978f58a04f18c41394f11849e071a6f5c3b71e2212b23bfc77f1c0d12ee2b884ba98cf08746334dcd8af237aa6ddc2c318b936662dc85c30a751b2601185471b9a1b2431f4c6383f61af46f04c59872236ea5c1cb8318b12f363318c50972b14a45e64b7f9b32318a5a5cb95169608745bf502589ee176c29f8db103b617c2811c46706b54086249835ca03f111426542db8aea0b6a657c4f709f615d42468759070632ba80ec01d003609aa80dc5750a3140662b98a32a02f10e41db8f4d0e7e1532723c4d3069a391c5514ff788963fda807c1751c1d06ce27e81b315453b2e17881b7047d2cbe27182408f7b288c5978b3c839b3b2c0e647afa01e23223c9c7af0f7a03143c950158c02166a597c38f165d404e31a8a7f202339f475d500f86522302806c59f0fcd0f0e1e18fa0a017396c287500992c2031440f50078786016a802c4ef10690a76050829ca007088c26150018b9227aa41bc837018620327ffc485090e0df27fec5831fc93fee2e682f512853fe623d869a86370c6c25e83d49fef18ac7fac177098528e600a8a389fe706ec7f8c5770a353fbe2f184e90c353fb60f681ef00c60b222c3c5e10b0e14f27f5c04b009a01445b24fe9887e3efa7f3c5cd0bee13343064fe58ffe3f8e0be8e34995f))) (q (q (ReplayFast.packedGroup 6 0x26c03b40f38c16177407984e3143a3a3a079c2f505e20bb4304848d091203cc4d488e112ee329c4268a171299329e1908327192a277a079c48d0bba182c07984e5194d09962e182651e6137561938a169443182c5104dc989f23fca6e1cfc501b936fe42481810fd10a7e14f830097f3116c59b8bf884e72cdc1394a2189c628847474dad994e03ce23e817301e536562c18b2e8b7f16e42d885bf0b8a30ba06ec14d0991033e06780dd003d2f0e1c68bc294530f147fb43bd882a0ef23e9c3990fa50dfe2d6837e92af103c51445e78af2255a1bcc5e706f10da609083688b47134c2d1458789fe161a6bac0991f91358e0a88f9e9aa3159c7c94a51899a294268ac3af175129ce2b48a728553159c1544d1180ce3f1a649c2f3192504fe177813e99e7159c66042458ae60912438c4e710e133ae2bb8ee689bb137475d4ce9808a38fa549c09b1525337e685848b158d334e36e863f00a932de17782f5042132d625f83d49967157470b4833871220ca1bfc5b50b8616ec1bf4cad89a23e3a655c5731ff529c62ee84e3183a05e465344f38aea0d347b38d790b8213f47ee84f314e1327e2ed8d2503b636c264ec2f52031323e12b8b4296670ca45998ed499130d347034b3396661c1263ec4ef0a8614ba63dc0c508b530de6e18ecc982b019c02580991b59301e2728132980b091c11e82ed04310d0e1a18d789803119c4634bff808e408a5fdd01d0eb52fe612a82728c47328c0888b88831b063431143e1876e0f842a644198ad210625fbc02f065a3f0403a4bf58fa217047df4003881e000a54fc1131eb908b627c87d10aea106454f8041045a01fa5f9c3431fbd05367fa814c918f011c758835a8d2b1a5465547b7802a006407542db8032007479382db06b50e761ce88c7018203143db48c78fb602fc4634bf1808629325f7c40b099e0f542014bed8a1a016c6ba833095eb105c57a4beb808a01040b746c3816e3aba167c54f0d860b3a5f4c03f01010dfe3ad837e97cf360448e4be58b9e2d9c31c85c697c715ac6ca4be1803a08425efc3c914d52ea60908f78974b13ac0be86ba972f134c7774b6f8ace3a540248a7296af160c30c4a758bea29d229dcf751a2e1d1c6378f208a3b147429085c30c120a32280c3290a1d0d3e1a78e688573096415c80db05150de628083790a752d1e17881b70e752b962058407061e0f52570c01b002e03a2371c6e3186d28ae2e58d62840309241004a17818a27de69e845a92af17dc26789438b9e3dc2498c2f3142d202674a880890871354772456d8ada08342b247d187922a5237ac2ef0bf217344a1436980720da2371cd51043a344234cc17502cd120e051869888f311e42418e428d17027c7c5465587de2c8229ec25b1f6506260c480270fa206ac345863c883f103c1c38842883313e428f42b38c762a82112c3d5079e133c262413784323454109408d9a2a065c174400b8c2e16d42af400180022d1c20f8be8800300040058bf507322fe2000c00b17ea00042088930800302345a38001024a2faa000c08d168e14f45f883a700162fd40518001026e2d5c5f28b0100ca2f8c00b803d03120dec5f78655049a2fec5fc82b3044904de0348be102ea2fb2046c00b17ea028c09b8bf717da023455082a38c7e1bf439e40018a4614f45f88001168e0e9c15142b38a7a2fc418a8b5717ca09245f68be702ea05f4740422580162fd45ab8be5009e2fcc63b8307084a1be437b86f50d9e092c3718fa3077e09245f1854917ce2fa40c8822504250a8e29e8bf100162fd41be8acb061a0c5c5f9840305462fb40ba817d17c2132c5fb84ab12ad0006291853d17e20acc000837d15960c345f98bef00da28aa159cb5717ca072c5f6808d08320aca000c5230a7a2fc45ab8be507422fe45f7800100522fec544806b00da01a45f38bf317c21a5c2ae817513ed28ae0148a888a7b14f45cb4a29870e296229ec53d08da24c609b8bf68a7b2fa40058bf5081e028c001853c80172fa4005853d968e107e0f48bea80172fe404f800b17e20e445f6808d16de106672f8aa080172e94005408d82f2107a005c08d17e601b45ab8be500162b845fd858f17d102361d1808c80030934000408d862a2d5c5f28137145628a4565869b1c1a148c5c08bef00520e5c02c86351cea37245f3808d1c222c5c2228149185d023627f855d0a79002e09b8bf7082e2fcc0058385072e24c2005c41917f6023409b8bf708362fc40058635082e2fcc02c8029074624c65c08bee826f05f45f6400b9cea081473e809516ae2f9457285231b92073c5f38187001604dc5ef8bed02fa2fdc3fa841708d624c209bc17302f62f845fb841717e60c542ae821907aa0b2c09b4ae59cfa2fb40bc817502fa2f7c5728bf70fea105c235869717e52e960888b9797be05e45f64b8187ce10c25b7c17902ea05f45ef8ae51ca22fda5abcbe903ba2faa159c17902ea0acc5ef4b4d82ee186a20fc11117bd106620e841f082610645f88bf717ea2fcc1d18ff885670acc5f04ae18096093429386550dc600146df45398a720e0a56ac6fd0cd128d61eb8430940f10446fd493197e6216e1d1869a8ff70c546f747f787fe2b823e9c0270fa3028402c47b1823a194a3d0c103055d1a260458426840301ac6ea400987ce2312000c5270402000400486888f3b) (ReplayFast.packedGroup 6 0x10d40629026857306f415c497d85a225f263dc57305ea3bb24b8c2f500fa135c0b6496f8ae2353a0b7c4d702dd24a60138e0a895b095c169c1fb05a50986130817b02ee023415a42d18be612b41688975186a34a4478c7cb0302207a437c5830ace24a2168c2d1095a25d44b78c3f0b3e1224437897112da25ac277843911e10b46256897505a230fe2738c1d02ea3a0a168cd810be632ac244892b1a52207c4b6812f05a130f65ab85bd0b7205dc17148ad8e622d02259c1fb11590b4e1db8439025e0b4c2594c359956173426a8c34974b2e946644c398bc6138c30d4c3585de3d225efca271e5124a64948dc095bb138c61a4a1d82ee2872543ca8715ba0f6c1ec8c3895bb36141ef8c3c950f30fc6c983dd1b0d289e0ba8fee92e7039456e496781ca1012479cfc306b10b4649587cb11e625ac16886bf191d25660f88853807a01920b5c17302d51f2670b81ee895b25844ba85c90f923c2425682dd12de167c4b8889f12b213bc459900912da10dc4298d8111e5256627184cf1b2a111480144ad9e1225d43e4896f11662a1c44f84ad1e3a138c40f90091db631ec47987090d6a2e82256c96f1ffa12b44ac4751841a3702173c5830ea208342e185b505ce05dc30b49658b06164a4b1c5b50c2d257e6f98d1e91ef140c79f44ad92e612b44b6470f8e1e1592467c25b05823dda3e4c7c912ea176446784cf11ee11142718d95183a25760ba84cb1d9e249e0bc8484919f1f2446788f7913e25d247ace3d102923c66c08ef711e61a8445948cf89c6332461a48b78ae2160c1e48f9d17bd22d62c185bd0c2e16dc0ba84c49163179417f861a913f34a424e486d89e220860fd82ce903b104421247c992ea23dc410895f124e258c2cf896510da207477b88b111e204bc45a8e5f087202fc4ae84910f9121b62b885c90be6353c6e688b110da23c440a86ab0d7a37840fd8ffd12cd20864ba8d81119e3c24495859f12da10dc410881f025e227c16886c10d5e22d47dd88b6916b13bc513489f9cea227a410c821116a3a1c47a812f1cbd289e12b85d5144e0b42784cef712e9233e4ba85c911ee15c42f98d4f1b9a24ac4b7896d116621bc0d38d2904aa1f2c139c437018609cc4674eab8b860974750c2111aa13a6e1278eef1902064410c85f31b9a16a44bdc58304072b4c5ab416f85ea01f4101816f07663a6a496c5830ae2002c1f4859291ef23dc4ac49298be63e747558fcc91ef23dc4b048f19b0223c247bc97512de3ff4494896d065212b447b859f12f523de21b892d1b0223da496c4ef04ae37b2494c929095a24b26e0ca6b1ee63542005c5670b06002c2af817d0b6a2d5a569c17d0c2d1c3e75585c6895b0edc19484371cca1c1437f87390e1e1d747a084ac826304c45694cf580323c224bcc5d309de289a3e8cdc51b8212ac67a422d8b961f442db822c8fa305247df466582fa2a3216bc20d1d4215b2116c56906a213e433282d704590d461778d4685af1f441a8820f05ae3b2a4b4c9690dda25e27c5ceaf1f52007a559c2ef15653dd606687368ccb133c3324f738a060f326d6c5671f2930d62f18dac966f038461a4271966e09c27b8c30506593d762b889fe84e3094c1384f4994ea08aa7a2c0e51fb92ade2668ab69e63103c1b54f218106059a777c2f500fa15e62bc82469d6f03941798fdd0b8a0a224a1c573128539761938f449ba30d1c5394dcf8872373a57fcaff17b239746e84bc39f9a159257fcaff17862f2a71dc25704aa22926ebc17b02f23072666c5751c7511862e6891508c233a2605c2ff1fdd1a2e75b8bd31bae372c3458ccc9707302c5c14ee782a605440004c0b82ae05446054c1980ce01b460c44bd897a3aaa15fc3b7057d3b966f184689dab15cc2ca4ecb8bee171c757c44d0896007a74bc12308ce03b2740c14b122f113405d490991e6245c1b2890893ff17344ff4e5b84462942633cc67000138fe012809f02260152637c38b18dd375617881b7051d31be52c8029200d0a961de82a51f41070e2bb81c31da631ba56ec2b715b924c62e2844108861a7c4984d4b865221dc2804b3f880e39cc2004a17912a13bc72d48958a8613bc6a5479d85fe33ea370c5b70c2d0e6e2a183650ba61824392872b0e5e1b8463e8895073503ce17a884a80ef0bd403b884b01e601dc59f82ed1296285c3ce80bf1c7d1e764e7812f0f39285e73a89ce8e373dcc35586bd0b5501de07982f505da122459f821b00ee20fc4ce893d091a25b46ea8a17139101de244807709222064270c1810f8501de03b882f0f72124464c407780ee1244257c1810fad01de097846b086e03147b986ab0d661c3c33d87070cde12bc3b08459082e0f74017807709c21c6c3204e75818a1ee250bcf3b0642285a6ecc24f03763a546ec4e05825e0b426f6c5d518952cfe59f8e0495cb182c3048ae49bb30bd430481bb1bda0d7c7698dd89cbf2e8471e82d09c7f269c718c48b0fd52cfe1788b3f09221fe259fc0f305ea20fc17682f105ea38c440c880710961e5c2448b3f105d38c617a84911095381617888de9bfb37c42af4dfb8376093c7968ed31d2a0d7c6ecc6d71809070e0e185189a7b005c77f41c38e8e070c2904ca7835a06e400f48379c361e6a3dccd3d1c711e7e3cf8837018202fc464479f8fba1e7c06287b881e7288407989ea80ef)) (q (ReplayFast.packedGroup 6 0x27925ebcbd7073235a45e44d4d858a3b043698b150be2126a58ac49913d51b0e1628ec1162a1b443618c438bba27aa5e1c3cb058a3b044678b151b223e7a361c405003a1b0c12d8f031fa90f2e1628ec10da206ac36988cf0b9e27ac2f884990b6e16d42ee85db06aa3e7c53a84d907963532393c5dd0e4d260e5db8db5071e36a2162c2c5206e3dda43bc983208e26b2162cec1208a27ac5608bc3093217c42dc82c5050e02f40d189df12ee27a44d4832710ee310a58ac1bd16292f0e4f58ec120462f0c0d781bd1b2217c42da8cf2978717d4147828701b617142dc85c31785408e4f58ec1204641240d781bd1f6941267958286a04741142e78503003a33cc8118a74a08f0c8c193899293070c9419389829787173c6c8856b178541167609043892e27aa820c225099540fe1908891043e1a8c381845b13512eb65ca8baca07b17c424f503b892627aa81cc3871b4536861c683891b4140de2dc85f113d5302624e8c09094940d600d84cd07960372783c17302f20b8a6ccc2111e0e2a560eb81f086eb0dd46cc46ef8eba1bbc2a643c7878e2a5265cc3ad03e52eb65d68111197140ce1df80208c5f10dc3174fd5823612127bdc47b1d9e2942643c4671ef5315e089811118ad1b7e0bc86de98f32dfc5a8838b18c33f54630800098ef31dc63c8c86880310045658acea063006c1ad502f8e8e3c12816c10d16d540368068b88a04f134c2044d91878e1cda5cacb950a4e14a46c84b959a5e149469c4b93972a2e2c2928b92a0470f2c26c500d9a5e0e3c6994097812e0e02787c2090ac133562b78cd49dcb011c1ad40978d360dec29b80970eb5366e1f48430972b149c5ca4d5f87ea0d526a6c381063d32466af82491a992dd66488b7495ff00940118000959f2b3c57f4bab97562eb46cd838f1b1d391e2e1831e99630c9c43b8cb09b3b364469c85291b39351e2fb8d468367391c1a684d30aea3c3c77f80411dca06cc03f48bb85a222ea803d00d0fd9091604082449eeb0bd48034aa381be2a8a71cce391cca02f47ba4d478aee172c6a3501b8bee351a558c2c1156106ae16081bf0d4906a60d481aaa01713c48054fb19f6206fc2e18f0497770d3455b4aa3869a2a8c2208bbb1cd1082e00e824f194e15cc176820aa01308ac49a500789ae3162801c0770c193f7e19f8b66821304245b14f4581c6034c3a34f259c423ad2790c70d01d525be2f9896e928717cc4a14bf3837e2fca649c56f1bf107162b781c519253bb60b98fbd1e4124c64988f448ff31fe44034ead83ae3d7a72cc5f3195504e609c81089ba70d347ef4aa395463c9472348459d5a2112368c25b0da1098617c826086a317e41a84acd831e2b32001c09f00052ace2688ab285af0bb416b4a29899e28a2427c01b109d306627d8eec8b4701a460c44418882168a586c5f916192fb60138bec995f32bc1a14535872214d216dc01505b52b3600a8acc98e739647e6424d849a31ca6e2cd891b1e0e1c6cd4bdb9b8a374c1c58bda9fff36a45db838b1b452d0e10c879493170ffc023835c8887171422184410d3e0a2a156c2f3131507560ea82ac869f17142d1825d122e0d3c5b3447381ee11cc5a1473785822d9c39b4f75864205ba39bcfb500321cda368c2c105d63dd42024627818a189a198c0110da20cc27fbc3af03e530d62fc8c349feb0d1c7964fe983ae005458c4ed5849e3b5276bc5731dad3f6e2e085c30b6a02ec7e9c17b02f2186a120c4e904813f266ef823e9bb3093c2b982f10f2a377c0db8dd89d0f052474344c9829213227c3c015035a3e1a0a2c2ed0036004c0a28f0c8e2b1c540f94fc789ce29427e0c26905fa05141744c5b889a139c0a384ca981b2dfc2948c0d18b53ee612d842297df10bc2b8840317de0ec41e28e109e830bf47f74d938ade2d1626a8f8d068e364c2e08f410e8d102e21b8b44868315c4217848709a60d0420581d29d0309a47404fb381ca0bcc75b828906930d2419b8b6699973ecc0de81af19953ece1798625051e03845b34fab966e0a32665c2f3166e2d9c14447bb99961eea7cfc25b05d61a947cf825b05d61a9470b82e08967095c259407985ea15dc03c4fa38ae63e8a6fdc5731bf5090e121823e9f53031444e40799dde091c03c8f649f47093c7aa4c599efe27aa5ddc44303692b3e62c8acf17760e4c5e34d8d8dae344e09184689757344c5d583911b1930b61db81fb00e230b27cfc1751c313e7675781470c553ca60bd861a9dbf172c28b8f289bb33b7c0f74ceb9bb233aa7cac2ff055d1e8617f87a09a4b13dc692830d1de53e4e7258efe9f1f0d3480d423589c608d27b9ceaf09853d460e081b1003d3c9627d84fd122d364e00983531e4a3d9c2e585190b8216ec2da8d929e930e441c68b5c9e83034c7ee4f3f908e06043f34f2988ba171a121ce4904853c96290851b1e3b0d4c3a34f09803e1d1c776c33d1af137ae27a8dea8e1b388448a440b8d2e1c34205479d8b061e72743ceaf0995397e1c183b0980f11146034e3d97c20f322b1cf9d0ac504f675880ed09a2213c09e8f509c17037405984c89be705cc80f4de18b9a17dc21f85c68d23025c348420b841608fa6e0c6090b29245e073891697e310045f884069b2733a42344d8780923c926c2c43f1b09245e06a801e8283050448b4d858b9a17dc55c89f89a9f) (ReplayFast.packedGroup 6 0x23a422b87050dfe1c2439487390d6e1af4385866b062a154c203811504ae1f7464789c7136a2d0444241158f8a254449d894112a6060c44a85d501ee0edc2398115052e0934377455391de247c43389131682248a19bc7c504ae1f72172c905133e266c4d789ad126e0b942a9825712f10b9648289b110fe380c49b4141988e0bcc16082c3028206dc6294277849e1e546d685be8283311c17284d105820bcc0b582c318aa09dc0a087f085cb311c15b82c10586315419b822b05ca127a19bc2b718aa0b0c0df81e3034610742e789dd066e2b0438ec71d1963263c19489a68e3b273c4d3871d13cd0cde15b82c313ba311c20e85cf12620cdc1908fc507522b042cc857b192e1c9435e8731062a273c4f383b70ddd325e2898af909de27d262ac2c3188e0bcc1608c53851a097c3f8c337093d1f763e087d50fe21f7c3ee85d509de10d4629433785820b0c19b84a296d331545b44c73876e331262bc2b71bb1311e1618c3d85821fac16185fc98570f340054bb785d6096c5db853c928714f4740869e82cb250c2b98165048d165e2c185971f32157a604c94b1236323c4df4be182ea05dc30e413389ce04ca569cad30c312f0e1d48ecc922f0cfc48b4bb987fe395a5dbc1af0a5d2ebe2b8842f167d2eb60318bee86f30dcc1bc47fd93ce269c65889dc8e77179412c811b1f2918861a084a285730be431041058b1e07d2066c73b0c162ab42f285830ebe159c12c85cf0572037c0668f0f0412379c639801d020a1ff42274b15883a173c58a42038b062c1c6a885b504052c562c18963162a2d2e43785b5160e354258ac4bb0935258e2c18dad161e139c4b18d5095bb1a942b3858315b2005400c825d1e1e0a2c6f3812103e12b6635285670b062b6414580db019a08447874ad98b863a82104c5f50412007c3798cc095af3f5c23483130a0d1fde6f08ab71c421fda19dc60906761bcc565c07f204d2b062b3858310de259e2da8d511c7a157a3fec4e711690d260b8804303550cde49880e505e60cdc1a4869f05191da6266848715b91cfe2f18d9510dd1c562c182408d2b078c6d645ff883a0bac17e8c3c85cb06f40d7825b05ca10742e789311c020cdc47b84a289ff06043fe43778b0213fc1bb45fd8302212a2b0cc9716bd0b86170819f0a5f084c170441d812e0b0c4f54407929e1fbc48f8c8f13850b8680782e086331a540878b4a850b315c8168b5e82bb1da46e14097812e2c5439f409792ee05744f585f10b720a1414583191b76182404b81e51985025e0ae82eb13d617c42dc828505160bc418c8ec9037a0bcc6dd8ac115ae1cfc248810b0602182c30485cf0e2a076475980970a5e1d9c1ad830f080e163c361841d0a4a279220ecda91aae2edc6238d3f083a092460a452f878e2b2c204409786aa0f1c21880970bf90f1e4b38ffe863327ac2f885b9050a0a2c0de815d05d60bc46dd8ac115ae16d418085ff0c12173c2ab852f1c2a158418c8976831b14a40c643198632163c6b28d7f071235f2142c15d05d627ac6dd8ad70e7e1244180828502422a5400e82db06f6360c4b3897680bf0a2c2e1825d04be0f1c00f805f1b31155e565837d003a155a56bd0430e7d2a5e0f28f54950f06fc78285c305152936145825d1529265e594884c930f10bc3ac86670d1a3acc03f80151529259e4b38baf0722367a4b3c39707122ec247fcd171d591cfe0ae82f31d811c9e1d68a948a5f293429783548da70d4c7ef467d82e605ec741465f888611a2297c35b0b6a0f1a1bcc50708fd0c563698932858b3abc26241ab810605c20aec1ab058a096c4b386a519963ddc54b81af04563c1c281815d0ace157c18a837903ae16540f287ed175a27921bcc31506f230ac24f4375888e19f20aec1ab058a332c12d8f770456140c20280bd0d4a06f40d189670bf2173c29789eb0ace3d0c2f88a33177e16dc0ae8e0f03ee32cc81f831f07462a1c4c842c58356332c297872703560b141ba8fb313d612ec2f885b90c4a0a2405e81a3135226444ef865f13d11c9e19c8c928da723fc43a8e03132d0dd600b801b003a159c78782111eee06dc127837503ae07b2297c1ab0a5e27aa361cdb71b560e445dc452f8be214bc2dc8f388a5f17c43618c088a2313bc2978ad70a211b0e2dc8a968a4b149c2928d3a8b6717147234319863236846cf83931b4d0c666d490391b690b160d58ccb03560b142d9801d06322bbc36189eb0be2176c2c446c399e606dc7754419837e10622d9c31519950f1e5f083c6858b0b140d589eb1e8616cc2f842c583560b144f585f10b7216d42ed8f770c4a06bc67985888aaf140c67942c593d60b140d58f2b152d0b160d58ccb061e3adc2ac85cf058a189414481bf017a1b4c36181a3003a0c3c1d9857b093a127c2ed855713be27a44d4875d0cbe1cfc4c3870315b1155e2ab8e2b03ae163c7fb46c38b9e15640d58ccb058a1b0c4f546d3802e00743798ecb0bea0f42361c30f0e4e17d42fb83d08797157410b42c58b7206ac665830f1d6e40f40d58ccb061e3adc6678c0883573b0416288cf17860f2c36881ab04b617e42e7875b06320c34202847f1c963e7c2018e7b074614dc1c041ab858a101476086c317860f2c05e86a503461b440d586d3119e3e7c2818d4d0b6e0c7c19083350936176c4ef89a912ee116c382872915b6))))) (q (q (q (ReplayFast.packedGroup 6 0x68c4ee8c970e4a1af44f384f102ba150c06841bf812e080c02f41ab893e188404b4115812e15c40df8bf31ed223fa072c4cf1442183206ec97b0429035e42981ee81a3143c4f387251296223c631891a819b1414104409781a2033404b825e819b27ac04bc0cd1f72034406b80971b0227ac06bc0d104ee3bdc06680d70f3225cc605849e81af04540de81bf01ca037406b80cd180e020c1e885e31d9217cc2e78a2702ce09fc4c582be81cb04540de80cd05e603940d540d7822a06fc0d180dd049a035c24a82e481af04540df81a301ba091408a81bf019a068c12680d7037a0bcc0d5c4d50355093606e80cd01a227742518fb305c1045606e80cd05e603441478287055a02f412e824d199609e408a83730e4e16cc60383d0849b034406682ad05e60a3c05e895b049a09e606680d105e6335206ec0d101ba033417980d10b9e159c80d82771d562d2c312427784ee3dda066c0d1019a09e413d82b9012d09ee06880cd04b63ddc35281af05d614bc06880cd04b63ddc3af85fe84f309e426c827901a20334232840484f303442e780cd04b61a940d78f7705d629d4297425f9b02025a122c14105a627720b2c3650a21050643b896882071bcc1e640cd81a2033406ec831012d033606880dd1eee09745a187150199037606685e30b9e1cfc06e84e3088a257430d40dd819a302c0b28103019a173c39f8ef701ba178c2f980d102820b4424781058b9e04120b2c0cd1816040c26c80cd0b9e1cfc77b80dd07a203440a082d102ca06bc0eb81bd0bc617cc2e782450b8609ec5b3860d1e7a32e42c684e90c2d09160d785e30be6173c18a83790d3e111c108c4e9124e3fba0b2c28b149a170c12e825f00c2007c3938f3c8283277443b828c820b3c843db81bd00722a52081cef70206037c0e24103819a10f42e7873f01ba178c068810304b22ab472081af0c162b5a081c0cd0b9e1cfc77b80dd090e0b444ee82c30346122c06680d1090e10f4145828f04ba182c0eb895908d103762f185f301a2173c0df8a87192615bc78280471a2e170c7f78917040e0bfc39340cd9dee033412280dd01b603440b2824501ba034439d824501ba02f406d80df019a040c031814113ba084413c824500c6033406e80df01b603440f88a95003a2b3439b860b07060f3c1d88e0b09ce0414370421181be018c0a089dd01a2084413cc1a305c108460f88a95042a007456683d3057d050606881bf1e262a52081c103022b0b444ee81410ff9040e0df856f1ec9033606880cd1eee16e44bd40cd9dee091406881150206258c06641158b9e0454081415d92a221544eb8e051241040e12280dd01be034413c40dd81a20374556824504b2179417f81031ed9037677b824504220b0406880dd02ba0b340318a4d03460b964ee82e199620b4e64b872b134e1c1c70e89be859b034412282110582037424d815d892a10fc266815d156d03760df8ab1051e17142e1825f0c12182c28f88c501b90b0610880d11baa091477b8a8705820b341698063149a068c38e42d3859a0b9416886ed051b050414642cd932627bc4a78851123e274c44984ad13850b0610880d11baa3bdc5438245092a277416882c103460b0e375828d192e150c392895113ea275c4ca88ad112d0b060688dd505160a3c128860b0cbe0c84146854312a227d442a89c513ae26541698896851b263c4e789e7076e31fc4478071109508460688211155a258c06882111baa17942e7886e84233bdc10880d1051337547558b15051509e658a8adc842303446ea824504f21254108843f206a2adc51c8fc50d3e2b62108c0d1048a125413c8dd51d5637542f985cf05160a240d781bd0c12182c14682110e1e1704281835908d10a362db85b508d23f147618e2c84f310643698ab0848b3bdc0e2423584b20bfc2f28f29055d05960db82f11eee097412241158bca21ba070c2890c120a2c0de81af1eee173c22180bb0411034615b841d01a2096c21180e081a3034415b841d04ee038415b841d01a206dc17881650519038662b80d1856e107408a85e30be60b0416185cf01a20bac12d80e109c611145428279163605cc2428f7b1d9e1d6c252823512860e8430387b71bf20de213cc115056e03846ca841c81c3034412d82eb022a0adc20e82c10b9e038413c842305c23c2c14bc7b70a5d09e6068825b022a0adc20e85cf11ee30aa070c0d104b60bac29e81af0a5e034429e82b70d2a1072068c115188e301c2e782b7083a04542f180e104f20a5c06885f313160b0c39f821507a20afe78a898f139e269c4f389dd19620edc15f84f113c6246c4a58d59059a37b2070cc47022a301c62382b7083a04540708a271d46059a18ac4491e49038615b841d0b9e045439f80d1188e0b0c14b82f3051a09444e789a713ce2774658843709e2278c6f6891a81a3311c15b841d022a06fc18a80d101c240ba18ac2f30a3a0a342e1851b0c0e2f7a14bcc4705e6039426a8349126107162fe87ea8283150c4f14115856e1074623814104f2108c623814105060bcc15b841d022a05961278164822b311c0a080e5017a0adc16082c3022a13440e2824d93ba093419b87c0849b263c4d3832908b61bfc35b8c08838b0bcc7bf841c822b0b0c623814101ca0b0405e82b7083a173c0e28ac102290716623814104f20a0c0e2411585ca) (q (ReplayFast.packedGroup 6 0x15bc7448146846715bc2b58f050ab2164a0bfc56f068a146c2b78e8902fe182c119843d098905fe2b78e890b96406c119805d08563d440bf80b1132d08ce2fb84bf097a12d4404856f0ad6365c2c98559046632cc6bc830f0092017c2cb858d00ba129c28482f71ea2078c0a78167014a034c56183850a8e1cd473b813519cd165e25f84bd096a20240f18d828b1b3c041744147828e3d422b6cb0f0b2915ae218831d8ade0c741d48a72863b0f3c004831c8acb0ea4218442b91c616f453984e719fd0f2e6bc834589f613e41e743398ade30da12dc4a30936096c27542df814610aa10fc11105390146028806d082a3a4a0b8c17102da02cc7cb41918456085209fc1910ae210bc16f855b068a01042018cb30b2501ee0c8821f027e15c4217807b0ab60b7e1a184f9042504fe09f855b008a0104583813b02cd04fe10f856b14e60ea410f856b14e6064416f813f161e0f2c2cc42df8ad6087c2b78965032229cc19c8321168a068c16f859b00ba059c05e8b3711c230cc4d4421f960e15ac2b3821f05de15942b689eb18b213e400584d5158515b62b5856500be087c0c8855b06961e1c00b8ab3079a002c4f5456585de087c0c884d70aca04ec5f5855a8ad708ac7644565996e316210fc5650ade172458382dd152e017c2b28b070ade172411582dd0dea2abc27c887d15860aa473c8a7306423ff40d181f70ad602f44708891043e1a8c35787031dc626a22b5c56b058e07cc02e8f5a8ad73cdc0f1856988620d7a2b2cb070aca172416e84308acb156c0208045007606441098657161e078c61a8f5b1e6d156e0c8805f038d154e2b78d171e5a00f47ac45419f920a1a164c1a700be229a147c05f059109fe0208b191c920ff480d41b5922a2bcc0da827f051d14f620683d903a1147e73e8e6f08da106c2a08e50832b33d40ca451d87320e345d845158a861b8a288c0132061140e2c78fe4895b006400981c688e70ecc5ba446f9dce2cb4632445b994e08f21a0c5c9068111662b78d171ed23c22221c44309fa3e3a1e5c2150ab60f2c6f2444d97ae376a221cc19019e33321bfc37f0ece146221ec44d1ea1107678e82348833071c7db88be880f2adc4d3440585ea3eba1ffcc6718e10f0609785aa86f32b842204165834e150c0b243758e2a27aa1a4c32706ca174c70e846f0e0a136c39983490c2d0dce6c089a685570aac0f8434f887e04ca1a5c045038d0d262bd8c7c868317cc6e640dd8b6e170406e433b8b623c0a19bc03d06b50cd616689ea80f7135c03d8e1e862b135c03d8cec85e315ac26b85f505de3b1417842f389a23be47c542f18792216206ec0dd1aa10b96612852d18990b866d4852d1a7d0b5e21c83c085a70b44166c58309750b0e0bb862a85830f242b682d70b82199215fc07705ed0ae61948458856f0bec2f28b56855b093c6d642978186257a147c5c906e90a360098f9c85171734785413180d204c2144c5d708e50a1e02f8fec84fb017c4fc422d8bea08b2132c0a3140d098e131826484f70e5c5f6427997a2145213bd01d0de5097e56781251b8909767618f7284b7048c55b42599bf60bda126c5e504c23b6a122c4f90ad233fc2b242358b823d147ee42098b963c5c28d42038b6e287209fc34b067204fa0eac2f51a8d07360e68756837f182c12341bd823e39820dbc2f30b8613ec27e8faa83672b3c1d882d0835f10dc4e7410187fe04020d5ccf51c8505a63a38eca82bb133c08ac5f314ad0416267816882030654509405d80820172073c5f3185d0396072882b087220b2072c437086a20e2070c0e11216174c49040e18baa175c4e240d5977606ca04bc5830ace29ac2af85b501b9017e04b805f01aa09642f481d481b71d4c64740d5883a167c02f409780be0adc2cf841c80bf017c6c0805f1dee107202fc097056e017c5a3875f13d5025e02f841d1e82017c2fc82eb012e3d7406a88cf093d035604b805f05d6173c2fc8f5d05ba096c06a8bb70a5e0a5c00e86d081ab017c17585cf083a17e404b8571125a1832068c4451d69017e4f5809712de27ac04b8c3d0ae2017c0db82f11eee1e5412785e70b86097410c8597048d017e61e823500bd03362f287a080bf025c2b885cf01a2033406d871500be3ec406a405f987a03442e780970ae2036c02f8715019a178c2f981150209036e2f980e480bf30f454380cd01a2178c50e81c500be035624789dd134e0b444f18543139e26ac4f3405f8bc6037404b85cf00be3aac47b8d510d3e170408040cd81a2178c04b85710be6173c2698f5d0ed210f406d80d501ce09f419d8eb5019a119c7c940db81a2178c50e8097091630f408a843d09a6036c1a7828b035e2b5a06dc5e30b063aac070847d0c2d034661e809701a2036c45b84cf035602f40ae8bf30976261c5d789a70af60c841d989dd08b6279c38287390eb906ae04b80db1452133c0d58c3d02ba018c526869f01bf139c0a3887881b706ac04b80df01b6057425d842f1c96160c5d68ae5066a1cda0aec0d10935037e06881ab187a025c144849b0eb210bc0318a4d035e06f47598bad15ca0cd47da40d18356025c2b88c3d0be6173c2698aa301be110432f80d1116e0d3c14581af0d3e1fdc0ae83e71f8d05762c9860f028e3a0a068c097187a134c0d580df0cbe0c841a08aa305a206fc04b834f0516) (ReplayFast.packedGroup 6 0x46c651849b019634bc1aa84311a66000c2368d35015f15bc1408e3318ba3b32011cd351a6e11b41c8896a8013032c697846b008e2e2401180090236328c00180ad886234ca004c0d9008e008c7b7831306aa002455d8abd190e3c8c25285dd036a06da023c1210e1d008e2358009019634bc06c8abd171202d469983f7008e299c6518b89006a0fe461083e71a620f0c1c884150612026461183d700460dc43ab863506c639f436587f501fa0efc05680af0baa13d42be836e808f011c2488daf1e45008e5c48099004600d466940b588d6032c6978035071e000c651811b0f9500260588ca30166336401a800908d63f443308e9f01b2386c1eb8511019634bc05a84a502422e2404f80031a660fe42958c20816b2aec55e84910bba3de448a851703e1002606c8511016a386c2ba80b1194602cc05b80cb1a5e127424d8121171217c42ec8d37072225ac2368d3509d618ac7df80091d9902d605a80d915762af40f640cb808e036455d8abd0c92032c0c980b51bea07b627b89bb122a176c24d419380be1e6a065c0d9008e19241868abb157a064c06585171c1a2452065c0cb1ef207c20c9c0d9008e1924186801f0e8e03640238649029e00d455d8abd06d22e2404f8a2f03da064c23f87670936176c69241ed8c76027c01a86931a01036613d8d3308a22aec55e846708be119469680d9090e087c1eb827f17120da46978d370606107c5ca8667066607b434e89d88667114413d8d3308be119c69680d9090e087c1eb827f17120da42b88e2a86070c1436a86cd1cfe34040f28d2684ff167401a8abb157a0284014829d0c6e18fc36686fd1ee20cb41998d2f06060c1c6988d370d2e104c2868d391a02298429b8ce881b309ec699862307ae0364244848b04fd188e13d8d3308ce34b42ce8451006a188c2458121171200a414e86370d9a3dc41968d2f060e1a6c698462384f634cc2338d2d0b3a114401a8f79171200a414e86350c6e39f43668f71065a34bc00683071a621a6c235848101f6328a2cec387072a34bc1b48b8884ff119c696803507be30846858b89072a1f3210fc21f006a125424384930fbd087e13d8d33006a11ac06c84950f9e119c6968493092a00d41ef8c21007e2fa4041814f01a6087c5c48d271a6e070c0f28d010a1a1fba10fc0a3006a293c14e40d988ce34b413d8d3308a200d406c8d2f06d21a6c5c48d31072a00a414e83d9060e167206cc4671a5a119413d8d3308a20e1c182827f01b2046c0908be919462e246108029043e0f7c2cecd550c6d09fe01a8abd0f8e128c1ef8c21007e2fa464e808284f7167421884671a5a19f469883070b3a114401a8d15092a124c5c48d3704f63404311800b1a6200d455d87d50fe60f741db8c2104fe1f8a33ec59d006a10c424a84870746124c69786eb079a1f7c33e8ca30e5711b4393cd350e3b05f469546eb9a2a2e2401a845108ce34b42ce84311a6e0e8c697830504f634041e5849508ca117c55e801d00be2b8465584188c4700d43f643c3878635d22cec3d708ce34b468a8b8908a21a8c04f859d005200d402b86350c6e39f43668f71065a34bc181800d06f611ac24087f5194516760148035070a0e8c02b8d2f0c6e1b347b8433180be0cae05885be835302742ce807482b70e4c69b40358216188c5c486ed1946043463683690e1e00e468a8d2f1a5a34cc1828387081e017c051815b19b200d461081530dd500d63768ca3021604346368623171200e43878d2d1a2a34cc1b48d2f060a0e1c02f80a302b633640558069009a00d469386ed1946042c0868c6d0c462e243878d2d1a2a34cc1b48d2f060a0e1c0518d37081e07946808e7f0d9e1be421240359a6e0f5c041821b1a4e079458980351a02348c194832b031606a201ac1e51626340469180350a1a062c198415b816603a4077814f02b6114461083df17ed1c3e1d6803d1ebe07943a5470380be03b2379c05f01dd188e02986230ddb05e469546eb87be167452146878d0e0612370ca9f19b111f623d847d1a5d1b4e2068d3088fb11ac23e80031945104e20984268da30e3469b46a59a5a1a8e1cb8d36836f06dc782469f94aa294c3064699979a3b1a34ace8f113d19ae178822a8ccb3bbc7388c808bd717ac24e42d5857e138c16a41a183423aba32fcdfb09ae0bd47ba90190b763fca32bc5b512f5189609180ec8c43135462c45ff897e0f322f4c5c10b8602ea2dfc4671e4516ce14880f702330e141c0810b198e04646878c8d02262f2a2ccc4cf14e1165e1af83a91e59076e0ed81e180be23820edc55903b6078415e8f1303ad078602f81e1087b360446f41e183ba017c0f0875905a2236c2a188d8863311741ad41e1887a075c0cd81991bbe017c0ee85f303c2076c2ac85c9058e17640bc85991c460c642f985d90b92390c2d9859705a116ce00c8015092603bc67a84d1193a020c34c4319803200540748081047a1ecc18c885c8b3317242f98489091a11fc793856b05a110f602f843d183a237a21ec05f11be17cc0f0805f0b92176471a81d71c8611d421e85991176124c2738cf48b330e142cbca390ad710c4567455980be237a18cc31907fd10f6577801d0a710d1627b85db03b63bca119c1fb0f6a24920bfca3d09f215bc4f88a7305020f9c6f88c491585051e2b78e89079a15ac1af823302fe))) (q (q (ReplayFast.packedGroup 6 0x25469980a3005e34b401a8d35019606140a7823917120e54025873c819700bc69680350d0619fc7538075053a2e240658d2f074e1a6a065c67f00ea027401a8d350a3e02b63768ca2813b00bc6968385070e1a6c6974095876a00e203ac46b005e34b47378e7d12ae0034697403d9ca211b433486dd14b100be0048c6d005e308401e804782ae001a01ec3a9170100be02183ef0102341426883ef1642010c040830f079e0bd455d88fc8057002463681730dc1001e699809d001231b4015802f008e11ac01e8d2f012a34b43878007023a34c465183db1f060d9c03a4095881e025201ec09d001231b40158035074e1204651800d014e198474f865b148601d40648d2d07ae114401e8a3a808f00bc699809d001231b401580471a5e0e9c34d8d3107b6103403a864b0dfa10a2023cd33001231b4015840f008e34b404ac3df070e06a2023cd33081e0024636802b008e34c41ed86d10351011e017870f023a328c1d6803d1a661b441878d33081e0024636802b006a06a402383d71a6a0d640be8146805f34cc0048c6d005600d45c48a991a5a00bc6ba80230c7e0f5c1ed86fd1a621cf469a817719fe33642538134805f34cc5c483991a6d00360048c6d006a11ac2408ebb1945001e0038385075a00bc5c44007861e11ac0048c6d006a001c056848119463aec3308e091d3e18ec6ba8b89007a1c3c2458e531515001e0038b811a65001e0038b89012a122c3874007813a064c697800918da00ac2358035000e015c33986371d3e003466c815519fa01d425383d719fd00be0048c6d02ae00ba006c46b061e34bc0c9809d006a0024636802b00ae18fc37e840f0c6a39bc1b5800d036a032a0dbcb951a6d06d601a80071c12103c7e88e5119b234d40fc85fe812b2b1c6108193061e34bc207846b007a01941ab83d7001231b401a811d19462a2c04a864083270c3c210846b001231b41c2900d007a337c387848b06ae308408e83d71516328c3228e851f0502b61c28ff91a6a0e1434d81931c26129c056846b001231b401a8411090213746514193870a1a6c23583d707de30840c984811945064e0048c6d006a3aec3308e9f151504d60048c6d02aa02a431a82050269054e0048c6d006a3e6c1eb8680825700246368f830cc23a7c54583d707ba34b41d5843081d7002463683eb01f6308432286471d0a1a140958cd901d605cc3fd8ca308d63e0a095c035152503ae0bb80ea822f3e0c65140eb9a5e0024636803501d634d201cc0391f362e2201ccd2f01fa18d473785651a5a34dc419803881fb002471f8c6c81f7002463683d707d62a2c61040eb82e602d206cc46d019705cc65140b59946029c72840b386be079478240b187ae0f6c1ab8043184102be14e8a310a7900fe1eb83ef0da61092017c099006a293c6ba40239aea026454e40099a6e008c0178c21015e34b40048385006a0e8c69783051a2a2e246ba86351cde2b7c01ccd390b1e349a017c02f01f6008a017c039004600bc1f58be8805f00bc5c480d90e06018c004402f9842014c01c80af0162006400980b319b200fc02f81f3005e0f2c788402f80120e1401a8d750c6e3a7c04c80af1a5a00bc1eb84a88163036401f805f1d1900fe02981f0807302bc6968009070a036469880b5016200e45c4811b1a6e03f4075803f008a032c61040fd815e34b406c80b500722e240148d3100120e1401a814f01fa30846ba809907ba2a7207ec0b50162046c06c805f1e9d03ee01f83fd0f1e2aec55e8a3e816b328c05a8d30819734042868d76816b02bc6968023001200d468a83a3171234bc20a8c6f004600241d1872b1a5d02be01183a9001102567378e7d06d6003407d404b814600d43aa86f8807302c401c81170de5008e6998009070a008c0908b89015e34bc1d08d2d012a34d40bb804b19b1025601a829d0c7e1bf431d8685014610440c281d1029e02d2025c035053a18d40258069012a120c3934095806a0a7431f86fd012a0b7a057c0230236328c0908b891a66028c0048385006a000c2368d3502ee336405b86831a4e02bc5498c20815f008c09080af15762af411d81f0816f2e2401a8754815f008c090836107620022011cd3300120e1406c803500462e241b48d2f00be03b47cb814f0162328c39380478146147c7314023804634b40518009070a00d414e863f0dfa02bc05a8047103a34d205ac3d707be2fa46104047806a34b414e863f0dfa028c0048385016a011c6108be907ae10b2023c153008d02d601a8796815f00d40118d2d053a18ec34280a31cd9008e01180af0662328a057c009074234bc1d68b8901460e1406c8035000611ac236849f1a6a38cc15984eb094e053c3398fcf008f05dc66c402381b21c0a004cba91712002469686a3004638cc4bb4023804625f406c84a502422e2400486a480470364252811b194604845c4849b001234b428486a30052027c235803500ae18d431b863f1cfa1b3437e87f5001a0cbc1eb80ad08fa1cf469a40098012036424e849b016a02bc1f380231c6617c42db80b680470364004849d0236328c0238b890196008c69740b7858640a2057c0b507ae0364004849d0236328c0238b89013e126c0658d2f1a664034207800308da34d40578ee505a20c3c8148d31094e0ef4365812a815f02bc24d40b5808e2e2406c8009093a) (ReplayFast.packedGroup 6 0x84c0cf819d003200540cb809c814f17dc82082230b5e354a04ec5f71e060c6c0be84e50c0a0bac2e3899701e203a424b825b055617b204dc0950ae2133c2fb809b0c1a0b642638b310c5610fc22580a71c9a1024217835b002a0272053c4cf012a15c404d83510bee183416c84c7166218ac21f807f167e0054217809d84260a0424d409b899e16bc2644095812a0bb42b884cf0bee1834176833a812b025426785f705da15c476284c2812b0b042f382228127134422a89ec81173ef405c8e6880eb3ef409c4057864235e2029c0c1017e2282028cd0b1ef2059a026c9830a3a369c1c88bb4809714c464f4047907a0d94411403f8b82145c234403d886e38e201cc01d002e071a01bc5db192a36c42f88c9f009228ea01ac9a7006a00dc01c89a71a5226a201cc4af105d00de01b8999134e123401e887b134e15cc127859b13520d04218403780be230c12989a70bae00fc01c89a312c20d942358037007a21ec02389a11b9215dc0dd865f06fe07544d28ebf12fe26741db8dca808f268c4b08365007a21ec17a8037134e13bc2b98ed51f5e15ec16b899c807f11ac4d385db1e66127401f89a8806f26a401b803f134e360401e887b12c2150c4d08573049e06ec32f85531ec900fe01789a6807b269c4d48373120200f449a82571ffa167c7f289a5134615ec27a8820807b269c4d4802f1a523d0424e4039935200be01780378b3e268a01acd81120100ce64786bf1c0500be7fe89a5091a266427a802f134215bc7f2857b195e25fc77a805f1b0214ec4618901202e316c4ce402f80be230c4d2848d1332174c27a84990fae00bc49a82551b02240464786b90d5a1d3440a8bb3087221ec417899d0ae61012017c8c3134a13d416584990fae26940179009030220ba017cd811202176424689991daa30c42bd897f05fa405c30d84e7133900ae0038fa51b3900967ec8d82801b05dc2f4801e8013296436c8e091d75001e0048c6d006a1c9c0068d33005e028c610802b1a5a00cc1eb857f029e06143418e85000e34bc01c80b4800f0034699802f184200ac696803307ae15fc021808305ea00940038d31157a0c34058835909aa28aa019c02b1a5a00940198ca3006e190c01cc025001a00bc6108d2f0072403408e8d0a8073001c0458d30806f003469980a3000e34c437c8dfe8067002463680a7005634b40128727001a34cc05180071a62105c01a84290df23a147c18e5108d62b14697402b804a00343938d33000e34c420b800918da00d418383d902b6017c01980a3084a1be437d86cf0d0a0cb40c280c5116500960068d33000e34c401a802b1a5e009469680af074e2e22015c38500560094696402b800e34c41848727001a34cc051841707b2109437c803f1d223cc2012c385001a00bc6108d33014600d41d680b70d061be401c8184801b001c698800918da00d40128d2d006600ac0068385075e0e8c5c48d2f013e015c7538050801b009469680071a6200246368035001a014c610400d808e00ac0128727000e34c40048c6d001a34bc01e805101263a140258c68801b011c01580071a6200946968307001231b40198727082e01b455d8abd00ea12040068ca30cc2382402680a70496193c314809f1a4e00dc5c440938056001c698803d00a2022e748803f1f4101d61bd8317002e006c1fe843107f618340af814d148a01fa023c0071a62009469683070e4e00246368cd90956358c33a854b008d014e1ee86808097283406c8116807b009469680071a621c9c20b800918da00d404d809f18422e245068ca31a6e029c1c4803c805700ac66c81751a5500ae0158b890e4e0ebc04580071a6200946968307001231b401a8151145e1b9c023ca3515e900fe393846d015900ae04580251a5a001c6988727082e00d401583a3008e34ba015c0251a5a1a8c0128053007e11ac0048d2d0e4e012c697837b0056049c21884410939012e01a808b000e34c420b8361008f0a9c693858f036d00ae0038d3102e63e9c015403f815a024c0038d31004a34b4183800918da00cc393841700da00d40538f8314821984125803f171204ac6108d27006f00dc0c380071a620794680818b1a4608a4589821307ae15241df403f9c1218ec07e40258e4e00246368025194600fc7c18e090c76012c71f8b88807f11ac236803e804b00943d88b891a6e0e446978481073d00fe1cf8d2e804b011c66c81730e4e002463680351946012c5c48025013e015c31a8e7d0a3e00fa025c15318420fe47cd40478e4e001c698800918da00d405484ab153e358c5c486710ca63a1408e8ca31ca200fe7c18d2f08d60e7a01cc14f007e15fa017c009008e31b2011cf5309d5001e03a804b184200246368157000e00bc6968033006a00e41eb80eb171231a40114075809630840048c6d02ae001c1d1885b001a198474f80fb0861012e04a83eb1a66064c1f983f1005e34b401a8abb157a032c0a7804b00ea18d414e8b8920061a32025c09507d634cc0c98d35082204d469780a307ae027434d8425074e012c5c44193826a34bc0048c6d1ff211ec0bb8385074e1a5c66c8b89153e129c708858709d5032e05180350196061209ac71d026905562ae8214826b02541f58d33005e34b41c3840f01460f5c0048c6d006a34d40658185084a054437c8cd91d2203644ab40958e3a)) (q (ReplayFast.packedGroup 6 0x82a0adc0190519055e0de84a482930e14200411d85e6389201bc56f0292381c08e833f006d05362b78d17029905461fd824680f337ec0dd8cab00f1053610c8cea807700ec74a413f89ea3d1a09ac135027d05262ed85f11e5e30641a24135887a237c09a88e11c66148c0a48d2903b6053479d81bb049e165c06b414d9a521ecc2918e3303b61764452814911b2150c2b9824f11661d642cd848d092622f41d483a3119a3f4c01a80f7065232942948cbe826b23840a488df029a0d0409a88b309321fe209ac8df029205341a08807026a234c2ec85f30a460e140a888cd07020d940ab88d9069200d45cb82ed00b628740978cf882af052432f814c82a3055c46c8c0b02a1055e0a488df029a17cc03b871511ba04d44698b9702a726ac01a414d82920ab445e88df0a46237427a843d02a622cc2468493029a2334599803482a70e147d1814882a30e1446f85d90292148c76981d703763cec1278f3301ad053646c848d119a12643d981491da60e1410d88a503ae375c07b8ca903763cec65083ad07522dac0c48cd08293237c09c8ffd11c1050e2ed85a50ace32ec2f84139827204fe46d859f11c104e647088df1a52217446e84f51b023f942bd813900b608ac3fc41399c76208209ac4cf0bb2008c2cf805b11b63ff446e84f51b0238ec2738fe50c3615ec61f817510421a54618885c825702f40628406822f069c34c405b822e017c455888b00b6252c0a184990f85016e02d894a82330df46fa84fb1af1016e0958119128e360402d4119826a046401a892b0a46017c6c088ab11da17ec44586b30e0e04e43e1829704e6358449c894d127a0c8c2cc892e827334a44a64135929604ac0d1805f11563c142da8f2d0642046401a8d811e66222c7a587c28233252c095856f09123d9c6c0811d023104ae4a589450256360409f412b929a252c6c0894b125e017c4558945125634a43e18139128e04642778543006a030c6a54119826a04ac4a289470912124c49585431272251c476892b06ca0462095c489025604d20a1c493091a00d44138938827f252c02f88ab111604fc4a4814310d2093c332894d103234a4270414380be22ac78f81a7129a34a42cf87c3128e150c4958493091a046c49c413f9ffa253209cc59f1299016e2ed85f10ade3cbc7038c9f03460e84186811d0912016a09ac4970f85046607b81190702363a095c939092624ac085856f1b023d9c47680f7023a251c1c0836500be3d8468b88ab003e04ac3558bb3103213542798ee1125e36042b78e950412252442782f5127a3afc7768c72825724e447686b70e160a2208ecc5d068a36c208dc2970069016e47684910f8617742f880350ade13dc2cf8c95006e327c02d8321067a11dc08d88ab018609c46b0411b86022f9203ccdfb049e165c03c41179b02252a07ecb7107122dca07dc2e5189d03ae24980eb139e40ec1a784930bfa03a2058c0b110cd03ae2498559090e124c07589bf0872074c1d984a70b9a046c48d811713ce03ec4f585f30b3e179407e89e30af63c642e9854d04a21d0208dc49313d603a42438493137e134c2e681150b3e278c0c0884b01e6364c44787d913b903ae07584a701d2121c24989bf13ce10e46e889dd022e246c02f88df13d62e944f184ef106a1aac5d9881510963964447411789261e744f540eb81d2121c249898f137e0edc21c80fb01d6246c02f88df13d603f42bd85850e0215344f184db0e72174c76d86e504aa252a07ec5e519f6185c17d84db1296377412a8dcf0e32212c3638e591de2223a075c05f01d6237a07dc49309da13c47c689dc81d7094c2d340e9892a124c3f540d980460f52065c43f098a2adc55c83ec8183194c5808520816f360473c40b5821a2d92057c391072e36e2056c3650b65029e290851909f63d4204ec3911909026e42b8841076e20a204ac05f04b1016e76e851a80830114074403b8ace15b43474023812a15c402d8023099e17dc0a182ef05e200ea011c05b0bee133c2b880ad012a008c1e480b7045a156c09f80391572027201dc60d0b623862011c0cb00460c6c02d80950bee133c2b880ad013600e465a8e17014e139c057827d008a0104024803b17de3fe44bb8c791099008e06580950136016c2fb84cf0ae202b401c80b5018210fc6c284e71886008a04ec5710139032e02d80950bee133c2b880ad013600e41118e5b016a03062b8842f013b203c74c84088137133c04d84b908b1026e04a805b0362084c60c805b03823c0422c814b0139016e04a84cf00b6172c1168f051ed2170c2da84fd042605a40a5809d0971016e04d80b700b502e608d832a816f05245fa40b58ae22cfa02dc09b099e016c05a8149100a132205ac4cf02fa052426340b18592247a02dc09b0bee133c2b880ad044612fc02d80af844616e404ec17d05d1016e2678571013617dc0568223097e029c04e40598c7e01640c1805a814f18142d88e0e813b17dc2678571015a088c1a884e713d63ccc760409b8ae2133c04d83c9014e0272056c5cf1aa5029e2fb82d9097e18342e78222813b15c404d83c9078a133c05384e7012a026c1e484cf0ae20f14053831b042606742fb809d1d9a3c0c30280ad163d027604a866b01360f242678571078a029c18d8213033a17dc21783eb07ce3c0c3028b1f013a02b62ed89ea813b) (ReplayFast.packedGroup 6 0x17602e8b210a4102ce0e181d9007e10c410281d50c4206440af81730406046c42180b306a607e425141d5807e08140ec816d010a28740ea420583d215bc7b381d9007e1dfc1be8431040a2b3c4ba42058386076401f84a306a6118c7bf81e31e0a13f41098b2103f31d1c02f81ed130a0bda01fc56f007e07e4782852108ce10740478fda816b2da41428399071a02d45ac41f98ade38cc24981d91ead00fe2b7849303b217cc01f8a3308c614847aa81e31c6500fe0b681c300be17cc17b803f06a6117477d821300823c140f6cfc10e8d01061a9856f1ece3c0476f403f80be0bdc30584970ade38cc0e185190a42155401f8fc10081076e1c88389178107660e1856f00be17cc7ae84f30886035417b416d8bc216d47c6856f1f1e3d9c28d837d0bb225d4218816c8387070c7c4822f14e60d346158f89085605d40be8e828387160c12085831fca13e424d8d790752060a0cec1d90b1e00aa0b6c35f03ca078c5d540038006120a0b2c00304c905660018a8881eb000c07a412d800604b2008c0030021046e5b181270fd5032e0f185f0815b00bc2cf80ad0a86272a056c59f1ffa3604065805f015a23544ea8889121e13c409c40ad8b3e34a42ec8d810be2046c71a857b1fde032c017805f015a0564451890702c3174c0b24159805e032c2cf85d90be234a46c0811b1fde02b4277805f02b204e43d94159805e032c2cf85d90be234a46c0811b1fde02b42778c1d02f6017c65e813901ee232a056c7ab10c602b4440411b9ffa167c065802f00be05f417e87ff0af6046c2a184ef02b2032c443415982b2228c488811711d5056609c88dd1152095c4104139834e2f542fd411b91aa24fc4ea888904aa21b2065c0cb068220fc69481810fc1032e0658ed6820707bc00a81d6819700bc1c28430805f274401782d1139e1264249848d00be04d44e489b3006a1f8408d82370196069c486805b033a221a017c96d005e040c005402f82b2273c02f813909321f84249802f091a032c4d9805b046e055448641598386056401d814c82b30bf40a2403b8b0600ea0aac2fb0bca0adc1308ed8820713e4539834319fd032e6a089b2812709dc1e64091954a0874568407d97222f2c2968bdc80db15cc7d7824280d72304406807110c101a646e88c1101a235c4578c2d10c1019e1a685750a4229cc2798c1901963e4a02bc4b50445000e02b80030ed5015e02f81350f1601ac163809300d2125c2f8825300ce00d42da8fa900ae1e12035c7630302024a034cd810ee1019e033806b0442198c40a400380061d943c58069030201f2034c05f026a024c3c6806d00d2067401a80c51d7a08243b94069812601b401a806900ce1d8475e86790ede1abc7dd406d80da017c3b6406d8f1601b4049806900ce040c359867b0ec200d4048815882072e847dd8091006901b63c6806d0f16172402d877105da27b466d84b71db5024e001876480db000c3b2878b00da017c09a82090123017c09a80bf00fb125c3b1406d80d2019c02f81350cee00d2001c78b00be000c17785f90b9201b426a81da80db01f400180910ec6126477e806900da1e0c01a877507c61de2048c05f00fa04d43c1820500690226061803480fb017c00185c90d4e0d42001c78d000617240a78089012201a403585f300be176403e808f012630743ff815519c60bfc13b8583044a2c5c1ea84a7087e137c01a81350ee21e0439082370d0d024e047807d000617642e4806900d6024c0be8b57020617cc02f84e702773c6480e83d482070af466e4093842a15747f1408f82ee024a03ec05f0be6172403e808f0006017c034806d00d6338410a81030d4e158a081c06d00d201ac67080030b060852047c15f02c2076a03ec5a300fa05dc60e407d82ea168a001c07d0eee01f4001808e812705d460e408f9a22019c0358175184d000e0018093011e01f47be87ff020617742ef85db06021a5c09d817302d904ee03e806900ce304a081c093011e3df471485f50206135c17a8fac8207000c047807d0b92384c081813b02e605d410d816d80ce31146208c0308da1e0209dc0030ffe024c03e806900ce304c14f8c108007024c047807d05ea01a4033806b02ee05ec0be85a3181e25c40b3816d17fa384c7be8c171c6a13ac235848d1752366c5a480031835024e77e807d011e024c03e813b0b45076e353860c81270f44106813b1a21023e17a81f880fb0bd42e4805f03b6024c02f81ed011e01f417a85c900d201b4035821f09aa3fec47e823107a2338210fc06900da1e0c02d8035026a19bc7178e9c812707b43c6807d00d201b403580930ea20f44670822919c9086e0b98e130b9217746f4810284171bc436241ed82c20bd42e4820b03da1832105ca5d011d082654d8e9c840b030c53c41f98b92406c0f6c05f0d4d076e353901a83ab1e9442541d38912396424581c483a3186c4f541c78c2a12ea0dec1351d8e016a0dbc4e31be6187a0daca49149618320d8c5c90be6176471141a984f220520cfc5010b420ae2021c35506b6010c2bc40538f26014c40880c3100506761768cdb02ee3b6a0cbc4ff0f59064e0d387b281ab008c269837901aa0d347c94041850601020c5c5db0bde0dfc5d5404b8ade381c0258c5c828716040a140d981b20f3a0c4c3110631061601188b68307159c4b241698032)))) (q (q (q (ReplayFast.packedGroup 6 0x17740168f3703c6393c7978e950a4217042dd85c309f6084c190837d090a02e40b9904102f20ba402e8167057e28cc26c83f50049017601b856f003e12442ee848d09123cdc72785c103c63cbc27d837d090a05e42e180791a2e3a54109817305d2017c2908321005a2cec012c04d01a61f2a00fc04b004a007c084802500f6307200fc03700f215bc0128caf00ba0e1400f850903c607942f885b51af20e845d38d8f0d9230ea012c05f00f2172c01285f700ce008c08284591df20bda033c03700ce078c2f885b51af200940e0856f1a2e02dc0d7846315863a1a05bc03700ce078c2f885b51af216dc2b7802d004a04746c0805f060207e40f681470376127444d8173106e049a033c0370ade00b40128d171b02012c0eb8e9503e20b1c24e8dd303d900b60f281e914323c12012c037004a3ccc2da8f0503ca00b2012c0371b02047401283010ade017c03c849d01821bd42c7843102fe0352016c05f023a01e401b89771b02009418081790ade012c68b85cb092e0b1c7998127152a16e42da80451af22efc01680b700ce062a05bc0371b020474012856f060201e402589e50702345c297819d15c9009608c8f330b6a00dc78281e5023a012c1c080b71b0215bc01b811d00960e0400f8d1703ae009208cc11d0ade36040258381003e345c01b81d7018200962c78024818300dc08e804b13e203040f18e950b1103066c08037009615bc24e8f6100ca04741c0801f00f217c42da8d791f1e119c02e80c102e63bb45bf818b103d03065b181190f9502ee6d98c8a80cf163c6fe4025818236aa00fc0251b0201ec08e8175060205e41b0856f1a2e017c03c81e11ec23d9c24b8de30dea3c0400f806511e202ec233846500ce15aa0f0c037004a01ec0bc849d058e3ccc2da8f051af207941908127017a017c6c0811d009604d44848253113a26a2016cf0500f215bc561802d106d047603c8d29007e127203dc04b00f2124c657849902f2081c24c8caf092636042b7830102ea14ec084801b002615bc68b805f006e01e40f185f10b6e16d47b58d7901da01ec08e8245045504262b78e9517861482012c56f006e012c60e802503c63a542908bc30ade345c01b802503d230746c0804b03ae042208cc0b50fd904261b08977009a163c36180c1819e279205bc04d12ed00b603d802d0455010608585bf021100962b78c1d06c2345c6c0804b03ae009201bc56f0b3601041d78d1501823d5424882c71a523ccc60c80371bde16dc2dc85b508b23c1436f80b7004b00944f240418082172c2b7859b0746345c2ca8d8115de07bc08c8c1906fa13dc1bd8c9507ce1a4423f8251199211dc1fa84c319120c840d1803503c209b435987071cca274208cc56f0b360e8c7aa4041808208142b48041040a15bc8128203058e166c1f3820902321272104c56f1a2e017c03c8f611bc6134c0338e68840b15bc2cd8759063901062b7902504060b1c2ca804114e608142c48079091a124c3ac8207812a014a102c56f204a01047c0851904060b1c03c8119093a08d45658f54823315bc81282030a3217042f784851bae05e41e38976808315bc2cd83a91a2e165403c8203058e17bc722811909f23a545b78e37040a010424e42058bde172c5868c190861046610182c70231080e0f980b703e904662b7859b0752360468b859500f2172c08c81d70b12361c2ec8c1d007e081c0bc8de9093904662b7859b075216541a6849d023216220fcc0790602051c71b41ed9ece0f3c52841d9806a10d464c8631124906ee8208e89099501e60dd8ff10b7601e20eac5f900f106be25c825c8323090c7c3821882db031459c40cf8a4a0b8204ac0351ffa15bc77a80cf0fd2017c46e80c3046e26f459c80951399033e02f81350ade3ff477a816d012a033c24e416d84a615bc0b681a30a423c1419084ed113a030c80387e10baa3aa20b6c25304da1aac359870702da09cc6b08989064600ba0b6c59f0fce1f842ea84f50c5d046665785d90b3e116408c84490421014e0538e33007e34a424e885f09da32bc2b780cd1a2e075c0e1805f0426142409a891910ca014c1158fe50af600d40b680c30f7d05b6119805a80a7017c24e838500a603b404280010f7605b40c88d1f0069064638287090e721ad413a821d0a9e31d42a28c6a82db204c03888fa814f03344f1891b032205b40d78559111e029c0a5c1c313cd029e0e1856f064214840d185fb0d5635e427d84ed0b82064441a8453086e273c59784e3014e15ec82082330296252a0d7c56f032205b41908d7909da14840d1805f11be17ec3558835086a26fa0c8c03f134d05b60e1855904a605b44f384f51e8e26fa09fc885027e22620b6c1c30ab2094c7d4884b180e279c12985d509ea06bc625415f82ee0ba2071c4f507c103366c080cc81a700d409a805b018627da066cc0b007e15bc24d849f0576098c06640cf98b614ea04acc3902ea2caa01fc03f02da167c2b78f671fde13a40bc8790807f15bc0b6803f019e16547c687891b2615bc7c685f30b963d8429d81ed012a287430684651fb5033e01f81d90ad100fe0b6856f1ece00fc7c283471fea0e0c71580b38b1e2b4a01fc0b303aa15bc0b6803f0be6128c7b380cf09fa057a059c56f02da3d9c2f980b301c6034c3a3815f9e0a118428c40b38ade076402e80b302cd) (ReplayFast.packedGroup 6 0x166003860c80ab001c2e3404f802a005c283404b8b06185a017c00714fa09f2014c00705b9007e19380928013273c00689c9139e02b44e84007800e00241d780908013026400381251cd5001e00485a90b9200a42d680070a7e278c5888abf0a522c72004c17d0011001e2e6801f012210bc00385cb0b5a18142e486010b9e00bc800804b0b3e075c6ef89e3002a063c6a8823f0106013c433887f10ea224c4308253065204fa025d001005216a42d78210805f400460585cd001205f42d485b10b9205ec15782bb093d00a600f83a30121007e04a801f001217242e6847b0935007e0038ae901260e440038af0801300242e685cb005202642d785a90b9202441aa8157061a203c1fc83e71bee0aa43248015000e181400f85b11b1614bc10b804f012a2bfc252810b093611ac025802f07ae01540e68635145a40440004029813200242e485cd094a048c049809500520e5c30186050c021a7c00485c90b9a1294085849b08d602642d785a902ae012c049809500520e5c8098e3e8053001c573400981320254048800715da001c1d483a3070a17242e68009093e11ac5738ae900520c1420d836b0dba0162004c3a907460e14085811f0246001c5738ae914ca291c20d846d001102660038ae2812b001c5054091800e4052027c007012228da025c5c90b9a047c24084a0805f001c04c8a36800f00bc00385c90b9a126a017c02f000e17242e6849e805f018c1c286030b5e012c0ee81e3009e05f40ba84c5200200bc2e685cf0b920bf43018605026a00d402d8e75109626e405e87b8809f042c04a80070b5217242e690010c3605ec0bb84e711ca00bc5088b1d14da2a4455f8aab013e2a9c05580270c7a03d43a7871f05260a542a385c90a1610ec1dd804f0306279a04ac5a90b92136c0e8404b80962bda027c5a90b9227ac2c786188097018c085838502f205f40ba86030b5e13142e485cd0b9e283c5348a8f013e2a9c31a863b026a00d473e8a2f009603e2003c0070b3e4002003c095016e07a405c81e50b92278c12785cb0b922aa40038b09009e149c585858f160602c40e58af702fa2c140b2854313b902e62d485b1056102de04a85c9016e278c3f580b9034607c44db80bb1446041c0888a7e817702dc04a85c913c61fac05c81a303e226dc05d8a05020e044452f40bb816e02542e489e30fd602e40d181f1136e041c2e489e30a4e025405b87eb0172068c0f889b718160a44127846b0b5216c430082b5018202ec51289fb0b1e05f450d8a1f1d9a0be40ba855713fa0e1439e8ad501fd03060be8e66817702542d885a9016e17244f187eb0172068c0f889b7056a02ec541858f02fa29dc53d839905461f4a05dc0b70b9204443f540b9849e02e405d89b703c62804083811114b502ee30185cb0c0a173430085cf03e2283c00384ad0a522bcc57e880b036902e655a81e3161102de05b858f0b522b4c80040b7816e17244f180bb091e024c2a180b88177172c2e489f281731ef45118b3d1bea0e5459240b78b9a180430185cb0b5217242d78211091e37d40498149028228545928399164502560ef81dd012a123c0498a0f16120e5c1cc839115f62c0c6fb8afc812b07740ef86030c0a17242e686010b9e283c04a81d7002a006407781b50f3e02dc534810f0fd502de301860502d502560ee81df141e041c2e487eb022229a2049c975001a0b444bb407b8ac23d2405d4067806a279c033805f11ba14246c088491232094c7d483270a1a0b446a7848d1379019e4f388491b02017c46e8509018a246403d86b10d661ca4383819f131a167c4f084ef1ade04e41938067111901ee4248fbb1231019e61882d080bb00f44bd4053826a280c02d40118dfa004201ec5d9134e00f4033805d00a601ec2db85d90bc626fc21a82990e0e115c062813310950176267805d0bb217844f1807d01be116203dc5d90bca246a033c5d90bca246c2ec85e3137e00d42f089e30b6a01ec4ee8d7903860c844f384f500cd01ee2ec85e3137e00d402982530bc2278c2778cb11e8d019e21a805304a61744625403d8bb2179448d8053007a17642f188e50bc2278c2e885b5006a263c03384ef09ea052c4ee406784a6312c19083291af2277201ec5d90bc6239402985e113c617942e8806700f601f40498035123627744e7803d0d42223a049c8e51336242c4da89c304a620d43748c4b0d561bfc38b832108ae02f4062883d02de2054442407d89de13d44f7407b8bb2178c2da85751e36126a033c5d90bc60b3424d403d92363d3414c87130e0e115c01e8ee880bb16d42db8be30c1e2a32029c05f0bb2237a025c16d139d010e2f981ab03ad00de1c181b2805b017c2f98092803f203c021401b80be17cc09d400d80be007c03c804b001a34a401f84e9023a014c6578094801b00b400f817d02f605dc2b78d170926123465784990a7613ac0a3801300363abc4aa80ed001a3dac3a4402d803e05f40bb8d81009615bc68b80790b960a0410980370672162460c8f6908b20df42ca86390b1a00b402e84eb020a056c17b83eb09e617aa02ecd1703ae05f40bd849109123cdc0f18e4f0a42003419080bd01a61ecc3e5805b04aa1b0c44e80cf0fb5012e00f856f0096317423d8c9e806f007c2188338804b2e4c03e401f806e01e42b7805f1a2e007c24684910912)) (q (ReplayFast.packedGroup 6 0x22d201dc0530036279c2c185670076259c067403b80a6006c4f382cd0b0639ec2b3803b00be17cc04b871512f600f44ff82f700b22f8432a8bff02cd0166029801b13ce0374421805c80a7006c15689e68037246c02d855900a6006c44789dd11ea380a029c05b0036017c46f803f111e167c4f18255007a13d4569857b1041006e02f8549029a27742b9824f00a6024c3ac8069050e068c00d80f311be263c47c81568037152400d819080a715240a689dd00a601cc2cf80e10a9205344ee89e30a8615cc2f980591236016c12b8081142e402c193898f09a6269a040c573137e27742cf89e30a86260421c80091fce00d2039c59f01c215240a68069137e016c48d805f11be27742cf89e30a8613d412b80f300e620d47a6900b0d561b04190826f02560f04004407393ba167c4f1824f0866150c27a82571cba182c1c28c5f034600d4040832100e6128a040c5430736143a039c4690242048c0f5406b8b3e377c6a8850503ad01a602f88df00d2159c4f38573022601ac4ee406980be044c4ee859f1bbe075c73c819b1aa2279c0348c7b00df237c035c88f022e016a034c0730b3e075c00e8019002a377c034824f0102116a034c0730b3e017c2f98069007a01ac02184d9057e0162035c05f0b3e377c08989dd03ae066c6a88073002a021c0348acd00d617cc01e809108662b4c4f3819901a20384037406b91ce1ebc0358c2880df01bc499881b10d6189c49b406f8af6167c4f184ef04aa1b9439c8b4f111d01a62cf81d700e6044c02f85f305ee0164034806f0b2603ac218406f83360664145801d0a72163c231811e80d3167c6ef81d70336354408989dd03320a2c02f82f71fce00244f184ef00e60054043801d07a601a403789e70b2a15ec05c893311de405c49d40b984aa04bc59a888e80e7167c0eb819b0332017c2f980731eba0a2c05c85b7017a044c4ee859f13c603ac049854301c213bc0e4805f1d36210c1908d6f0e4a1cbc299836511a2221409c890a817b0bdc2cf84d303ae007400c8e791bbe093c22d81c50b361b5c6c68e691a2a07d205cc11313ba167c4f1807301d6024c2a181d70336066414580e10be613bc02f81c901222b4c219857b06de036c09a40738b3e377c0eb819b1aa2279c4f1811313ba13bc02f85f3007a024421980b91d3601cc21780930a86240c4648905027221fa039c03d0b3e075c6ef81131cf202e426b80ed1fa62b4c0398e9b0be60244219819b1aa2279c00c89e313ba13bc02f859b023e077c0ee832105b6046c05e8f2302c6123c60f80e10766237c02d888f134e2fe425982c8817300f4569819b1aa2279c0cc8019002a017c2f980f1027e10bc3ac8c3103be077417b80730366046c08380b901bd04fe2f9803d012210cc4ee859f13c6024c2a189030069047e2cd81df0365044e2cf856f1a2e075a033c06713b5036e12a805a818b27741928135111e04fc0d3829a817f175c06d406f907a205c7b1880080a7014c04989eb00be178c46f806f034e223c0e989a7064e1c544f384e9164e332430b814b13c615ec02d85431ade2b2439283b30d7a02ec08f85aa80df0dd44f389eb018a01bc004805f11be178c02980930b3e278c56d85430e5a1ad408986190af60524014884b017e054a089c14b018902fe08980bf1c61044e02f827511bd03164f585e302ba016c037800900be237c26080bb93d6017c46f805b04aa17cc1e08ef11096223c056801a80df27ac02f88df00a6024c6ca8b2f09c6279c2bd85850176278c02d8adb0a861c945ba86bd076616ac0948b2a80a701bc4f5805f11be056c4f184ef00a600246ca8b2f09c6279c2bd80bb00b6095416781fb111e15cc0e98077134e041c062898f11f2212a05dc9e700be237c05d80231cb60504425405393d601bc284811307ae05943a186a900a63d0402d4165822612ec2bd875902ca279c0b5805b169e093c447416b9e8227aa0b2c335022703ac4d3815b13c613bc4f585e300de263c65885130e4a1cc4089815d92f6279a089c1130e222d6a0adc9eb00de0ddc2c28cc908e2279c59784db131e0024089815781d6269a089ce8b1da2102a037c1a313d6017c46f81a7111e167c03b85731816093c2a04053870a27ac4c782d31862279c628888e8037053c4c789eb1cb203cc089803d001225ec4f383b7003601e44ee401b93d6017c2f9857300b2237c02d8255131e32c425881a3049e006c11f806f03ee0f94105805282970bf44f5414996ea051e1db898e828332c445c89a6827f26fc7f0898e8277150c049412784d6015208fc129203e002208ec2850f6504660828f96822b1aec30d861913c6136c2bd8dea822703cc2b980c48223044c0888393070e35ca089cd711af60e246b540c19b0e07bc0c480c0813b0a1407e83970226027207ec115023212ac07e411983b62f2208acbbd07122f12088cd6d071a359a087c44f00a9006e30381be800f001c00d402d800e00b2021c007008504260038276820f001c0ae4105800e1c32080c00711e503fe003810081f3001c5fd40f5800e0652068c00701a1039e00380e681db001c08a40df800e2ee206ac00717e1033e003886e818b001c80d40c1800e09f205dc007195902e60038478816f001c7e140b1800e3f32056c0071b9902ae0038e228133001c4f64095800e2efa048c0071c85) (ReplayFast.packedGroup 6 0x12746eb83851fca001c2c78069011e01341c18e5f00623fac052865107ae012c0a7802700b2017400880a3000a003c09684270df21bdc32e8723049640cc0fe8b9f16c22d545be8547021a06940634027803600340008003002600ec2f9805f0b3e176401685f1058e127402181ef1fca163c034808f009a0e0c72f80310ca20f5c025814f06420e146eb8026809b006c2ec805f0be603e405b83b08063006c00980010bb2000c2cf80430be6017c006803b005a07bc7f2808f0be20b1c24e858f00d2001c1c28dd7042a00241c18e5f089e0c84018805504d600540c3835d07ae012c0a78011004f027c02683d7003617642f882c71bae3fac00980010006167c02185f300be003401d802d03de3f94047849d0b1e01a40038385042a0024027840f004e109c18586f90dee3a44125836d09ea40ca027c3d7070a013c6a28d031a861f4c2068aea809f0f5c1c28051025a109c12486f91aba342475387d280233fac0084031803617642f882c71bae004c2cf83831fd6000c24e8001008617cc02f800d007600b40f78fe50b1e397c0478069000e0e1410a8009009e141c1ae818707ae014c008c05900ba00445cc8b8b01460924096401180222f4c5cd8b8d0a52028c1004011861201845b68b7b16a6028c05480310022109a030c30900c214a45cf8b7916be016c0518249026200c45c340619f961b6c7488e550df21a240e7405d973a2e3c5e78b7716ba2e145ec8bc7061202a4018818c80b301645e78415178d0166207840d1789014e00d800d000200240018013007617cc02f859f0bb200b42f882c7093a010c0f78fe50b1e01a404783831cbe013c1ae83d70096053c2768321000e0e146eb8215013e009c026840f00a3103453181c71b4901365b48a4f1541009e013804d084e1be475380d3154101366908d0d1a0e346c1248534804f009c33681590c7a18fc38f86fd084e2da402d87b304aa32442a381a70c661ea43d385510f45012e1c28e7300962dfc5a88b8308de103c0508aeb0cd9012e02f8080805b03d401c84ad04d6141c087402180be006c2ec85f10002004c001849d007608542cf8043001a17cc0f4806103ce0eb408c83af0eb2166c5048083005a181c0b8808f00420ffc371839d181a0202010c2a100b9004e001801b0bb200342cf805f0be6123404980211bae016402685c5088e11d4513804b0c2e2c5c03b82150be2004c2c7805303ce342c02888451e7e14540cb40538b3e006c00685d900be12340108dd70be6016402684750c2e01dc001804b089217142238001144e2c5c009858f00a6024c004807b013a1234049846b00da01c45ed87d1083631bc5d1407b8be6203c16d81d70181004e2ec85f100be024c00685f300260d5460083370ae2035426b80b500f636fc422805b0f66045c15040778036176402f85f30b3e123402c804d088e112403b90190ae63b5c1278ca702a210c2026c01b0bb20842010cd290035000e00d8489003617642f8859f0036176424983810126000c0478fd3092e008422e885300e601342ec8493092e214c22e843101660242010c01b092e167c2ec84930126000401d80031c6a001c1c080130862162c26984091a160f1a009c093159e07a4088400380361764249800d0b3e017c2f98ffd00261174001810114723f1402781268007006c24b8dd70b3e176424983810026214c7f5845d00e63ff4073800d00be30040498451000200242f98b97000e023c0be8091049e02cc0f182f7089a02d403d814f00b61ecc001868b0956335c64d892916f1000e04b8031015a000c67b839916e5000e05484ab019200846e38d5b0cb207fc00140ad871a0e445e784ab16ed025e75284ab1a320e3468e4091801a017c60083211ffa17642cf85f301ae03040d180ff12e20944043c093108a36fc79f84b10a860472009c01b1ffa017c24b859f09260e0404985f3010e07a46858065002a004c00b821908b605d402882f71eba10c4088408780363ff42cf85d909260e040498001001200340d980b3000e023c0be806d00e21f441c58ba280e30e4407e406d9ae603f41cb80af1b7a12ac67840699ffa176424c848d001a167c02f85f3020a16fc7588e5e80bb0ffc63b887280a7017c2f98af30232040c0774001803601b42498499091a00ec029806900be023c27384c709a20204036801b092600ec273849900ba014c02f8069011e131c268859f091a132c2e281b10c1604f40428385094e2dfc09a805b006a326438d81d9000218b444180710549020609a805b03b220ea039c5f30122075a036c59f0036176401d805300d201b402f85f300b206da034c5d900be17cc08483ce80a7006c02985d90b3e17c4163859900d1014e083857100ba014c00d85d900be1d642178e3301960bdc0ee8133062a068202ec05d18620174083801b099e17cc02f80ad0bb20b54036c5d90be20b1c034cc3f093901767d1824f1dae006c1d780530b3e01b402e823d1fd207ba02ec01b0c1606b40dc808f09ce0b1202cc0f906f9014e00d805309ce3072029c03b00361764073843f042a11140298107044e1d6481540538076006c2ec80e7042a05f40ba857308960f3c263860b09a2093c0c8403b9ffa006e00d89e700a600ec32b805909ce16f202ccd510ace160c2af81850be6016430984bd01610166025803d099a))) (q (q (ReplayFast.packedGroup 6 0x24001800100163b646058177000e3a6c3ac80930702150c6d48cef06ca011c097893a800f004c2b985950af6000c00789e7002a0014004859f000e1bbc3a186c70175001e002800f000e279a00ac003002a0002009c0030002004c00ac0790199004e00180011b02093c4ee8003001e279c008c05f00dd003e001879d0001002e00182ff00010016273800311620002001c00500063b5a002c0030b3e00142db85e3007a176401f89e313ba003c075800b0126128c2a18125024211a430385930c22360a007c005007a03ac002803d007e178c001859f070206cc005c0050bb2178c190803d007e024c001818313ce16e400585930af6004a005c6090ae228e429740058006060c115859f00be00142e182670426003c2c9859b0af6002c34681e903ca17c47828eb90022139c0048ae513ce27744f181c500c6024c46f888f0a86069c0a4400b8006060c115800504d2167c00580851ce601fc22c80171e8200da005c0030b3e055400285c500e609a413381830456002c2f881f1002a3f4c08d401580be0d2c01f8e8c8017000c0c1805f001e166c00282670426170c0aa8e4f0016279c1478eb909d20bf400884e700122b9400a849511ca04544c7401589b6024c062898e8017000c007859b000a170c727818300be0944115859f1a523f4c00a83211d2e00640498df50015006602f8003030608ac00a8e97000a003c2cd85c31c9e164c2bd82670426167c24684931d72136c30a81770022139c0048ae5004a019a00ac0051a523f4c001800f0b36078c2e18e4f030608ac75c81b30306164c2bd859f09b6193423d84930d2e01a4201817709ce019c0cb805f1e7e211400c8b83002a318200cc00901ca006a00ac50d034e0472007c003030600141338213001d002e05a8845032e064c04340058006060c00282131d720bf40af4005800a15bc68b4005800600145048f031d7100160aa8003030608ac2cf85f31d7213a40558005001607a42f889e313ba071403180931472150c12f400b803a006400a805f036628e41ae800b01d212541478040800b3ae400a8003030608ac03f802315ca0bf4002400b803a00548108a38800b007400a81771e19000e0aa80030b3e01ac00281d704ce0bf45a6808c800b0014001806b0b3e377c005800f8c120042005c00300d617644f3859f1bbe16e4002803d007e178c11581d7002a007403f80d90022182c17e808d02ee18742bd80eb012610c479a8012800b000c2cf80050bca05a40eb40058ae60bb4001859f12f62b4c126858f1bbe39e411f40038b3e017c7a082fd000a0b9c04c81450006002c0148423086217142dc85c30c32163c1d78745075207bc18f8ca680170014176857305fa17cc00589ff0862003c2c780b30c3a16e4781400f8132133400485f305da15cc4ff82fd05ce07547a0859f0b2a15ec007861b183a16e44f189e705c604a44c780e3087226fa007c57b0b3e136c24989e313ce01f44c78701137d002e02f82fd000a0b9c04c800305da15cc7a0859f007a186430d858f09ce3c0c26c82670eb20fec1fa8c05070206e43be400585fa003c0058dad045600842c58005183a023c2738e270c16009c2ec800d1b5a017c2f98493092e10c4060837903de3a6477f4027800a17642f8800b1b5a08ac02f862505fa001460e84e7001600846d6808f0b3e3d04006857b045634a424e842f010a019c0048c1d09b6009659480e5108e006e6f58824800b00142cf8f410016008417e800f0b1600943058dad045621c400d860f04c203840bb84db0012278c4f384f50af6017c2f989dd1f2207bc70b8e9900720ba406c83830b1a17141288045009200bc20488e5029210ec606809a803736b44f3805f1db6186c01e803f13ba3e440f9828f00360c8457c872d11be223c35a8815123500966d687c9002100866d682fd0c3a37040bb8e2680170bf47a0859f0b1e140c569861d13c616e40bb84e705d2002400589e7026e007406c83831a920edc010842f131d00862c8858f15a60bf430e85b91e06182c007817705d2002c70b81f119f6140c147801b0642279c27380091e82167c09b801d0706278c06c8d490772042c0128015012a00f401f89dd0126150c00980fb0afa305200dc03d0b6e344a005c2fd0b1e187456985b91e06182c0bb82e9007a00fc27385b719f6140c007805f0016083c6f8841908d207c4091828e801f0bf42cf800f0b1e140c569861d0b6e16e401e817709ce0ba4781860b03d2006c0058df11a2a11a200dc9e3026e00741d2802a801f0bf46d6822b0d1a003c2ec85f11c6a307404783af024a162c2738f9b1c4e0194329860b1a79003e6d6822b0d1a017c7a0859f13c6279c7cd85710eb2008c2ca8093001215ec00789dd0a86004c190888f11be054c0d38473204d004e2cf89e313ba150c27a805f0a1e237c447872d02c2055435a88151215004617e8e2702ee1dea007c5711a2e11641098fc0800f051c00440058b3e0034053400380ae0fa41e840018b3e017c00d800d0bb2000400480030026010c7f280050b1e001c24c83af03de068c09a805b006a06f43dc843701861aac80387e5200a1efa003c01b0026000c44f40059dae004c001801b0bb217c40028125093a0e9c0104005803617642f885f300be167c00680010006004c01d802d042a010c00482c703de) (ReplayFast.packedGroup 3 0xc4c88321001600244e087ed1b02247404580f7150206045cb884d05de0c0465e4013800a002c02f813500262f9c00287ed0012270400689df052206a407b8891030215cc4268ffb0dea135417a830100ea29ba009c005092e002e002800b001a277c01a801f00be04d46c0891d04a606a44488ed70132003c3f682c71abe3622007c035001e04d2005c005001a277c01a801f00be36041808d831b460b1c46387ed0016320a008cd810009003e44e800b811204d2003c007195500262448004800f17dc0044005800227aa001c3250125000600180011b02003c00189e7002a2774008801513ba167c4f18013000a)) (q (ReplayFast.packedGroup 2 0x270411b800a8007000c01a400b8002004448e4003800203ac001400589320012004c48d0009001e0008003800a00344ef8003027627942ed81431b02017c79989e9123a04d43f684f104a6002c00489c10302213461a805b006602fc4488439000d002e01a801f001d000e002800b092e001400689df0026) (ReplayFast.packedGroup 0 0x1c02f81350002001400487ed0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27544 : (runProg 6 (evenMask 217) (s27544,get4 s27544 0) p27544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h32 h64 h79 h84 h96 h108 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u31 := (R u64 (R u32 (R u16 Z1616 16) 32) 64)
  have u28 := (R u64 (R u32 (R u16 Z1625 16) 32) 64)
  have u24 := (R u64 (R u32 (R u16 Z1626 16) 32) 64)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s27544 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4935 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,Z5974,Z1044,Z1044⟩,⟨Z1971,(R Z6907 u28 28),Z1971,Z1971⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5277,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1326,(R Z6228 u116 116),Z1326,Z1326⟩,⟨(R u108 Z2224 108),(R Z7139 u31 31),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3470⟩,⟨⟨Z523,(R (R Z5466 u48 48) u112 112),Z523,Z523⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6548 u28 28),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z5713,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6796 u28 28),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 Z2852 120),(R (R Z7735 u28 28) u31 31),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4595 u48 48) u112 112)⟩⟩,⟨⟨⟨Z35,Z4996,Z35,Z35⟩,⟨(R (R Z1101 u30 30) u54 54),Z6020,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,(R Z6961 u28 28),Z2030,Z2030⟩,Z3318⟩,⟨⟨(R u7 Z341 7),Z5317,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,Z6352,Z1369,Z1369⟩,⟨(R u108 Z2292 108),(R Z7213 u116 116),(R u108 Z2292 108),(R u108 Z2292 108)⟩,Z3527⟩,⟨⟨(R u108 Z587 108),(R Z5501 u60 60),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1712,(R Z6600 u31 31),Z1712,Z1712⟩,⟨(R Z2612 u116 116),(R Z7559 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3757⟩,⟨⟨Z859,(R (R Z5768 u48 48) u112 112),Z859,Z859⟩,⟨(R u108 Z1846 108),(R Z6833 u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2945 57),(R Z7771 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5034 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z6092,Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R Z7002 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z453,(R Z5371 u60 60),Z453,Z453⟩,⟨(R u84 Z1434 84),(R Z6416 u31 31),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2339,Z7266,Z2339,Z2339⟩,Z3593⟩,⟨⟨Z632,(R Z5564 u60 60),Z632,Z632⟩,⟨Z1749,Z6688,Z1749,Z1749⟩,⟨Z2665,Z7606,Z2665,Z2665⟩,Z3806⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5801 u48 48) u63 63) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1895,Z6860,Z1895,Z1895⟩,⟨(R u121 Z2961 121),(R Z7806 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4811 u60 60)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5206 u60 60),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1274 121),Z6184,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z7060,Z2171,Z2171⟩,Z3424⟩,⟨⟨Z483,(R (R (R Z5402 u48 48) u63 63) u112 112),Z483,Z483⟩,⟨Z1495,Z6492,Z1495,Z1495⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z7337,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,Z3658⟩,⟨⟨Z687,(R (R Z5665 u48 48) u112 112),Z687,Z687⟩,⟨Z1765,Z6752,Z1765,Z1765⟩,⟨Z2767,(R (R Z7691 u24 24) u28 28),Z2767,Z2767⟩,Z3881⟩,⟨⟨(R u84 Z1004 84),(R (R Z5843 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6885,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3055 121),(R (R Z4876 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4946,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,Z5984,Z1049,Z1049⟩,⟨Z1975,Z6912,Z1975,Z1975⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z302 7),Z5287,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1337,Z6244,Z1337,Z1337⟩,⟨(R u108 Z2271 108),Z7147,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3489⟩,⟨⟨(R Z543 u67 67),(R (R Z5474 u48 48) u112 112),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u1 Z1672 1),(R (R Z6562 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z7505,Z2560,Z2560⟩,Z3715⟩,⟨⟨(R u1 Z814 1),(R (R Z5725 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z6808 u28 28),Z1821,Z1821⟩,⟨(R (R Z2877 u87 87) u103 103),(R (R Z7746 u28 28) u116 116),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4659 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5010 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z6030,Z1105,Z1105⟩,⟨(R (R Z2054 u48 48) u56 56),Z6974,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3323⟩,⟨⟨(R u1 Z392 1),Z5332,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R Z6362 u28 28),Z1377,Z1377⟩,⟨Z2308,(R Z7225 u116 116),Z2308,Z2308⟩,Z3534⟩,⟨⟨Z599,Z5524,Z599,Z599⟩,⟨Z1729,Z6632,Z1729,Z1729⟩,⟨Z2623,(R Z7582 u24 24),Z2623,Z2623⟩,Z3780⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5773 u48 48) u63 63) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1855 108),(R Z6842 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2949 121),(R (R Z7780 u31 31) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5038 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z6130 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z7010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨Z462,(R Z5380 u60 60),Z462,Z462⟩,⟨(R Z1443 u96 96),Z6428,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2346,Z7278,Z2346,Z2346⟩,Z3613⟩,⟨⟨(R u79 Z641 79),(R (R Z5568 u48 48) u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1753,Z6715,Z1753,Z1753⟩,⟨Z2719,(R Z7621 u116 116),Z2719,Z2719⟩,Z3830⟩,⟨⟨Z917,(R (R Z5817 u48 48) u112 112),Z917,Z917⟩,⟨Z1905,Z6866,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7820,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4839⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5228 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6194 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z7089,Z2187,Z2187⟩,Z3430⟩,⟨⟨Z487,(R Z5414 u63 63),Z487,Z487⟩,⟨Z1499,(R Z6506 u24 24),Z1499,Z1499⟩,⟨(R u79 Z2446 79),(R Z7356 u28 28),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3670⟩,⟨⟨(R Z700 u80 80),(R Z5670 u60 60),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1782,Z6759,Z1782,Z1782⟩,⟨(R u126 Z2803 126),(R Z7706 u24 24),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4211⟩,⟨⟨(R u84 Z1013 84),(R (R (R Z5849 u48 48) u63 63) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1952,(R Z6890 u24 24),Z1952,Z1952⟩,(R u121 Z3059 121),(R (R Z4885 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5994 u31 31),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),(R Z6922 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3255⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5297 u48 48) u63 63) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1341,(R Z6258 u31 31),Z1341,Z1341⟩,⟨(R u108 Z2278 108),Z7160,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3501⟩,⟨⟨(R u16 Z551 16),Z5484,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1694 65),(R Z6574 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7520 u24 24) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5737 u48 48) u63 63) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R Z6816 u116 116),Z1828,Z1828⟩,⟨(R u120 Z2920 120),(R Z7753 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5015,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1112,Z6040,Z1112,Z1112⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6980 u116 116),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3337⟩,⟨⟨(R u65 Z415 65),Z5353,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z6380,Z1391,Z1391⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7242 u24 24),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3568⟩,⟨⟨Z618,Z5538,Z618,Z618⟩,⟨Z1736,(R Z6648 u116 116),Z1736,Z1736⟩,⟨Z2635,(R Z7591 u28 28),Z2635,Z2635⟩,Z3786⟩,⟨⟨(R u84 Z894 84),(R Z5784 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1867 u116 116),(R Z6849 u31 31),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2953 121),(R (R Z7785 u31 31) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4788⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5045 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z6148,Z1235,Z1235⟩,⟨Z2136,(R Z7043 u28 28),Z2136,Z2136⟩,Z3385⟩,⟨⟨Z472,(R Z5388 u60 60),Z472,Z472⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z6450 u24 24),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7285 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3641⟩,⟨⟨(R u16 Z653 16),(R Z5579 u60 60),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1757,Z6732,Z1757,Z1757⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7641 u24 24) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3839⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5822 u48 48) u63 63) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6871,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z3018,(R Z7825 u116 116),Z3018,Z3018⟩,Z4853⟩⟩,⟨⟨⟨Z267,Z5258,Z267,Z267⟩,⟨(R (R Z1312 u28 28) u58 58),Z6204,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2212 u44 44),(R Z7107 u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3445⟩,⟨⟨Z491,Z5444,Z491,Z491⟩,⟨(R u126 Z1544 126),(R (R Z6526 u24 24) u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z7370,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨(R Z704 u80 80),(R (R Z5688 u48 48) u112 112),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,Z6771,Z1791,Z1791⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7713 u24 24),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R Z4343 u48 48) u112 112)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5859 u63 63),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1959,Z6894,Z1959,Z1959⟩,(R (R Z3119 u116 116) u128 128),(R Z4896 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4972 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6008,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z5308 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6272,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 Z2288 108),Z7182,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3517⟩,⟨⟨Z575,(R (R Z5490 u48 48) u112 112),Z575,Z575⟩,⟨(R u65 Z1701 65),(R Z6584 u31 31),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u116 116),Z7546,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3741⟩,⟨⟨(R u65 Z851 65),(R (R Z5754 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z6822,Z1837,Z1837⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7758 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5021,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z6060 u24 24),Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R Z6993 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353⟩,⟨⟨(R u65 Z428 65),Z5359,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1423,(R Z6408 u24 24),Z1423,Z1423⟩,⟨Z2326,(R (R Z7255 u28 28) u116 116),Z2326,Z2326⟩,Z3574⟩,⟨⟨(R u79 Z626 79),(R (R Z5552 u48 48) u112 112),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1741,Z6672,Z1741,Z1741⟩,⟨Z2658,(R Z7596 u28 28),Z2658,Z2658⟩,Z3799⟩,⟨⟨(R u84 Z902 84),(R (R Z5796 u48 48) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,(R Z6855 u31 31),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z7797,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4797 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5053 u63 63),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1265 121),Z6172,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7054,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3412⟩,⟨⟨Z479,(R (R Z5397 u48 48) u112 112),Z479,Z479⟩,⟨Z1481,Z6464,Z1481,Z1481⟩,⟨(R Z2396 u112 112),(R Z7322 u28 28),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3647⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5656 u48 48) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1761,Z6741,Z1761,Z1761⟩,⟨Z2757,Z7661,Z2757,Z2757⟩,Z3861⟩,⟨⟨(R u84 Z997 84),(R Z5834 u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,(R Z6876 u116 116),Z1925,Z1925⟩,⟨(R u121 Z3045 121),(R Z7842 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4862⟩⟩,⟨⟨⟨Z290,Z5268,Z290,Z290⟩,⟨Z1317,Z6216,Z1317,Z1317⟩,⟨(R u108 Z2219 108),(R Z7131 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3454⟩,⟨⟨(R Z514 u15 15),Z5454,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u79 Z1591 79),(R (R Z6536 u28 28) u31 31),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 Z2538 121),(R Z7381 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5696 u60 60),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1805,(R Z6777 u116 116),Z1805,Z1805⟩,⟨(R u126 Z2818 126),(R (R Z7721 u24 24) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4527 u48 48) u112 112)⟩,⟨⟨Z1025,Z5956,Z1025,Z1025⟩,⟨Z1963,(R Z6899 u116 116),Z1963,Z1963⟩,(R u126 (R u121 Z3157 121) 126),Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4937,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,Z5976,Z1046,Z1046⟩,⟨Z1972,(R Z6908 u31 31),Z1972,Z1972⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5278 u48 48) u112 112),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1328,Z6230,Z1328,Z1328⟩,⟨(R u108 Z2225 108),(R (R Z7143 u31 31) u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3471⟩,⟨⟨(R u79 Z525 79),Z5469,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1659,(R Z6550 u28 28),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z7494,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩,⟨⟨(R u32 (R u16 Z775 16) 32),(R Z5715 u60 60),(R u32 (R u16 Z775 16) 32),(R u32 (R u16 Z775 16) 32)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6800,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 Z2853 120),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R Z4623 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5000 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z6022 u116 116),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2031,Z6965,Z2031,Z2031⟩,Z3319⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z5319,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1370,Z6356,Z1370,Z1370⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z7217 u28 28),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,Z3530⟩,⟨⟨(R u108 Z588 108),(R Z5504 u60 60),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1723,Z6610,Z1723,Z1723⟩,⟨Z2613,(R Z7568 u28 28),Z2613,Z2613⟩,Z3763⟩,⟨⟨Z864,(R (R Z5769 u48 48) u112 112),Z864,Z864⟩,⟨(R u108 Z1849 108),(R (R Z6837 u24 24) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2946 57),(R (R Z7774 u31 31) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5035 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z6100,Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z7003 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z456,(R (R Z5375 u48 48) u112 112),Z456,Z456⟩,⟨(R u84 Z1435 84),Z6420,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2342,Z7267,Z2342,Z2342⟩,Z3594⟩,⟨⟨Z635,(R Z5565 u63 63),Z635,Z635⟩,⟨Z1750,(R Z6704 u116 116),Z1750,Z1750⟩,⟨Z2669,Z7612,Z2669,Z2669⟩,Z3809⟩,⟨⟨Z909,(R Z5805 u60 60),Z909,Z909⟩,⟨Z1897,(R Z6861 u116 116),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z7810 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4819 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5214,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1276 121),Z6188,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2173 108),Z7061,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3425⟩,⟨⟨Z484,Z5404,Z484,Z484⟩,⟨Z1496,(R (R Z6494 u24 24) u28 28),Z1496,Z1496⟩,⟨Z2439,Z7340,Z2439,Z2439⟩,Z3661⟩,⟨⟨Z695,Z5666,Z695,Z695⟩,⟨Z1771,(R Z6754 u28 28),Z1771,Z1771⟩,⟨Z2769,(R (R Z7699 u24 24) u31 31),Z2769,Z2769⟩,(R (R Z4023 u48 48) u112 112)⟩,⟨⟨(R u84 Z1007 84),(R (R (R Z5845 u48 48) u60 60) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6887,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3056 121),(R Z4881 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4947,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z5986 u24 24),Z1054,Z1054⟩,⟨Z1976,Z6918,Z1976,Z1976⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z305 7),(R (R Z5292 u48 48) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1338,Z6248,Z1338,Z1338⟩,⟨(R u108 Z2272 108),Z7153,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3495⟩,⟨⟨Z546,(R Z5479 u60 60),Z546,Z546⟩,⟨(R u1 Z1675 1),(R Z6566 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2564,Z7506,Z2564,Z2564⟩,Z3716⟩,⟨⟨(R u1 Z817 1),(R (R Z5732 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6811,Z1822,Z1822⟩,⟨(R u120 Z2907 120),(R Z7748 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R (R Z4667 u48 48) u60 60) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5012,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,Z6032,Z1107,Z1107⟩,⟨(R (R Z2055 u48 48) u56 56),Z6975,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3325⟩,⟨⟨(R u1 Z398 1),(R (R Z5333 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R Z6366 u31 31),Z1388,Z1388⟩,⟨Z2310,(R Z7227 u24 24),Z2310,Z2310⟩,Z3563⟩,⟨⟨Z605,(R (R Z5525 u48 48) u112 112),Z605,Z605⟩,⟨Z1730,Z6636,Z1730,Z1730⟩,⟨Z2629,(R (R Z7588 u28 28) u31 31),Z2629,Z2629⟩,Z3782⟩,⟨⟨(R Z887 u20 20),Z5775,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1857,(R Z6843 u28 28),Z1857,Z1857⟩,⟨(R u121 Z2950 121),(R Z7781 u31 31),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5040 u48 48) u60 60) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z6132 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z7016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨Z467,Z5382,Z467,Z467⟩,⟨Z1447,Z6432,Z1447,Z1447⟩,⟨Z2347,Z7280,Z2347,Z2347⟩,Z3620⟩,⟨⟨Z644,(R (R (R Z5570 u48 48) u60 60) u112 112),Z644,Z644⟩,⟨Z1754,(R Z6720 u24 24),Z1754,Z1754⟩,⟨Z2735,Z7622,Z2735,Z2735⟩,Z3833⟩,⟨⟨Z935,(R (R Z5818 u48 48) u112 112),Z935,Z935⟩,⟨Z1914,(R Z6867 u116 116),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7821 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4842 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5233 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1282,(R Z6196 u28 28),Z1282,Z1282⟩,⟨Z2189,Z7095,Z2189,Z2189⟩,Z3439⟩,⟨⟨Z488,Z5423,Z488,Z488⟩,⟨(R u126 Z1533 126),(R Z6508 u24 24),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7357 u28 28),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3671⟩,⟨⟨(R Z701 u80 80),(R (R Z5673 u48 48) u112 112),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1787,(R Z6762 u116 116),Z1787,Z1787⟩,⟨(R u126 Z2806 126),(R Z7707 u24 24),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u84 Z1017 84),(R (R (R (R Z5852 u48 48) u60 60) u63 63) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1954,(R Z6891 u28 28),Z1954,Z1954⟩,(R u121 Z3060 121),(R (R (R Z4887 u48 48) u60 60) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4957,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5996 u31 31),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1987 7),(R Z6923 u31 31),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3256⟩,⟨⟨(R u7 Z312 7),(R Z5301 u60 60),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1355,(R Z6260 u31 31),Z1355,Z1355⟩,⟨(R u108 Z2282 108),(R Z7161 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3503⟩,⟨⟨(R u16 Z557 16),(R Z5486 u60 60),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1695 65),(R Z6576 u31 31),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7525 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R u65 Z845 65),(R Z5741 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z6817,Z1830,Z1830⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7754 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z4736⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5016,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,Z6052,Z1113,Z1113⟩,⟨Z2083,Z6981,Z2083,Z2083⟩,Z3339⟩,⟨⟨(R u65 Z418 65),(R (R Z5356 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z6392,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7249 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3569⟩,⟨⟨(R Z620 u15 15),(R Z5540 u60 60),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1738,Z6652,Z1738,Z1738⟩,⟨Z2637,(R Z7592 u28 28),Z2637,Z2637⟩,Z3789⟩,⟨⟨Z897,(R (R Z5789 u48 48) u112 112),Z897,Z897⟩,⟨Z1871,(R Z6850 u31 31),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z7786 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4792 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,Z5047,Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z6162 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z7047,Z2145,Z2145⟩,Z3386⟩,⟨⟨Z473,(R (R Z5390 u48 48) u112 112),Z473,Z473⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6452 u24 24),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z7312,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨(R u16 Z654 16),(R Z5582 u60 60),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1758,Z6735,Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7646 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3840⟩,⟨⟨Z943,(R Z5826 u60 60),Z943,Z943⟩,⟨(R Z1922 u69 69),(R Z6872 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3032 57),(R Z7830 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4855⟩⟩,⟨⟨⟨Z268,(R (R Z5261 u48 48) u112 112),Z268,Z268⟩,⟨(R (R Z1313 u30 30) u58 58),Z6208,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z7112,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3446⟩,⟨⟨Z492,(R (R Z5447 u48 48) u112 112),Z492,Z492⟩,⟨(R u126 Z1545 126),(R (R Z6528 u24 24) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2515 57),Z7372,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3679⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5689 u48 48) u112 112),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1793,Z6772,Z1793,Z1793⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7716 u24 24) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4391⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5862 u60 60) u63 63),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1960,Z6895,Z1960,Z1960⟩,(R u126 (R u121 Z3151 121) 126),(R Z4899 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4977 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z6010,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6927,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5309 u63 63),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6284,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R u108 Z2289 108) u112 112),(R Z7186 u116 116),(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,Z3519⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5492 u48 48) u60 60) u112 112),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1703 65),(R Z6592 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u116 116),Z7547,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3750⟩,⟨⟨(R u65 Z853 65),(R Z5759 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u44 44),Z6823,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R Z7761 u28 28) u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5022 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R Z6068 u31 31),Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R Z6994 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3355⟩,⟨⟨Z436,(R Z5362 u63 63),Z436,Z436⟩,⟨(R u84 Z1428 84),(R Z6410 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2330,(R Z7259 u31 31),Z2330,Z2330⟩,Z3579⟩,⟨⟨(R u79 Z628 79),(R Z5557 u60 60),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1743,Z6680,Z1743,Z1743⟩,⟨(R Z2660 u116 116),(R Z7598 u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3800⟩,⟨⟨(R u84 Z903 84),(R (R Z5797 u48 48) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1888,Z6856,Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z7798,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4802⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5198,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u121 Z1268 121),Z6178,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7055,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z480,(R (R Z5398 u48 48) u112 112),Z480,Z480⟩,⟨Z1484,Z6468,Z1484,Z1484⟩,⟨Z2401,Z7326,Z2401,Z2401⟩,Z3649⟩,⟨⟨Z683,(R Z5661 u60 60),Z683,Z683⟩,⟨Z1762,Z6742,Z1762,Z1762⟩,⟨Z2758,Z7667,Z2758,Z2758⟩,Z3866⟩,⟨⟨(R u84 Z998 84),(R (R Z5839 u48 48) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,(R Z6881 u116 116),Z1928,Z1928⟩,⟨(R u121 Z3046 121),(R Z7846 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4863⟩⟩,⟨⟨⟨Z291,(R (R Z5270 u48 48) u112 112),Z291,Z291⟩,⟨Z1319,Z6222,Z1319,Z1319⟩,⟨(R u108 Z2220 108),(R Z7132 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3456⟩,⟨⟨(R Z515 u15 15),Z5455,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1592,(R Z6538 u28 28),Z1592,Z1592⟩,⟨(R u121 Z2541 121),Z7383,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5698,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6793,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2825,(R (R Z7725 u24 24) u116 116),Z2825,Z2825⟩,Z4531⟩,⟨⟨Z1032,Z5962,Z1032,Z1032⟩,⟨Z1965,Z6900,Z1965,Z1965⟩,(R u126 Z3197 126),Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4942,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,Z5978,Z1047,Z1047⟩,⟨Z1973,Z6909,Z1973,Z1973⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5283 u60 60),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1331,Z6232,Z1331,Z1331⟩,⟨Z2241,Z7145,Z2241,Z2241⟩,Z3472⟩,⟨⟨Z529,(R Z5471 u60 60),Z529,Z529⟩,⟨(R u1 Z1663 1),(R Z6558 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z7495,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩,⟨⟨(R (R u16 (R Z780 u15 15) 16) u48 48),(R (R Z5718 u48 48) u112 112),(R (R u16 (R Z780 u15 15) 16) u48 48),(R (R u16 (R Z780 u15 15) 16) u48 48)⟩,⟨Z1818,Z6801,Z1818,Z1818⟩,⟨(R u120 Z2856 120),(R Z7742 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4651 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5005 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,Z6026,Z1103,Z1103⟩,⟨(R Z2052 u48 48),(R Z6969 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3321⟩,⟨⟨Z387,(R (R Z5320 u48 48) u112 112),Z387,Z387⟩,⟨Z1372,(R Z6358 u24 24),Z1372,Z1372⟩,⟨(R (R u108 Z2294 108) u112 112),Z7219,(R (R u108 Z2294 108) u112 112),(R (R u108 Z2294 108) u112 112)⟩,Z3531⟩,⟨⟨(R u108 Z592 108),(R Z5505 u63 63),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1724,(R Z6622 u116 116),Z1724,Z1724⟩,⟨Z2619,Z7572,Z2619,Z2619⟩,Z3775⟩,⟨⟨Z873,(R (R Z5770 u48 48) u112 112),Z873,Z873⟩,⟨Z1851,(R Z6840 u28 28),Z1851,Z1851⟩,⟨(R u57 Z2947 57),(R Z7776 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5036 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z6104,Z1127,Z1127⟩,⟨(R u121 Z2121 121),(R Z7006 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨Z1436,Z6424,Z1436,Z1436⟩,⟨Z2344,Z7272,Z2344,Z2344⟩,Z3595⟩,⟨⟨(R u79 Z637 79),(R (R Z5566 u48 48) u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1751,Z6708,Z1751,Z1751⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7616 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3821⟩,⟨⟨Z910,(R Z5809 u60 60),Z910,Z910⟩,⟨Z1902,Z6863,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7815 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4824 u60 60)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z5215 u48 48) u112 112),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u121 Z1277 121),(R Z6190 u24 24),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2175 108),Z7063,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3427⟩,⟨⟨Z485,Z5408,Z485,Z485⟩,⟨Z1497,(R (R Z6500 u24 24) u31 31),Z1497,Z1497⟩,⟨(R u79 Z2440 79),(R Z7347 u24 24),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3663⟩,⟨⟨Z696,Z5667,Z696,Z696⟩,⟨Z1773,Z6757,Z1773,Z1773⟩,⟨Z2770,(R (R (R Z7703 u24 24) u31 31) u116 116),Z2770,Z2770⟩,(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u84 Z1008 84),(R (R (R Z5846 u48 48) u63 63) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6888,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3057 121),(R (R Z4883 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4950 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1058,(R Z5988 u24 24),Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6919,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u7 Z306 7),(R (R Z5294 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1339,(R Z6252 u24 24),Z1339,Z1339⟩,⟨(R u108 Z2276 108),(R Z7156 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3498⟩,⟨⟨(R u16 Z547 16),(R (R Z5481 u48 48) u112 112),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1689 65),(R Z6568 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z7507,Z2576,Z2576⟩,Z3718⟩,⟨⟨(R u1 Z823 1),(R (R Z5734 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,Z6812,Z1824,Z1824⟩,⟨(R u120 Z2908 120),(R Z7749 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R (R Z4671 u48 48) u63 63) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5013,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z6034,Z1108,Z1108⟩,⟨(R (R Z2056 u48 48) u56 56),Z6976,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3326⟩,⟨⟨(R u1 Z401 1),Z5335,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1389,(R Z6368 u31 31),Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7228 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z606,Z5528,Z606,Z606⟩,⟨Z1734,Z6644,Z1734,Z1734⟩,⟨Z2632,(R Z7589 u28 28),Z2632,Z2632⟩,Z3783⟩,⟨⟨(R u84 Z891 84),(R Z5777 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1859 108),(R (R Z6846 u28 28) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2951 121),(R Z7782 u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4777 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5041 u48 48) u63 63) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6136 u31 31),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z7020 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z469,(R (R Z5383 u48 48) u112 112),Z469,Z469⟩,⟨Z1464,Z6440,Z1464,Z1464⟩,⟨(R u126 Z2380 126),(R Z7281 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3633⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5571 u48 48) u63 63) u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1755,(R Z6721 u28 28),Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7625 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3835⟩,⟨⟨(R Z938 u20 20),(R (R Z5819 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6868,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4847 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6198 u31 31),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z7097 u28 28),Z2207,Z2207⟩,Z3441⟩,⟨⟨Z489,(R (R Z5424 u48 48) u112 112),Z489,Z489⟩,⟨(R u126 Z1535 126),(R Z6522 u24 24),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,(R Z7364 u31 31),Z2507,Z2507⟩,Z3674⟩,⟨⟨(R Z702 u80 80),(R (R Z5680 u48 48) u112 112),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1788,Z6766,Z1788,Z1788⟩,⟨(R u126 Z2807 126),(R (R Z7710 u24 24) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4287 u48 48) u112 112)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5855 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1955,(R Z6892 u31 31),Z1955,Z1955⟩,Z3069,(R (R (R Z4888 u48 48) u63 63) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4962,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5998,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z6924,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3257⟩,⟨⟨(R u7 Z316 7),(R Z5302 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1361,Z6264,Z1361,Z1361⟩,⟨(R u108 Z2283 108),Z7162,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3505⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5488 u48 48) u112 112),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),(R Z6578 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7533 u31 31),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R u65 Z847 65),(R Z5745 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z6818 u24 24),Z1831,Z1831⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7756 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5017,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z6056,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z6986 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351⟩,⟨⟨(R u65 Z421 65),Z5357,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R Z6394 u116 116),Z1393,Z1393⟩,⟨Z2323,(R Z7251 u28 28),Z2323,Z2323⟩,Z3570⟩,⟨⟨(R Z621 u15 15),(R (R Z5544 u48 48) u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1739,Z6664,Z1739,Z1739⟩,⟨Z2651,(R Z7594 u28 28),Z2651,Z2651⟩,Z3794⟩,⟨⟨Z899,(R Z5794 u60 60),Z899,Z899⟩,⟨Z1873,(R Z6851 u31 31),Z1873,Z1873⟩,⟨(R u121 Z2955 121),(R (R Z7789 u31 31) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4793⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5049 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1242 57),(R Z6164 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7048,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z476,Z5392,Z476,Z476⟩,⟨Z1476,(R Z6454 u28 28),Z1476,Z1476⟩,⟨(R u126 Z2393 126),Z7314,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨Z657,(R Z5583 u63 63),Z657,Z657⟩,⟨Z1759,Z6736,Z1759,Z1759⟩,⟨(R Z2745 u61 61),(R Z7654 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3841⟩,⟨⟨(R u84 Z952 84),Z5828,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6873,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3033 57),Z7834,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4857 u60 60)⟩⟩,⟨⟨⟨Z269,(R Z5266 u60 60),Z269,Z269⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6212,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2216 108),(R Z7116 u116 116),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3449⟩,⟨⟨Z493,Z5448,Z493,Z493⟩,⟨(R u126 Z1546 126),(R Z6532 u24 24),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z7375 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5691 u48 48) u60 60) u112 112),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1794,Z6773,Z1794,Z1794⟩,⟨(R u126 Z2815 126),(R Z7718 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4487 u48 48) u112 112)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5864 u60 60),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1961,Z6896,Z1961,Z1961⟩,(R u126 (R u121 Z3155 121) 126),(R Z4900 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4992,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z6012,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6947,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R Z5312 u60 60) u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6288 u116 116),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R u108 Z2290 108) u112 112),(R Z7204 u24 24),(R (R u108 Z2290 108) u112 112),(R (R u108 Z2290 108) u112 112)⟩,Z3521⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5493 u48 48) u63 63) u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1704 65),(R (R Z6594 u31 31) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u116 116),Z7552,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3754⟩,⟨⟨(R u65 Z854 65),(R (R Z5761 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1844 u44 44),Z6824,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z2940 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4747⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5027 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,Z6076,Z1123,Z1123⟩,⟨(R u121 Z2112 121),(R Z6995 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3357⟩,⟨⟨Z440,(R (R Z5366 u48 48) u112 112),Z440,Z440⟩,⟨(R u84 Z1429 84),(R Z6412 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,(R (R Z7263 u31 31) u116 116),Z2332,Z2332⟩,Z3589⟩,⟨⟨(R u79 Z629 79),(R (R Z5559 u48 48) u112 112),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1744,(R Z6682 u116 116),Z1744,Z1744⟩,⟨(R Z2661 u116 116),(R Z7599 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3801⟩,⟨⟨(R u84 Z904 84),(R (R Z5798 u48 48) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z6857,Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z7800,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4803⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5201 u48 48) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1270 121),Z6180,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2164 108),(R Z7058 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3415⟩,⟨⟨Z481,(R (R Z5399 u48 48) u112 112),Z481,Z481⟩,⟨Z1485,Z6472,Z1485,Z1485⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7333 u28 28),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3651⟩,⟨⟨Z685,Z5663,Z685,Z685⟩,⟨Z1763,Z6743,Z1763,Z1763⟩,⟨Z2761,(R Z7671 u116 116),Z2761,Z2761⟩,Z3868⟩,⟨⟨(R u84 Z1001 84),(R (R (R Z5841 u48 48) u60 60) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,(R Z6883 u116 116),Z1931,Z1931⟩,(R u121 Z3047 121),(R Z4866 u60 60)⟩⟩,⟨⟨⟨Z293,Z5273,Z293,Z293⟩,⟨Z1320,Z6224,Z1320,Z1320⟩,⟨(R u108 Z2222 108),(R Z7134 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3458⟩,⟨⟨(R Z518 u15 15),(R (R Z5457 u48 48) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u79 Z1595 79),(R Z6542 u28 28),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 Z2542 121),Z7385,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5707 u60 60) u63 63),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6794,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2838,(R (R Z7733 u28 28) u31 31),Z2838,Z2838⟩,Z4539⟩,⟨⟨Z1036,Z5966,Z1036,Z1036⟩,⟨Z1966,Z6901,Z1966,Z1966⟩,(R u126 Z3198 126),(R (R Z4930 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4945 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1048,Z5980,Z1048,Z1048⟩,⟨Z1974,Z6911,Z1974,Z1974⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z298 u69 69),(R (R Z5285 u48 48) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1336,Z6240,Z1336,Z1336⟩,⟨(R u108 Z2270 108),Z7146,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3475⟩,⟨⟨(R u79 Z538 79),Z5473,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u1 Z1666 1),(R Z6560 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z7496,Z2556,Z2556⟩,Z3713⟩,⟨⟨Z811,(R Z5724 u63 63),Z811,Z811⟩,⟨Z1819,(R Z6804 u116 116),Z1819,Z1819⟩,⟨Z2862,(R Z7743 u28 28),Z2862,Z2862⟩,(R (R Z4655 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,Z6028,Z1104,Z1104⟩,⟨(R Z2053 u56 56),(R Z6973 u31 31),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3322⟩,⟨⟨(R u1 Z389 1),(R Z5325 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z6360 u24 24),Z1373,Z1373⟩,⟨Z2295,Z7221,Z2295,Z2295⟩,Z3533⟩,⟨⟨(R Z593 u80 80),Z5522,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1726,Z6628,Z1726,Z1726⟩,⟨Z2620,(R (R Z7578 u24 24) u28 28),Z2620,Z2620⟩,Z3778⟩,⟨⟨Z882,(R (R (R Z5772 u48 48) u60 60) u112 112),Z882,Z882⟩,⟨(R u108 Z1853 108),(R Z6841 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7777 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5037 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z6126 u24 24),Z1128,Z1128⟩,⟨(R u121 Z2123 121),(R (R Z7007 u31 31) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376⟩,⟨⟨Z461,Z5377,Z461,Z461⟩,⟨(R u84 Z1440 84),Z6426,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2345,(R Z7276 u116 116),Z2345,Z2345⟩,Z3596⟩,⟨⟨(R u79 Z638 79),(R (R Z5567 u48 48) u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1752,Z6713,Z1752,Z1752⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),Z7620,(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,Z3823⟩,⟨⟨Z915,(R Z5812 u60 60),Z915,Z915⟩,⟨Z1903,Z6864,Z1903,Z1903⟩,⟨(R u121 Z2964 121),Z7818,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4838⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5220 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R Z6192 u24 24),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2177 108),(R Z7084 u24 24),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3428⟩,⟨⟨Z486,(R Z5413 u60 60),Z486,Z486⟩,⟨Z1498,(R Z6502 u24 24),Z1498,Z1498⟩,⟨(R u79 Z2443 79),(R (R Z7353 u28 28) u31 31),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3666⟩,⟨⟨(R Z699 u80 80),Z5668,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1777,Z6758,Z1777,Z1777⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7705 u24 24),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4207⟩,⟨⟨(R u84 Z1010 84),(R (R (R Z5848 u48 48) u60 60) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1951,Z6889,Z1951,Z1951⟩,(R u121 Z3058 121),(R (R Z4884 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4955,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1067,(R Z5990 u28 28),Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z6920,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3254⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5296 u48 48) u60 60) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1340,(R Z6254 u28 28),Z1340,Z1340⟩,⟨(R u108 Z2277 108),Z7158,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3500⟩,⟨⟨Z548,Z5483,Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z6572 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7516 u24 24),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5736 u48 48) u60 60) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,Z6813,Z1825,Z1825⟩,⟨(R u120 Z2914 120),(R (R Z7752 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4691 u63 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5014 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,Z6036,Z1110,Z1110⟩,⟨(R u120 Z2068 120),Z6977,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3327⟩,⟨⟨(R u1 Z402 1),(R Z5338 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,Z6376,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z7232,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3566⟩,⟨⟨Z609,(R (R Z5535 u48 48) u112 112),Z609,Z609⟩,⟨Z1735,(R Z6646 u116 116),Z1735,Z1735⟩,⟨Z2634,(R Z7590 u28 28),Z2634,Z2634⟩,Z3784⟩,⟨⟨(R u84 Z892 84),(R Z5781 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1862 108),(R Z6848 u31 31),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2952 121),(R Z7784 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5043,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6144,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2131,(R Z7036 u116 116),Z2131,Z2131⟩,Z3384⟩,⟨⟨Z470,Z5386,Z470,Z470⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6448,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2382 126),Z7282,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3635⟩,⟨⟨Z652,(R Z5575 u60 60),Z652,Z652⟩,⟨Z1756,Z6725,Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7637 u24 24),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3837⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5821 u48 48) u60 60) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6869,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7824,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4852 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z5251 u48 48) u112 112),Z247,Z247⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6200 u31 31),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z7101,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3443⟩,⟨⟨Z490,(R Z5429 u60 60),Z490,Z490⟩,⟨(R u126 Z1536 126),(R Z6524 u24 24),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),(R (R Z7368 u31 31) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨Z703,(R (R Z5687 u48 48) u112 112),Z703,Z703⟩,⟨Z1790,(R Z6769 u28 28),Z1790,Z1790⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7712 u24 24),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4339⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5858 u60 60),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,(R u108 Z3107 108),(R Z4892 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4964 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u69 69),Z6006,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1992 7),Z6925,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5305 u60 60),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1362 u28 28) u31 31),Z6268,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 Z2284 108),(R Z7165 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3506⟩,⟨⟨Z574,(R (R Z5489 u48 48) u112 112),Z574,Z574⟩,⟨(R u65 Z1700 65),(R Z6580 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z7540,Z2596,Z2596⟩,Z3739⟩,⟨⟨(R u65 Z849 65),(R Z5748 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z6819 u28 28),Z1834,Z1834⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z7757 u28 28) u116 116),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4744 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5019 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,(R Z6058 u24 24),Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R (R Z6990 u24 24) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨(R u65 Z422 65),Z5358,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1422 84),Z6400,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2325,(R Z7252 u28 28),Z2325,Z2325⟩,Z3572⟩,⟨⟨(R Z625 u15 15),(R Z5549 u60 60),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1740,(R Z6666 u116 116),Z1740,Z1740⟩,⟨Z2656,(R (R Z7595 u28 28) u116 116),Z2656,Z2656⟩,Z3795⟩,⟨⟨(R u84 Z901 84),(R Z5795 u63 63),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,(R (R Z6854 u31 31) u116 116),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R (R Z7796 u31 31) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4794⟩⟩,⟨⟨⟨Z163,(R Z5052 u60 60),Z163,Z163⟩,⟨(R u57 Z1248 57),Z6168,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7051 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3390⟩,⟨⟨Z478,(R Z5395 u60 60),Z478,Z478⟩,⟨Z1478,(R Z6460 u31 31),Z1478,Z1478⟩,⟨(R u126 Z2394 126),(R Z7318 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩,⟨⟨(R u16 Z663 16),Z5655,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1760,(R Z6738 u28 28),Z1760,Z1760⟩,⟨Z2748,(R (R Z7658 u31 31) u116 116),Z2748,Z2748⟩,Z3854⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5830 u60 60),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1924,Z6875,Z1924,Z1924⟩,⟨(R u57 Z3034 57),(R Z7835 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4861 u48 48) u112 112)⟩⟩,⟨⟨⟨Z270,(R Z5267 u63 63),Z270,Z270⟩,⟨Z1316,Z6214,Z1316,Z1316⟩,⟨(R u108 Z2217 108),(R Z7129 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3451⟩,⟨⟨Z503,Z5450,Z503,Z503⟩,⟨(R Z1547 u96 96),(R (R Z6534 u28 28) u31 31),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2535 121),Z7378,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R (R Z5692 u48 48) u63 63) u112 112),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1799,Z6774,Z1799,Z1799⟩,⟨(R u126 Z2816 126),(R Z7720 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4491⟩,⟨⟨Z1023,(R (R Z5871 u60 60) u63 63),Z1023,Z1023⟩,⟨Z1962,Z6898,Z1962,Z1962⟩,(R u126 (R u121 Z3156 121) 126),Z4921⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4995 u48 48) u112 112),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z6018,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6953,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z5315,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1368,Z6292,Z1368,Z1368⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z7205 u28 28),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,Z3524⟩,⟨⟨(R u108 Z582 108),(R Z5497 u60 60),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1706,(R (R Z6596 u31 31) u116 116),Z1706,Z1706⟩,⟨Z2611,(R Z7555 u116 116),Z2611,Z2611⟩,Z3756⟩,⟨⟨(R u65 Z856 65),(R Z5766 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,(R Z6827 u116 116),Z1845,Z1845⟩,⟨(R u57 Z2941 57),(R Z7769 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4749 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5029 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z6080,Z1124,Z1124⟩,⟨(R u121 Z2115 121),(R Z6996 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3359⟩,⟨⟨Z452,Z5369,Z452,Z452⟩,⟨Z1430,(R Z6414 u31 31),Z1430,Z1430⟩,⟨Z2336,Z7265,Z2336,Z2336⟩,Z3591⟩,⟨⟨Z631,Z5561,Z631,Z631⟩,⟨Z1746,(R Z6684 u116 116),Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R (R Z7603 u31 31) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3805⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5800 u48 48) u60 60) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,Z6858,Z1894,Z1894⟩,⟨(R u121 Z2960 121),(R Z7801 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4806 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5204,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1271 121),Z6182,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2166 108),(R Z7059 u31 31),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3422⟩,⟨⟨Z482,(R (R (R Z5401 u48 48) u60 60) u112 112),Z482,Z482⟩,⟨Z1487,Z6484,Z1487,Z1487⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),Z7335,(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩,Z3653⟩,⟨⟨Z686,Z5664,Z686,Z686⟩,⟨Z1764,(R Z6746 u116 116),Z1764,Z1764⟩,⟨Z2766,(R Z7680 u116 116),Z2766,Z2766⟩,Z3875⟩,⟨⟨(R u84 Z1002 84),(R (R (R Z5842 u48 48) u63 63) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,Z6884,Z1937,Z1937⟩,(R u121 Z3048 121),(R Z4874 u60 60)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5275 u60 60),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1322,(R Z6226 u116 116),Z1322,Z1322⟩,⟨(R u108 Z2223 108),(R Z7137 u31 31),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3469⟩,⟨⟨(R Z519 u15 15),(R Z5462 u60 60),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u79 Z1598 79),(R Z6546 u28 28),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2544 121),Z7387,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z5710 u48 48) u112 112),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R Z1815 u67 67),(R Z6795 u24 24),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z7734 u28 28) u31 31),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R (R Z4563 u48 48) u112 112)⟩,⟨⟨Z1038,Z5968,Z1038,Z1038⟩,⟨Z1969,(R Z6906 u24 24),Z1969,Z1969⟩,(R u126 Z3199 126),Z4933⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27544 ok27544)
