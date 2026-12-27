import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s33217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 6644097059) (lf 1080958476085461016) (lf 6644097059) (lf 6644097059)) (node (lf 15369674949) (lf 7822338316140471222316) (lf 15369674949) (lf 15369674949)) (node (lf 123710025212065) (lf 7231817308207136849932) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112711552835717) (lf 3441009) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 1080990361923141656) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 963886874261880884) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 8191093040436098662420) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074117) (lf 131948911853575) (lf 46730922074117) (lf 46730922074117)) (node (lf 1080961229026328720) (lf 8486457122796149047324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 8855464076158700388406) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 8560226081394077073430) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 963886874261880843) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 112157300195368) (lf 35738356211759) (lf 35738356211759)) (node (lf 1794139) (lf 8412679184486756958292) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 1044936279760633894) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 981884780365135896) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 8855401020266358947884) (lf 15503909063) (lf 15503909063)) (node (lf 6913024067) (lf 6272631652368769122316) (lf 6913024067) (lf 6913024067))) (node (node (lf 1302673) (lf 85763786211335) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 774704901304713244) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 119853881704500) (lf 5436465223) (lf 5436465223)) (node (lf 1908965) (lf 7969876226739257507860) (lf 1908965) (lf 1908965))) (node (node (lf 47830433718291) (lf 100059182432267) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387137825643986964) (lf 918828887084204072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 954865382698156090) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1933532) (lf 8560036932408750424090) (lf 1933532) (lf 1933532))) (node (node (lf 2214846491) (lf 1026943867054456843) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 1026940568519524392) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 1035944469642133588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 7674755355251759988778) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 981890277923356696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777861) (lf 1008906378532012084) (lf 1777861) (lf 1777861)) (node (lf 1603336999258325028) (lf 7969930265536739541004) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5436219409) (lf 123151744958475) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 963856087936040988) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8412553067204515938358) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 7231862349700968775702) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870386419851410) (lf 125353654517812) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642742935) (lf 125351036878888) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 8043699256020504772672) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 936849888300892192) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 981870486713761816) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 963864884029063212) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 8486529217773582450784) (lf 1826911) (lf 1826911)) (lf 3359031))) (node (node (node (lf 614411) (lf 3457383) (lf 614411) (lf 614411)) (node (lf 1333122667058085924) (lf 981902372551442456) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8043708269824413548682) (lf 954868679756480564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214782563847118798886) (lf 6125039689778361270292) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 1035913683047514123) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 7084387479601361141788) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206733) (lf 8486457137089800208438) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792662138928) (lf 8560054944608236683286) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 102814874558611) (lf 918839882200645639) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454634) (lf 954865381221548072) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287348761) (lf 1080969471202246720) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 7969903257133114802212) (lf 3326229) (lf 3326229))) (node (node (lf 106113677910173) (lf 125351036780568) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 7527109346167288709164) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 7453151215494289850380) (lf 14967070927) (lf 14967070927)) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3260753) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 112155286732824) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 8412634126500250615852) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 7969687071156861091852) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251173) (lf 819740897712603164) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871693) (lf 1035944469373550644) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454227497) (lf 7674593213570546450452) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83417800140907063963435012) (lf 94567328546860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 8412679153700431380508) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 7822284280641524072506) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 6051252716781923729434) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 1035944469373550603) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405495) (lf 1008922871206674472) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224275482) (lf 8265123246295321624660) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 8560172046994641551398) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 100062672109592) (lf 125905692565667) (lf 125905692565667)) (node (lf 15637995717) (lf 8412724198492798189612) (lf 15637995717) (lf 15637995717)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433739) (lf 100059182202887) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907620) (lf 7822194192156302082076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 123152416636980) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098538) (lf 7969930269934786052116) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 47832447049751) (lf 112155286732811) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579116744491030) (lf 1008900880973791272) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990910679573217428) (lf 8412679170193105797178) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1818814) (lf 7453277323980437848090) (lf 1818814) (lf 1818814))) (node (node (lf 2080595991) (lf 1080989262411497483) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 123152416636968) (lf 35738356162593) (lf 35738356162593)) (node (lf 990912328639266970) (lf 8412697199984778100822) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309867) (lf 1044936280431722544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 963882476215304216) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908945) (lf 1080963973643681844) (lf 1908945) (lf 1908945)) (node (lf 1062977070778040516) (lf 6493929535256949604372) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 14026940557) (lf 131948911722507) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1035913683047710748) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 864791191127326774) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 6272640665065582018582) (lf 16175194343) (lf 16175194343))) (node (node (lf 48930482233365) (lf 131948911951883) (lf 48930482233365) (lf 48930482233365)) (node (lf 855784546461073558) (lf 837769590141796392) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441649815) (lf 8412670166292385923136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 85769020735512) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 1035922479140732972) (lf 6644359235) (lf 6644359235)) (node (lf 105784551419033653416149022) (lf 8855473108646722584676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522871))) (node (node (node (lf 1663115) (lf 3391851) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 1026940568519524376) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 1026926274868150324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108608643239) (lf 7305631310497920057364) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 12013723795) (lf 3489988619) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 837755299711893532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085556881) (lf 8265105215404137693238) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 7969786155846221561878) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073868947) (lf 981890281211904064) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 1026922976333217832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1549291054346977304) (lf 8412670172889455689804) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3277079) (lf 8781623046772594769956) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454621) (lf 94561490010136) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940561512599404548) (lf 8264979109117012951084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8265145767599913156766) (lf 8559955859918876213260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 123151745187864) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 8043735273822407524396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1013431976714698912) (lf 6125039685380314759180) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 253969) (lf 3506547) (lf 253969) (lf 253969)) (node (lf 3020201997) (lf 954848888546983964) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 1008923970718318644) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404901) (lf 6494019607249497178132) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 85771907383428) (lf 918828887084204043) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 864793390150582330) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 7305631313796454940698) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223348365) (lf 981902372551442443) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 1080980466318344232) (lf 12953575607) (lf 12953575607)) (node (lf 122610379350227) (lf 8855419056655101018196) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211559) (lf 8560226090190170095654) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 954865381221548056) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712327) (lf 8855464070661142249516) (lf 1712327) (lf 1712327)) (node (lf 15504007331) (lf 8560054939110678544396) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 105557411430407) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 8412490002516081475612) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1080989262411497524) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 8560289130689348747284) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546408279781031942) (lf 117653515960331) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 100059182432296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761367) (lf 981886980462428218) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7674593220167616217120) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 85764591550488) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 126450951569448) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853149) (lf 8855446079352376918102) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 8560199085085080240196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 126456052375714) (lf 112157300195352) (lf 126456052375714) (lf 126456052375714)) (node (lf 50032947060803) (lf 963872580610506804) (lf 50032947060803) (lf 50032947060803)) (node (lf 1062977070777794724) (lf 6051225691885624573972) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 11879587985) (lf 85765396856843) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 7084369465202851627036) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 8265060179407863906358) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911023) (lf 7305658333195195957270) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261056276323049492) (lf 864793387331960843) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 4228341803) (lf 981884780365135912) (lf 4228341803) (lf 4228341803)) (node (lf 999917878962176198) (lf 963875880487796800) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244303) (lf 8560054952304818077732) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 100059182333976) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 7084369473998944649260) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 6051198665889813790732) (lf 123710025195735) (lf 123710025195735)) (lf 3244351))) (node (node (node (lf 81000833945388945089052676) (lf 3539307) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218878664867) (lf 1026943867054456856) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 954875276826345524) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526567) (lf 6125057704176870785044) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 112155286634507) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 864776897476165660) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948497) (lf 8855401025763917086774) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 7969849206241004863510) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8043618171440365453450) (lf 105560230330379) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 483357) (lf 1008911876090232872) (lf 483357) (lf 483357)) (node (lf 14564384981) (lf 8486466156383682871372) (lf 14564384981) (lf 14564384981)) (node (lf 3424537) (lf 7969786164642314584102) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079196) (lf 918828887084204056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14295802051) (lf 7527136367765052981292) (lf 14295802051) (lf 14295802051)) (node (lf 53332689952801) (lf 6124994649384040972300) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 131948911951896) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 8855392013067104190508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 7305631306099873546252) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (node (lf 130304007577771) (lf 1026906483658653724) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1080981565829988404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145191) (lf 936849887495585812) (lf 16175145191) (lf 16175145191))) (node (node (lf 954848892909928580) (lf 1026915279751708683) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 94561490010152) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 8043735281518988918842) (lf 48933972254741) (lf 48933972254741)) (node (lf 1769656) (lf 7453223280784909303834) (lf 1769656) (lf 1769656))) (node (node (lf 990879889489084556) (lf 1026940568519524363) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911309471) (lf 1035945568885194792) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733373595) (lf 8855446078252865290324) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326247) (lf 7969786166841337839658) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 56627600613411) (lf 1026922976333217816) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564335813) (lf 918834384642424884) (lf 14564335813) (lf 14564335813)) (node (lf 57731139264549) (lf 7674737324360576057356) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 3288473613) (lf 116553869885451) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 837755296490618908) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 7527109351664846848054) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 828750302432985110) (lf 15906480301) (lf 15906480301))) (node (node (lf 100066162565266) (lf 123151745187851) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015777091751) (lf 116553870114856) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1008908578226700346) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7231916398394055458848) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 837755296490422296) (lf 12819112095) (lf 12819112095)) (node (lf 106115624272048) (lf 837764092583641132) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 8855473100950141190230) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 7969930297422576746566) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3539301) (lf 1138699) (lf 1138699)) (node (lf 57727112241189) (lf 1026937269984591896) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 1035930175722176564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273252903) (lf 7305604288900155785236) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 954848888546885643) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 8264961085922410414108) (lf 16040583343) (lf 16040583343)) (node (lf 14027448525) (lf 7896161326730020814902) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 6494019608349008805910) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590831888008332066826) (lf 1026922976333217803) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 100062672109608) (lf 105015911276715) (lf 105015911276715)) (node (lf 999917328870719638) (lf 981890278997311552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178773) (lf 1044936279626416164) (lf 3178773) (lf 3178773))) (node (node (lf 87045020344130017658339344) (lf 116553870016536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 8264961094718503436332) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 828743704692031500) (lf 15101321375) (lf 15101321375)) (lf 3522881))) (node (node (node (lf 112710479126669) (lf 3309935) (lf 112710479126669) (lf 112710479126669)) (node (lf 783720904639398026) (lf 1035953265466703896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495237412451287052) (lf 1026932871938015284) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071984270166999206) (lf 7231862348601457147924) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 46732801122323) (lf 123151745089547) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833297) (lf 7896161312436369653788) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 8486511180285328752694) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 7969885235038023893014) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143888236557) (lf 1026932871938015243) (lf 18143888236557) (lf 18143888236557)) (node (lf 434221) (lf 981896874993221672) (lf 434221) (lf 434221)) (node (lf 15101272277) (lf 1035940071595622476) (lf 15101272277) (lf 15101272277)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1008900880973791256) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 8265006130714777223212) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457250336) (lf 8559964867118130970636) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260747))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 100059182432280) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 7896125292435443646508) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 7305604284502109274124) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 131948912394264) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 981901273039798324) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243941) (lf 828753600833699860) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801155093) (lf 131948911853579) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 954848890023739420) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 8855473083357955145782) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 8560262110191096102934) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214830101) (lf 981901273039798283) (lf 2214830101) (lf 2214830101)) (node (lf 96111964126363120197550110) (lf 1080976068271767592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 8486466160781729382484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 1071957877524906022) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3539287) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 1008906378532012056) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575865442498) (lf 8265123224305089069100) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6913024035) (lf 7453223273088327909388) (lf 6913024035) (lf 6913024035))) (node (node (lf 1433745) (lf 85763786211339) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 6715389547731715719196) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1080983764853276724) (lf 6376005711) (lf 6376005711)) (node (lf 1974505) (lf 7969885233938512265236) (lf 1974505) (lf 1974505))) (node (node (lf 30238650343447) (lf 102258474123275) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 954857684640038952) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 8855392020763685584954) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040845503) (lf 6494019610548032061466) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214846487) (lf 1035951066443415563) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 1080983764853276712) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867210) (lf 8855473099850629562452) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 7969903260431649685546) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1026926274868150296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1908933) (lf 1026920777309929524) (lf 1908933) (lf 1908933)) (node (lf 1603338648727093284) (lf 5903633724897170210836) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1187981) (lf 125351036649483) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 981870486713958428) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 8855274924974350483510) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143666798638) (lf 7674584207470803320854) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 18143619768341) (lf 126450682724363) (lf 18143619768341) (lf 18143619768341)) (node (lf 855785096552530086) (lf 126450682724392) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 119311441748119) (lf 7896161332227578953792) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 8560145022098342395936) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 1008892084880637976) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 981879282806980652) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 8855464099248444571744) (lf 53332690034775) (lf 53332690034775)) (lf 3408183))) (node (node (node (lf 1155211) (lf 3309929) (lf 1155211) (lf 1155211)) (node (lf 1333122667527872550) (lf 1026938369496236056) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 927853687049044106) (lf 963875879145439284) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 108203214755541699262988326) (lf 6493974571253223391252) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013707411) (lf 85769020735499) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 7527109337371195686940) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948557) (lf 954863183674900534) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792661942320) (lf 7231916392896497319958) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 120407060603027) (lf 918839882200645643) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454618) (lf 963872580610506792) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332377) (lf 7896161338824648720460) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 8560226089090658467876) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954589) (lf 126450682626072) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021443) (lf 7822257251347178405932) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070879) (lf 7674512144379207122956) (lf 14967070879) (lf 14967070879)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 116553870114840) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 8486421102795223040044) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709622460577) (lf 8191048000041778364428) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046286980976582794) (lf 3391859) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 837755296490520604) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 116555346772020) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551800420) (lf 7969741118750436147220) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 83418980732527781374738436) (lf 837764092583575563) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 8486466129995403804700) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8043645209526441345082) (lf 14430134419) (lf 14430134419)) (node (lf 15168323762) (lf 6125039693076896153626) (lf 15168323762) (lf 15168323762))) (node (node (lf 121506840682651) (lf 116557561544788) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405487) (lf 1026937269984591912) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224209946) (lf 8412697198885266473044) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 7969885243834116915238) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1080963973643681816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630405) (lf 8486511174787770613804) (lf 1630405) (lf 1630405)) (node (lf 15369789635) (lf 7969741114352389636108) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695883) (lf 100059182202891) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907596) (lf 7895981168451274506268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 1080987063388209204) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545428901930) (lf 8560226080294565445652) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 84022336846697872777953286) (lf 112159514787892) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 1026915279751708712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 972894631594852500) (lf 8486466146488078221370) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 15973728446) (lf 8560172040397571784730) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228112411) (lf 126450951569419) (lf 4228112411) (lf 4228112411)) (node (lf 4362477601) (lf 1080987063388209192) (lf 4362477601) (lf 4362477601)) (node (lf 15101305051) (lf 8855419057754612645974) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 8191327243009885143088) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 1008918473160097816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908953) (lf 864793387331960884) (lf 1908953) (lf 1908953)) (node (lf 1062977070778040484) (lf 7305586274501646270484) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1319057) (lf 85764591550471) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 85769020932124) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 7822338321638029361206) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 6494001593950499291158) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573015638421454868) (lf 954863182198259723) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953526455) (lf 918834384642424872) (lf 12953526455) (lf 12953526455)) (node (lf 122609976631495) (lf 8043744292016778559552) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221))) (node (node (lf 18143888220177) (lf 1080949679992307736) (lf 18143888220177) (lf 18143888220177)) (node (lf 6644392003) (lf 94565113954348) (lf 6644392003) (lf 6644392003)) (node (lf 12913153249393756454942) (lf 5534689831825006821388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803))) (node (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1035947767908483096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1035933474257109044) (lf 1679437) (lf 1679437)) (node (lf 131407277777063) (lf 7674566191972782178324) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161207443) (lf 9328558120) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 8855274910680699322396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178579089) (lf 8412679167994082541622) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107185) (lf 8560081966206000955414) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6862900449933387776138) (lf 1008911876090232843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 532539) (lf 1035930175722176552) (lf 532539) (lf 532539)) (node (lf 1549291054346960920) (lf 8486457149184428113996) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3293463) (lf 828755801064947750) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454609) (lf 819749693805658136) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940565910645915652) (lf 8412553061706957799468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 125351036878872) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 8265096202707324796972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1013431976446263456) (lf 6493974566855176880140) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 963856087935942684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 1026938369496236084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257893) (lf 7969786154746709934100) (lf 15638257893) (lf 15638257893))) (node (node (lf 954848892909928580) (lf 954857684640038923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 8855446047466539712540) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 7822338323837052616762) (lf 1744981) (lf 1744981)) (node (lf 15638143161) (lf 7453205266386399789082) (lf 15638143161) (lf 15638143161))) (node (node (lf 121506840682637) (lf 1008923970718318603) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 981902372551442472) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350219) (lf 8412724220483030745172) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 8191327237512327004198) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 963872580610506776) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638143175) (lf 1080958476085968940) (lf 15638143175) (lf 15638143175)) (node (lf 1035953273856082082) (lf 7453277316283856453644) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 927837191354318986) (lf 112155286503435) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3288719403) (lf 8486276978811053899804) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 126450951569460) (lf 14027448523) (lf 14027448523)) (node (lf 16175177901) (lf 8559982887014198624278) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615985488019) (lf 117657073008692) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 102258474123304) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106587207) (lf 8855419042361449857082) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227907) (lf 7969741125347505913888) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 774704900767711256) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 1080990361923141672) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 8486529212276024311894) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 7969930296323065118788) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 126456052433063) (lf 1080976068271767576) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979623499) (lf 981886979388424244) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 6125012668180596998164) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 819740897712504843) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 7822239228152575868956) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 8412634131997808754742) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1080995317645164718) (lf 7674593214670058078230) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 954865381221548043) (lf 1269787) (lf 1269787)) (node (lf 3959775259) (lf 1008906378532012072) (lf 3959775259) (lf 3959775259)) (node (lf 999917878962176150) (lf 8265123235300205346880) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 102258474024984) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 7527091331768779194412) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 6124985642184786214924) (lf 15101321435) (lf 15101321435)) (lf 3277119))) (node (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 1035951066443415576) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 963882476215304244) (lf 44535388872717) (lf 44535388872717)) (node (lf 127008828350631) (lf 6272631656766815633428) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 112159514787880) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 7822338307344378200092) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 8265123229802647207990) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 7674728322658879438870) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8043618172539877081226) (lf 1080969471201902603) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 532533) (lf 1080969471201902632) (lf 532533) (lf 532533)) (node (lf 15101272279) (lf 8855401037858544992332) (lf 15101272279) (lf 15101272279)) (node (lf 3522841) (lf 855785095410728998) (lf 3522841) (lf 3522841))) (node (node (lf 8265006124671624773776) (lf 954857684640038936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543875) (lf 7822284272944942678060) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 6493929530858903093260) (lf 53332287299617) (lf 53332287299617)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 918834384642424856) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165251) (lf 8043744281021662281772) (lf 13893165251) (lf 13893165251)) (node (lf 7181475939) (lf 7453205258689818394636) (lf 7181475939) (lf 7181475939))) (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1035913683047612444) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1008926169741606964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1908967) (lf 1044936278552674324) (lf 1908967) (lf 1908967))) (node (node (lf 116558702747780) (lf 1035922479140667403) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824083) (lf 819749693805658152) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 8265096210403906191418) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 15571026104) (lf 828753601236353050) (lf 15571026104) (lf 15571026104))) (node (node (lf 990878240020267148) (lf 1035947767908483083) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325111) (lf 117654858416168) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 8486529211176512684116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375401) (lf 8560081977201117233194) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 1035930175722176536) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077637) (lf 954863182198259764) (lf 15638077637) (lf 15638077637)) (node (lf 57731139018789) (lf 7969903243938975268876) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 117653515730955) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 864776894657495068) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 7822257256844736544822) (lf 13893198023) (lf 13893198023)) (node (lf 1080994217999302828) (lf 7969714098252183502870) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117658348609682) (lf 123154631229492) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015777091735) (lf 117653515960360) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 8855446063959214129210) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 7305703374689027883040) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 918820090991050776) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272032) (lf 864785690750517292) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832803997) (lf 8486529214475047567450) (lf 14832803997) (lf 14832803997)) (lf 3473717))) (node (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 57727649128487) (lf 1035944469373550616) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 102261695397940) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808365639) (lf 7674539170375017906196) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1812111379) (lf 963856087935844363) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8412535038512355262492) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 8043735279319965663286) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 7453250300183650320406) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897410068490) (lf 1035930175722176523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 1080963973643681832) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 8855419045659984740416) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7969849213937586257956) (lf 3195157) (lf 3195157))) (node (node (lf 87046200935750735069642768) (lf 117653515862040) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 8412535047308448284716) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 7010429357724455305228) (lf 122610245099727) (lf 122610245099727)) (lf 3547567))) (node (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 837765199746654346) (lf 125351439925272) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495239061920055308) (lf 1035940071326974004) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1044962122311188646) (lf 7305649324896429572116) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 29139004497941) (lf 123154631229480) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 8043735265026314502172) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 1008906379203444790) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7969903249436533407766) (lf 974899) (lf 974899))) (node (node (lf 2214830107) (lf 1035940071326973963) (lf 2214830107) (lf 2214830107)) (node (lf 434205) (lf 1008918473160097832) (lf 434205) (lf 434205)) (node (lf 15101272277) (lf 8855473095452583051340) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 936849888703545382) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 1026915279751708696) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 8486367059599694495788) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401054597152) (lf 6051225687487578062860) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 102258474123288) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 8043699245025388494892) (lf 15369543813) (lf 15369543813)) (node (lf 123710025179297) (lf 7453178237092054122508) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288703019) (lf 774704900767809564) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 1008922871206674484) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731273498665) (lf 7231871355800711905300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801187861) (lf 131950724382760) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880016) (lf 8855392004271011168284) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 1080963973644107830) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 8781623039076013375510) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 1008922874092453972) (lf 1946329101) (lf 1946329101)) (node (lf 11732417495893667069982) (lf 963886874261880872) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 50033349713947) (lf 963886875604074580) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 7674728331454972461094) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 1026920777309929496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027382981) (lf 8412697176895033917484) (lf 14027382981) (lf 14027382981)) (node (lf 7181459523) (lf 7969732107153134878732) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695889) (lf 9328459800) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 6862963500321660567580) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1026943867054456884) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 8560181044298291658772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47830836387863) (lf 102263909990452) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680295) (lf 963864884028997672) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 8043744288718243676218) (lf 117112149942421) (lf 117112149942421)) (node (lf 1949918) (lf 7453250302382673575962) (lf 1949918) (lf 1949918))) (node (node (lf 4228128799) (lf 123152416636939) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 1026943867054456872) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867162) (lf 1080980466318524500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 8191264189316566958122) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 105560230330392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638143185) (lf 1035927976698888244) (lf 15638143185) (lf 15638143185)) (node (lf 128108474425509) (lf 6051207677487115059220) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10805715085) (lf 7113736203) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 1008892084880834588) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8043645207327418089526) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 7969732112650693017622) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48929945346069) (lf 7113965579) (lf 48929945346069) (lf 48929945346069)) (node (lf 855785096552530070) (lf 7113965608) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610110881991) (lf 8043735284817523802176) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 8560226086891635212320) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 1026906483658555416) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1008900880973856812) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 1035951066711900256) (lf 53332690001999) (lf 53332690001999)) (lf 3424567))) (node (node (node (lf 1269899) (lf 3342697) (lf 1269899) (lf 1269899)) (node (lf 1333122667527872548) (lf 1035945568885194776) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 981897982156300426) (lf 981890277923356724) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407277777123) (lf 828750302298767380) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14161191059) (lf 1080949679992307723) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 7822257242551085383708) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432081) (lf 8855392018564662329398) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488242360368) (lf 7305703369191469744150) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 120409073885339) (lf 954868679756480523) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 981886979388424232) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691792317210438565912) (lf 8043735291414593568844) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211543) (lf 8191327236412815376420) (lf 3211543) (lf 3211543))) (node (node (lf 106113677893777) (lf 7113867288) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 7896044227642150830124) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038159) (lf 7969660049559096819724) (lf 14967038159) (lf 14967038159)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 117653515960344) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 8855355984270085161004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 8781343810401557757964) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046286980775231620) (lf 3424627) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703013) (lf 864776894657396764) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301325) (lf 1080980466318344244) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960349040680) (lf 8560036929110215540756) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117108525670547) (lf 837764098019508268) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 8855401011470265925660) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 8265006138411358617658) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 828750302701420570) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572230805) (lf 1080980466318344199) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405471) (lf 1035944469373550632) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558295504352788506) (lf 8486484175180238897236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 7969903258232626429990) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 864793387331960856) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335815) (lf 1008900881645305900) (lf 14564335815) (lf 14564335815)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433759) (lf 102258473893899) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 8043555121041219354652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 1035953265466703924) (lf 6375989319) (lf 6375989319)) (node (lf 1630361895557480490) (lf 8191327227616722354196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 84023517438318590189256710) (lf 116553870114827) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 1035922479140667432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990909030104334484) (lf 8855401027962940342330) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 15973728446) (lf 7969732118148251156512) (lf 15973728446) (lf 15973728446))) (node (node (lf 6375596059) (lf 1080990361923141643) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 1035953265466703912) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853205) (lf 8412724221582542372950) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 936856486981271620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 100067236438178) (lf 1026932871938015256) (lf 100067236438178) (lf 100067236438178)) (node (lf 1044953874766020804) (lf 918836583665713204) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1044961022799544484) (lf 7969669061156398088212) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1450129) (lf 85764591550475) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 1080949679992504348) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 7896125297933001785398) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 828753600967917590) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056275853262868) (lf 981884780365135883) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12886417590) (lf 954863182198259752) (lf 12886417590) (lf 12886417590)) (node (lf 122609976631447) (lf 8412679173491640680512) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 7453250307880231714852) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 94560953106456) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 1080958476085526572) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393488019486) (lf 5682263784414951669772) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522875))) (node (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 119853881704472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 105560230330420) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 7969714097152671875092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 100064886702120) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491159056) (lf 7896071240443822080028) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16175079633) (lf 8486466144289054965814) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074417) (lf 909828289865531414) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8043492070650799079562) (lf 1026926274868150283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 483381) (lf 1080966172666970152) (lf 483381) (lf 483381)) (node (lf 123709622509781) (lf 8855392030659290234956) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326231) (lf 7453250308979743342630) (lf 3326231) (lf 3326231))) (node (node (lf 864779649745649808) (lf 837764092583575576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953940565911115702276) (lf 8486340038001930223660) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332690018385) (lf 5682272791614206427148) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 126450682724376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 8412670155297269645356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1013430876934635680) (lf 828750301761896460) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 385035) (lf 3449251) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 981870486713860124) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1035945568885194804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257893) (lf 882806691967041556) (lf 15638257893) (lf 15638257893))) (node (node (lf 116558702747794) (lf 981879282806915083) (lf 116558702747794) (lf 116558702747794)) (node (lf 12282388643) (lf 8486529180390187106332) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369429) (lf 7896125300132025040954) (lf 48933972369429) (lf 48933972369429)) (node (lf 1900760) (lf 7674566195271317061658) (lf 1900760) (lf 1900760))) (node (node (lf 720662262378037388) (lf 1035945568885194763) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575583) (lf 1008923970718318632) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350171) (lf 8486511196778003169364) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 8560262118987189125158) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 981886979388424216) (lf 1368103) (lf 1368103)) (node (lf 1777863) (lf 837769590141796404) (lf 1777863) (lf 1777863)) (node (lf 1876069) (lf 7969786150348663422988) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 112159514787864) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8855211860285916020764) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1080990361923141684) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 6051252714582900473878) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145171) (lf 119852807651339) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 105557411659816) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 8412724206189379584058) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 8560036935707285307424) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 85765396856856) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 131948912394280) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 1026938369899003990) (lf 15101305037) (lf 15101305037)) (node (lf 3326257) (lf 8560226106682844512324) (lf 3326257) (lf 3326257)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 1035927981531652258) (lf 981901273039798296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 1008908577555300404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616135) (lf 828747003763834900) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027202705) (lf 837755296490422283) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 7896026204447548293148) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 8486421108292781178934) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 7969741119849947774998) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1026920777309929512) (lf 34638576050203) (lf 34638576050203)) (node (lf 972895731106496662) (lf 8412697187890150195264) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293455) (lf 7969786163542802956324) (lf 3293455) (lf 3293455))) (node (node (lf 53328528744465) (lf 105557411561496) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 7822239236948668891180) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 6272559594774731063308) (lf 15101321431) (lf 15101321431)) (lf 3309887))) (node (node (node (lf 81000834017453136398098442) (lf 3244399) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 123152416636952) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 981896874993221684) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407143297191) (lf 6493992585651732906004) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29138736029715) (lf 116557561364520) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766673) (lf 8412634117704157593628) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966672) (lf 8855419040162426601526) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 7969876227838769135638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1286173) (lf 954875280517398604) (lf 1286173) (lf 1286173)) (node (lf 532525) (lf 954875276826345512) (lf 532525) (lf 532525)) (node (lf 15101272279) (lf 8486511192379956658252) (lf 15101272279) (lf 15101272279)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079184) (lf 963864884028997656) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289283) (lf 7896071249239915102252) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457315920) (lf 7453160222693544607756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 954863182198259736) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430101703) (lf 8412679162496524402732) (lf 14430101703) (lf 14430101703)) (node (lf 6778806307) (lf 7674566187574735667212) (lf 6778806307) (lf 6778806307))) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 85769020833820) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 1026940568519524404) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 7453367392674450538516) (lf 16175145189) (lf 16175145189))) (node (node (lf 1237015) (lf 94565113888779) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 837764092583575592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531272257522515988) (lf 8412670162993851039802) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 15571026104) (lf 7453232287984164061210) (lf 15571026104) (lf 15571026104))) (node (node (lf 990879889489035404) (lf 119853881704459) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325103) (lf 1080981565829988392) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 1026937270387376212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 7453340383171314171946) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155205) (lf 3277151) (lf 1155205) (lf 1155205)) (node (lf 56628003282983) (lf 102261695397912) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712325) (lf 963870381587218484) (lf 1712325) (lf 1712325)) (node (lf 1603338648727339076) (lf 8191264172823892541452) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 3288604689) (lf 119852807421963) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 918820090991247388) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8043618185729653817398) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 8560009908611962896406) (lf 1957999) (lf 1957999))) (node (node (lf 117659959222418) (lf 125351036878855) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107859607) (lf 119852807651368) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 8855473085556978401338) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 7674638256163890004000) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 954848888546885656) (lf 10671579287) (lf 10671579287)) (node (lf 106115624206496) (lf 918828887084269612) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832738461) (lf 8855464095949909688410) (lf 14832738461) (lf 14832738461)) (lf 3506485))) (node (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 57727649128485) (lf 116555346771992) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 1080966172666970164) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808136231) (lf 7969687075554907602964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812127763) (lf 981870486713761803) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 8486322014807327686684) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206735) (lf 8265096208204882935862) (lf 15101206735) (lf 15101206735)) (node (lf 62129454063665) (lf 7674611229068567592982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102815008792731) (lf 102261695397899) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 864793387331960872) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 8412724209487914467392) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 7674728330355460833316) (lf 3227925) (lf 3227925))) (node (node (lf 87046201075363972919820304) (lf 119852807553048) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 8855256905078282829868) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 7231790286609372577804) (lf 14967070935) (lf 14967070935)) (lf 3178821))) (node (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 837764100167843978) (lf 1080989262411497496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 112157300195380) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071984270166769830) (lf 7674584206371291693076) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 46731190542357) (lf 125351036780555) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 8265096193911231774748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 8855446061760190873654) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8560199059796312801302) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 112157300195339) (lf 15944730714125) (lf 15944730714125)) (node (lf 368669) (lf 1026932871938015272) (lf 368669) (lf 368669)) (node (lf 1777877) (lf 8043744303011894837332) (lf 1777877) (lf 1777877)) (node (lf 3293467) (lf 972878685722574886) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 1035922479140667416) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 864785693569187884) (lf 15369609413) (lf 15369609413)) (node (lf 123710025212121) (lf 6125012663782550487052) (lf 123710025212121) (lf 123710025212121)) (lf 3375437))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 105557411659800) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 8265060173910305767468) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 7674539165976971395084) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 85765396955164) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1026937269984591924) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454243881) (lf 7305658332095684329492) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801122309) (lf 94561490010123) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080969475564863632) (lf 8265105201110486532124) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698602707) (lf 7527136375461634375738) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 8560289131788860375062) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 1026937272601968724) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 981901273039798312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275530) (lf 8855401042256591503444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 7969876236634862157862) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1035927976698888216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253893) (lf 8855419034664868462636) (lf 14564253893) (lf 14564253893)) (node (lf 7181459491) (lf 8560027917512914272268) (lf 7181459491) (lf 7181459491))) (node (node (lf 1302667) (lf 9328558104) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 7084324429206577840156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1035951066443415604) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098570) (lf 7674755343157132083220) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 47832447000599) (lf 105557411659787) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 981879282806915112) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217476) (lf 8265105217603160948794) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1949886) (lf 7674611231267590848538) (lf 1949886) (lf 1949886))) (node (node (lf 6375612447) (lf 1035953265466703883) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1035951066443415592) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 8265123247394833252438) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260715) (lf 8560199070791429079082) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 954875276826345496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777873) (lf 100062672109620) (lf 1777873) (lf 1777873)) (node (lf 130307766132901) (lf 6124994653782087483412) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456909) (lf 131948911722503) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1026906483658752028) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 8412580088802280210486) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 8560027923010472411158) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48930482233367) (lf 9329000500) (lf 48930482233367) (lf 48930482233367)) (node (lf 855785096552431766) (lf 131948911951912) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610110881943) (lf 8265096213702441074752) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 1035913683047514136) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1026915279751774252) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 8855473106447699329120) (lf 53332690001951) (lf 53332690001951)) (lf 3473719))) (node (node (node (lf 1400971) (lf 3359083) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1080981565829988376) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 1008911876090232884) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108608643271) (lf 7231844334202947633172) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403111059) (lf 94560953106443) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 8264979100320919928860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353741) (lf 8043744286519220420662) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792259289136) (lf 7674638250666331865110) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 102815008776339) (lf 981890277923356683) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816283967642) (lf 1008908577555300392) (lf 102816283967642) (lf 102816283967642)) (node (lf 1549287205854937112) (lf 8265096220299510841420) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3227927) (lf 8560262117887677497380) (lf 3227927) (lf 3227927))) (node (node (lf 123705863938193) (lf 131948911853592) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953868503918561476612) (lf 8043618180232095678508) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967038111) (lf 8191020978444014092300) (lf 14967038111) (lf 14967038111)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 119852807651352) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 6051252709085342334988) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 139275) (lf 3473779) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 918820090991149084) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 981902372551442484) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760168) (lf 8781397857995132813332) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 117108525670533) (lf 864785690750451723) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 8412724189696705167388) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 8412580091001303466042) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7231844337501482516506) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 1080980466318344203) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 116555346772008) (lf 12953575611) (lf 12953575611)) (node (lf 12765570287405265141786) (lf 981901274113589332) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162407) (lf 7969930279830390702118) (lf 3162407) (lf 3162407)))) (node (node (node (lf 873787397950750852) (lf 3391835) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125355869642914) (lf 918836583665713176) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077639) (lf 1026915280154820652) (lf 15638077639) (lf 15638077639)) (node (lf 15504007363) (lf 7969759128750899150860) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 102263909990424) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 8264916049926136627228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 125351439925300) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 8560262109091584475156) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546408279848181766) (lf 116557561364532) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 1080958476085461032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573102740) (lf 8486484160886587736122) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3162371) (lf 828753601639006240) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 131948912394251) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 1080989262411497512) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 8486511197877514797142) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 1071965575314260038) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504802) (lf 1035940071326973976) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663051) (lf 954865381221548084) (lf 1663051) (lf 1663051)) (node (lf 1062975421309026468) (lf 8559964871516177481748) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1712273) (lf 774704900767711243) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 6863008536317934354460) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395921) (lf 8043699250522946633782) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 7231871356900223533078) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261056276323049494) (lf 1008906378532012043) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1531963) (lf 963870381587218472) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 8486466149786613104704) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 7969759141945038684196) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 3489988632) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 6863008545114027376684) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 5903624713299868942348) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162431))) (node (node (node (lf 80999653353768227677749252) (lf 3506539) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 1080983764853276696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1080969471201902644) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526599) (lf 8560009907512451268628) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 105562444922920) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 8043645193033766928412) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206673) (lf 963870382929657910) (lf 15101206673) (lf 15101206673)) (node (lf 132507191877809) (lf 999900282413105174) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8043618172539944263818) (lf 1035933474257109003) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 483373) (lf 981890277923356712) (lf 483373) (lf 483373)) (node (lf 14564384981) (lf 8412679180088710447180) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 828759099599880230) (lf 3408153) (lf 3408153))) (node (node (lf 1008894837821505680) (lf 864785690750451736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758931139) (lf 8855274919476792344620) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018337) (lf 6051207673089068548108) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 7113965592) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 8486457131592242069548) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859683) (lf 7231844329804901122060) (lf 1859683) (lf 1859683))) (node (node (lf 647179) (lf 3187075) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 1008892084880736284) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 117654858416180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145191) (lf 891813891221798932) (lf 16175145191) (lf 16175145191))) (node (node (lf 116558232961156) (lf 1008900880973791243) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388627) (lf 8855464061865049227292) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 8265060181606887161914) (lf 46734814781461) (lf 46734814781461)) (node (lf 1900728) (lf 7969714100451206758426) (lf 1900728) (lf 1900728))) (node (node (lf 990879889489084564) (lf 1008926169741606923) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309487) (lf 1026938369496236072) (lf 105015911309487) (lf 105015911309487)) (node (lf 121510733439179) (lf 1008922871877861460) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309863) (lf 7453277332776530870314) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 30239321546787) (lf 1008908577555300376) (lf 30239321546787) (lf 30239321546787)) (node (lf 1908935) (lf 864791188308672564) (lf 1908935) (lf 1908935)) (node (lf 57731139264581) (lf 8560081960708442816524) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 2214731789) (lf 116553869885447) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 819740897712701468) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 131948912394292) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 6493974572352735019030) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782210711) (lf 119856096297012) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 112155286732840) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 8486511182484352008250) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 7453250305681208459296) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 819740897712504856) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 819749693805723692) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101304989) (lf 8855464093750886432854) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 8560289157077627813956) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1179780) (lf 3506533) (lf 1179780) (lf 1179780)) (node (lf 26940786663461) (lf 1008922871206674456) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 1026922976333217844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029942616103) (lf 7231817312605183361044) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1204243) (lf 864776894657298443) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8043600157037493141532) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078755344) (lf 8855355989767643299894) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856913489) (lf 8560036930209727168534) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85231410240267290920763402) (lf 1008908577555300363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834533905444192282) (lf 1035927976698888232) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999917878962077846) (lf 8486484164185122619456) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326223) (lf 8560081973902582349860) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293657) (lf 112155286634520) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 7896026213243641315372) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 6493920523659648335884) (lf 15101321423) (lf 15101321423)) (lf 3350935))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1080987063388209176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 1008918473160097844) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071984270166999238) (lf 7010501419716539875348) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 46730922074131) (lf 119852807553035) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607917) (lf 8486421093999130017820) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 8560172038198548529174) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888236565) (lf 981896874993221643) (lf 18143888236565) (lf 18143888236565)) (node (lf 532509) (lf 963882476215304232) (lf 532509) (lf 532509)) (node (lf 1777879) (lf 8486529206778466173004) (lf 1777879) (lf 1777879)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453062800) (lf 981879282806915096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840311491) (lf 8043645201829859950636) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315872) (lf 7969669056758351577100) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 963870381587218456) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 8486466138791496826924) (lf 15503843527) (lf 15503843527)) (node (lf 7181492323) (lf 7969714092754625363980) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 85771235328007) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 1080949679992406044) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1035947767908483124) (lf 5436465227) (lf 5436465227)) (node (lf 16175145189) (lf 7674728321559367811092) (lf 16175145189) (lf 16175145189))) (node (node (lf 30238247673875) (lf 1080958476085461003) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557072917) (lf 864785690750451752) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 8486457139288823463994) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 7969741122048971030554) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1080983764853276683) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1008926169741606952) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 8855464092651374805076) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 7674728333653995716650) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 1080966172666970136) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638143173) (lf 981884780365135924) (lf 15638143173) (lf 15638143173)) (node (lf 1603338648727339044) (lf 8560199054298754662412) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5436088337) (lf 119856096296984) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 954848888547082268) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8264979114614571089974) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929895) (lf 6125057705276382412822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117659959279767) (lf 125351036878859) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642841239) (lf 123151745187880) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 7822338327135587500096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 7969786161343779700768) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 963856087935844376) (lf 12819095707) (lf 12819095707)) (node (lf 106115221553312) (lf 954857684640104492) (lf 106115221553312) (lf 106115221553312)) (node (lf 8265136760400524181660) (lf 1080983764853407834) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522869))) (node (node (node (lf 352267) (lf 3424615) (lf 352267) (lf 352267)) (node (lf 10920940892388331929636) (lf 1080980466318344216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120410416439491) (lf 918839882200645684) (lf 120410416439491) (lf 120410416439491)) (node (lf 108203214782563847118798918) (lf 6051252713483388846100) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 1008892084880637963) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 8855256896282189807644) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948559) (lf 8412670160794827784246) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792662138960) (lf 7969759134248457289750) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 120407194837147) (lf 1080966172666970123) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 918836583665713192) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106603545) (lf 1026926275271098432) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277077) (lf 7969885242734605287460) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919787536) (lf 123151745089560) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 7084387488397454164012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 7305577262904345001996) (lf 122610245099679) (lf 122610245099679)) (lf 3195205))) (node (node (node (lf 112710479093893) (lf 3408241) (lf 112710479093893) (lf 112710479093893)) (node (lf 837765199679471754) (lf 126450951569432) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301387) (lf 1080976068271767604) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071983720075411622) (lf 7969732111551181389844) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29138736029701) (lf 125353654517800) (lf 29138736029701) (lf 29138736029701)) (node (lf 1080969475564880044) (lf 8412670146501176623132) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 1026920777712959542) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 7969930271034297679894) (lf 811059) (lf 811059))) (node (node (lf 1946378261) (lf 1080976068271767563) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 1035940071326973992) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 8265105231896812109908) (lf 1843417) (lf 1843417)) (node (lf 3326235) (lf 999900283486847014) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 94565113888792) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 8855301941074556616748) (lf 13758931077) (lf 13758931077)) (node (lf 123710025212113) (lf 828747003226963980) (lf 123710025212113) (lf 123710025212113)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p33217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf41c150eb80a643aa83dc0dd00a241ea88ec1a1223940460339010a013019c804500b80ce402a800c04b200111860348460811b018c046408980c60222231c06908c5119e034846684ff019c13f427780ce09da13cc06704f109ee033827a84fb019c13e408780c6021a042c0630109022e031808a9f8301947e0416d80ca05b20b5c06502d505c60328170a23f00f47ee511d80ba036c0bb8156a23706dc09c51198d720aa287dc5770e291ebe0db90fa8f471ebc3d144938d72124a88bc1bb0c0a07ba82ec60503e11f463b387d08fab20fc3ea4793858206ac1aa905d070e1e4c44987d08ff71f5c3fd51158e821dd644b8774a227060c0ed5111836e0cf409c510f836e02ca7e4c4210aa91d4e0338fc8813b1d4c04e506d807a41b2886c0411fb9442e0209002a21300f4801510781aa12d4059510581aa440e25b80b2a203007c02b5097a12e01ca87fc4ed0c2943ee87d8138a1fb04ec87dc01d1fb91d7e43b875ea1f31b6c26950f78752076287ac05f214943ce3bb87e8a1e3222c42e50efa17a077a876c3c721b143ae15d905ca1d3035487250e78fd21fd644c87f4a1cb019c16380b288cb01a423250e385f202ca842c09d210a04b2234c06908d1438616480b2a1bf17ac26850dd864e429286dc4e501651d3604e874d112e200c26947578eae027286cc6a508b1435e2f88fd2a0bf1d3404e489ba0be090a445c89b11161c0a86ac80309a1434e1d482eca1a317c426a47d390ee1f4a82bc09d20ae077a83ac019013a41d439847a9907e1ea283cc06720f1433e0e2854702751f8644987e0a19b081415550cb8dda3f62864c0df20c11fc63eb87f0a12f425c04e50c7840a08b23a7c74f013941de1aa809d20ee055a7e9c09d09aa3f4c3a6508184064202135c35504d5431627e85c30b11430e27d851aa183017c13550bf86de316a688c36d06e634423e5c89b0f9542f63b38784a17700fc7ee50b9807e400a85bc80d0fae1d2a574c36d15d1427603180c70542427285ac9c9142e322c07e8aca9393272407d81031605272652e8105139142ce164824c8f3f22143cf50b18142422a417c89b105d1e963b387a48eab1d5404e481191362042857c1e9077941560629054a15b12e4059509581864252855c36d154941860e19060a15307fc32e8246a14f224c3c950a580a202748428130a147034c30581f48e8722643a150a1a0b20ba284fc63f20cf1c0c833884ea13b011c042509b91321e8a848c053212142660d08179013a01c484bc74d112e1d0284ac063007a021239dc7f1013a1cec3ab47518ea20272849c09d08261d443f5c8930fd51e5e3cb883f0fdd42460ff8242a11f0f1c29e84188f671ecc04e508d80de0b9c3a187af91321eba845c03f00ad422603484b30165421e842809ca107420c04e476791261d9a842c76711261d42841c7531fe204aa3d9c75505d61ce639c87b2a0ab018c0c890548ec7225c3b1508185aa0ce4126477b90ee1dea83fc21f1b5941f63f38780a0f706a4095477791321dda83cc20504fd1f9e44b87e6a0ef1ddc83ac8990e9d41ce3c081daa0e302f40ec809d20af415c3c0416f80ca05ba837c0a105f941b60618056a0d7037c09c47698ed221dc3ca50698f061d6e44c875aa0cf2274444423380ce08ca7f4c0691fd1419639c879690d3226c4345063817e0762830c33b0271417e3cb809d0e721d52119c2d104f508be117801f046505ce0328172a0bb07fc120417381ce05ca82dc2e720b302743d69057912e1d3282ac0450109414e101824c9107080c127473d8e7a220a828c06502e5413e3648726a09b0fec3e4c5b90a4d1cfe39f87c8a09715c438c5049841a083c385500f8b7a403a823c23f1da941162be90438d361c52820c1cf0bed40fe03c849a8f73226c3dc503d86961c6281dcfeb005d40e62fb84f9108e40de409851c8f8322743e050359022226c422503386e62f1a818c4fb0a3940be2d78720865b049c196502d861608fc195488d911a1c0a409c895102540ae1d786f6a053203c416c89d1059409e34b8714a04b034417e50238d461c52810c1e90c29407e2c4870310622254446501d901e206e44e881aa0370d8c1b2831904f1406680a870aa02f0bec17980b2a02b00a40158632a02716f403c81e70331404610982d304f1403e0f28079033140363888561024e14fa805c2d104ed40261678278a00f13e428d500586c60d9c033820505a209e22a5c54f0a9603c2801c0cd00ad400607181109fa30f547e84fff80d212ec1ea84689ffb044401482309ff70ba43c7c78f112e1eb27fcc4c1038a153c2f447cf912e1f3a7fbc0a5015e07ba7fac5551fc1001600480050002128429c8411025a3fce3f68ff190ee1da27f7c6670e153fb6055802e9fd7081c104870a9fd312f42344fe78de21be47f2c2cd1fc713140594fe1837617a27efc0cb036e07ba7eec0cb00ad20e644b88388227037c08941f78b6a126a0f8c1f7014207c27edc6b90e413f6606883b506093f5e2688fd58fce3f4e44b88029fa301a425d84608bff17fc3904601837607bc30087209f9f01a41e7847d096611827e6c6b91f9716f43904fc985a609ea7e3c4530d55214644d88509f8b114c2c64fc389ba13bc0594fc181de05b2281c5030a0a00ba7dfc20b059e09527dec5c309fa161a7ddc23f04bd) (ReplayFast.packedGroup 6 0x66a871c4ff0a5540de27f85289c1716c44cd4ded90ce1ff24d1c8450be9266e0b285a4932b017403091af09f625ee81b883092b71f7c402494383ae17ea470c10f0a591f36316862b005d168628085a289cf168439084e7106621b48dd45a18f9a268c2db91c489e70bc487144e780ba018447084f709ce16344cd44e7a36a1f344d191bd11c21c9436586cd0e52250c02c805d00c2016c02f850d0a0e143c211899509e6169c23184e70c2206e48d48e0b1c0614f409d8dec89e7143c39286cb0d9a1ca42d081bf12b602cc0b584f306ba18448d48e2c92b71b3436580b303c613cc308491b8d9a02ca0f1c1e703c602ca470d1b50f9a268c8de89430e4225ec359899b123616941b7837d12b6059447051bd80ba01842e085d30baa266c4ca84fd0b1d46d63e689a3128625ec4cd85d30e521c9416c86d3097226b62bf860c93571b4c4d3c2d90e5126262bc860c92f71f344d1894300ba01848d7858b0b1a26242e084f709fa26542b685510c1a25be21285269287017403085ab0b66266c8d78988906f0bdc1de47cda36a1c848da805d00c2017c41b887110de1f3440088351286266c2c5858d235e170438089890e5216ec1bf88e106ae0ddc8de494380c2016c2d685b10b5e2624470897b06ee0df48df847708f225bc48d89ad098e0f9417b89a70df120de4d5805d00c2017c35586ad0d7a185c37f87250e4e17041bf91c71336162c41b87cd06ae256c1c7896f06e6250a8e3c05d00c2017c2d885910b2a164c470870b1e4a0dc41ac895a934f1a7c4d351c591c20dec4a151b785ee1bd28dad1b5135a1acc8db51c38afa408a8e0c20504f146d68da91baa37f018402d91b2a377018402f91bb134e1adc48d89ab0d561af4393836f06ea46f64ad838f12dd46ee4d591b980c2017c8d851b580c2016c4378801236a1ae48dbc91b06f2250a8dac97b2367133423b51b18c361ab28d7c4fb0b1946b602987ef0fd641943a8800f048546ae03084ab109946a603180c50165469e00e822ca01f16f480780b300c606628d2c5af0b5143c68788660a347012404351a186aa0e1a0fbc46508d20f3c0fb519f809608c28cec7430fd1466e0dd80d322054666028853d110a3fcc098406f830201ba8cbc2b707520e0a8cac2b707521d543ea8382a32716dc0ce5191807a021a8c7c0e7223546362ed918b8a0e168a8c4c1bd01ce05aa8c3c6b909313f062ce8fc0a28b01bc8a281daa30b06f409c5183835e0c9c09551818a0e16ac2e885a2a2ff03840da818702d545f605d803708e601ca8bdc16b02de03bc2d151798a6e04c28bbc2cd22ed19be337870aa2ef1bbc18251758b761c828b9d06d032945c62ea860c87af0f641eb870aa0ef017c15e9076891b12340c98086a2470a8c89150d990e620c42c3509d807a427415090d8a2df1b2c392516d859a1c9a8b5c4c1084545a6251884ca2cf17543945165838a04e28b1d06122c3007402b50738ec641ca8afc58102b545760e383a4a2b71ac4390515986aa06ac0ab515786260d9a8aac6b30559454e1c680b2a2a30b2c0e39104a29f071c7f1514d8ade13fc826514b8be613428a4c3c30821451e298813aa28b1d0c3c151438486450600b8412a27f0cfc3854fe385b23f8a89ec75d0e8944ee2398070a27316e429451378be6076a89ac12d1fe21cd285ec5ef0a6e076c85e812c9ff70ad432b86d91ff6090a347c2430f32219434751338a7a04c2898c84d20e544be28c810aa25b0d3c1d2512b8a62194c21142a5854a1c82894c04100ad449e32c91258786104a891c48f011143e627686f8a1db138c37c50d9811216f40cb50d38d6a3f2a410c8210e0543464168586a153039438543d383261c821e8c3d307a21c2a84cc5d50e49425e15a82572119423e08b85bb0331423605c8035051e417a3cbc7970825417e02d908c9ffb016c84b489b80a6226a44ec0b72131226606090f88f27014c3c9426b80be09aa44bc4a321a1225615b90d29127018486c489180c243b2447c4b10b9d223602a90a8910b12a4847487b80963ff243cc04b0459055e02e81568483014c120407380b601ca136c05f04d9056602e815882b701740ad441580aa1052209c055082501be02d806e88af018422b441180aa104220cc0550831105e02a8416848f014c123424380a6090a122c053048904c60288130825b0144096412f80a204ba095c05102551156030845480e3016c038407580b601d243bc4cd08e909be02f826e88b3018422c4873912a223242fc89510bd207e44a881e8f8b22543e24771912a1dc2429c89510a51cce44987329053224c414478d91261e323aec8930eb9213644b905e8e5f225c39747f3912e21ca3edc8970fe51f663ed87d88f9b1f6c3e647bf8fb61efa3d5c7db0f551e863ed87a08ee71f6c3b9484b909a212a41ac84d106920864268820902f213440b4801909a2002436c88510d9218644288608fff22143ff4855910a215239bc89d0e6d219e44e886690b7227442d47d78fae21ea432c7d710c921063eb8840901b1f5c40647e58fae1f9241fc83f10f1218e41f8862907b21dc41e482b90ee20aa3c3c8770f0d1cc644c87308fbf22643ef478b91321e2a381c8910e05222644787028e6f222438140198e6e006239ac73500311cce39980188e631cc400c472f8e5e0062890c3550356)) (q (ReplayFast.packedGroup 6 0x334182534181de4ada7f1c0c31fc54cfe2f984d4a323030c8c84113807e044a99ec5010b494cee0e0811aa6731c2c1e88631005d4cde1e2846d08a940261059008a66b00ec31d83e8a667039c8304ab1a6664cd4550821f15614cd610d821d158d4cce5428a9904422a1a928c18b24a205b217ec0d103da07d417e83050b6e4c12998c70520924cbe164824e9fa70adc06086dd1fa54cb62398037017612841e1932d22921fa43f587df100e0f9c2b184d0a65b11cc01b80bb0abe15841f3895b09a14cae02e80dd035241d239dc05d00aa14d40d6873b22914b0e32e92c2a65316f40ce53278e8a1e3411353258b7214b2991c189010d4c0e0fd9302a643180c98fc5810bd14c762cf816ca63743043d490e69c1306040bb8e08a6331c241a4531783624c5629e812ca6270dd41745311830202dc038530f8b7640da88ac03922294c362da915a9e2300cc05b8f10a61716e427f852ca6130a3c039530783fe226a848c2bb21214c163598720a607095c9655301828e068c0ef52ff8fda1fac7f88751001a04b23cfc7bb0f3e098297ec6290c954bee3828554913b017444e52f98fea1e4289ec1a31b953c460c0913c9c334be4788817d1c314be60c081771c054bde35c808309354bd61e38454a5e716b4390513d80e244f408552f18b7a456a1dfc6190c79048e17b83be823f048c08f9074a5df16c497552ed86961c5a975c6b70e414b9e18592e6a5d31a8438a52e78c32477c3879066a5cb091c3b48130a5b34b648064f43864e3d0a971c37f0e4d4b861c783bca5bf17a439452dd8b621c8296dc6b70ca119ee314867aa5b3206c42152d78d3a08c280ec4f925a6407480652d58d7240ba969c10323b94b4639383af0e2d4b3e02b92cd803e09328cbc1a5232d4b2e15a889a842b1c143848214a59309fc95cc31306c515260de85490275445605d81ad02fa160c89d911525714b1e2d8819ca58b07ec961c2c304854b062dd8526804f0084013802d0a0614aa3fbc49f08da11541f387e10fed4afe05780a503e94af624292bb879e118295cc0db02fa056295bc59d20a14ad62c1815aa56706cc1628386a56306a406e8130a55f0ec41b052ad8a124aae1ee870aa553007c08852a78576091a8c6c5af08b64632952d2a10e154a8e0cc919301c24142950c4bf07ba118a4b7c5d50ada183427f896f0aa14a7e4368832a53b04ec1a4529ba5364a744e2810315fd4a7607d810514b14a6e5098ac701fa321a94cce7b1cfe14e4722501f8622055480f46e98e4e1ba438a52978d921c9294ac4ff0e154a4e37f8320a523186c31e528f8b6e1842946c3910e514a2e0dc91faa513087c19087bb0f7a215440b863f0dfa147293cc62924f14a1e4008856a3a3186c8e886a6880b1afc30f86a687e70fcc202802ea50b1a8438b52838d7e187c87852818e2e112c38c49259ed63de43528f82921b214c440490992122494486527f8b8217e293ec80f103614fa777c5c31ddd49ee07e923aa4f31a54324527781e6147293ac23f21e149ce2bb8718a4e301a403285b10b4d3bbe0938eeea4df15d438c490986de2422936c4e10c2949ae3819269902e146a933c1170335499640b87029cab399472a81791bb1492e2d5924a92130db448452638d7a1c9a930c0630036019c01282310559497e2bc8526a4bb21543dd523780c6019c17b9236a4b71c7c155524980c60194924492586f2249292cc5b30ada40da92bc4ab24ab1b1441f8754a4a7397c0bc8dd0a4a316ac0f7524f843a493630d863ea49701a403285d30b4d49262db81e90331491e04f92458036015a921c4530d4d4906344863ea47f114c2c3523d8ac640c2196c711065948ee27c855f0a393e7638881270abe03f429f901d0a393db613484531f3a3b6c1938f6ca11f018c011801b00ca423c0ca52398e3e0662332c6650e1548de35982aaa46b006c01282309c0f06040bb8e069c3f05f470f5233859e082c12752318592220a917c049011148b610882130e15439e02f82b30ea9116625383c70832439c22c522b81aa13d2914c4ab078e197420c522788c611a42d791d6a44b0184254884ca447011490f52218bda173290fc0c7052e022290ec0d1243706e4059521981a2485e0dd80b2a42b0b1c14a820504ed484e27d8588a423141c4cd520f8c361902906d1fb016601941b3520b88de11b46ee4cff8c32187c67f5209837207d42ba86fb869a1c62198c0d3018a378a194c3290df60cc2903c58308a948160258116a40719d412a52018ef61d1c03851ff835203740ab51fd85960e92897c039225d47ee03382d1016547e616a824ca3ef036406e8dcc891f123c04486b309e942160289084a3eb013c017407b80f60aaa3d1c2b305ce1e8c86051f3895e195420951f18db60bb28f7c1bd01ce0502843c1a3210e04ba8f6c1bf06ba0b441d251eb86ba402a8f4c2a3060f031c04442ff860e028c17f51e787120c4c1b051e58b7a020c0ce51e38d0e1b828f0cc5506f22fa281cc55d2071477e30c863ea3bb13e42ae851ca3b7216c427509f8c32427a8ecc5b30a4d475e28385a4823703840b541158236007408a51d58a02149a8e9c57b238d474631e91cf90a621aa8e6c6af0df1472e39e86e6a393032404451c78b5a140429451c59022214431e86fd0a3546f6280852ca3771a7c32451b582ca) (ReplayFast.packedGroup 6 0x1eac472808d10e211ac38f805b00be233c47c805d00b6402447e80b1097e12ec13c827b005a084c23381651bfa383433f8e0291fb1194231802d07b6266c13e48cf8526123c3d588e5119d23e611788e31c4123de00f802111d309e4058846291cb1aac438846b0e3e018402d86b70d6626a48dc886f100211e41f2898f06f60dcc1b688f911c90236149848f0f56023447b80c90e3e031430880c70d5623f4030805f12263e947d08f370be223a2489c0a304f64b8448748f78d5623f449c887108d60224022808b245e1c7c02e80610d5e0de447b8919123a46e448a886f106a16348d784f70a5a244a48ec1650b4d23f6438871f011e025c04a806100b6017c14086b70d660a94151829f13523e947a68f972372087c43782e910021ed423c8477101a18ec26a8fa70bda112c7d1408d8526123c3d5887108d623f4052846508c6008448f88f1123a023248fc6b300ee0dec47248fd90e211ac47e808b0112007c010846708c602c413c891d91ee245e38f890b82ca1694384836691c7238c10f821b123123f6355887108d61c7c030805b0d6e1acc4d491b910de200423c83e107ca263c47e808706e60db447cc97312be23e423284bf071e1caa355c3790d5523f60108045237a119a478c0a3014a09e401684628f57123c14985c10f55239e26282d30165238e47e822111cd19fe32e867f09cd1eae1bc86ab10e21c7c02e806100b6238c48f86af123246e44378801106a11e42c583e107ca24543d5891291c721c438f805d00c2016c35b86b3135246e44378801106a11e42c583e107ca267c3d5898e8d5726bc359891c891f0a4c438871f00ba018402f86ab122e17044a289510b16267447887ff10920de4471890b123a05942e989a5099a17e40e48199053e01dc03e8f251e4e12f42474957899a17d2478c6ab00c22514438871f00b623c24a8c6ab10e21c7c030805b10661ffc478d1bf08ee2694263857f11e2185248bc293122e25124a4c37306da2542487c37306f2243a4a2c6ab06e625c248bc2930d562444485c36d12b923de1b683791215233e1bd88ce91e307a4471c37b11c5233e1bc88ce91d30de448b46ab86da0dcc438837900c2017c47486b7121e242c1c7872911e221bc93186aa91e3170402e8061100220d48df858b122e174c48a48e986da0dcc438806100b6017c47886ad10d621bc4298801106a46fc23b84c711d223dc4b5895712230e3c39448f982ca4cf247bc71f135923a602e80610b82162c474842511f2174c47b48f180ba018402f86fd0c3625644b6838f0e4e1ca435e86ab10de200441a91bf0b1a23a647489a08cf31a4c38b87150cf219dc16a8339084e414c326487190e21adc35a88f090e321c44bc86b906f22462474c5d3133121c643888e912221ac449cc379123d244647488f186f22442474c6b30d7225fa438c37910e21ae44be91b90c3621ac429842511e121c648e91b90c3621ac429842511cd163e081923a884b087c920429390e22524149842512521ae44744425884a4d8c49f806100b611dc3fe886723c510969b1893f10e225242c78929099a109449c458f852621c44a486dd0d72241c4a291b90c3621ac14688530c7d109626384250e3e163a9b1c87112920a4c35b88e9920e0b8c474458f8ba626b2212c87112920a4c030805b00be24d42c78929084a20cc3ff84770db621b49b34425926a4d9449c9363125a15e438f805d00c216342c584f709fa17048ec89310c1a10942a8458fa6ca24e449a9363125a15e438f805d00c21ad482684e1127e251427b860d2372170443788350b1d4d8e02e8061235e20cc436936300ba01848d7883310da1ffc43889490526016c02f84770db64d9e7e38944a6cb24d402e806126ca20cc9b391af12594d9e49a805d00c24d944198fbd1262162c2e0858d09ee1c7c2be85270aa210a438a536590e225243ff886d237e4d8e49486b5127e478e8dc894490e31c7c02e806100b61ac43578945125224fc8dc886f100220d423c83e107ca24b48f1893910e224d42c68fbd09ee24c4791c56f0a4d21c638f89450d5e24fc8dc886f1002018402d86b1125211e41f2892d07c21eae280857d0a4d0a4e02d805f1e46252435986af120e251449f91b910e21eac149821d11d1478e02e806107c20f94496857926ca149a791c94526c621c43d591e31e46139a8f1d36310d221fc47486bf23c54d9627b85010b1a24d2791d36310d6214c4748f23120e1adc35c893f1252186c344863d07ca41144964f2391d2016c02f8f2305261c5c10e8693127d4d8e03084052372139c49f86930d6e1c5c7918906a56f0e443934f2391d20a0438f806100b6017c9b1834b1e4621c443787ab10020a4c1be821d11a224fc35a892908ee46fc263893903d215fc30a4f2380ba018402f86ab080a46e435686bd09ce24fc30b86930e4a4b443938679038e0e3c1c99009049a41247918029256d4d8e1ba8926a6c31a1410e91dea6bf0b24129535d8d0a08749adc26123be21443ce5359805200741185357866a09429aac20304a148261d89208a6a70f0c20a53518192022a9a7c4bf269b0b4c36952a783fe4a9a8ebc5dd23ad3c5e1b6836b140d387e1f2920e9c13382470f8f16a69716cc294534994fa294c1f28a5ea68f035406886129af3477c31f861b1af14d163148676a687))) (q (q (ReplayFast.packedGroup 6 0x406a908c6b524212ffe1b98bfea78b3fac11653c386f20dcc5fc458d82a6163294ec31306c20d8c804815d02c24a729e0c06b03354efe189839b06c54016189839b06c1025e2d888f7012e1ad480253bd9062207c80653bb879e119a9dcc81f10614dd61b99374a76f088410f8b28a76b0b2437953b3a0120d829d8c36706c64ebe1688278964f088459353ad8d5e18a43488648a757086c5d253838d664bca9b2c6af26c94e06189870a981f13f460751b78d6646da1b4c31306d149a61ba8bbe963f4e045e542f1a52249a442b407b85e21ac403d89111f9621be9c1886e9577088410f8b1e90df21bc55d538386e60dec9c1503f8b7a40fa03dc6b100f50bc6178916f08c94ea61f291a09abb35746a690291aa94e9e41f87eea74b040c28e53a38c36419a556c37915594e5e9cb8c66a7430de4611539f87ca47129cec37918494e6e1b9939986f22fda9cbc37517894e56632837517854e4e29e8de6a71f086c5c5497d977e0df455f4917819a25f2178c2f10d621c7c9c748fd8e3e245c47e9391897e1c929c7c72922de1c9423192a107b616941ad870aa71b218c3f7536fa6de215a8f3c31323ce0e241a5900906850a461f28290a7170df455b538986ea317a9c3c34b06850bc681782f0a4cf0c2c3878736a00b16bc9b5845b02ca23dc2d287050e1240141b1864f090a10240cc926725154e1630b82170c954e061ba8c6ca6ff0dd45e3526780f2499a0a8c8190ee60542955c2d306c1242e09388190ee6052a178c2f125564e04488937f12154e0e1bc8aa6a7034dfc4888abb95420dd455d537f8b6223dc8b788fca5570bc41bd92aaa6fb1af437853738afe408a955c91110dd242e1bc8373154d23de2d8890a91d30f6c955486f86ee4dca04bc8e911ee025c437537b86f22aa29bcc37306f22fca437c16524cd0a46435886f10a6200470f829108f14dde189838906c54dd61bc8bfca6e70df45dd48e9805200ac47451458d3e192a2cbc047010d0bc6034807b25ba165c17887210b320d9c383831926e645bc231802109e602cc15482ab019245129b9c0a1015e118c01083cf010e0ab48dd823085e3028c05882f108c60aac0108086a6e30dcc562536f902e1482581cb0319154db61f98648a6d7143c0b485a4a54b087c8ef459780f61ca4390872506b2165c952536987361ca29b3c3e5200d3e9e1ea84bb08c51bd6384836288ff010c226407b9f4e01a4390847f0e520e7c8b784f300f60b6437a407b89e601ec05948d586f60db446a53658d3e1bc224dc4690966126a470c5b9080e23829b1c86b10a64a428bfd17f0c1d34661b68d18a6af0b1c13f49a3905e268a9a2c36b18a54d0662a836b18cd34c61b68d30a66f0dcc6ad533182064c4618583209a930dcc6a4530986e6351297bc3731ab14b5e01592cf8042045a95ac3dd08d1488621f860c9f4f40bc7d39220a5470dc4561525f8a3e494640b8856a43b12fc169921ca4834a7c2c6522787ba0f3c32442138426081432552218e521c9416884bf243b09fc0168468a4230ff493c5203837a039c0b650299f7a40a48ee51f186f62c128f1c6932689473e1bd8afaa37f21a443f86dea37b186c21251b98b8640728c2c5770aa13e9e817918495e32bc47d351858e4a12fc8c251a189f646bc814851aa3330e7c394518588d20f741ed870b06b21ca28bcc0c10e99451696b86f8a27700841185123890e1c82876c27f05a2432e1698726a17b0b4484ed22d04fd421e69d88f91a6d3426843836d06e63422843cc4f06d6318279bc6a312b12ba65748f36935b13844d650778456193a82fcac506ee319a7fdcc8506f62bf27f1c051210d270e081810513852c0e1bd8b029e4f473c31f4ae195c23c9a7d3cacb06ee31b27d2c1d713693e8e10582cf04fd3e8607081189f3b0db44dc4f97840a08c2573c37b06da2b9a572cf9706da0dec5724f97957e0dc46274f4d90da1012574c37b15d12b861b9837b06da2b82578c37306f62bc2793cf2706ee0dac55c4f3798b60dc45654f2795760dc46254e3f8b6e4a8a71ec0b7228938ce0d390bc9c4706ac83b4e21818e4272706c0b920bd380e25f92268e7712b439d47f7878a1fda4d7c0c123e126a62519220934b06c48cc49a1857a46824cfc25b1ff52676252889893371c1c1b1499980c63f8a4c7c1b524a125fe01a930892fb0b249674979835a4ad24b9c1b122f125ae05d913a92bf0b2c90e495d89f23e72037c03300dd256635890ec84d70af41354897817e225a44ac0bd1129224e25588929123129c448488f8366223a446c2bf1119221602a888492a316cc92f491d8b622472106c20d26ad251624f93369273070498e491f80664c4248cc5bd25ed245616690ca922706dc09d454981ce152247cc68323bd23c616b920291cb16c490848e381ce4612438c0c922451236062848c8f5703348b146ab83824d0233fc6692661123e0e08fc0853b122414f809791e223dc044408d891e0a4c030805b0f561aac046867f1c7a238c49c805b00be01847168871011e025c04a82810d6e0a7414c89a91c4638cc8dc821f05d221bc3da8801101a11e423b863b1c7e13542f6844b1c75238e046867f00b6018435986af0526238c1178e2291c71abc35988e28cff0a4c24787ab11ca19fc49c48cf88ca118c28083cf0a5919fe3578293091e) (ReplayFast.packedGroup 6 0x318603c8494984f309c3928c33897a17a2613c4bf11d211a2608c4d921b530168d78bf7a53e1a9a55dc02d0a21107620e86d2948b147c9289290948716ec2b887210dd21aea23ac45308e9263e9cc8c648937025c24d93dd071e24440b281610e4e4f7c26290fb0d361a8c36986bb01460b34390898f077927fe9ba8b1e893727fc24d809714861c542be8abb1821290e35186bb0e4216ec2d88c1093ff126c8088d4d012e144c4ff87150ab62aec52190291941290e52183732729290e5218d55148a350255dc1650b624ecc9e78e0b0b524ec42f085e30636118c96793e2948b2fdc110929c9487144c62f8c69186e318c63283e50c3613e438881650b6249ac9e78309276127fe35186bb069a1c8438c85b1088a10fca298c27180a0f942668fac8937404404b849b13fe1c542be8581148640a49344a438b0240a463049ff9a9a1a8c35d834d0e421c642dd855b1a7e4de42c08c8d19021334a01449b8b02353428989ff0936290c8148b1e94871c5455d855b08a6290c52283e526fd2916861880f280a20b47de4a438a261604814449b893633245228d51237231b224dc5130b02126c8148c3689371c5455d855b09f6144c2c0849b08a6054c521945b07ca186c184926b20521c44a024abba712144c2c0902918bd27fe27d8d4d0d021a8c1a687190ab63f146ae8c33099a27fca0e8abb1abe29ec50b821f13c9357e1ba810317952aee6af8abb18d935761a687190ab613ec2c08453285e290c1ba903294873574521810318d13f167e2938986e64e227e2cbf106f2317a6a6c34d24e5331e27e93bc8937114c24d8fc5234220c442183e5103e331c521837513f5331e27d8cc71a9a17dc1ba85c31839516e9d883670052516a9dec5c3277a4312a2dc02d0a2248b27e2c82d10ce3f124ffc9ff0ac6516461783751abd51661f290c328af4944321529d87ca387c42b88170a3613e494e5453984a0dd46aa542f87ca0bc26a6c1d7198f3534a178cc6982330441ba8d449a7f34fc1ba8c0093ff29141ba89fea83b147440a88110e7a211436f94510be94f3e00f8029283949f60cb8199008a045a8ebc4f924f9025e8eb93cf012e4f440b293dd2835475e8eb93cf012e05949ee9396a3af434c9e7809723ae51062ad92e8a3af16c49e48165277e4f748eb872128821704a298375176e2ef45e68bc1099a13e42fa8847103e515680689e8a8a7317c6378c3718c6133427c85f5108e207c8068a06a88316c40b288fd0b4d4f3e8699441279e1a7438b9011069911de2f88476a79f025c9e79441272d4f3ea208b1f279e4e5233cc6290cf14f3ea00938908a61334a2983750d42512c38a93cf1781514e350944b0e2a318c9e7c55b279d514635e944f8b821c92a26c4c50bd1512e35090faa89303ac09e52d9a78e17d26b0d2d90be930ce61983751ac1511e05784f4a5c71af49715445a7723ef2a21c5c314cd301660283751a81309e61383751ab5268e4d18586a86f12f423253fd8eb61fa294ecd4b06ea306a04bd3d1253a434ca2181650b62025ca1b93b127fa007c0148116a86f16c40b29436a8874a74a20c6a121f64f7a9e3c84b110d4a769e893c70b621a8494e93b382ca16c49d953c7a1a64f1c9e886a1205150fe2e0837f0e5150f6024819aa87713f4a17c5c3201940a61bc837326f24dd45fb8bf108a643ec5fa89ef020640a27e2c4531f8a162c37e85c1285e1a9aa1cc33906c150de384831b0b5212f42318021283b045ca1053fb88a610129e9c01f00524fea9e3d01127864f741c7891102ca1c9c9ef90fb098a1af49e886810d3a1a4c36982d306c20c241bc8c2d18262f645948c2b184608fc30f870f09f643c29d9c7090a1e4ec400f93faa53b4fc40b2941d27a21c2c9e98e0b06364f1c1f993e3240a1932808c31307364ecc80293690e4e4a74808854d0e1550d642d887ca7bb0e3c9ee5433897a118a04bc1650b62025c2d354318b8217d2a17c6bd0e4946ee35791baa85b040c91e542b8d96137c37854298c521932210c4210ced509e2e08728a817114ca0554258ffe2052a11d3f70be950860cb819b018a022224dc4fb1f8910262de86b5004201fc204849aa83f0c641b0541d8e0e18b49d8541986c6506418c93eea7f7045c9fd541b977e0dd463053c7814e4f1aa0cc06527f1505e9f48360a82b019401293b0a82704ec1a353df871e244439384c50bd2029c9ef54038b864f3c2fa8453108e207ca015411a18a170c4d1540f88ca4e4625e9390a807325c50b8c472806503627e900ca7134e245de540ba7ee161aa04c61f0d7e1aa2a03c0ad073e406aa02cbc106ea318aa01cca10b86325aa00cbcd06ea31ba9ffd2af03394ff69d881970336007c0f28088a7f74f8c1b181b9032d4fe61b1836500ce4fa29fbc5c112214fd6032806706c94fce2628fe0a7e3027c05381f5211d4fbe9f4802f27db05849d853eb814a17a29f4c319063600ba9eec36500ce4f729f3c0b1014a0c029f2c38f07754f8e0cb819b018a07d29f0c453279d126e24d8498a7bf07049e353dd871e406c8658364a7670c4c1cd93b306914f6e2f484c50e4d4f6605885e8a7af0d84808870aa7ab0f3c23153d3863218b43854f2389fe16ec79153d18afa4ba29e7c5c313463ef29e6c1e50779148e2918714a79713fc79153c98d5e1c829e3c0ad038e)) (q (ReplayFast.packedGroup 6 0x4b7e075870aa53f0c5494f45438a861c2a5f4c36d17d14b3e28391e6a53f0c5c017529d85ae093a086c5bb0a0600bc08685289ed33da41b5837316653da67b48b34a51f1544944c709068549de0268116a4db04dc2ac50a981c642a2904c3170685461e2de9186a3cf16c42d1430d861a0c2c65f4fad8e263eb28a9c077033138fe0f180b300ee38fa808c50f0b493da61b68b5c96e70dcc5b9491d8716454a26dc5b70e41122e705891d0a1a118a1fac0970b6e01e42ad83f503d249b21fac3f500f2156c1899415012e40141cd87270a220b4c26d43f580f2156c37d4079812e16dc03c83f50e42122c35d8579012e07a42db90fe8917025c2bc80970b6e1c840f486150916149c384838f24112ff62db8bfc91c315548b2855088ff11fc02b46e982ca16a21fad01107ea025c2db87211ed21ba21fad011012e16dc03c87210d76479c90487090a52149c47083f5091650640c38614a413025ca0a851106c2432c26d51e7a0223da61cd86fa9ec33d3c7b086a51ed1136e2db84db2373183430a85d703c5436e30d86a6a023025c2bd807897a32f443904ff589f613e46d54c6b89f22e4a03fc4fb09f2352a03cc07f00f1303e0b2927c97a30e3c1de86eb0e4d01fe5e8807e83cf17540f39166980b07a46074bd1812e16dc5e88c04981f16dc47e4c05812e0c4c2bf86fa97fb1aec390407997fa01e25ffc2671fe92ff604b85d522ce4da40f3c5b70aea49bc30781e72411198627c8711024e198429f8153103a065c408927697f713f43304bf58afe410a5e8c1e911fb15fc93648f98d021e8e2bf87148c63419c47c4511873e05741b1445b873a0bc6366872680f301e403fc0970b6e1c849b986ba80f3116c04b90db05e201e428880970b6e456c808941521b6116ca2d88fd0e16185c0ae91b9073a0de43d18bff069e4a2403f863317fa07e431847a389f6303a318c37317a22fec5fa830b0e223bbc34186bf21e221ac44086df09361b8411f87a28a2301e422d939a80f3116c04b90db00f20bc60f4838f077a0d841638279005a14448dc4079a3ce116c04b90db282a16dc8ad945b02a6057447e91b90e160e7430b863117962efc5e684fb251201fc5e486830d7e0bc403c8c048c63025ca0a90db08b6516c47e91b9073a1c2c2db915b0c62500203cc3e1089e01e2318c15d012e116ca0a928900fe0dd4636901318d501fe04b815d09b618c49f7807f251e175c0f192b52652013403c528f8e4a4a3c36781e2a5130f441ee8078a3cf116c04b90db282a516c47e91e72729404e34186bf051123f60ae851107a20f6c03c84e9873a432c1b040798b6e136c24a818900f24a3c2eb80b289b713a426d80b288b7025ca0a85b702ca174c1b19199123a1c841ce88fd2026116c05952698b7614a22c5c6a7253e162a907c6dd214148360b2836297fb0dcc5fe51e7871e46e69eb8726a36342dc26847a381821e8a8d2d2512185434636492970de64544378428d905a484a144c28d10fe2144434924d0512126a7fad36309353eee159931a9e4f030436d82b9214133261bc8c848cc31c443304c2d8d2e1c5a330c1270cc11c0e388830b0e05308e9e680b29487494470f4853847e3b5a330ccc90b110a4642c87a11f750646868884e812f025c0c8829118520de4652429183220a44616837919510a464298f270cc23fd430d8191012e4f741c7891102a61c9c52185c10d7a0a446118c071826114c6024291a34a0de464284fb052119864298f2723ce4f740b0815d0cc1214e7fa93df1e4d0a465e28c77190a114c1f28587052220c48d888530512483a8d2d3a11935436e01493eca0671cdc427924ca0534f6c3944ff582ca4f74793c19127863c9a7e2c34d0e2d3ef61b98d469e4f06449cb4b27843e2c9a777c30b0e2221ca6afc689251131be344830b020631ba6aec68121f535362b890369a7f1a6c87d4c6f8ac64a22631d39d193930de2ae9366984f15dc811428d8c361b84142828d1e4e126a354c6890dc1126e30d86a88323404424d819127ba05940b0815d27be198609c8660931f08744e74661871e3544393816512223f2c35885bd21f615dc34d86d321960b341b083bd0e1206247fa842f08523ffc24a44d9847e4d720c8c19109363f2c8088d4d0df615f426c937906e6263c1bc8bf513de46e45e844d98b7a05949d98d3f234a382c18d84890b8249f40cd81c901e64de41b9837920722fd20c8c191163d106e30f870f0d7e0ffe11f8660832306440ae816500ca126c8088d4d09b20ffc1ad841b25bd136605884d887ff06440b290111a9a126c7e586fb0afa506c0b0813d02a61ac41ff834d0e2e1a6c9ca825309f6309c61b8c6b166a31bc631823f0d7e13147c14c63986e318c7778a069aa31c9c630c4c50e51309ea0285c3218a20c440f837528aa2eda1ffc15d02ca309c0b080651f961ac42f48d510e5231841f783ff0a224ce2630c15d00ca16f46088c61241913661ce92de88370c6c18c939108360fbc1ff8fec8837136438387090b7a125403f93e908360f7a6a8c5e90da61c9222dc5e108b6169a0c8c49b1f9616f480893f11a9a1bec2be8d3f06363544a0385bd24fa4f8c0fa90a3022e0644052802107fe11a424a4d518b7a34fc18d927d03921c248d28e0b091217040cd80f3283640e4a024d3fa7a64ec2664d3b90a7d) (q (ReplayFast.packedGroup 6 0x1948ab50f38fe23ea2442c88521e625e23cfc79f06410c76016802b0639544635a86489ddf13f42298eef10d61a9aa87c5bb279151d675d94751d7141de35b840b20ed5436156950b818e021a948c71f0de145c61f292908ae715cc8b855099406287408289b6aa0f130c8875505871e540e91b8908aa03167c7f054ff86f62be29dbcb3f194a08745e253aba76e4eac614507fa0fe2e52943c47b250e190aa7ec36d197553ee3f388249847517c61154f983d2183a833d0670c7953de3f387dc9faf12847eb9480a9eb06bc9ca54f38bca45baa3dc4f10df1490601c947aa0b3030482c4fc78b16114c7e386fd2481162e229858a87ff1c3c1ff53658d3a1abc9b294df0de553c6606935f0de5489e9c8922708c553be0dd8910a7cb0e3c6a8872927ca1c9aa0ac35f091e4f5a9f2d41527c953b603b82aea9d71a6c38b4fb387b6166c2344fad9f5a3ecaa74c33f0271539e35994e58d324342a0ec0cb03dd19e633c87268d231b2434886af283a1bc290cc4c52431179e2f38728a8df08fca3754e396460b9460c54e18be20772a6fc72522a21c9aa49c5bb2925500601e9400832313ec30d83e50c7a114c0c854d5a4b216cc2b68f0d809a149a6ffd4d51e1a37faa6ec6ed269d536e35a8650a9b3038407285a4a9af16ec296541b80ce0b4ca0d54d5830237fa6fec18102ee37f2a69c539278545de1da91769f53069405f875698c331843694f5985a609fa7a9cf531eb23ea412b8f809ea73d4c12e82591edd3d4e7a9825b1e8d5196a0387289e1f16e42974e698c1a034c3074e178af61c52700ce0102fa05dc70b4e019c0206047874e599cb2377a733ce531ba539766f28e5d02f239b272bce5702f2399a72cce6902f23962729ce5302f2398270acddd1ba6377c25781fb078651926ffce1502ee37fa786c17d1e195346a688c4304362f6aa68c21f043a2eda9e2c04127894c9e01a828f264e25faa67d049049d53360148110a997037409654c99fd6467aa63d22d04ed5316105866b049d3ac6758853d1d49402e916900aa98712cc9ea54c1838a04fa71cc4a5095e38e282cc2b920b226ba877c1a321de04aaa5fc1431bb152f621e8614a9771f943a554b9808208c411694b78d6e192289bc0bf226d52d631486930c9552ce10582cf049952c6a47825301d602b409c54af819a0b2418254ad836e065a9d8c0e72761045e01f8116a957032c0fa54a989760f5421148658cae4b143cc88650d19529e8d68413294b004400b889aa94719fc918864ea9430f3ca1953a7a74e1b02a4fc4b1094a17d2a4ec05100a60cbaa4dc6b3055152662d585d30b4951de06f813c981b0b5c1294c0b838604fa603c8110b1d2fc62e185f693e3127c26948f98d0223e487d8c0291f3302c6008bbd0d0223e45e992ed0f462fc44f88c0703ae157c1b692d317c22044422947726d123e66058c01177a1a0419188f9180e3f144f8836d203a4fdc5f04c0b9642470c6068687208a302aa4bc0fd0a410f7638285a50b520f74a19415182a2148241dc5c902b21ddc41d54958dbe243431e54938a06149aa48c365077a06d4a0d51bfa37e1a9a967c5dd259d50962ae8877284a401a90ec8511022190c18f851ea05f0d940338fcb0d72406a03dc07b0dd60b4c25f921d04fe00b48178462a91f4124128548d88da4cd2a45c1b10a6e4e52a44c4ad2291521e2508539229152160679103838e440aa41c067059e02caa40c4a7078e1042a3fc0e7127151f6043802108c544ce0d89132a8f70f0ca3cc51907cd4cf62d6933ca8ef17042fb54758e263af2a39c7e107d11bd60b286f4a8e34c1404b4e43839e390aa37c311065551b6428886923be126c10b8267055151ae35982f70de551a60938ed6a8cf0b4c91692c8a8c719d494e49ad8b6a26b24d7c2b9135d26860d589a0a787050ca3151878106461a47ec5b511f91ba62d886e89333071c4cc497f817225fa037c0b700dd058e2d88162a5ff1adc9e151d58b5a47524b7c5b312dd047e028811ea4af018492b508380a2420a8cac1a52329125e02892fe892b125c38f8494a8cb19743cb92c2a8c7068c9ca5461808240eaa2fc2f505de02ca4d3c9a70e4951762ba8714a8b7214432154558fd6104aa29c6d10e4d507694b86c9209e1a448a886f2a1a34344827541b81a642b2a0cc72705a613a41b280ed02d9246e365891aa82b0ee490cc2cd2431501e1ca8393016550161c98727059a42baa01c4b90e4912660318069093150060618088a7df18ac1fc8648a7db06d40fa53e383d2464a9efc4fb0a3d4f4e1b68b48a79f14042829050a78718b4114864a8427084c13f53bd836a41429dcc19d0332038490253b3805e05849fc43df8a120f7a9cdcc852186326a8a2cb3d08a62cda808c36b17713e660e081949e9f019403383669c6b1abc8a24e2f80d24e6a712ce251f3238d41458f549c4b3894141828f1c5d389671282871e9d058e0b19010a76306f409d506f815a41ba4b5c03712d54e86102827ca73b06fc82851a78052469a9cdc3cf005d2fa61bc8be8a7332e2411f8d94a72f04b4006884ca72b0364096538985ee0aba9bfc2d104fd09b6352826ca6f30f6c230537585aa093a9b1c37318a93fb62d8850f02c63fb48f3d4330b513fb62d891e70b4a118c0b18fec82bf057c2d25339a53e1c2a98dc36d1a35) (ReplayFast.packedGroup 6 0x4cd620986591bd14cae2528dea9fb3080c6e8820f22011ff66ea8dd11bae0a9c14187fc841f083c1058dd5042e03346eb82a7050610dc2158de90c9a54543fec25d16551e2e25687fd1bcd089671c8dd3056a015422584431bca37741e18dd9221a3f746e88031089207ec12b8de309420304a43932b0fd21fbc6e6909b0f1641941208323064e376c11283b123da375271cc2fd1bd60b5c335824f003e3f7217ec6bd266a372c17e8e391bad0bf62218ddd095e43f48a487ef20ca032c88580571ba2007c17e82c9049e1a647ec8dd885fb374c161865d03f6091c6ec8327076a376c16581b905f938e606580570886377487e84af0042112c6f284492292378c3f586db0182201c26984d508d63a9c2f68e38a66b39546f580cb088606dc20793351bae442c7ee8dd100364e4c05882fd2a730ed46ec5393a1c243946e98e150f2e375299acdeb095e43f406584431bba0f0c20887eb100e06dc36d80c10f5e13542f592b703e94c4ea4090fd8a62218c6e5895b836e43f2431c5390d151cc629a868b889637922ccc3c30942491c345807b0c76375c06086dd01ba19646e982d70b32104439884bf1bc227c44ad948c8e63032c88780b31b9606ec9c945998c760f0c3f487df291a4cd46f0846b0b311a3612e807b1bad16663f788630d1601ec25f8dd70dba1a3432a8deb0cb2374c16b87eb248e128402a80c10b32032c059819f03721d4415b8dda81bb4c4c209407b9bb254dc6f284411bba442c6e8803b0d16491c90c8de7059a0f0c06584a100aa0ed418282fd036a06dc6e68dcb00ba037429e84110fd21f7c398948d03fa378403d8dd48d1754dc6f284411bba0f0c6f587f30caa47cc36b8dd70fde442c43195150d1554de340840f098e156c22680431fb9530e06086dd09a94d3e2258de8a01337942208ddc8b33194c02e8dcd00c2378402f8dd50fe619646f58dd3097e4d3c23290090b324c12a42c28304ae0ba29d7c33d1bb14e3632a951523e64c4e9c6868ca60f12f47d952c3867237628c4c3c7078a377c2158ddc9fa7017c98349af889237a436c82c3095e197479389af10ea1b12793c25b04ae37a46e882851cab11246f142858cba12bc06086db0fe637a4225910d1bca373c99f88070fd6104c20b83c1078e0a1429a8de11bce12f41e48462935f197425787eb214e104c00b92c288fb11f4a61499f817a069c35647fd894e12846f08de300d25212360c7fd1baa42443cc87d70d821a946f088998b3e3ffa3fec4c1038e0b448fd835d01961aac6e781a31b9605cc8c485951caa531a3d9c4311bbd1b0e36c865704b6491c15a805303f2003c00b81ff1baa0b4413c827f05020d741748dcd0f621fac8f98ddf0d86379c25881ad0b251b0e16884c1038e52148fd8de30196129479381a11b9d1ab636c865704b6164c02f805d001e37546e6899f06ba0b44140827a8b270ad4029889b214207e40ff8281275e37520d9cde30fe6377c7ff81b30b26376a0d9c1b30356379c2cf8dcc8b27378c3f98ddf07aa195c04c819f248e0ad43568dcd035206b46e58de70a9e166c2c9813b027e00741919339048a1e641ee880d08d62262356c59f1bce06c46e593331bb111e62358fa6879307240d181a11b963734994947e850b004415c86db0182128402a87570e9a1f5c36183c707860f2400b80110182128402a84790ffa219c35682850f660dac7dd47f385721b6c06084a100aa1fcc98989af04b609746ec8dd31ba244348408dcf1bb60694a9b91f3078200441e38fd30e9a37842f8846b1c7154de3f99313135e09746e88dd9221a373c12d8dd32102376c0d286db01820ae41758281094201543f5875100be40246ea5313a626096c12e8dd91ba6374488690811b9e0ea46ed53138fe60ae436d80c126251fce32a82b90db612843d687f30d8938e6a198de68f2f1e5c6f487ab84b2442c6e847978886377421b84491bbe38e432e83c30f2e110c6ee805f0586014c32e888d095e0f0c19187af1b9e37643d58ddb0892104c8798de2a20f491c36b86d91bc6375c1659106aa6b19741e184af083108960fe82830449395603b819c98972f7c1b78375189537fe6ff8e548f4b09ac3d292b097c32ef41b68be0955354d4a9b8aa902062a82a9bc0fb01fa2efaa9ac9f3136604144f4415f8b62057a83dc4fd17ed2f7e1b9837906da2f7a78bcf17145a0dcc5024e9fa4163a7a753d07b1d4e11c46f1507b88e611b46f04e35805a083c71a840c870302fc02881470be61354403880310121d9c426878720f60e049805533878647caa98c1a30a7204ba99fc4a1267d0896860836d044954be2eb916eaa5b013c2064119808a0462a95c46d13e21a94a94c8050fea115a4f8c46d13e1549e85b84d2aa4b421424b9523802a10427a1c9c71602040c5644b7196e2548a75ecebd1e863cd24bdc4fb12f6161a5b8cb7103ae073c5464b7196e2073454b552393be27540e989b0aa4303b40b552618d664982a8fc4cd0bf5546e27d80fd0a393976271951a9c13382472e515580c6019c8aa551d89c61ac43784bf788a62fdc2c3551b80d2018c1fe8494aa3324dc1b989689ceb0a2c1438e74aa2f1c1c33b52538d0215f438a4f09a4a63942707ce0f1e1205f472f4e1182fa384272cc6811f89386670c8e58aa2b374431d8ddcaa2716ac2d4515780ce))))) (q (q (q (ReplayFast.packedGroup 6 0x372c0de8dcd00ba0654050805700823744021819f058207ec39d8de92a2a09644b9889b03962a64a148a9a92e702846f28057008237441128dcf028e372c0de8dcd05821cec6f48259032a170405780a70cb2377c218861328ca2dc248bc535291217362e6883d0fd91cee2218ddd086e11246ef8de3017e1cea48ac53d082d21960cf82c5095e219429e8de7038237348fb805d2105219624b8fe300be1a360088dd50832194c919420b86460932012c20b1baa14c40168025057e37ac346914f1bce14f46ef86750fbf130c211468d856603346eb414183860502226c20b29664ebc0184381897a379a018c0cd0592093c02b8dcb044a373ca628de9004200c402080432a2a50a46ec83391bb61a346ee8de91bc608946e780cd05920e0421a8ddf09420f0caa187e90fda1f7c41e83e908d63a9ca1984671bce16042f8853d0b910e066f18dcf1bd2491c6f2844d0be6051c33a841f14e2230c6f580b30c26129436b81c107023732346c0431bba194c1128dcf0646111c6f281470862377c29c95311fe64d4a17ec0d1221d092e21b8de8807708946e780bf081e112c2218de51bba38542f9803b267e1b5436d8dd7295e0e9c1258dcb290e41f4980424ba75e245a01dc03b078602fc2508055100e20343f594872292104c6e585310a6a194c6f39233038a375402f81fd057e1ccc3ab80d7298a0502112c68d10ca377c03d82251bd2491c17e8de52a6e378c21e8ddd078637648868fdd2a2a007c00e91111b9614e448a824b049e4a741648deb271a375a125c24b2852466c2ab8b96922b3f7400f82251bd221946ef868d05fa3794a9b8de3087a4434a8a807b2966245c12894290ff91a366ec88651bbe01ec96682251bd2491c065910d1ba209743468dd71bc60b248bb919b0e59219611284350e291e9636e89f08b330c9c87587990fe214e49a9407b9ba608946f480cb00f637ac2cc8dd72216015c6e8804304b2545443286d71c2a1a3e2188de28b3316646ef82251bd21b6412d910d08563744a8a886480f7374c1128de900f6375c12d85991bbe25cc6ea910d085610c46e89515054e378c14187fd0dba19443578b2e8b3308946f4825b05fa3794a9b8de3087a196415a910d1ba254540fd868e85fb08946f48447221a378c21a8dd10b32377a03dc2251bd20bf42238de3086a01ec6ef42fd859a374c92380cb05fa1e941da83b3068e541c71c47a585fa0c8c6f282251bd2491c90c8de7059a032c18290250dde0a046f1807b1bbe130c4b9895f28fe443c6ea8ddb036a372c0ff8dcd0a6e1e9217ecde5044a37a492392191bce0b3406587af1b9614dca9c8305204a1bbc1408de300f6377c261897312be51fc6ea8ddb036a07fc19387a51b99089621b8ddf05fa37ac1128dd7122a376271cc347036e3f7400d801d24324a3c09d4225844a128472a42258886377471c8dd305fa37ac9c990fd229208943f78dcb20ca1ebc191955e8b331664a9b9008a59b4b346ec538d8db24e32966c2d506724b347ee528b878a52324b9c4c30196019c94582d31bb602cc88782c1037606d46e58de7064e47dc4b9876b20ca557eaaf81fb0482095c12c8dd91bae24546f4497392e6558621a8de4aabf44346e850e78ca60b3c6ea82c91bae0b5c6f580510562439c8fa883f0fd61b1436c8de90cda557620b8ddea4ab0b3c6ea805f0592375c16b8deb00a20ac406084a50db64952972c1af00a20c9c9728751214a429c0098246a5cb003400792e4aab71b6c06082b105aa0b446e98dd5050a3c9c6e890910f1e5212958c2b105920b2c6e98ddb03fe0c9c3b4c2470ed24ac28bcc6db22f153160d181a51b960d046ed50a180be19d46ef80550cd637a405a80a50142028c04f80cf019651fc6f18dcf1bae128436e82b30506097485082e9034e1ed46f3880d298a4cfc6f255598a7a555e3918de6aaab0d040a0955381d24b7a999cde90dba02d4aa58dcb1bb20cec99994b3027e37346e9805d0342014c15a90d72aa3153c6f350d78946435aaa7c0cf1bc542f62528de28d570d7435590bcaa9b0d747d1554b819a375c21b90ff1bd2096c12e8dd3210337648408dd0a1ff032c6e780cf1bc603346eb8437086a37a46f286dd028e17cc4f389df0df21c7c87f5397900e200c3b39396aa9310dc9898ddea8ff03340595193a32651faaa3c6d505fd55166e6834f02d547d602f82bd0ea143a615a82bb1bae43a46ea43d187a247d2aa1c41323e6194c32c8deb1ba6440494e553f8182015424f8061100e1d444f893930dba37a2a62c19f034606846e58dcd0a8e039c09d5313817e015424f8061298a375c9c99313100e1d440d281a7034606846ed8de71b963734073953f267e55068678de4aa7f1b6ca9ec7231bd55316a628de70886482c6ee80cd017e127c22580571bca00748a588070fd65204a4385311b9654ee0e2813aa98b110c90580bf093e17c426888070fd61cc4a4053138fd652042989313034606846e593b11b994c4e9c9805500c2127c05f884d1006112c05f849f1bca4c4c8a5539385620acc15a82b91baa374ca628deaa31f095c0fd82b50942015406084c5097e379c6f08061231e373c0d385f12596213432c88031bd2128426893138886482a8c7c0610942015498987ef0fd641943a88241036206b41918dcb231e3732989c3c72626) (ReplayFast.packedGroup 6 0x9fc6ea82bd1bb6093c85090808577008c158809b0056007401493e9057643a6127877f8ce21c2a15dc02b004600749f4834f01360ac406b802901d6143c0778dcb08d237346f082bb0ca619d46ef8363110a555a15dc25507364b241b4409b8562008c03d8dd3056a375ca3f8dd305763754158802904fe0b0c6f584bf1bc2130c6ef83c7098a379c8748de3057637541608ddb0136035c1a7835d1b9a160c4bc87790efe1fac3fd89451bba110c99a50e9858637ac03d84b921d143be41e85cea1af01ec09d50ad894a131c6f08ea71c661a941e29528a107069c86b4769858614f432e8768a0fb0af46ea5025894a0b143a849178be2069c6ef84a1204a195448b50258be2069c6ef83c30942104c3f58807112e1b5c48bcde90896245c6f250099bba377c1e184a100aa01a448a807b097a40246f582251b9e0334a3f90e121ca0b2c6e98dd51bb619740d2945523e9402625e807b1fa30b34a3f4e398fe2377448a807b033e377c250933f290e45248a586db1b9614c429a846b1bd6379c950813b29820c5c96f419f886e17cc48a8de90dba067a719c915098e3784753849f09a126a6261807b059a491ca3f47ab85b201ec06683af248e0c1436580b28d8f0b3485645cd8d4a1b1a136c2bf04d9125e16686d288f3125c20841c3894a070a0e5c07b05620ae409741c38346014448a85f30dae4e5c26a412fa8fe375a06ed065254d01ee0978ddf2ac203746e987ab1bc601ec2518de7038e376c0e28dcb064e06ec6e781c123ee04bc6ef849f1bc224542f98147230643bc3b68fd1101a1b540cfc47909ad01ee3d58de3122a01ec6e7819f1bb6070c0df81c71b9637348fb8de7039617346f2817b1c65173609784351bbd072e0978ddf028e55820cfc7ab1bc624542e689a900f6373c0978ddf01ba374c029819f058202743c38e391b9607146f385f121ae1b547e881df086a072a7e8c0a1015a0e9c1d483051bad072e0e281cb1bcd38e606e8dd300a61eac6f189151352067c1608751214e04bc6ef8327048e004c21a908316e3051c6f249a98f56378c48a812f1bbe03746e9805d012a37340de81bf0382372c6ed8de725ca25ce29b9560922b02fc12445cd8ca604bc6ef87ab1bc603746e982251b9e10dc21584351bd237746f286570be637ac2e6812f1bbe1eac6f180dd1ba6014c0cf8915295214c44b9809d109a20f440184d108d63f442c085df0b92379a4b9c12f1bbe0f5406e8dd30582376c0df81c71c0524563d58de301ba374c029819f015a378475383c509a2201c40187e1109a523415d82b51ba237546eb8205052a09e22e6c06100ba37846e694a9037e179a097c7ab1bc612840978dcb037a373402e819f01ba374c02981b71b9e02fc0e18ddb0582027441e87510fd607146f388651bca14d44d4412f8f56378c25080dd1ba6014c0cf812f1bca01ec6e780bf0b9a14f46f381c70382376c6e682c100ba1d443f58865889611046f491271bb9173648a87ab1bc601ec6e788651bb6071c6f385f10942067c2e68416922b04bc6f280dd0f66374a432c7ab1bc601ec6e784a1017e04bc6f280dd1ba60b0497287b38cb24d3a03dc0dd00f504be06e812f00f6373a097c7ab1bc6067c05f85f3028e04bc3b38785226e0ddc0ef47ab81ba374c2248de9122a375c3d582251b9e111c6f289730eda2dc46e587b3025f051c06e8dd32a6204bc4324b71922a375c71c84491bd203746e981c32216376c6e882c103f62dc41214e398f3225ce3f884491bd203746e98447086210f46f28ddf1bba19649a985350a7225cc6f34915889237a41128dcf01ba374c0cf825b056a02f42238431087a37946ef8ddd0cb20f0ca538915095a1e646f387f1038a105429c8dca96e319643d94973838a372a48ac09b01ba374c32c84ad048a379c0e281c71b9621961938dda8f9f09fc234834f22bd1cee05e8249844a373a097c19f038606fc0e38dcb23ee4c546f340dd9c72372c1128dcf01ba2dc439d40dd92e604bc6f58249014237a43e78ddf0caa245406e88648f9f37a44b9812f1bd63f640188dd70db237646f582b9044a373c1918249033e0ce46ed83a9112a1eb43e7838490cb1cec4b98323044a373c0978deb1b9624540188dd7017a21947f1d2c31bb51cee4b983230e76372a097c249014202b448a824f049a04bca3186530cd6377c06ecde91b96089402b80311b9e01040218dd7028e3774a8a8de5088e0f0c6f186dd09420372124c2491b9638e605080ad00ae007c9d7824c849309244b9c0ad049a245600f80a100ad19b60e087288493245432982251b9e0284124866b0cda37ac6ef897316e3051c34549738886377419182251b9e395425783c3017e21942098ddb0fda06fc0e38ff123ee44cc6f34249849204746f480311bae09748948dd0922b02840569101049d1cee1128dcf0896110c21b84491bca37746ef8de32a623fcca43412f815a093c33580a1025e37a402b8441008250a4a8a89e0825f518c6ef80ad049e379412683230ca602840978de7038a06ec6e58dcf0a7254c402b876d00861fc49a98ddc825f518c6ef80ad049a12b429a812f13b604dc6e5412f8a6e067c056824f049a518c32983231bbe04bc3b687f11229072e6f280a1015a08946e78057028e007c6e58dd90396374c19e824c839737941128dcf028e)) (q (ReplayFast.packedGroup 6 0x2c46ea8777107e0d540ad858108d217346f040f19bb6054c0958ddf013a008c03d868101e20b5c0cf8255893a12847f4419f813a04ac0a9868101e20b5c1378dcb03520174028809b0eaa1f5413589a1070e37541a78fa281e3545c33b870501e104ae0cf865302560c8c04e8dcb005208946e781a304aa152c6ed4255813a372c1128dcf034609540cf802300f6107c21884372a96378c6f480b3122a0b6416582d51bd6375c3568dd28a970c9c6e9824d24aa1a3a17ec4312179095624e812b013a372c17e8de3093e12942518de11bd6379c12a8dd3064e13ae3918dda85fb10b42178714838702746e5802300f6070a0cfc19f0d1d070e8a880d51bb643841938dd2833f00ac27584230a96379c2a28de50a6202746e5809b01ae089421b842b05fa373c6f48ddd034617cc0e1812d1bd61db44d4880d1bae067c719454b805613ac211850b013a170421a855289d702746e5809b01ae127426084bb096a379c6f08de30362018448a84eb210a0bf46e544eb813a372c26089731bcd04ae04e8dcb00a2026c06b812b093a130425d84b50986379c6f08de31bd606c403089150eae429440685371bca109c2198ddd1bd21b5c4f84255813a00a425284a31bd6379c478831711323ecc078412b82561db44068225086210ac21a8dcf1bc637746f285f31c6638e46eb825513524caa095c09d1b9604ac255c1a3049104ae04e8dcb01ae04ac17ec225086a2dc46e74255813a372c028809b01ae00ac17e82c905960b1c6e98ddb1baa06bc02f82550ea20cc648a868e85fb008c03d947e85c30b24135c029041509563b390a7026244ac953424ba14a0906191825083a31df43ea87a90ef2429c0ff832704d609041709120813b02740d9c0a322c104be39d865d2606374414289af1bc502760738dcd01d603a4015802300f609546e9866f016604bc2758deb095637842a58ddf013a373c06982fd1bae07440d68de70a9e108c0d98fef1bd10746011807b0cde02cc04e8dcf066213ac6f582fd1bae1b6c252812f016a07446ed82551ba6039c6e6805d0496164a04ec4ab1bc213ac6f58c1101ce37340d0824b09563784097802300f619bc05980b504aa374c029805d0136035c0158029013a1dec7e987cf1ba9092e2a58ddf09d637ac12a8dd30cae092a2a5c4eb1bd604bc011807b0cde02cc05a82551ba6039c6e6809b0cba12bc36144ab89d637ac097802300f619bc05980b504aa374c0738dcd013612ac2a58ddf0cba1b0e1128dcf0342529a2a5c4eb1bd612ac097802300f619bc05980b503a2376c12a8dd300a6039c6e680eb01d2026c015854b0846194c38586671bd2441c92b86c5034221d46e790a705fa090c3618dd68a9713ac6f584ab004601ec33780b3016a09546e9805301ce373402e80e9013614c42a58de7035a160c877809c89d704bc011807b0cde02cc05a81d11bb609546e9805301ce373402e80eb0136035c01580290e46379c0d68e031bc212a4912809d0eaa1eb43bd906512f20d3c13f8dd51fa643ac32983230da60e9436a83a7202e0bb46eb412f804619bc12a8dd3210237a40978353886e377a097c02300f619bc12a8dd306a637ac793812e86a7008c12a8dd30cde42046f4807b01660d4c6ea80e901d6199401580290e1609e4369863305f21acc32282ae86a700ac07380e901d619bc011807b016609546e990811bd2199427580b503a2376c0298dcd00ba026c06b87231bce06b404e877b06a6380c6f047a7a312224a1a9c35312f119be05281d11bb6458c6ec41d181ce373407480d700520dfc0e887f90ef619bc26284bf20fa379a337c7f90ef6074413780e71b9a0dfc12a8dd301d603a401180291fc6194c33786651bbe37a484087a70356026c06b802b06aa3f4c87ec15b094e1604850c4691bc1420603d825b025d3f8e01581d104de039c6e6805d013606ac12a8dd300a603a4011807b016613ac3aa87a906fe035c0148fe31baa07fc711837d04d541f66f0897906aa1e9a701c46908c616bc2d244eb89d6379c25684a91bbe378470187de89d73ffc6ef84a11bc613ac2538de089d71b4c27594329fff153c3ef47f983a209bc0738dcd035609546e9805300ba03ac074809b004601ec04e849d01661fe46f38fff0942127c6ef8de10a9e19bca544fff83a2039c6e681ab00ba026c12a8dd300a609bc04e802300f612747f4d54f01651fe6251954e84df008c03d80b5122a02cc25c8de283a3039c6e681ab06fe03a406b8023005201ec6f5826f016a24540598de3096a12dc2598ddf1bce37842c181d10ff222443d3cfe31ba9074648a8de3096e379c2598de10b06024c3bd883d02b2172c0ba85eb03a23fdc6e7426f9bd6039c6e681ab06fe09546e9805300ba03a404d80d7005600a47f18dd503fe0d543d3826f0d4a3784608809d0ef6056c2c08fe90e593046015802300f6127425284631822378a3d3c05d0136035c3d3909b0ef61d3c0ad84af095616046ef8fff1bc13f8e1b1827e84ab4ebc12a4341869e09fa15dc029049d0956014824c8137026c1588029049a026c12a8deb058a3f8a12ac09b0562035c01482bb0986131425f8ddf1bce3784840825506460d046e5853d22663fcca4043418052026c158908104aa039c07583411bb6519c83e50818d9e0aee04d82b1004600a403d80b30576) (ReplayFast.packedGroup 6 0x26c03d87570e9e1f5c84d87b304d608dc1378dd70e460ebc6f591ed074a37541a790c10d8a0a04aa3426f84b64d3a135c0311ba603c46e6809d1b96014404d80291fa6226c6ea81fb06ba47ac8f68dd1242a0a041d3905b1bad09360d98ddb02b6379c126953c836704ac6ef809d1b9614e46f280311ba60c9c0d9824d1bd6055c3d9809d1b96026c0288751214e1fac0188dd302560aec6ef424d8062374c0958ddf013a372c028809b0cba152c125c15b1bce03c46e6802b00c23784077c4bd01dd09066f080ef8b3e11a2018c15b1bce04ac6ef809d1b96014404d807b006202c416782d505920b5c6ea8ddb1bae37ac02f81af0e761d5c3fd81d10482373c07785310a7217a43028de481df03bc329809d1b96014401882c91bae1cec04d82cf1baa017c16a8ddb035e1d443f5812b2ab9090601880ef02b6379c1678dd505ae37ac02f809b0592375c39d809d1b96014416a8ddb035e1d5c3fd81d1109a1e043aa87d5016201ec1d4824121cd03be0ad8de700620b3c6ea82d71bd6017c04d82c91bae1cec04e8dcb00a20b546ed81af0eae1fec0e8884d0f021d543ea80b101ae00a403d80ef1b9e0ea41258241835e14c42f485eb03be049c1c241d181e237340958ddf0b02167c4488de081df00c41678dd500be026c1648dd70e7602746e5805105aa376c0d787570ff60b5c6f580b102b6379c0788dcd0256377c07785310a723794302820b1fc237842c0889081df00c41648dd70e7602746e582d51bb606bc1678dd500be026c06b8029049500c60e880ef006237aa077c0f11b9a03bc076802921d100c60788dcd01de04ac6ef809d005600740118029049a093c99c86691bd200c43f98dd6841712f4a8041d182b6379c011807b1bc612dc1c141b1804601ec05a8915016612dc6f1415b8052056c6e981d105aa082c0ad8dd303a20b5404e8dcb036204ac6ef853d01e2373404d80d70482429402f954d1ba9090601482410ca6093a0e8cddb0256377c06b809d1b960744899876d0fe21d9c0ad8dd3036214f4028809b04d642948fa868c84d703c46e680ef0e76375c16494cf0ca609020e8c15b1ba60b846eb873b064602746e581b10256377c29e802904a2439c126415ba89e056c6eb809d1b9606c40958ddf0a7a03c46e6809b01ae01ec166826f02ae42940e88323064e373c6ed83b301a20e940b081ec82af03c46e6802b0052017c0308dd502ae37820e8c15b1bae0b34137809d1b9606c40958ddf0a7a026c06b9085214a52fc19387ab1bb5056e04e8dcb036204ac6ef853d00a2026c06b873b044a373c0e88deb02b609568428757028e1fc44328de482b700a402f8dd502b63d620e8c73b013a372c0d8812b1bbe14f404d865d1e4e04ba0adc0f11b9a04ac6ef809d1b96035c1a7835d1bb60c9c89987d1232d055e25f827f02d211a2097d1ad294a1062078c0f1025e37ac011807b059a09bca3f812f1bd602746e581a900ba04ac6ef80510136127425f84c50eae37846f387f102ad03c60978deb013a372c0d4805d0256377c028809b1bae1cec0ad87570fe203c425f84c51bc2379c0abc3c70a7a1042078c12b1bbe02746e5812f1bd6375c0ab80f11ba60c9c6ed87231bce14f439d81a901360174028815b0eae210401585cf0b02160c850415b813a372c0788dd302ae0c9c6ed812f1bd604ac6ef84ad2aad055e6eb815b0256377c0ab8ddb0f16375c0ab8ddb0e7604bc6f5809d1b9606a402e812b1bbe026c06b95592149055e0ad873b005207441358157068237520e8c12b1bbe008c03d825482b71cec0978deb01e2374c04e8dcb035204ac6ef809b01ae00ac05882d905a6376c6ea832706aa074487e826a825f03c46e9809d1b9606a402e812b1bbe12bc0978593016204ac6ef80f11ba6197404e8dcb0352035c03d82c7059637546ed81ff25620d5419387690a6214e444685cd1bce37943c889150eee378c990815a8b2704ac6ef80f11ba6197404e8dcb01ae008c03d85930cde02d448a873b048202cc6f18dd7064e12dc2598ddb1bb2379c6f083af225a2212337c12b1bbe12bc0788dd3013a372c0d4805d0cde04be0978dd68cdf02746e580f11ba617346ec83271bb604ac6ef84af0352026c02e80510eaa20fc32e83af0d8a1b549a145cd8256377c257809d1b9606a404d805d00a21d5c3f8875520ca03c46e9865d0575164e0958ddf095e03c46e9865d013a372c0d4805d00a2026c19182410a971d543ab90650fe20aee8a08246848304ac6ef809d1b96035c011807b016a24540598de3096e12cc6f389a51bc103c601480f104821cec9978dd6848303c42a5802905760b3c16a82c91baa376c6eb824104d50aee07882ba8a9704ac6ef802300f6127425784a11bd6378c16b8383819e02ca078c02901e2067e16a92c3049903c60788de9033e245472a419f8ca6376c0788de90cd6067c0958ddf1bd612bc04e8dcb0352017404d80d710c642920abc12b1bbe02746e5805d0352035c04d90a50a72379429e8de700a21d543ea874f0eee46541c181571b9e0e9c0ba905c84d704ac6ef809d1b9601740d480d70136429429c8de50a7a379c02887550faa1d3c3bb915906aa44840ba9195074e41746e7419f8256377c6f584af013a372c0d4805d00a2026c06b802b00520c8c1708dd70e760934a59874f0eaa))) (q (q (ReplayFast.packedGroup 6 0x139c04d8ddf095e03c40988de3087a37741e184130fe2033c02a9247044a373c03d92331baa0afc0e194c50eae1cec6eb90e1059248c426f824f033e4bfc18041c3a46637540788de926be4d546eb82a71ba209741418b2c8367026c07886bd248e00c433e81b30082080c017862f0ced06ce35e80f1013619f46ef84af1bd204c46f1843d1bba0f0c20987eb019e01541128dcf00f63744a14819f089a52cca418dd709be1cec36c825d120653140d8c2b90ea1067e0788de90262378c21e95151ba2026c6ef84af1bba0f0c20987e92136033c923807b1baa1ff40fe90e1059212cc26f8de106020a0413641318262379404d8ddf01e237a43f98dd70dae24541128dcf0882377406e89170fd6379c403900902ad04c60cf84e70136377c0788de90dae24542578055248e08946e7933f100e20343f58413082e0f1c29885350a7237846f38dcb026212f40e58756833f026c6ef80f11bd21fcc6eb80cd0dae245425786bd248e08946e7807b0cfa43840cf8ddd0882379499f88070fd6104c20b83c70a6a0e046f0419f8136377c35e80f10cfa37a4923807b0fe6375c06690e10dae24541128dcf01ba245c3f58de7100e12f40abc9f11bc1026e04d841f013603c46f484b51bc61b5c1128dcf0982379c2f881571b8e10d430941578d7a026c07884b51bc608946e784c11bce17c40ab937d0e3e1acc0ce8c2b06fa2c420abd2910c21026e0788de9248e00c404d81571bae096c12e8dd31ba20104101802f079a0f64a5c41578136491c0e582251b9e01ec06690e528fe43846ea82cb1ba6017c0ff87971bb6014c6e581a508620c9c6f18247122a429c812409ba48e01ec04d8dd302ae375c06690e082af026c6e98fd9044a373c0cf8ddb034a0ea42188de3094a03c46f486d905b61af46f186f71206240482c409b81e237a492381cb044a373c04d8de7034e06c46ed81b31bae1cec36c8157112906ce04d8de7044a373c0d384b1248e072c03d80cd21ca37541988fd2836312c40788de9248e08946e7807b133e375c165947e813703c46f49247039608946e7807b013602640d281a11bb6373488386c0813703c46f49247039608946e7809b1bae1cec36c8157112a376c17e86ac82af014c92380310f621eb485391ab04864b146f081f91ba20f54020802e8137491c0e5807b019a4394a3f8dd5059642446ed87950fa620f40ab83270136372a0abd0910f2a1f4c3c887f5006201ec3c983871b9a0d3c82885810b3e1e9c6f0409d844a373c0188895013a376a095c2b509421964a6188070fd6429c8a140f186a6055c6eb93930892378c48a82251b9e04ac6e5868b0942068c0a3853901e20044a9240f1828e03c20abd2470362055c6f541b18892378c1128dcf00f626a40ad8ddf262637820abc4431bba11246f182251b9e10dc6ef89172626379c8048de0825739540ab82251b9e00c403d812b034e06940d08de71bb637342a78ddf2626378425e83c90b3e1184828835b255904ae0ab812b1bae110c0d981b11bce153c80441b3844a373caa48de0836304ac6eb924700f6056c6f584370886377411289171b9d056e25f8fd082af00c486b41319b9e01ec0d381a11bce373425e91930b3e17a2095c3530256110c6ee412f844a373c01885f10be655046f3412b89424e4c1128dcf122a00c41e1812f219e379c2f8812a825f0f0c1128dcf09424e4c48a8de50be604ae6ec8055044a373c018807b027604e483085310646376c20883a90fda1fac3c387d30ea207748cb805d02ea5512078c1a30a7211e206ec4a12249035e1128dcf094212fc2628de11bce4c4c2f894c31bd100ee6ef8dd301ae37448c78deb0fe600ec6f440d7856a015448a849d050a37ac25f84c51bc2379c03083c701ae529c3a886590fd637a4398841081af069c124409da0c2376204dc03100f604ec09c85310a9e0c8c6f392b3111e1e4c1a7858120a23732048c0d50d8d00c6015812b1bbe03c46e68031093a12b425382411bcd00c6124809101ba37ac0ab815b1bce06c40d980311ba604ac6ef809d1b96014404d80d70346095206ec01d01ba400c6eb40dd8256377c0188dd30cba056c6f38091036206cc04e8dcb01363c9c255812e812306cc0188dd30256377c04e8dcb0136074404882371bd619749728ddb05960b446eb8dd51e4e556c8488de30f321fc491495351bc23f3c6ee4091816206cc0188dd302b6379c0958ddf013a372c06b8091122a1cec6f18dd703860b3416381311bd637543b5865d01b908de0d980311ba602746e5809b01ae0b641698ddb1baa06bc19390f483a306cc0188dd302b6379c0788dcd013a372c04d80d70b3e378403081d1046e37ac16c8ddb035e437211bc1d101e237340ad8de70b3e37842c081b30062374c0958ddf013a372c04d865d25ca11646ed86a505a237520e8c0b10366056c6f3809d1b96035c04889150e76378c6eb81c3059a0b1c0988deb1baa1d943fa81d0836700c46e9815b1bce04ac6ef809d1b9601ec29885391bca06cc48a873b0362378c6eb80b10c06070c16682c70bd237ac6ea865d254e4be40e841b3813a372c25580311ba604ac6ef81b31bb608dc16582d105b2375c6ea8deb00be07fc32e8f27259508de125809d1b9600c46e9824d1bb20c8c0d98ddb0256377c29c8de502b6379c0788dcd00a2) (ReplayFast.packedGroup 6 0x67e7a1819f01fa041450a419f94b603ec644408b818a022a04cc295033d024e2b2882510521f9c3c284110132024c0ed4303895a17bc29a841129f6159217ec4b308c10bb60a4913720d244ba174c4a9240d0b860cc8045032d0b3e0258047033507ce04f80a703e50b0e1f28a4482db03840b642bb808a021a145c037016e05e49008158850b071c8274283899a1b7a137c8510f724a4c31f426b871e354212ac6b305ee1be2126c3e50c79092e203932484931ae4157424780560084088424581fa040c5624241848203f40818acc84832c1407d8c8c846f089457d80fb1905089607e81031585083e259848108c9082e03484bd242d014e0298e371c4e0a0c71841ff80a2015472541fb83de03441dc41b5836a50720e8c1c11865072e0e0905083870bdc1dc41b3a5da40f49c38345077219fc2a193b083631a0c30c949482c30fec78741578d6e193a097c16106ce0a6c0ca412b97b20de462040f186de315206bc43d22161be204ec2d92435026e24293ba80f702f40d8405380a63e6c1458f5680a70a3c1438f5080770b343778302806302fc8b440258c0a082a008c09d0ca6004401281571bad0096008809d0ca6014c6ef809b1bd603c46f49247006201ec0128de3097210f40598ddd05ae0b4c16c83c31ba637546ed844704b642446f287990b321fc46e5914708290096008809d0ca6014c6ef809b1bd603c46f4924700f6128436e803b05ae02cc25f80d71bc2201c1e394548023027432980531bbe026c6f580f11bd2491c1128dcf0062028c06680cf1bae378c250812b1ba6004412e8dd11bb201048298203066a5314017877f07a20f041ed8ddd082637843f5953e8023027404d8deb0256374c33880f11bd203346eb80cf1bc61b740298ddf0942194c1128dcf00f600446e5812f2986201c40587eb0e72105c44a85312aaa376a008c12b1ba603c46f480cd1bae033c6f186dd00a6377c25080b5013a194c02a82251b9e00c40d181b32986201c40588030fd61ce420980dd082e225400883c71bba376c4268de10086009471741b3813a026c6f580cf1bc603346eb80b50ca6014c6ef80f11bd208946e785f11bce06cc15b84ea8367068c250805503661f9c4268011082506ce36e87ad07560bb2095c0531bbe03c46f480cf1bc612840668dd7016a0294051809d0ca6491c1128dcf21020ad40e1812a813b014c6ef80f11bd2491c1128dcf013a374c32c81b30146029405a80cd019e42046eb8de302560ad425081c3825e44f4a5341b380a6377c0788de9013a374c32c809b1bd6491c1128dcf00f606cc01d8dd701220b340ad8de30166378425084c5078e379c2098fd5112d00ee6e98053013637ac0788de9248e01ec12d81c3016612e401d8de2838703c46f4825b00a6377c32c809b1bd608946e782d305b237546ed90910f1e22520d9c0531bbe03c46f4809d1ba6196404d8deb248e00c403d81571bae1b7412d8de3097210f40598ddd05a60b646ea8ddb088e42446f287990b321fc46e5914726a5055e0298ddf013637ac92382251b9e01ec04882cd02b6378c0598de1122a128426283c71bce104c2f887eb100e134490581318086015a04ec09b1bd608946e782d7181a48cc94e8883298a375400f8dd100ae017c0298ddf00aa03c46f480b5019a033c6eb8de305660a0c12e84a1241d014e04d8deb00a604c404e8dd102ae374c107929c82af03c46f4809b1bd626a46eb8053019e378c36e809d1ba209741128dcf02ae202c39c88951bb61cec03d82b5290a4ccc6ea409d826203c46f4809b1bd626a46eb8053019e378c36e80a3044a373c4418dd304b6055c40587390139055e09880f11bd2026c6f589a91bae014c0678de30dba1cec1128dcf02ae1f7c87f88972aa2372a098c0f11bd2026c6f589a91bae014c0678de30dba1cec92380310ca619d46e982b504b604c43d887b5214e203412181f903f63744020802f02af0f341ea81571bb904c60988dd5013637ac4d48dd701e237a433a8dd304b6014c0678de30dba08946e7807b112a4ccc6ed419f8082431a098c09b1bd626a46eb80f11bd219d46e9825b0ca6014c0678de30dba08946e79091214e1ec404ec895013a376caa58dca80a7026c6f589a91bae130c0788de9248e08946e7807b01660ac416b82d305b2374c6ea8ddb04b607fc02986530486429c3d888950dba1a3a029c2251b9e026c6f582d91bb606941698dd500be26a46eb80f11bd20b5c6e9825b00a60ac439d84311bc61b7444a87b10f5a429c42690eb093e128c1938de11bce372c1ea8ffe813703c46f492470062026c32986570caa374c6ef92331baa10c46f18915094a1b5c0988dd10082080c01783c1079a0f546ee952b1bc104c60788de9013619546ef86571ba6194c09880a3041e093a098c0f11bd2026c32986551bbe10c46f186d7094a245432b8dd32466375415f9247044a373c03d842b086a37746f285f309aa42b440584bb0e7243846eb825d05060ba204dc0f11bd2026c0988de3087a067c6e981b31ba2096470a41b38262378c04d8ddf095e10f46ee83c308261fbc832819f1ba60b0c0e180cf248e01ec4d78dd70366375484887971bb2372c1938ddb05960ebc05984df2685070e06780f11bd201ec12292a704b609646ea8dd71ba206ce87282c7052a137c180419f8366)) (q (ReplayFast.packedGroup 6 0x325c65085c309fa251c9f2826b071e24441a585e9188e285c05681c10ac24034817881f1596211c8204661824632dc37382e31689173628a8c9706fe0e4433045158d5a1454645855b1aba40f4a258d3f188e2d146578cb30e1e186436186bd0e4e0e3c2e68c5b0f860dc44288acb075a18f2361c6ad0ab640f46238d5d0a2a322c8a68c7d024632dc0f186c51951107669f8725134e10748c245158a2a1ab63568acb0d86177e2de85de8d87048c65b81e3195231f46ae86c30e4a4a3435e8c470d8b0a0c440885f1aba512c69f8caf1966173c5a246c398fa35740f18ca9024632dc26685c10bea211c42487c50e7a0a0c35e8727256e0dfc1c78c4718b62d1469f8cb30d831c3ca3746ad82ea078c6548123196e251c2758ae9071e244439385e70b8217742f286bd28be32841de81c90bee285c422884910221cf4a8d8c8b0d5a31f46ae82828d5b16e42ef468f8d3a4bb2346c24f246218b432545cd86fe0e3ca378c5a83870bec357869f28f5048e0f18ca909d60bdc3598c27192e19d40918837038607242e693cd03c2285c34685f7108e207c1a592dd188e5034650468d928e170448d872a8b9b048c565942703c613ac09181c3106e07246138c970cea32a42fb8847103e0d2c6238a1712ba403464584fd27063282091c5cd03c613ac359812325ba32821a0c5e122dd048e6138c970cea078c2758ca90b861a342fa8bf1098e072412a91b702461c8c34b859906962d141a08cb31f2608fc623468d984e325c27e81e31952170c423881f0722311c8068a1687a31acc17b83d127111a2e34d8fc489cb139450b45a3a3c619ec97e82d720a513962728d3f192d13960f18ca909ca170439286bd0b4632bc3458c7d186e205439e8b450d120a0a2d1c1e3195213942e087250d9e170c65092110b4631b44888c5b06e22b2c2d892eb09d5168e1d38af106d6122c62d44e58d3613e40f18ca90ac61394657921118fa13342fa8845108e204440f9007201a0f84623927925da1adc58f44e58d36078c65485630b4631b42a18845102248ec9b3900706ea03cc07e8c7d07c22f2c56585bd1232020c8f284e527da066a2d1c4f903c632a42b192ed168a311c344900d103a207c9cf91c5108e31f41f085f5098e168a345c1e31952170c650867f8b5e177a2d1c1e31952158c40f88472082168c565467583c632a42b08a168cdf1bf429f465d9e8a1c4c7a045a3923213aa247c48f0aa9150e0eb85630bed14560f18ca90ac6285a0f1c5a30a2a15fc0f18543188e40f457845438afe1c643d18323069a2fd4659870d0d4232bc30c81e31596168c2e093730ba6176465084fd203e316c1c7941905c3318439341e385c227fc2db872103c6150a170c5a30ba632842ea8c970bae17640f185b70b82251c50b940501660b849f2838f06960ef462380d50c2a156c2bd865c85c3168c2ec82e10ba641440708645a0da4f8a0f1c66f0c8a325c0f48c6d26e632dc5a282e50b46181438c834d0e2a1a044a38bf50d4232cc65786190e1a174c2eb8ca103c613f41d087270d7a0b5c370834910fe0c24445466f8baa168a330cc470c670c4419642e18b6e07a417081990b4617044a385d50ba617642eb8721192e32843199405142e403c8f491c9077a18541c8855b0af6311c32ec661191519162d181c5027603a407586450cba4ba42db85a30c0a0f2486780df032d19762d181c502761c2c5fa90148c8b2bc42d181c5027e4ec49bb8ae88c7f480c1b14633a8be07a41de819900ee501a2efc7210bbe1ad435c8caf17960fd485f462f8b6e4082308d3b9055d16862db94f888fb475423e85a08c0716cc4c445df95960df439086b91795173e30c83fe8b4715fc39485a30c1a183c73489470e4a027625c809c8b4716dc2d145cd871e2ba22d1cae912222bc22ccc2550e26048a2c9c7c1101d152e1f2936724a218f22a1c71f128e15fc30a860f09de13742ec87191f86150ca03945f0779150e636834d07421c9c1b582d3200a316a28ac5d5192d13ae5e5836f06fa316c04b8aca89cf1a4c97644d5841219148cf415f8bbe057a261c3fd23750f5e18e83d6896b155406f88e0895708fc093832e893b094c16a836088371a1c20d43559ed60d547b944158c3209320c1c82f108a060c2fb4295852a1ca21d6c3e11e45097e20a83ad0ac6097c35089fa84bf158c12f856313de10661b989e884bf156c340903d13d627a44e6869b04be08fc4fe43ad882a1a04350869b182a2c8c60b8619093a1af4393837f08321b9c2f98bbf084a21643ec836d075a2f8c1c78bf2893b1864370841990fe21442128bbe84bf087c24e879d04bd105620c8414893b516c28c826e88f30c4444544598d7a1b6c93f872c8833158c20c444d9102217c1ff44198ab61a04350869b13f627344fe82e50c3227bc81e89eb0e1e27a410f84250616427c42c8515082f1efc19044158ab61b5459194e317e61a8434d903d182a305c5ea86190e1e08fc4f98bbf043e1094185884f10b21f043df832f028a0c82209c40f0aa9101e25084d287b700dc1f394bb00e10f660818c1487a308bc11886b321990f262a393b0870f0db45b643858346076a1c1c149225d0e062a394c086b7091c319901525510d4ea0385e712350d063358c0c86630ff4a6d429587760ee490c872682e305ac0b881c10b45) (q (ReplayFast.packedGroup 6 0x4fd41de93cd03c2246c3934c5b871e4f6c4884c4b8b4230cc2ec9104988f174c4884c338b6e46e2615c6b321a1305e42e83fe982321a442e4bf38736459a5eccbd91df52c462ea857516212fc60b293be97b33bf43898eec87eb3f6c1fa41398bba04e2318c6190e1a18c25e5c61b20652dc67588e4e86770cec60541398a0e1ca41ca928d02c64b3c09c8fa70ab12d168bd85a6965b243414149af8dfa09322c6c3e5238a0a36422887f135d060e10f868525cd05fe04191870336113c2c6417b8b8605fc8189039101e05ec146417f82fe060c9094b1fa0f20aaa2c3c45323a1064622983e509f6064434087150ab6430c40a880f10da20b486d94510b0d06461f28453032251448e84abb80522aea588c09d21312c167db8fb10b063caa37ac6f50dd12bc60b2836495d30c6c0884acb8ba6492c04e87d8956b16ac3074a45a4a24d9a47bc5d30c1d20f647b8e0b04ea20f250bd3bd033927fe1ae816e8277037c09d49fdaaa604ea4f8c3c307cd26be4ab9451050526a607e81cf047e39824d2c4a108210226044819493431adc8ba499f8d7e048a124c0830491262635b84da92f31a8c38b49738d7e1b7a4a3c1e522a52466026943c922f2ad41bd8bcc922b1c2c1af94c692070e3c9fa93e485a30b443be49018702302c39448f187fa5442473c41b286a1b82467c5bb0a5d1496854852509d518b631682030c95226e1d185e686a70d4ca038726912b4eac9db489191223c22449c89302fa05e47354893802205dc70e4493a32242542da84929123383c0c081771bf5223e1b68be2911b11cc01b83c301ba53dc1f4488780b6018470248858b3612f49bc4073893e11bc26890b700e5220e2bc88758b6614ba432c3c300aa12bc84943038a320c0a431c4fd1a890fae28c803907d520fe385883d8a1e143401746739dee3c046fc8eb31c9e3c1c88a8efc8ce3010402b80a3110620f410186730cd619c4a5c4673907e10dc339483f8082015c05188830406478c11846738082015c0518883107a080c33994b8907b110c22087149073110c38d4825899a1b9c37186810d7a1c54392855b0b82255a405c61f0d7e2fda04ec7290c1e027430647fd808e08c225fc4bf08c51e9606087a48ff71d548ce917c8ff3019c4734361871e0d823f9d53b06911fbe1bd837921551f662e987248faf09044e5810514311f5625291788fa739d400847d18e4e486439447cf832a06742d8939c8f6b3fcc23e479580be0acc3a8425f9826097c60c43f38d6e1a7c3ca92ff07e51ece1f2936f04991eb612388ce8f5712fc95d47a98a0a04423d3c4cd0dcd1e662b781148f2f018c15347958c921f3411586508f274bfc9b64237846e29540828a0e8f2313fc8ec478f902240c23c5c305054d0af616082bd1ed51df6384909c828303a40a0417182e216a23b5d3f520350276069809c8ed302fc99f46ad80521ab21fac63507e901e631a80788eaf129c97a4755894245220adc06902b51cee1408c4a8077035401d473185ee526a396c14529151cae29a94888d8f1acc9c446c589fe53520b9c1bd02e51b0e1ce94188d5b00747f646758726432a330c5e32331172e1178231040a496a2c4c0c52345150e062932283a3167c0e844eb809640ea272c111022a01348ea447d8352532a20ec5b50c290eb62e588390f010b5622484431231078e16a82528247048c636836b18b62bc40f184eb19520eb464b841d196e1acc96e91c31942322c50b84fd0b86150c4228847105e207c3308588883b0eb464b81e302462bc4636836b18b6145463e847d196613ac20e8ca9099a139464584f90bf232bc35b8a170e42075c2d885fb1942211c2e19411103e19860a9900d277e311a2fcc619186e1a0c928824c89cb078c654812315e231b41b58c5b0a2a31f426683ad192e11f465984eb083a45d42be86b70e2a32bc3408619168a0b94373887f110e2144425863d0bea0f842e191d519410eb60f1812315e231b41b58c5b0a2a31f423e8cb3083a32a461390fb289632dc3408caf099a2d1430c82e50dce21fc428939f0c7a0eb4645447d83c613ac4a3847d29ce32da23ec4e508f9177e2d894708b9b1acc8ba45159f9a025a20ec675192e309c50b81e3195232dc33a8c970ac6322c8a68c7d099a13fc0918c6d03ae156c38a841d0d0217045a285f905ca472c424447da08a322a091c6ad0a2a325c0918cb703c632a42ef8c7d099a19842e085c30e524a346508c47142e302c09385cd191616b42be847d1dfd17362ef8c7d0cc2170450b85cd10224a34623891118b60c4428a8c970e22078c65486ad09f2401c61b888b07c232bc27586170d6e1a843244661942e078c6548123196e133435685f5108e207c28a8c970d86198434092ed188e15f480684f9191519860f18ca9024632dc26686ad0bea212439e8847103e145464b82830d7a4adc3938c47071e403462d84fd06e232843308aca8d87078c6548123196e133435685f510921cf4423881f0f8a145464b8715207a1a046238283201a1af4380872706fe0cb2356c5150cea325a330c5b10e420e3c1c981e31952048c65b84cd128e0a0c37386610d7a0b6c5e587250d6e1784a03807703ca48e40ce859d299219fe84e82a68bbf19fc2ef45cd9222316c39487c30b99177e35685df15951ab6356837118b51ab60f18ca90a2a) (ReplayFast.packedGroup 6 0x107a895c6bf08a646fa893d1df23b6173a892d22d21d944861c99452a22b0c4493a511188a61012830c23f1a5d30465a984cd169510162028c11083531ae27d8c6a9f8713e42ae942e982f186ca368c169e9b302c09f81b7106d3b267e186149caf203c3e0832e9c0708fca344821904250ea372c23f024e3b220b8c91b202e380a08dc5f5278e1b92057c17108c650cc057811b0b490d161a2953b0e5138067008e5700211d4e40a84531e9908ce3a982330e4d19b630c910e8a9b142c2a690610e5105be0b781bf837e19b2739c7d31ce5075e2218526839b075c0e68aaea21f0f9492f824ca20f10ec30a5105943e28745158a27143628942fc8a22a20300840168069107e119287fd50d055143f62d5936a9af7190c8ef83e51af5156638485530866156274fc23f138d3a767538e9f1d393ebe87e86570cb23eba87ecf770caa3e0a87ac23f1bf942ce85991f90779415e05b9056a1df028c05681eea1d7302c874d4c10e51439e5a681271709438696c86e681a7034c27a444d889a0a0a86ec5b30afe517427f8d4d279610a425a50db81fa435e34186190f65432e3e6929f252942fe28090bf079e16a247bc5ab11ed1bf637e851e935f26bc90e5071899a0a0ca8f89570dce527c15c81a720e105fe81890c301e605fa863c06700c60ab2860c02108d12bbe632837b15dd341e1b68d0690c7455427994ed01650b467ac82d10e4d01fe03f8862a17f14048f3933ca17b1a7c19850b786ee4dc2856c37319092fe60e78bf8a1570dec5a3441986ea1062852ca73099a293a607c6ad181d42861569357055d1f5e1b987d6a13335a42668d92a1270ddc54350918c3e11e2842c37b156142061bc89fa8faf0ddc4da42418fae090452f507d827e47bca3b94ac811304fc8f79477014206dc0444fd38c3e499a71acc931bbb0dec58441679fa621ba011c02302cd0e661cc8ddc99530e3c654483da4e220f21fac5bd07e9080e1018e34a0b302fc82c503b817e40ea4ffc1bf13fd221e2d891b48d5b00ac35643f78c560fda1acc05d110d0b461ac82d082830cfc0a0506986ba50520d9c34b0365417624f952a90774fd4a4847d585721f52361c0ad0d851a360d6883a8b471a4c2d142c985921a32097c31b025d00c60d380309c6b007c71a50598942452a81dc1a729c13e961bb8fa5158940ce026840c9a8736140938a5c90c7218c6a15025991a0db4691502186de274a2f2c7270bca501a7eac38f05c135264478bbf06de313a447c379111d343e6a48c8697df025c5f7417f87c205fa5f7cbef1fa931a604b8bba8a0f141c687836d18d10c1e1508306a03704f4a3b850526953bee2298efa9fc73f8c550836f157140461bd8a90a01f0dec9bd500981c213927ffc37b16193fbe0e785fa9fdb12dca014f0b98860dec56d4e678ade438a0b3c02b003a505c9fc827302ce02ca71cc4df0d961bda708c4f11c7137f67338dfd1c223c2a2f3c39f0bcd3fa627d923e950b3fa45428379150d3fa61bd837d16313f4e04b873a97bf2f7c1b7836d176d2f7e5e7837918691426015850911c12eee7e98c5706de2f1a39dcbdf0e7640445dd4fe386fa0dc45dc441f883e17a2734c3931c3a1bda636c2f718d92fb673482a895672acc5f64fd9818a0aaa7eacbcd06de31727a2c37b1511245e48b8f4506fa2b32546c37b151930ae923868118553f4e1b6837917d53f46595837916813ede5a0837b15313ece05693d887ef0fdca884fb1808e012c0ce4fa7838a0d227cdc2e10e4e0b5c1a44f5787420bc2717c3f91c5d3d462ee918a9e8b0de448b4bed97920dbc1be8c59012e2b22559c37906da0dec5f6809715652fbe1bc836d122e025c5f74f43a1761854277908a9e832dcc5a347938d6e1e4a795c0ad01420c021c3c387168d3c9e5a38f0d86f62a7a058c0a3016213d2717c629081638ba06fd3b101bd3bb6776847e9e13387437c4d2586da349277bc24f253a4ed2776c7df0de139d6a5484949cd72d0c1bd8a9a9cd3165c1554e55a02a42a2650c3a31941141e1b5837318ad04361f8810c82bf141c0af417182e203842d44e3985f61be258ece3906da0de458e4e3996660dbc58c4e37964e2cf2719c3a307423872718c5010e1538be28193389c3b137c27880b29c2b0e840594397872e3852688cd11024538561cc80b28ffb0aa43fe82aa9c1f3c342944e058e3e1852701c71f0de537ee1f8802e9bd74a3426292b6959716ac565463f8c7e0d226f3c3131bce0d8a6f4c313277e0e6c6f3d3b1069137962628c228da31b4436780b29bc716ec6a640df81be38223c8c56d0f21378604185bd033105fe2de817e8f5b1eb4a194ddf871e244462d8fe1038220dc9ee427da45a09f26eec31303820d8a148c29126c1376e2e680969bb30e3c9fa809d0bb20e3c36180b303d618541de86c32209375e2dc8fda9bab1c7c1574dd38b6614048e394990ba645fa6e8d4d909c9373e7ac82aa9b9b06dc09f4dcb8ff21c9a6e3d2e1071e4fd465b819902ba517a578c1e503c23f843fc8af0996f0e3c151829f25c206241b24cb383ca07841d88d5128a602ca1d9c3b30fa132be77f8ef508da3bea654c909280d32862ec8728942f285c0cd4c978e524fcc3934c8b8bae17641c98e3e98fb0c4c1cd8511241a40a204ec09d0e490216042849486a753cc1a94c6d871e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc38b44d3894a134a174c0cf1ef63dfc17485f123090ba67bf871b1eee030c714918500b601540678f7b094602d4174905d0062200c2688473019a3dd47b786dd097f110c7c042e9a332033c7bd84a3019a3dbc15b82b31ee63dac8808807100a1fac3fa8743097e3de41e3846f29020ba422a853d1e361604766835d02e512fe0678f7b016a028c25f897f1e8e08148e08f5905020d748cb8074897f11ac23984bea203033c7bd80b5014a1344235846f22023de225fcf75079e12fa8cccf83232a016c02a80cf1ef60ae436d905d2309440623192a12201465e0bc8f1aa32b03347b7518d818638a28c4c4271ef946160658f2e8e3710d421b871aa2bb10ac7ba507380a23b324c7ce8301c23de248cc18120e64f0a070c17502f23c6c070931c827704ec766483f8e4a4574393429185c6087414843b9931e0ee21b3d18d0bba26aa13ac6a125fd055e0b2831306ce1ab41ee8275107e08ac48c815683eb06e40fa518395222ce407d89d89f470db45a34dcba3f6372a37ec641102e1bf2108cfa31eae08446f5928d21da08cc1a481c5040a20dc8d486c6882f216418584168aa315442ab850b223543e6306871f21f21bb438a50f98d4643e28b1c57f013939a61d78e68a277288c50d84cd145517fe01e88710bfd43f65098a150d062862739c55f0aba2842127c4fd049d1f4e3e98e72a17b007ca6644d38dae134a7d8c7cd2a2108b67d8822ca15f09d404b5055923a05944a34ab58aea2ad27f5c26b0d6e125c7d5d2791f27109c2d14497871e1adc393891105c2125c05182d3077a0aac1e98600962316dc5884f6586960a5279ec6ff084907ce9f881f29ba7174c28091c71ba643f470584e48b2f03142cb4ee780aa018425387509dcb06740cc80e1022d0b1e38f82ad055e0b1c9a14e1f8aee43aa516c375145937b660a938f190d1cc60278049214113ae91a84ea8937025c9d0447b8c360f941268e1f0d02085c12a946b0e621b1c26386bd04ce01ac24d8ded08f524363449185121a493a771c6850c32198a55ac5d115690e9605180a1074912b63b187e70a7a12b4a9193169c272aec7f542cf854a0b3a0dcc1b903761ca26f9ce131dca3b9c6f9932d1dc53cee7b28fab04ae3e4a709c1471c253ce62af85611711384e79e8e131e724cb479d50198dde537a7b6c9cd13a627444eb89dd1eda279274fce9f136d3f66a59935f054d3c565a9812717293a461658726981b078c60687269cb708fc0938e469c6f0c5c80c434787220d1a0ebc44b03ad381e7bb84ad1efd2fde2be903c935726ac392489391263c544498e071cb50eee9ba929d0e4d07ee0fd83ba89871a8497642c99fb22fb2127c5c317ed080e35782c92946080c12743f78d3e42f426183f7234e1c14a304347868e0eea6f2cde523122cba6f2c21d04422d1a593ce37164e08745e14c8ba4a2163a625c709062a0c5c7078529021a04423e9c0110fa60a3c74848f793620dec4e74347868e23da3cbc9d707ca27621a2c797139a087c4f4402980520c541a24389a7e22b820d9c313071206cc9bb498f85560abc102918292a315bc086810f0806535a47bd2092825220e521851e8f5346a415547978442263a301c0670f2d043608694928b4341343d4816089d30e3c28884e91222379439344eb805a13aa2bcc57905de312a016c02d227515e60f492490b4242bc47b92e119150fee27085b507f6180c2bc895111061854983905509292a8655c8269154143563ed90d4955b458c1bd8aad22c5011602290a08a3f0f9428f51938616419a85fcf9d22cd389e8ea8c9a938b284c1bd89c48b9f08840368e2681e32fa407842d18d0a173a108c21105a1420e2d690be82670c5c0994af1898a2bc26ecc26b1bb11eb625e87ac9b8f1c7c6e3505d817e420a5f7c3c520b9245e5f7891698974924625428b83420a2a6e8c5ad1ba2471a884d109217206528c7c37b06da2a2a607c5b1181d26be42889aea317087ca2d4f9d86f63e728c4c21f1799461617187a6935f0f944d750f387ca190a865d0f308213f8e1bc8b2291d30b641de431d863a23a2764d1410ff101ce05d807298bf0dac62f42bb86260e6c39392ab05c1011602282ba82d316b40b490be846f08dc4e0440b8b7607a492485791d910fe620583f921950d1e0db83468fdf1fbc7f1518387124dfa8bfd2092a760d1a14ac3910529441e21f9106a2f7025c5ef467589f6502a13dc67504f545e621d9220a2ef065414b83bc978b2ef41b78c4c81e303c45e2516f8d6e52d28b4c37b15a5459e50283711369458e5e1837d15851a5634a9428a2b7456c59f4ad986f62b62589c37b1625456e1bd8a96a01f456c562497da01e25f28afd15f06f60de44d9515f93d20df44da515b86fa0dec5e250ff838202ca15dd0ff0576028c13f5159a46650e28aac0a1288d053e3b8814ea0932aec824483f8f9a20fa333c66725f5454e836844909291536944854d0691452e2d7915a8fe71fcc394514785c63d523c5c06700c6027c054878a883f1b2434c841e9c2b0e8c70a4133874604cc1a45143a0da442c155514181424faa045c08b26a2185289ec0431fba52f2899c9e7099a275a896c6990ded0b3e167942090c752cc76a4821a6be0ef2183c7111041011e02383068cef1acc43144218d824b8c2e7441f8e4a10843938677038e) (ReplayFast.packedGroup 6 0x10f47bd416d88623dea0b5c2b1016504b63f3876308220054096415b8f6a1d520a0c5f30bda3cbc7bf84c11fc104661b691fe81db045408880e50a4d005e00b8f7b01c7111c062c4490e39005e83680168187464403acfdb2129005e00b8f75000204c2038c0bb2a4e01c200bce2908e600dc062801b003a010401f8f471d06038c7c0863b00ea3dbc7a9897f264e1d1400b947280eb11cc01b80751e5e030c07681191eee1f8421a83ed0a323df208cc473017601d47978745100e25ac268817502fa17ac0da8f1a81db11cc01b80751e5e103c1e1888d07d23ebc3ee92190fce3dfc3aa853d0a62244c76640e3889610dc7be932d1eed030e25284a31f0648647bf4075800201d47668143018503160008056816b11cc1ed4075800201d47c0844b018901d603a80e3016a111c7bd40e3800203167be81490187422c74140b5817e4ec429881bd0a9211041e48f771eea3dfc70387550be21fac40394c3112e13447b786d708da3e0c0ad8f7880eb000401a8e83029201d47be409f800201d68b084411eea3c6c7418177219e3dfc22384351ef6381c05f85f103ba01ce8368e28806b00048454009852e09e2000d18d00e63dfc0658f2f019e3dec2f884a3016a016c04f84d1100a200c40487430f0e002481d8071000200d40188f4722163dbc16e80748013030c74180cb1e5e0024050817502f21d3204fc0cf1ef611cc04f8f748187033c7bd80731efe032c79785f1094602d4019818103ba3dd404f91b100e1027e00480cf1ef60294235846f25763de2004c581013e030c78d80091c5205e48c2400980e600242c080c3267a3c6c04f8175018a3cbc0bb8e8301c60462061d18d0012027c0ba80ed014205ac0658f2f03020504741409fa30a030c71480cf1ef601cc7bf84a3001202d405085f1034e05b47b9809f1d9a07747ba82870b9221043c481db028e0ba2143c0731efe14f429b91891eed077623991b112d505b60398f7f019e3dec0b6903b075246520b6c0731efe069c0678f7b0be2128c1d6409f81d253a2039c09f01963cbc00480a1018638a4039817903023c6c7419521028300fc574407380e63dd40678f7b018638a423980cd1ede25ac3a5880d133a3e0c39180cf1ef6030c71480731eea25ac3a38787019a3dbc04f800902da032c79781410e0e02d40508f73076e0ea457681d913fa45fc766812715a1027e0398f75001205b40658f2f0282033c7bd80b502ea027c78d80cd01863dbc7149239006e11cc4b5903f0e8e1d2c3c3880d133a3e0c3918f73076e0ea415b896103ba22742f984a11efa038621a8f76813f05d40398f75001205b40658f2f02821c1c0678f7b016a028406680c31ede38a401b847312d6135c3a387490e961e1c39c880d133a3e0c3918f7307520adc0ee82eb099627f48398ffc80e70ba40618e29019a3dbc004816d01963cbc0a080cf1ef602d405085f3013e05d40bc80e11e363de426b9521093e01cc1a7835f0002001c7dd8f6a813f144c0618e29001205b40658f2f0282033c7bd91370f122034143809f079a0f3c7bb8f7908de4162143c0cf1ef6144c0658f2f001205b40a091370f061d0c2f980c31c5203347b780b51c7a01c4143846f079e3de20a0c1a503463dcc0a08ecc813f030c71480090e12027c01a80331e8e3a0c07194608a27032c797816d00121c1c050814713fa3b32070c18101c10a1e00480a3013e0a0414782871e8e3dac103804f27d209da26bc0090e0e1c240518281050e135a0b6c8b102da3dd429880cf1ef602d406680c301961d5c7b78e291e5e3ddc02d84730a8a153c7be8ecd0be601440d189190faa3a0c7c1803f11c21d143a3876710521e1c23e8565070a3c6c28981751f4123860678f7b12d645f40ba817905020a1c78d8f6b20d24cea458c0cb1e5e1d5c7bb85450a9e3df40a38ecc8eaf05b47ba80c31c5200dc0678f7b08e614c43aa87e90fea1d0c3ab416d819e3dec0b684a10225135e48a8f6a82db0ba40b6855b00121c2426b871b8856155226bc0090e120cfc074854f11c105b68c28f730392033402183b702da0ba62208f7c82db03347b783a9056e06940618e2900b614c400480cf1ef6028404f85f302da05240a38e831d9a153c8358f77253e01541e090ca82db016c45890568277127c7bc40e181c23a0a004c71b1efa0ba40678f7b016a028406180cb1c523cbc2f9813b1eea11cc0048175030205e47418f1b01c205b47bc8581093e43544a24009818638a40678f7b02763dd423980091eee1c6c7be80cb1e5e17cc0668f6f016a25ac3a5880d09ae1b7421b8f8082770024089c42b1eed00260618e290e363df417480cf1ef6044c7ba800908d611bca508f788013033c7bd84a101963cbc0618e290e363df417480a120b2201c40287eb0fea1d0c48f8e830eae002420885310a7204ea3abc0c31c52032c797891f1d0602d405080710eae05d40bc85810e9b05b478d411381963cbc0618e29019e3dec05a8473006e416440388050fd61f843a1948713e249040388ecd0a263a0c0ba81128e370ba40678f7b016a1c6c7bb80550942030c71480cd1ede11047ba84730e9a3dcc2258f810dba101c40387eb01ba1c8c7d7474d81963cbc0668f6f00b6033c7bd80b5056e06943a686dd08963e024c7c5310ea91d5e05a80a1123e01c43ab898e8e37)) (q (ReplayFast.packedGroup 6 0x426c3c083e708d611c4714803d232250040ba828104f244bc7b78013243e09b47b5402b806a3a0c0048f7d00623dd428c8f7f001a3de400b800100563e0c4cc914f1c5201942388f1101b63c6a015c0351d0600c47ba80391efe071c000802b096e47ec7b581c9001a3de415f803322a201940318f1b032a37fc714889f08e22272019c4491ede3dac15f800d1ef21a947ba8f810db20a1ca998655274d00c621e802b804a38a40048f7d1ef602fc7bf800d1ef200d4741802b1eee00cc7ba846d006201ca019c0091efa3dec0008f7f004a38a4031914f1f0602fc0158f77001a3de41e38033097d01ce236924080671b5c8f987eb100e1da2015c00100c6453c7c181c7001a3de426080b323f60b2c7b58f6f0db62fbc8ae400980123dfa012c0351d06060400a4009886a3ddc0068f79006a3a0c220857f001214c42a39481016a3b32004c447086a112c7ba800d1ef23dec23680bf1eee3e040048f1b038200942038807100a1fac3fa80dd128a3ebc2c0944c804b491c00086dd0dae3dbc7f28f828013491c0068f791ef611b405f80351d0600e41e384a700aa018400b800101b605dc00a8e2900561e9426980251ede3e0c7a382cd229e4a2c7b987dd1c461cbc7b581f9001100ae0bb81a101b600e440388090eba1e1c084837320c500960068f7908da000420387a509a61b547b78f83059a0a84180400d801a38a40128f2f006a3a0c0c080730029003601980251e5e005c0398f7b017e003425e8f7f0126069c2f881db02ea4642006c0731ef60094797802b1eea003401a8e830136027c29885450a8e3ddc76684a1229202d67f993c2813f026c012800d006a464404f85fd032e167ca1b409fa322026c012803503a2065c2d884648137009479780731ef602fc01a8e83002e3dfc0d385f12226024e00680e10f02005c0158f750f0a1fac7bf80251e5e003401a8755034612b403dc09f1d9901ce223800c804b01cc0158f75001a00d474180250a6201ec7bb84471ef6005405d84730eaa12840ba817d0fd63c6c40390df036901ee21a800c804b00d40068e83004a3c6c0be8071888e0052012c02b1eea003401a8e83002e01c476680d9004a3dfc03d80931eee381c03a4093885a003203dc00d00e23b340128f7f006a3a0c06c802b1eea005c7bd80e1094201d698b853d0eda1fc48a4407181ce244a015c441001b01ec8ae809302ea01ec1ea84bb001a3c6c0158f7f035a00d474180db00e238a47be8017225e1d643ba81590b0211842408f7b05da01d2049c0711c5200f40158f7f001a3c6c7be80351d06005c0008087090212147bd8f750bda14642b580351d06036c00b88270eb644bc0bb807480f701c4714803d00563dfc7be80351d0600047bb853500f6021c2358481090a3dec7ba875529ee490203dc02b1efe3df47bb85351c0e00d4741800d1e36036c0388e29002e05d40ee8f750136121421e8f7b0bda1a3422185811f021eac7d7867d14c901d688f8f2e805700ac0388e2900671224891402b80560084a19402ba9423dd444284bd006a3a0c0068f1b01b601c47148f7d002e00040438175225e1d643ba802b1e5e064c23286ad07ba16040ac81a903563b347b9913f223500ae01a8e831efa003478d80db002e44bc3ae81a105da3dec03d81c505b900360068f7f006605d449c802b01dd00ce05a8f7b1efa01c4714800d1efe12f42cf92bd1eea00d4741801700663b3406c912f0eb21f9ca4388991eed00ce0068f7f0b3e12f4034800101ce05cc8b28313072e0d0a018c7e1100e4162006c0b51ef601c47148f7d089e00d474180170bda01d406281891e5e069c04980bf03b61e143b388290e5a3b340de800d1eea12140198462801b02fc2f68017034e076c3c288290eba1e04034844f006a3a0c000838300160034019816b0061031603a80711c5202d47bd8f7d0bda170401a8e83232212142438f751e1e14643068afc80eb01c471481752322121c03a40b580e238a400084b3090202d40ba947c816b00040388e29090212cca3e80711c5202d47bf848109663df40c48f2f08c6024e2f780351d06005c1e083cf07aa3dd47bb85190a6a024a05ac59f041d01ee3c2807a80e3031401a8e83030a0052019c5ed1ef2005c25d8f770a6a15a200ac03310720052019c441002b3dec7ba896b0e8a1d743f58017006a3a0c01982d91efa005428b80b5021203844b587450fc21fac3a0847300b6015403883c30eaa03741f4872f0e1a0864341830f213d02d601a8e8301b2036c7668f1b0a924ec44c78f76802b25ac3a2875d017600cc05a801502150b664b587450eba02ec28c912f002a02d2038c4a108e601c204dc441090a00048d18035261e000424291a305b216c404d42d9800212149178049079e4bac206407b8002422425980351d061de488e807b1ede4394165835480f700d474180db03421de40ac85810002422416c8f83002e02f40ed82eb1efa01ec2168f7680f7068402e8055095e01ea175c5eb1f9e3dd401a8e8301b612cc00b82dd225e17bc3ac8f7f0fce17a47fc85311eee12bc8a442d9802e0b3416c8f6f04f23dca16ec0351d9a3a0c06d8017087a3dd489787590ec6534c143c4311eed09e605e90f683bb1cac9fe912e834714c429e93b11d9904ee235848502761342096c1a3070a14e4096878082f3) (ReplayFast.packedGroup 6 0x1ec5098bf51a7e1a6c36486cf1432024c78b83f50fad024e0918a110e2a156c5068a0b1412133461b836b032220445028a0f0fae2114a18848a80f71a6c38a8bf51a7e1c5c03d8a070fae3c5c63e834c80f74bb403a86b713d2457c1b78097140901d63148f930c9101ce33c8a130e4a17041d38a0b114e34fc5fa8a0d142239cc3eb8f1708321454a738a09143230dc038d03512ad01be140872706de28141c7805480c7442c8e640558832281a024c5630b19011e2be952c801b4f9c006403d89f605fa01dca2501f6040c56d88cf19bd00e664280359f7a00c60188017971233246098cdd006a005c6ca93990076364c3428c85043e00f417b86b300721a8ca788f4a807b2e2466e8c85002e365401d8d930c3200d46cc842506da213c68d885b071e498c168403b990a332460986b71b2e295c01d944b1afd00ee00b8d950c3e3374185870f2732049c19787c311160dec27e8afd25ba362200bc03b1b323374642830b1992304c5c4869b21f635fc388801724224b546c98d890d12087c27e8bcb1b2d005e6cb803b1b32295c66e869b21f635fc0938711171232141858cc918263fec01e871f0d6e364c344821f0c3646f4427885906da1cdc3df8d1b09fa4c446c480f3002e059444382cf1d8d00f601d8d991ace3fec52b8cdd0d3643ec6bf81270e2a2e2496e8d8908a62404a078efd0d123eac6c9403b9992304c4c294e6807344341de8c8506da0e3c68d4035a15a351a019c2f70d660e446f5928d1eae20dc0dd82110f5100c60d9931a8057387427991cc804b1afc17288e6802f238ca6094490b490056a728c0c802727ec509821b13c10036180940722d9002e6c08a630ac636b2004c5e50e4900166628d590836356a000c001085600247be80051ef600040068f79006a3a0c00b8f7500720f14236851907ce1fdc3f18581105615ac2b385eb0a620502004c43500010016218800181c600040048f2f02ea005488f8e28800300140048f2f1fbe00047bd800b1eee00347bc85eb002638a405d846f1fad004e8c880c30922124a000c00500123cbc009860b0c0e18247bf800100123cbc0db800d1ef200d47418017027e238c81b91811e36160c11b400180123cbc0098607000200140db928d03d9004e0048f2f000a06dc00081ee801714c40048f2f12b600167bb80091e5e000476680050a7a14e47bf8f7d222e05d483680711c5100160028ecd001a3de47bb9481006a3a0c06c800d1ef20f1c253801700021fa43f687f51fe2115c98b847d29ea3dfc78d8f7300ca453c3558924800b00d47418ecd01b200347bc8f77094e00247978017000211ac0028f7b00163dd403a8f7f096e181c4bc84f480173b340bc800588d600d474180d9001a3de47bb83c700aa00247978061002e0004237846d1c523dd40248589245e150c0ba8f1b0352002c0608f6f08820a5c1508f7d1ed63d1c29c800503fa44d2005c1a9006a3a0c06c8f7700123cbc0068f7900161d943b387771dce056415885831efe06ec8d484c51f060ae415f8f6f052e3daa005c1a9006a3a0c7bb8017272a14e417440098012002c7bd85f1017e00347bc84a9006a3a0c0098f77004a3dd401c83c508da134440384350fc251e47be40258226004e00580251c5200247bd85f1017e069c0068f79002e00041e380131eea11047be8535134a1fb43f58787100e011c89b4013801a3de41e3800900163dec2f880bf095211b4268880700261fac4d24013801200d429a81a30a7a01ec7be400b801a3de421e8f75078a002401a8e83002e10c42238f7706063df2004c00d1ef200242538f77093e05b2004c0131f0600ac7b980091efa3dfc0068f79006a3a0c000803b001600c415b82bd1ede1fe404c81c11e8e3c6c06d81770066112421e8f811eea18ec1e2838307d61f943b04033806a3a0c7bf80131f0600040158f730076002c01882bd0ff2070478d817701b6071476681a500123df400b8f7b0be60bb409681131ee9002e0048f7d001a3de401a8e8300a2002c02a8ecd1eee00f47bd842b1eea14642368032807b0154143403b9efe13140048f7d039200d47418017017e02dc05e8f7b1c523dbc031803d01221bbc224887103823e04710843d0bfe3d1c3288f75245618ec0b0851914b100c67bf80131f0613140158f73034a00247be800d1ef2018401a8e83002e00043a8874f109a1f843a18781007638a4031803d006205d40bb80871e3611ac0e080b3059a3dbc1d481df0be63dec218843d1eee49047ba4031834a00347bc80610e9e1d0c4268781007638a43a887e1002e09e489b8f6f1ef6112421e8f8100623dd201dc1a5006a3a0c00b8181004a01bc13c81d905023dbc1d3803a8027004c7ba80731c5210f4012407380263dd40158f73058a00247be842b1eee01540bc81a5001a3de40308017000202fc2f98fa922622034023c1750276468a009c0091efa00347bc80351d0614640098051001601547668f77006611b40b64033801a3de41e280351d0600e400b83e70fba1f8c3ed875f08aa042c2c0817502ee480c78d401380123df40158f73002602fc05b80bd1ef638a47b784491f0200c43ee87e72a660a1a018c00d1ef20f1401a8e830a3200e41f583e70c7611ac0238f46802700347bc8061034a0b141e280351d06146401c80170ea21d3c8d5875d0fc2))) (q (q (ReplayFast.packedGroup 6 0xe6c18993d71f824efa0c2d2dd0dea0594443829d06c905e61ff92e30d8105ae62a816b197e05e45b380171a6a4f44a258039146e349c0d0871109f2049c6038d3701e2207435b8541081e168a00bc16b18aa005c5b3417996ce31540bc8d3502d6005e51b8d39002e34ec65f821f237a061442c80390f7e4cc20bcd3d102f106160b59045030905fe344821f0c8649741904179807228dca25855f1a4d005e00b8b6702d631546138179208a349c69c8d35146e00e40bf821f020613e44418d16802f2d9c69b8c272386349c01c84f902d632fc62a81831a6a005c51b416b82d64d8c686803323c1069635192ec82d731540d28d35098605aa0d2cc5526c634341a58bf716ce53ac9398039146e087c8438c8b1a4d068e74c87131d510686a258017997e08fc387830d1a4e049c19787c3180e4f4400b4185a386061469d8cbf1a6e1c3c30c8a3716ce08fc2be8c55061a087c0d08ae7213e047409385bb09ee349c38d852683430c34212832f0f82213a0c2cd371a761a0c9e88d3482ff31540b58f3705ee2fa20bdc55b0a9505e6813816d8d5e3e4c9d640638d3a138c031416b86e634320acc5010b5a16a4241908282ab474c2bd90088283492c2e985ab22c5044e70e912c813f5114a1d409386f201ba03dc06f06f205ac4f640738e320ec4394406f80de0154509406f80de01ca02ad44100f6484403d90d3136a01541be92d513d1015603d90d3136a01545028a0f02aa05bc94289cf142a024c039834b1406303411f8f1f0e263c8202ac07300f6434c02a826b092e457a049c07b02f6027a039c07b013e015403993d1208a284c87e814080e7281c03d809f00aa024c509814100e643f2049c07b21a6024a03dc07b142601bc50381131432050487e904500e5044e03d8a1300de044c0ac816c80f701ec50c80e327a205b203dd3d102f21a8438a855b0e2e1b545048a0b00f628543d189cf14221a1c266944b141a1c3427c81851f2205fc0588a03069a3f541468123212228120c2c717041a303419c833d1f3505e603d82350d4228540bc817f8e2a4bb478b817da6d20e6c18980eb06920f244cd40eba7020e6c189854d263203ac3f9417b8d0e273a0bcca03047e273a0b6c1231422229c02a8a0902da284c3489365142a1af430f8179141e093ca258a0c82f3229c9b286af25ba1f5c50381c302ef1b2c48d85e328c905b609180551412282c0c8806f141e281c78b85df0fad05ae04b915e82b3281c78b8ddb0fad044e0378112828301bc0898a1102b21bec2be80930ab628445058f170b1a0fd45044113940e1064503857f0e3205041a6406f8c6a273c0b68a150d0a05ac0898a0900de1af40bb834b14060b4442e885f10a222049b089e90d721b8416d8c17024505de03786bd139e05b450a86850c32229c9f2871924e628142be8a0d14161c3427c911514060e440b9c34700524a72037c635139e05b450a868502262824393838f00de27a47e6916682db273c31a88a70d3653ac0b68a0902261a2450c904f0d920e54734416d9a7e28348228a0b0d361c542ad8bf51422027c0b689e91f9a4b544da817b141d05b64e7868900de1af4144812282d7027c0898a088283048c3eb81410c36229c2db8b111f9a2834504816b0d7a15fc8b18acb0b8241ec507416b99421c9439387d90bae0e841cd8e3e82b317ac0a0c14102b23c5a0a0c1230c360e6c0d987270e52281c35e85c10fae0e6c1898123012e2fc41b18fcd141e054c2c58a08822705ac1c789cf142606cc3938a030d7a044c0098141208a449c50a4141822627a41c787270d7a06cc5018a0b07ca04ec50a8bf50d92048c508890d1431044e0a08113141505ae4e78a1302d6004c0ac8a030226282c45391c30afa411450c8a150c3205b450885b31ba625bc8b18123141e28342e086bf20f505b60898a0b208a285430c91c31432267c2264113914e044c50a94e717ea34fc50c8a11141a39cc2c6416b942605ac50583e50226190c50a885717ea34fc40b8a11186e28320b5ca05139e284c0ac9045140628548ef884f0f82216c2104159914e3d920a0c1b3071e280c39389cf0d7a494c0a083e1238615f48228a1923aa285430c844d142216cc2bc8dd882830e3c39386bd0276411450a413b85a2476c1df41138c3211ac1f2824d109e216c0898a05071e1c9c35e812d14060b444e7412da00a2ffc0914113914e3d941a7861914061c3c188873709f213ec5068a0f0272459a085c973286a106a084cdcd18160ef206ed36907362fcc18991571f36175c3938c612762028c16980dc81cf0cdc09e40e381ce1a7c27686af0afe038a077c3130c7d039e357869d0e2a17f439040e3a1f21bc2070c38d077903761cb836881b753445988b1b04422d52009c345002503668eb858e818b406c6fb40c381fa03ec61d40bfa8023b9205bc5dd0e5102d6139838b06c9027e50c805580aa3cda049c7d7140d015635888a701261bb402a8a0329ca1c9c50a89cf181a08fc00083af0699026e11f8000812701547e286b1114e434417b809307ee284a02ac09b25da281c02a906f1f9a1f5a02ac05501364bb445390190d621bc436584f302cd026e37692b70e4e0e6c78b4055914e3284a97901709e60152049ca03142a18d479b82f304a6273c1a2822f0d0a08fc3518f4a80e70e9c0398a07208a) (ReplayFast.packedGroup 6 0x25cc4f1424580de0de44e6837b13620dcc4ea857f0af108de1c7872680ab01bc02a837b06f226c44c489cc845315fc97442138d4223f4886833080ab015486988f680ab23dc9e889d92896276c02a89d70daa277c89992e90ab608a42fa8845105e27947f482128453277c2e1821393ba4bbc4e68097204101564ef92e900aa512c4ed417d8d3a1c520bbc17713b615c40da868308d6186435f821313be44cc0d891bf07c2114c0be42138b6651743c8917907c217442c389dc82ef15f44f2821302ee277a109c1b508d644cc30c86bf0362093c1f0817da3aa27720bbc1b5114a05042bd85b313ba027427e85c1101627920acc15923a901560da86af0d3a01540bb821306e623bc868836d16ba05f43168ef6842714c459a8377150e31f47b4417782ee06d20f2c8170e0505de34e871700aa0d320b6c34d12f101560b693d10d1e1abc02a8b57168639ac5c692dd042505b6347816c80ab070c031868f03ca23ac5988055166e05dc0918b3d0443114c04f41e583861a3c34e86af0a620794476836d285605dc6ef8b4883cb079432981c3042649140bbc17726c9084e031869d0d5e489c109924726c9084e357868f0d3a53c40e180630a6250ac48086cd1bbe491c109891b280e51940dd85c1106e40747b641e58386018c9e8868f169a23d45ba9365171e1af40bb861f1dde2e1a0dacb471e1a3d047d18b6d071e1c9c482826b122208840da809709d21c1c18c831b046e467c11491751b8e32dc0f281e10fa21fe4153422984423e8c5b68905036a025c2748707063608dc5d78709176a24441148b8317224b5c0c894330dd22e8a11bc9a10d6e481493b864e846b114c86c4229870e06d428a422184523d041c38f27044216ec0da838f12221c9c0c281f918b605740cb42298442378c7934221968e2dcc5c890ab153e0e1c5a381b517560e3c4888515030a17045c189e71746040c2b1897b08a62ed2108d3551fb103a6221915280c71a8403140e781d2039a107c685084107f6343844c83f307a457841ed988e376206bc44301ad077e19a915883bb15fc38c41b59e8207742bd8b91036a2d1a0eecf2703b71c540ecc4490c5d06d60ec8b9d0aea40f40da8b5a83b33c345da84f906f20e1c59781b31f9a26245ad8b83175e0c2c38883e50c3649ac2af89e6836b3c9c322832321ba2e4407981e928ba2ad43408ba309f62fd4a2588fd17662ebc3368b82835b158c12683e52349057e0af88e50bb6059405a8c22835313ec93293de8047007425c82f7106e008c2468dce82f30db40b541578c3e490a015c1d9005600f465582f70d66069479b8c270d4631040378f4d18ee324412a812709e2055c6539027208a01d4091855b00723294522847a82af310459f81d9005600f465582f70d66194c11f94f11dae3b2c342825d194a3afc1158056807b00f4091412d8f8605e201ec02b12763d940ec803d194a1adc0d48b3f025a49e47c98714825b329c0d4803d194a055c0ec812d04ea31dc01c8c41080a08fc343825108a6326c977806f022a091474641a9807a1a84652412d82ae00e4015803d194a31040ec92d519362cfc27d81a90d021a4c0968ca710ba187c35f870f222a21a4445816b28120c2413383608353055c01c81d900564b5464d84fb007a329459f86b718821b540d492790c92329c30b86bf0e1e1a1c38a91151fd605aa0d4c03d07fa32920abc03d03b504b601e8ca518821a4c0ab403d988204b401e81a918ee06d48228ca7167e1afc202813b08a6071464d41a99bae076201ec1b5192206a463b8c91007213e4388802b03b24b5464d806f1ce6049c01e881d0a7e17047e68ac512220dc40b5403d80720764408803d24f62b120d4c0390c3639cc2a5415783522cfa096c02b00de310436a81d921f649cc69f8577167e1a0465386bf0836101411f813b10ba113c1f0885110d2477ca04821704ce04b40ab8c77229a446401c811505de0ebc9af824518c23a3a0abc41508a60772096c1d9230e3c8c63b8415007100ae096802b0d16329a096c12303da05ec6558c67167e055c65286890259055e633817b195600ac65386790d7a055c43f8377158a06b463e934082af24ec0ec86b70056329ca5a822924f238bc34987150ab60f840f68c6710224e6c85b93410b62055a01ec811105e00f20bdc1d90056329c49d94e68057076449d865302f61a040ef8b3f0d0e1a14655802b1949018e031833083bf39640bd41dba7a232920bdcc6703b2076c655817b1f9a1a8c8e1806f1f4a07c40fe417b98ee076c65581230c3e07e461391c303be408c648817b007107e60ed8cab03b2194c49d81f902671a74015d36525fe1b2c1dd8f5707e604cc01541f98246187c63b81db195632940fc8039049a0f9442b8817184e408c648855b200d07f601c8115048a39ba0fcc1db1956319c0ec85cd216d07b60ec8fcd20bd0776713803883b71b5432981db03ba077e65286a11f89076e30c86d50ca6076c38c834d03bb0aec9a041db98ce07642ad85770afa324401c854b18ee3f3485b41d9a01e025c07841c587c206f62be91d4825b31dc09683a70d7a1c9c1cd9340836f13fc4a8412d825a186c2be8b3f05ca1b8443f885110d218f435383e108a6389a096c3a700720f940969340836b1a2459f41ad967e512c17286a9194906a620d8ca68343)) (q (ReplayFast.packedGroup 6 0x10dc16a862f027606b401d8619043e109401e885710a204ac40b887f06da042c1418ccb143632e4a168887199d00ee221906d0076337c52c9099047e3a247c7814502923b4c3d78f308077098411f8a2519a633dc01d8563099a068a130c2370206293453884cd1f0a14647c742379d12004474387fb1d0906b608b80e5096904ee140813b1b3e29f46808dc3047e158c7c38f8f1c561fec7c5413b843e1864130813b06fe08dc10f870f061608fc0d6832b2692516c3e14261843e339411f935a8277087c30c813b046f28ac66b810323be49740f7413b835a4d24931813a835b08fc185821f02061e7a085c619084a0db442b88170d7a1afc514810b0206158c28e87011abd042e11b8cba80171a843409023001240f40058cf11b6e08fc10f935a8017002481e810b25ba06b401e8a631b523f348ba84db1ade002c6c08dad04bf0a34081878e835b33ac50f821f1f9a45d426d812b199a012466c410b801240f435c810b19d6333467f8cef043e10942bc86bf165a04aa085c6b9001200f46da8d6f0af2187c35f81fd1b5900f611f8619043e109442c87a104c100368369129055d002601e8c27007a1c54340806f207a079c01592e9063200242b1831b1876321c30c829104be3f3409c8c711906133419a4009a07a00f438a92e90632079c00681390011003638a86530e3240f47e68515045e08cc0919247001a41b40748e25089e2f342028bb6801b0ebc00680a305c1002601e87150ca640f418792e903ce00ac340806f035a0ccc4958c3918e231e463a823f09f618641488bbd02163e3c17e86bd0db6002417a8f7085fb08fc387892b21e2445418484e91899042e11f8681098e10bc21d85091f163e1c17e83c31f1a129ca4087e90fea042c22b433380de1c54340903d03ce00ac97481ad066632742c68c82866740f40f3802b0e2a1a041468811099a194c18792e90666321c30c8335a256048a199c02b099a01bc81e8049247a310c4a080f3047e09e47c78f330162466c03941ad98fe32346518cb10c3206b2191c2af0082172a18dc06f0ac6323418ccf2309fe49a4214826c861f40f4606403d807a1c52186cf951dae05140a38e8d21763af201ec6a119261a043518c99207a30f41488bc11f9a31cc4cf86a31932186481e8c3d03fa076401e430789f2443a181d35924090c061bd8a9285e70de458d42ef86f62b52176cfcd16390bae1f294570a3d0ba61bd8b0a85cb0dec59c42dda0da01041e842d9a28a048a168c21b18390b3e9df839b200a4da40e08ec90e4d0b2e72e83f6858b331c04f8585060d0afe76a842b0cb23be215ec9ad261a0af4270857f083a077415f80a303d60d3419982e0857f13842da85730bae15fc20e82bf028203a48608056857f41b406581311cea11fa15ec1410f4626b42eb82bd0e164ad407442bd935a1e8c98380e885631a1470142a1859a3a4214ec845108e20443b891dd21ce052a144c1b921450a1e875946884f3072474581431daa238c8b9426d89fe12d2129c1b92955093e6f98f3f1dd2050c749424d998634f487a8aea83a7370458790f519ed07360e689b313de074c4fc41cd839a2fe455341c7902247148038b08825705e40e3812b007209348218cf8849b33441f2864310b21efc30c81ef0206288a0f7c3210e02443a0bcc51502f1071e09585770072288c674810306da48ec0b5881507ea21548798cd0825704ac015857d16a6411410f8cf90d0a2b6467d924d109e219c1b6816b1bb63f348ba8cfd19a2056435f815719e507161c78fd525c21c9c05181f903dd024e2b08d6080c7018c0b5857f00c605ac0378f17217e0de42bc89ec80c742fc51e809300c628ea049c0931a7e28ca049c8af012628e43488a3f049a1adc4d08fcd24f228c451783e10511024e2f5826d038e3f0c8228a3080c7024c51a81c5146613f42e180631472094c5178191101628c48e18a3e80c7024c51a81c51466170c27e861f115e018c51f880b145e1a841fe83311f9a10248d38fb080c728cc457936500c61af41278a2e838b024c51a944b038909b65178fcd00f507160e38a3904a628bc0c8845314623c8c1f08c2723a21afc51f40938ca616c40498a331ea217749c88c27135506c69c88462812716c404992eb0499024e2d88a39012627b47e69305145e28fc26686bf0bf206c40e28a3084a73f3413c41c784a6071c9e88a3884a701bc129816b038e09b451c4253850e28fc5188253038e28e42f580550d0e28ec9088a2f05120f8493c86b700f50a2651e806f06f626e42f5942500f6114c9778a34850f094c0e38a39147a018c51782871476187c071816b0d5e22bc037837b13724d9435e824f25ba28d2143c8af0d21094e6ae8a32838f071c1298a3e838f015434088af0d0a28ec6168c2b252e413c36489ed038e39a45164279812627b213ad4f311363d5c059426d86f23e744c489ec84a71a2402a424d8bd601ea012c687004903b6076852e848b0dec4de415982ca05620bbd18301fa040c543405593ca01bc1b989d506da274c1bd89b106f2273412289df03662744185805513c20fd44eb861b02ee27643cb824d0d0243ec4ed84f90e221574935417780aa27842e6904502ee278a126c06f06f626c402a89e106da274c12289df07ea275c4d7917110fe215c40b8c3713b6309c69f81b52266) (q (ReplayFast.packedGroup 6 0x4e7c59c413980aa158c18c8b38825b0a44036410b801201b497892e900da042c69f8b4282172d040da812320263f3458c406d984e34fc5438371041e2cca004d043001100ee1bc8aa88013002481e812d25d200ec036821703c608fc09c8e3480db04b40d6403b825a00240bf8147207a002401d811525d241b4096803f21720444282902300da042a0a3c12d20da40f49748009007642f41378933022a00fc85c850300db0abc38f803d83ae1c5201dd03d0e320024096906d00764ba40ad826d007a0ec41da814704c630f45608c73192608fc342806d01fa3204137903d04220abc186871f088614ba036cac1002201b45e082111d1a110c2248437046d098e81e8719001204b4836803b25d209b40ad803d0762051c6ee821f06f62b54130c23f0271051e5858c9519da35c46d980fb043e00447228e7700da0c9c60f82111ce100f681e8719001204b4836803b25d2056c136803d161632546d980fb043e0b4201ed03d0e320024096906d00764ba40ad826d007a30f45608c73192609bc11f86c7042232641308c8101fa436c0a38e6084c304b4004803d158241b481e8c3d047e4ba413782111bfa1b1c64c8c930d0a471c130826305b60a9c4ff83bc84c340f461e879b10b6106c09141398d0a4d6a01ed03d0e320024096906d00764ba40ad826d0272098407d823f16124d743428aab007a1b1c586413985a204e410f821119d608fc7308e8b028f051c723415b80de26fc5328a4914c6056c34286c70d46173c4fa426d867643a201dd2e9007608bc35c80411f2e450a01dc12d0e3240f4136826f05fa0ed479b837900750bf600482fd0613045401f85a085fb04b4136903d04de04e4875800902c20bf4811810a85fb29940cf82d084df30f464a8bc109b2324a136d03d025a1c648368c0d00121b1c35c815b055e0ed485c88fd02c209b41bd8c3d192a32044d4802a84db2b045838ad515f22c346378b088077307c01d8bc082b72994531868502b5042609e8109003a542a0adc06f143e2994531803d14cd04b681e90fb025a056c21b826c84cb01bc10f8a4c82b743ec22190e2825b04b4a2590fb001240f408a830902b6238c8368443089210dc13294b105dd099687d84370892110c836903d02b6238c184826f00120454096868128960992177c01105fa0c3c18d415b861209bc0048115025a43ec340944b207a41b42218449086e00441778265045e0c3c5588e791cfe39ec73e8e511c8a4cb40ad426580220a0410882370656099411f8acf06da2ada184c00921f640f421b855103761754a0e426f80120c22132cb01162a2b74564821f04de0c2c3ce813b04ca2bdc16d86b906463f6a195ce191c021fec449431b845e2ac44e38e7f1cf639e49968e7c861f08bc70c88911c123804449932d00250c26613820e85df238c17742fd802208bc17e8e711cfe39f44488e791cf64cb474f42fd9562534411f8e5285df123c2ab420d9f7e083424e412da1f61a04a258c27001240f407982ef21c6067c0618241253600f4096820f871e02dc36182e0825b01bca25929b207a030c87d8681025a03f4572412d957e2ae418886190e1e083c427863d0a2e222444588610259083e3e0885b041d0bbe22190fa818754240618ad302062ada174c06f05ab0db403142d19cbe39fc0a38e4484c330f407d8ad483c70bbc61e41ad992a0024174417f85d23252004d023001104ee10f83e506421eec3de88550df9002609d8d3f001101ae15386ba806b3cac0704009801204ec0f181ad0e2a1a0481e944b063207bc01a806b03ce3702035d44b207a1c5418c81ad03c61a040f780351b3635dc53c85630256097c6dd4035a07a1c5418c8681043e00d45138ce119aa040c1f282eb0e0205fa01ac21f207a1c5418c806b006a4c443dd8855237a368201aca5b1ad61c5434081d9006a0db468f8da1237a215c428884b10fe0a34412838f0506052422c406b843e1c54340826101e6040c52783e506da190c031885710020a4453990a510ee4a1c035888714d6114c53f4291a07a079a130c30b043e05fc98883e50f7621546bc41ef9a062a046e48da3043e040c20b8d7a83c730147e68ab2835b34fca258cad035a0fd462c836f1f9a2f220d6cd3f207a1c5418c8c89289632b465a806f18f606b42b181d9005506b61f28715088611243178fad099a00aa09dc0090276410c64a413b801204ec38a86810d421a6c6d98db914ca3f342bc8d711b5e01241b68d831a5645d4135838f1222371c0d1c1f90e4d04ee00487150d360de460f4139843e0b42005c1e3104100268118009207a002c38a86810d42042c18c837902722f7460c8c31140208fc08186191bca4c440d187b68273002481187150d42002c81e810b06320de4340813902761a841bc81ad0c3e30ba0d6d03d06321a841bc8c1517b60db45f5823f06161c3c34081a3108607bc195832f06fe04740d684f724c643c20f7c70f0ca61f0c44584fb025630920d6d03d06321a8460a85550aa610bc2e0862f185214542b189571811068e185870f0f82216c933832f0cc613dc08e84128277186410f8425007a21645ea87bf02060db40f78bcf07ea2f4a09cc9eb007a27ea095c3670271042e1bc803b98422f5c60e86870079002e38a800b0ca640f483682110502408c00490fb28960c6434084430892) (ReplayFast.packedGroup 6 0x2a72057c007048e02242d684e50a0247540b480ae817b002402a903d000e2a240938531003251dc04485b3017a2a546e881550a02544c9e8887b1d8a2ac47ed87ac817b001c5428581011216cc0048055207a001c54481270a620064a3b82471fb62a3c54e84671df500660038a87207a2a24185800900aa02248e38a95017a03fc07a8019152e16cc066d13d10e900660938711119a232ca1d82c5013e208c1e5873f065a0cbc160820100324194121861927a22a6205ed1c7152a015454481270a623934a60901b1d5a170c54b4089800e1c6402a80090a6240f408a817701123ce405e8a89150e2a5c5488127203a39342e0833b0e5102f6044800900aa3ce40038177022a40f41bd80550a622cc40158127039e39346e68e6c811301540038177022a0024298903d019a02f40448b31150e049c4ae8e4d0b8204f409f8dcd01b5022681e8719001214c400380cd017a01540bb81150b1e0db440787c106f62a24545812706160cb4726837f0111037e0048531207a04f46e6810901bd036e06f860f003a02842da8086819b015400380090abe02f61728a90800f01540048007017a076c79c40bd801201540038561207a16ec9e8904500e202f429488cf09ee0f84291868103b22e945a9802b174e18648c940bd8012015400385bb0ac242ec85c8f4300560db4970816a816309e47994089a3de039c1b140718e1a1c445ab4007a5d201c40968007166e0c2c5be80090e22033404491751702186c05883e1017a033e3408714817b2e0430d906709fa2de41b6815916bd02c659b830b00aa00248ea8b79058a1c540ec8b7a81132cdc02a8b750206301c3b7814c800f408c38c80090a6240f413680cd02ea1c6481e83a701120ebc05880071d8a41b40674007874e40f438c80cd075e04e475d8ee9017a44a41408ee902ea028c03b8df7019e3b148298ed5056a38341738007006e1ec477a90a70886090c15f8f02819f37dc7748217212e218c15340b1819a1c6404483af1dd206d40ba903d074e08bc0678ec5016203246fb908d212e0acc76a94b31dbd02c606681b5019e022409c908f025a036c05884f52206500a06dc12d17f902260da80cd027204b41de808927ce033c06a922b0b6e41b406d40cf845e3b143178eff099a2252044c139077a033417a808916820154098908b119e39340818b8a811304e41de82f500e2033402a800920da04c48458df7119e3bd496393e307ca11c459c8b87013e00c2038c147019a04e481e8009166214c40968089019e2d2c02a83bd106e06d403887210546036e845819c80e316c42dd85b716a22d345a985c300e250b2044c22f01b63b1409e801d0111033e06680090a6240f4050813f019e08bc06d8ec4819f029405080a30272423c08640cd8272423c02a8009024e033411780cf01460284052810d828e308a067d129019b002402a8139207a033406785790239033e067862e819b002402a81270272051c1de80cd0272002402a8127207a2d540968b4b0a623c540a383bd1662423c08e8837036a055c796951f063e0a741b68e6d22ea043c5a48299283e04320abcb4b00aa050c098908b119e3a841f28b4c823b049c08e80db1e5a422c0a1810a828f40f4598838f27a504e638c8055001214c481e83a707620ed46e68139028e049c598910d02ae064c0c48721053e0d949e94157801214c481e871900aa07a41d383b1076a37340a38f15025a049c5a58b31248e07840e486c7054e06d41338b592a3e2114434836d196601cc0e2940916d5051e7788ee9028e44347624147856e05d40a341398a6237340ba8055045e04e47628ef11dd20adc0a3d08d20da37da09cc12705e62cc2096d0d31f9a2c741fa8fd0825703cc8369328821708bc7268e7f024e036a004c00900da04ac004806d02164ba45cb410b80da00245bb8b3b00aa042c5c2903d169e2e6c09c830b07ca040c1bc8b250c361c3c09681a9173a2e4c35992dd060104e68218b98825b040c341861921ae443c2b18c6b02822e52085c00900da2cec81e8b4f0616042c09681b5208a4f445cc8b970e1e04e45bb8b9b0c321a0c35f814725820f842c38b9325ba05641b68b62828f13dc2808873172621ac0ab4139801201b4095c10b16763f34095412d8216002403685bb16764c14095c3791649042e004806d06022cea036c00900da042c69f8c27041e463a085c06d0012042c096903d03ce015438a813906f22ca45bd8ba911f6040c340836d02d604ac5cf84fb05861a845d24139a07a04e40f3803882730c6438a412d821601b46028178821701b400485eb02161454176410b984e06d481e871506321a8469f868100aa042c2b18b8d171623d45ba8619099a0de41b68b2316c204ac5c7912b170d042e61387150d4206d481e83191a7e015408584cd16ea2d2c5be8b7f0c3223cc1bc836d164204e45af410b984e1c5435081b51a7e1a0402a810b020604b45d68b7f0f66186c5d8412d80aa1c54340903d06f20db40968b4b11e62df45908b5f0c3204e60958b79285a13ec933880e825b0db41bc810321ae23fc5b48b2b0256097c5d0412b8b62057c47285db20a9042e61387150d4240f418c8d3f17162e3430c8b75036a1c543408b8f225604ac5c3406d8012042c811903d0e2a01b459b812d005604e434081b5051a1a0435083191682))))) (q (q (q (ReplayFast.packedGroup 6 0x86010800d0e2a191c8ba4021801a16ec117923500424b04467870909d2009a010c719246a00b41179359001a16ec0278231040a081c1048e310a4a0a949ff8a16801b0034836804122164f442e5887b01da14a42218522801b1c54221800d0e3e14bc01f80ec801b1c640068729075e244483682af0fdd005e79d8ec50a7a3d7a006d03d002e04b40064017802600842d680090a624504894400d80421c7c0048531002616b48a086011f6640f4a608007002e4b841de924702de453c8819407098212f4836908b0262015c006904327a2007c13b82ef05d2021484280af028a052475a40af823a3b12042c123005615847048ab11ec1005e00980210b5a00242989141211600242988013004216b438a8719075e1c9c37686bd003240a40e0903d248e354416d86810e3e450430085c1000e022c29587050e12193c042906d20860ba405e8017005615847048ac9157a2b3455b861903f9005e10f889106da005c1268ae30ac202ba05ec1d30ac2382458b8af5015f133408d408b88861c52010c0090a62004c01085010e2a4504221908b0a5d00867078529022242a482193d12029004e00c8007001214c481e8bf500261c7c2db85b30b56045483690eb00424ba438a8c0d0d0210dc2248443011602bc94d80bd018a099474e939103ed031672d8f0a817b2c541bd8cac815f045410f806f013a02bc63d8c890abe0f9475040af8c32396c61c830718750276061819f047e049c76a8ed11d9e37c49968ed28117045404e4085923a0d8a010c0130e3e04ac114822e8027004c30a84490e29004e974903d0012001c5fa8531027202140108f43002601bc0f581e9227a443443a808b08fe13b4303809d043e4a6c53e8a790d0e2dc2045d13d10ea41b4037903d001214c409c8bf50032001c224860d013a087c132929b28663a72042c02117ea00242988084802700242988bf500260084042c0af08461374306402180423f72009d06d0e32004c0f483b5221a0a9c7ee801f03da43b2009c1e90e320ed481e80090a6204e45fa8019000e022c11780cd010a0554a6880c50026049c08585351c9502161178085013b4a64061819f04c24a6a042d4d1024e02f4008810b1c92157c1478bbe803300645fa82bc8033027483680090a6240f404294c1003201bc01585610212001c0a3815701d202840e0912900ae382400f904325d22adc1288ac9023a411a074c085028e055c83680090a6240f4a60801900de00ac2b081090e2a03a40e884bd1c1217a455b859b024e048c9ee827d15423b7a0abc1bb2839051e8368085001214c42de819b03a203a438a412da086303205ecaa9043a4a6a042c085122204243f74085a0da14540428073265102162de8089004e413200cc0190b6a3f6c81e80090a6200642da8139000e02f4096814717ea26b447e84e10b8207ac1fd801302ae52a48b5802107de02120abc11502ab00ec94c4013843e2ac400994d112ba37b20a3cc05003104e66e694c10c1d04b61098018817b084c117401982120064974822e8033410c08480bd013a0064004853125d204b409c86a30d62138c17d8eed0042015a09cd03d0e324d7c1d78009210a14c4795813f027239fc7ad8f491d8a0c9c061412da086042405e809d00323cdc004812d0273034c8af412d800e1c6481e812d04362aa4749825d04ae3abc74586a1041a01c2096ce7f1eaa2aa4171824081cf5124073870a82131ae47ed8109025741b4885810da5d20c8a084c6b90e3241b415682af075e1c5439380e90d36537207dd0492165037ea59935f0551036e342819e81a7157c2b08030817b027438c85bd0a2a434c05e91e525aa020c1da8a1726b2092205ec51505aa1c64003801921a640f4004809d0b7a1454298907d017a0314117810300621584762812b25e2049c1da8bd5228e3392062c21b043e0f6400940bd845e14c40388e7f2532391429b8e8107ae02be821916a813b006408a85bd0113045483690bb1dc900662dc8161209a006428a802680e3087c5dd4027a0da42ec85893cf033100661848160800f002402a8007011200642b080270b723f6c1fd915a804f02240048055003215840038027005601c48ea8155210501c6044800900aa00642b08027005616cc81e904516864f445a086191662001c5438071167a13f404e901f03da2cca04ec8eb0b820272013d03d00120224822807127a2001c01380af06f60c2c54c8a9b151e2a5454e861909fa114c777945121b102be04480af238d009e003903d1e89006601380bd0112375c0578007048e42f40048531207a51dc02a904504a200645988b43024e3b5406d82d908ce2f6200cc37b0031009e00c8089000e0024298903d004e512489c80de804f002438c8089238e015400c8109024e393407d8b3d09fa02f46eb8b37207a14c406283b11de21c4400393d1208a2d045a18619004e0f84201858907a208440da8ed50d060c948334027a38e21d438a80271fee1a8c23080d3195d042681e801906f62cc2062ce4d01f63aec0e7818120da031401540db8cb2195c77c87df1e0902f60038a84803302240038055001214c481e8a89024e0064a3b90bd017a21e476293d1156102f600380bd152e002402a903d151200641238a87061602246eb80af152a0b14663861702a6463c06d9077071e4fe206dca990c36) (ReplayFast.packedGroup 6 0x664817922306c900de34292a480630ec40f84027a77e16549b44003800600c401388d706f6249a013c00306e6009a001c031006e000a007c1030071000e001800f06ea243c483400f8006243c4934003801e145402b940f0006016c027801100ae018402f8e2d06b20d740ae835900ba018402d805f20521ca439385c10d7a0234390818b1c36016445e88b31f8e231202cc06100b6050c0a48df50a8e38ea027c05900060d640c6804e80b3503c02bc0030b62003c0b283590332145495f93d5037a145402c888702ca0d6404692d7286616c40b28199110e058c2d292050e120abc4af83628007000c007c949124e0dac491400380ae020c140808f001e000c04a805900ba018402f93bf00e6503c792829f05360a5c03683d31e3245bc79486351e263efc78e8257044e1e343d883ab05cd01b602c805700e601c4036407380ee01f433092dd107a0a7c2f08365073a02ca038c08300ba018402f940f1e4a0a7c8ba83d300ba018402f940f1e4a3c4c14b8f290756258c4b38965032225c2036c96d06e624fa02bc18f009f023439040318062012e2bf8006806f023426d4031806e00c4025808d009e015c03688b922ea0dec451406d809e015c1b6800700c215f42bb8953130206cc04f894a80af001c2be892c809f0234003855b132a013c03780fd11a2015c7e5892880af001c2ad806100ba4ea449f8577098624c404f8920809f018402e91af10661ffc4188813000e156c8d083e1106a265427d805b285a04141b688ad114606cc28a88ab11664ea48d988c3119215dc8dd88bb0c2e1c0a025c007009615dc4c8404b926a22f4025898306f6237404691748097001c2ad806100b6040c2c7836d102a20644aa87ff0ee606cc1bd894d11ba049c80e8515029611dc4bb4031806e265c0188993000e156c02e802b06da05ac0d9894f122217040254031800e156c2b8802b00622304081899480972fec460404582ee015201bc037008a0a4c96e88d106e2248c037829325ba23440d9838f12224bcc49080b70b8224b44ae8930808b023402c92dd06f63d9497988d311b2228c46a838f122202dc2e0901d11b500de015803706f6237a01bc08d25b900be71c8ca8804f0ddc4684021a19a0aba00ec53100d9005e00b85710115006600c8110802f15c400b84ff27963c8c3e490e323aa1c7c8258715252a42f426a804525d20d6c3348667219203ba00bc017006e0c5c18a83130ade399c791801d0221005e01b8317062a0c4c00b85b90d721264013930b005e04441ea9186802f00dc00b8317062a0c4c38384ff0b721ae424c8027261600bc08883df1bc211740104037806e0c5418b8dfb08020c5418b8037002e423c088804f1a9900de18a8313006d005e1898315002e00de013856f0039009e27f86b90102092c02590a0803b13fc707871f0b761cc487190010089005e01380170ada16cc6254017862a009c00b81b703e1005e0138295002e0c5418b8027005e375c18983b5005a007438f81b709fe0444877852d0b1219fa00ec315062613fc8ba87fd21de427200bc0271bae0c5c18987070d6e26841fc864f0b2e00741da90ef002d007638386b7004e0c5c1fc864f1bae26842cb8315005e4fbc1dc80d10c0200742ac4027804e07cc91b8036809f1c7c11890c6806f02ac05492b7208a1b4a013c0a9014e0c5c92c85b30e424bac359802708160442013c31709fe13ac3c54021862e0c4c0e5926d20a1007609b833f066e07ea00cc799022a100409a850b1f9238da00bc77d05550036314841e80171b24089400983c20ef2003d0430016004c00c8007001214c481e906d21d60084006804f0e2a30343408437003a045408b908b217242ec854808901ca028c9e692e125d213542d8867f004e45048058f3b002e38942e180711785007600485310e2a10dc2248443207a3034009800b00420034875906d0032001c00e809d002239347548e8b1d423a8c0ff805b024a049c09080bb08e600dc25083c319aa08e411e9074803b1c64027906d00260064004853100e600741d883b5221a032c0f0872720521fe496e82a725d21aea00ed06d258e06548a081c100ae40a462d801d0f9d01ce38c80090a621c5421b8449088640f460680130016008400690eb20da001c488872900e60ebc3e780b1049e095c00b92e926b1013e0be80cf0012004c0058021001a40f429890eb009e049c3518f02809f0214351804e810b0b74117404f8012004c0058021001a41b4003903d0d8e53447b340218e2a002c037903d001214c4875906d0026006400383a70d02110c3518449086e1a8401391050616013c042855d14b2008452d40858e221a0477f8e411f5a3ee4094805b269214ec29e85f521c2211442482df0172222c39e86df0cb62192027c04f004229f42668a4c809f42940f7403f8e220c2c2554021843e1c34298910500424a94185823f1172291c45b8a5f109e215c428885b109621fc1bd909f1dc614cc8384027805600c427c80271b8235d4539821f02060baa013c70d004229c467b858f0616049c11f8e5680431c3427c8531043e4a9442b88170b1e4414185909e801b1584069802a8017002c009808b23aa003438c80090a620ec40f090288017410c010800d01164b04467810f211e524c81e800b042a004c857800d01164b0446785bb004d)) (q (ReplayFast.packedGroup 6 0x2ae39383b1250902a616688e8802b0e3c41d92e1002a506a021c31d08d1008e02180ab0c521a7c04380230e2e0d3407180a8815f4bbc04340ab8d3e1adc32580d7296d021e011802715c1015e02b81c11fcd009e34f802700463f12010c5e30e51007e5f68f59003e021c01040a9a7e204ca01bc0371a9e0dcc64a4037800e15fc6d780070ab632542f5857d14ca00dc5cc8d83020633b4185837b06da0de45858d2b183e09ac0548c6d1fd636ca054cc9500da357c6b88db92296377a013d44b004d027638881270f82206c196943f0a7d02562e180928003049c2b0951f108e1dc43e2881f02960cb4a1d80f306fe061400040438d3a010a048cc3d047e325202fc05f02cd010e3578091087a473402190028123194432487052789023e071868f02cd02361d18fa70e51022e1c982f08113317c6264003800644d2042c00320e1020e00190748103000c08f407f80061cd203ac0030e6501ce001905a80331b1400c40718bae372a036c3e5043e04ec37f87010c82494428f402781c64f2401382ce80c34d5406f4049850a4a5a01fd09d157609fa017c09129bd003600386fa800b00040028ca3001a15fc017400d994600346de92e928960dcc1b68d5b1a66130c1c78c5b1fd6325c01a400d994600342be802e801b36fc30d8ca31b220034017c007266d003665185771b563fd453783730b1e356c40b80290e0633d2002c6a3000a003435886b318c6309c3d1803f164e00ba01fc061009209ac6ef402f8f46470c613802f191e320c015805918e900be3d191c312f2309c03681a500e200bc6a8904f1bbe00fa017c3af005d01c60509141252e316c01f406d86e6354c6a58d451a8201665218c36801b00140064015a9de4b82006d42b184e408c8e187a3001a06946ef89012a06539400a803f193a323c0378c3f167a0ac464f403f9a4a346427c803f14d629a4510818313b900fe1b6858f0b2600fa024cd31024500368e187a300c2408c2ad8c27001a0164263804906e631d464e8c8f00de320c0bd9367206a250a024d1c32046156c6138c6512d2352c6a08d4500fe3554a72936706da186c0248d5680b3018437886c900da31946ab8d4b1a82351403f8d550c3e01649b3406d80c20dcc63a8c9d191e327c641817b1f861a1459e400da3861e8c0308c272a3a1b240064061a5ee048a006c00d18ca354c6ab8d4b1482351403f861f25a601661b68049901e342c93382cf198900361b9837725e22b0a002c0052a3200340718166801b1a7c071800d02663f12002c02300922424357869f2856070c6548aad279205c4a8780ad01c6003400483530596080c024827b034a43ac002806306de27da002c00518a6323c64f8c3f1786048c59e82690dc90126357869f2856070c65480e327ea0d4c6ef40238d5e1a7ca1581c325d648dca35825525fe501c01183f280271b8c16d92e0800b0db41bc8be6800300140098b3d1906000463280070aee15fc037802921d6323c0158c3f09f2049c03087170092327402c8c75099a024c2e087291222314c03683b106e21a1c07d8ac300e2327a036c4cd00b7111c7804059800e15dc0148c3f191e43ac0378c83167a434c9088115044a327c6068e5a8093000463280070aee00a4030857f005601bc61f8c8f024e320c8758b3d0daa1a240248c7500b2314c02d82e317863f349514061987e2cf434d8713004a327a02dc02b000e156c49b87171dd60ebc1d98729205251d40e08f2b039e37845614059800e15dc01490eb0afe0d3c28a806d022a08947274001967a0e9c02c8fc5187e1a6c64f8c0d047e0d3400040598daa016434d82bb268901663d190fb06d60b3c629401386e600140098059000e15dc014805514aa22fc5308a2109f21c44185805b0e2e0184536837b138232cc07d807114d24e8c8de40718aee19ec03a84270e3e1adc34a8e13045901860038577005201545108a5514c213e436a8a6b06f227dc0c18a691fd60b5202dca210d361c4c0128a6a80b30014520801380b22fd42bf801303ba25a41a6836d15de342c0ef8b111bd1016602c8d530072001c2ad85771b4e00a41b68cf302d61c4409389110b82036202cc059289615dc87d80070d0235146aa804906da2bbc6a085151a15016602c8d7d1a962e4c08185630052339c1858d5f1b52001c36a837918363fac692405980c2016c5c38d45239e43ac66d8059000e049c3508071181a3634343885280e31a8403a86b7012e3522030c5610206163c1b6880f103220443e08773108a01840148071224201cc65e807d824e0532039c5611222316c1c785c10382407482089570ed6333c7e68ad680e31b5401f89111f663f5201fccbd16ca00fc697406d800e1a6c3898c0d1206000465e906116c900a61c892ed06961a6c014406186da040c68582cf16de3f1466286a10616357c6aa40298e5200a41dd917e806f0e4495b834b02e50096606809a800b15f48228007000a319459e8c9f0daa0dac62982bb187e009409140058afa001c82293d10daa0dcc1b68b6f1aae355468580370576213c42d800480bf17842f1901680bb1acc96e8bec80b7320c98481a50986364464180599a32362c02d803906e635141bd8afb07ea016202dc57f000e4c2202cc0070ab6363c5c38d650d1246f4428828c80af12dc87f404f815a0e340ae80e1032e) (ReplayFast.packedGroup 6 0x3c0154099800e1c4c3d18a9680d3510c53b40659e7a357a020c7150b7216ec8c886a327a21c7c0038041058e0c8c04c9142808316ec020405780ca01a2026c617296d007638280570f2500666a8931e800b021ca198004802f15c400e8017069a412a00bc017003216ec2b8801d10dd006600b80190ae200740b340199a9a4f2c0268571003a005c27f8e1724de00641f891070852061c2aa90c927f21cea034c069010d02860a9941100bd025627e8094811f0e340e080e101320d92045c57d000d02262c085be800b169400240878b52001203bc45f0009019e2ce800480bf059400240578a1e0012029c5b10009013e27380ca8093002c17040438e1e40b201fc1e1009d00ce0068252804f002c15d4021801626aa00fc00d18f9000e028800280373fbc81a9496802b1124223871480171a8c00a800b25da006c7ab800d15c2059c1c485cd00ee00fc00a800b25da1c5400f86b30df20a24011801b211e173403b949b1c261ff200fc023002a002c006801f002a002c17c86b32856491c00d91c309e606fc006803303ea00145708de10112344428381911a11006e00a800b00361acc006801fa5da059a00dc0150016006c057808e8037007c930801a803f006c00a89088037006c00a800b1eae007c39485e31c39007e00a8e330015006e01086f90036007c006805e8043007c00a800b001a4a340b3401b8df2006c801401f8df20054005801f0e4216c40439260803f0be41a08e15004213ca00ac02700861acc00a86f10df21b2c279839f0042010c01386b30df2003400a86f10d9613cc2f382cf003d010e02180491f8a1ac438f806b17a101260068167004e1be422d838f27ba244417d93f500ad010e006809707364da439383990341009e01380430092144463683131f8901268e1800d004e0e7c02193050e4e1ca437785e312b216fa021c027073e02b40df876a804f116c70e800d00ca019c0698167002b009c930400b8d461c5c1a691c30d46001c0058717002a035c0218045a0da11042238494801701ac00a800d001606fc1ca872701d21bac39091090b7d002e4bc86a301ae00540218007184e2404006808b007e01aca8180050046002c2f490171c3a012437c822f0e3e41b422080d5086a02fc0b7804500a619cc5828aa91d623a9c6014045845e028402280db253502863e98e9d11f1005600a914b238602842d8816d00d602fa050c015121202843518341014e13c448d8727280e3f12053c0a701421a8c8a580e501921bdc391816d01d301ac1de40c981420d0437580c90e4d03963518fe71c223f12053c0a10d46452c02e801506821ca44d38b451212032438f8f0881431a8c2f18341014e0284a328fc48193405c8fe405d863a06c200ad14b0d46005417b8fc4802b0124278801500b90126351801f84aa3f1200ad12504661acc00a87290b221c8200ad14b224a08cc876827100ce081400a883f0e4647b41d286b30a1a06c42d385b1003e1bb47e240158682501c00392d500d61b1c06485988017413c0729505002a0124890800a81cb1b2400a80e50d661a5c37940e5801a059a00ac6c9001a1a64968924729ce059a004d23705ee1acc26f84f1280e20dc00482c9003e09cc00a40098e4200240c9941b24b5038e0358cb70331037e0b1800481bb140400240c789ee13ec063800481b34b7400240d79aa23fb4365902a81ab395408b40d3871e0d92068c0fd24f6157c48540c78b62059470586e9016a251c1058c0e80e315dc003400d8afe1c6438a8007001a0d34351904301ba1cea020c00710dd0036006857f0e2a050488680410892185430985b30baa384c1148230801b15fc0068071018e035406882f505424d1c30a8e05055a410c2d985d501a61c62038c00d054215fc003902306090036301906d054e375400691630bb201c2006c4ef0afe028c3018c330019034e0a09233069a37a401f400d8e2a1a8c00690430576001c570407392ae0a0c3d384b1057201ca067c5af000901ce4ab951f0182069c03940cd89f207942c740198b6600649e540cb8d6e03167d58006818303040ea85fa817700e44e1802a802708fc04d87131d190006687804b190e032c66f830b007200046cd80131b3e309c52c8d9d1b020dec30f8aff058a0de40028c150b624c12009cb8b0196337c0008d9b047e3034062868714b20d3400387130aee0a1c6c04001990e004c4c380c501961a6c7e280bb1b3e410c1c789110e4e170435e8000818b031468e89031a1d032e68789871ec903161b68c868003321c2ad85770002004e1b68d1c8003360452c8c8700720dec57f8c7d0a2a337c84c8d69061617d4000884903921cf40098d0e817b091403740bba242413c3648049075e044a03bc6b31eae09d4a79889b05f201dc58f8676811302241b98d06817301ac97040b1871e068c48840ab86261dfc6f3406b800e01ac1c789110e4e18142bb81f902ad01ae00380b90c0a02c40dc806b00461a84a2584c3250a02ac1d883b50d7a3184169902921de4bbc58e80230c0a1104836910d0c9a185c48b80f115662f7c34381fd00a62f82035c0b707621c9c0038577017218140dc9029248e44341d980070c0a06e4065906d283a1fe448d806b25b902de05b80068173001c39483b1016f112c38b40b1837202c4393924701961b42058c3b129d5))) (q (q (ReplayFast.packedGroup 6 0xc2c6af89c5009e083474f89c70d0e3a32012c04b00220db4038802500f500d604b8062804b00d4008805d012e009202ec01106f20db405b834b09f2163c4078045012e2f3a022c011000e156c185809c806b00441bd837906da02dc1a58aa515462abc55593f7203900c61bd8010805f47c4008402b9a2a34a40368b62805301c4696402586da0de45f2401b86da004600d80110116009463884f9125601bc025802b00e200a40358c39005e40344ae881d157a204491d80f3006235443948727077a02a48368f9928fd00c600d80110116009463884f900de01c40148c39009600ac017900d10461cfc1bf838f0c663132017c02f00de006c008802500e200a461c8127001631fc875806b009600ac003855b0b8217c43948eb928ea0ebc36e8eb6805f00440128b37009600ac0058c7f00e200a461c801b011631c427c806f012617042e1872912221c941bf8c4d0d7a18cc3e187c710221cf493d8abd00a61b7c5e2868925d631e2012c00b005e048c00d804b005601c4003855b004a00a401a84cd27c200c45db917b271500c6025802b003613e403780930b8224443f7801100d6022c018403580e200a4875801100d6009400d812300de022c0258bcd1892049c01a809718ba017411982691db6114c018c053017d00960128123003601bc025802b002201c4014806b21d600c46248cb1024e1adc01a822101b100d6037804b0056022c08a82411c862b32018c071005200bc0128123003601bc025802b000e156c04584cd27c200d462192eb0062014c2e080c3156e073c81c40358036012c01580070ab6048c26693e1002201ac01784f9004a01bc0458711012617042e385c50e5224441bf8031127a011462b805301be0c44319927d013a1f0c0a9880f108621f43e584792476547c41283570c4a189c08080f703aa01d43ca403192221ca435092ff0d6e4a149bf83af22860aa2017c0250246006c037804b0056022c03880070ab6321c01184c3191a30ec266812727c243ac01792eb00a62afc0e78fef029e211a017c01100d6022c497802f017209ac01a82a128fd00be0458b39191a2efc171892f0246012c0088233189e09a476e8ed922aa00ba012c0310116006c037804b005601c4003800b005200948758c8d18761c4c2668b39024e1a2402d40318246186c00d806f009600ac003855b09f201641f28fc326ce203c3e0881b00621c44806926b0b820c44037801b024e1ca4488837f1666096419440318d024bb40058c490d122cc200dc00b011601c4640801118e6012c0158c9900360f9464984c3187a048c01880370c3e1afc0fe8b3a806301c400d83e1011632040088c7307ca324c02592790d6e2f041be80311581006e0388c99000e111c0038441003500c604b836f18a1006e038800700de012c015801118e6133404880311676022c640855b00362b047da8689192649e434a86b70936048c04b8bc11f3e09a462840918ab610fc2228fac806301c401b8b3b0d0e012c015801118e6133400392ed012230347c884391f1100460088fcd00964bc448b803101160044869804b0a2a3f34091807101362efc5e38bb909f2186c0578bc90e1a1a0c35f8029176e445458c40af8022048c7e690d301362f1c30d803101162efc27c804b0a2a2ee403785bd00e21a6c58c92ed0d1241f45db81270e2211e43e182330c660d44770409b809600448698fcd0a2a2eec025803100de004428a90d31f9a048c2de807120260dbc62c869b045e2ccc976821d0d1241f461a81271d8d00c6008804b0a2a3f340388c5106de2f02008c0710116001c008806f022a00c4022802309861a8447883310c2e4d54091809b19022b0464c8037167630f407e86870025026e037804b005601c4045809b157e322459c8c8d1876073c3438127047e3cd46e68ed6813701bc038800701362a1c5668ac9156e1a1c093823f12023b5a04dc06f009600ac003855b039e032493d80d1102a311462488610e1a1a1c35f80d70cbd0116037804b005601c40458c93190e2b1c0e780d10052310a018c06f009600ac008807101161a6c90892ed1926321c56380451885004600580710116012c015806f002232646468acd039e03440148c48802301bc0458115009600ac003855b015e00c406586890136073c07e8e651d360df48778ff7086610fc2228e971d2a3a6406b87fb002206e48d440d781fa073c93d881920721dcc29e814a813753ac0388ac90052303404d8ab681972a1c064c04b005601bc0e78071167603440148b30806301bc025802b00e20d2c0188b3b150e2cc4022c1cf01a100c61a580070e26012c015808b022a01bc31a846b00e2156c34480c915822adc27c8127006217041c0900d1c9e207440f80f7038e211c2fb906d008a37e422781d1013e0a2c759403180de01c4560834b156e049c0038713009600ac01880cb1e0e17c402d40cb80e2001c1a589008063001c1a58e1f00de01c4560834b156e049c003804b0ab651d4018872881931a241a580070e26022c08a804b0ab6073c07e8e6f20da43ac21a844702ae0df40a880111d4a3aac5b887fa815f022c59c868900de022c0388c81157e00941a58c3b024e001c025802b039e156c8759475015b06e4a0e4025811653ac6448071005230ec0128b38814f001c2ad808b0a42430c06c8240801f) (ReplayFast.packedGroup 6 0x1c4c01a803f088e3d8a01fc0b70116001c389830300763aac0a1910d0cb900ee2238006806b00ac3448011043e02dc1a580070e2600d49ac813d00b500d602586d5016e0d2c00387131ec63b1c8aa813e8057022c012801100e20dec5488b8506da2d847f180070ab60094045804b007214545ba84cd01422e3c9f080d900a6038a009c007016e0d2c3298687291e004a012c0b70696001c389801101160094025810502060154015803500761adc0328061007e02ec06189bb1d3e271c26686871f2210e432490b50c2e015e35f81fc807f00d401d86b700560094008810301e6036401f805d07c2015a02ec0b70696286c35b8065149e1c3c008830b09f6001c2ad926b0c3e294201fc03500761adc06c84fb00560194008802502060154025810501e6001c2ad83a7007e0c2c02b83e121860db440a880f1022018c39e882d0f82211403a86870e1e4444a4e808514e9015e35b8007016e1c4c97f80110ca2192411587070c560db40318f4f0f9a4ecc1d8812e807f00ac05b8011004a040c02586d50696001c2ad8a23227601c451493e1143d00ee0158011004a040c05b834b00ae00ec50d8a2507ca00fa02bc02b0022009408180550116012c08280070ab60e9c05d89bb11424a6c1f286892316211443f808480770044012810300760b54012804b0022040c538802b149a00d4079800509f6015c53d4005800a036202bc4cd000e156c22993f71345001638f80b700be00140cb819b0e120a7c957403b806a00ac00880250206015402580070ab6087c344836d00c600ec5259459000a13dca178a7480770044012810300aa087c1b680630d120c2c01a802b01e6001c2ad803b116a01c452484f90c62293c1c7826b122202c48908c23038245dc069403f80220094081808b00aa087c1b680630d1200d401580070ab6190c42b8817018e146a01dc3e528b2133402f805327824a1a01ac011004a040c025803b003600d2015c011004a040c015803e8077022c01d8010807f012c008836d00c614548af402b804a02dc0088103011604141a58fcd1fb6030c06784fb00564a6c4e4801100aa13ec185861b237a213c39b80710e2226fa015c011016e0d2c0458fcd01860c2c02a804f216a3a7c4e386870e1e4a0a012c011000e156c1b6837b004a017401586b7007e015c7e680d909f6012c8188815101e2064408886d0f7e2114037806500e6255c2e1807d00e200da03ec0070ab61a1c1464073905a1adc0b5807328163712039c0b7069601ac9fd8cfa80df001c2ad903110321efc40784fb0d6e02dc1a5806f19a2013c0358d7480df13ec008942d101e20643df807110361adc36a80b706960194037806b00a232e2037c03728763352032c0b70696031202bc6b7016e0d2c003805700e23eac05b834b00222b7401b80770b1d015e05b808b022a001c38992ff0daa0d2c329868704a2004c567805184d6125a01fd2eb002200fc02b805100ca2a3c067804f153a50b427d8a9b1fa6203a032c6b700223f3406c942d09f6013c407881900ca2dfa02bc6b7000e156c02b804b01b213ec818804f101e20645d380658f7e01aa02bc099016d014601f86b70022133402880d9009e2a7454d861f019a01c454940518d6e02dc0038713002250b427d8815101e20643ff87bf262201ac10b865122de0f8423a8bb0807f1adc05b834b00222a240258fcd01b2013c5a98b4b16b250b43a98b5680570174012801106da02dc1a580070ab600fc9d2805700963f34032802b18223f3400880070ab64e94408884500de01c440c87bf101e4c4402884cd008a2dda028c04b002241fc066861b175100ae012805700963f34008836d00ba001c2ad803f274a0194408884500de205439e83790056111c028402b80e20044003855b00ba009401f93a5102221141b680b7069600ac5a4942316a500ae00880070ab64e9440c87bf102221149888639019a00aca11907e80a301c405b834b000e1c4c008855b01160e9c75586df0dce51dc96b830305723c048198f6300a23c547da8223043201cca4f80c107c602045a5406f9f9a012c003855b174a2da403d8b7c80cb3f340258811108a205442a80070022156c032806f00e201dc6b78dad00f600aa03bc8190ee6001c2ad807c80df02dc1a580070ab6330467b807b19a5015e00880070ab60174012803f274a205442a837b016e0d2c02b830b1512019456d40578022001c2ad805d004a00fc9d288190f7e1dcc1908071016e022c08a801106f6001c389834b00ae01bc5448fb7019a049c31c861701ce393a037c0b706960044003855b1abe01f456d403f80220db438084f9007e01c402bc01106f6001c2ad8a931abe2c2201fc4f909f613dc0088fcd000a01c4015400580a6015c7e6805f007e02d44a38087000a01dc059405d804a0044003855b00aa012c02e8fcd00de024428e870109f2357c0388a62812300441b6806300aa001c2ad881510222154422806514e2293403dd3f712ad01be012805d1f9a012c05b801106da018c003834b0ab64bac35b805309f640c440a880f1032204439e882d0f7e21140378fab00eb293ca058a7e80df02dc02a801106f60d2c003855b074e1a1c03588a91446021450d406b800e02dc389801126224e14933405d816e00441b6806300aa0dec1a580070e26156c0458115136e)) (q (ReplayFast.packedGroup 6 0x1c4c2be800d000e0044005800f000a007c0094019a0da1c7c7724005815a04540028023155239bc731801b04ba397a008c019004e0e6c9b4839925721c9c00880670155006600c8014803739bc731867104b63982004c00b001100662be800b20da0004772871f003a44a48a180a320f100460068010800f006c003401180321ca2002c2810009001e00390930021006e00f801a804b010401e4001800200ca011c0010399007600082c6803700047b4401580022b82009c0010e7500460008b34801f000417f400980020a849a1400780020dcc5464005800221ba001c34d0003002c04580030002090400380050012477440784f900220dec0058003000202dc1a589cb008a2b7a004c071000600047ff8010800f012c001800116260042002c08b0006000401740038096000c7e692f10002245a001c00900220014081801d002601b40018007004631a2004c08b0006001c0088097111d001e05b80070e26005412a40058006008c00380110ab60014840836d00f2018a002c003000e02dc389946b00120952001c01d00260004008808b000a297c53b800314fa087c0388a6700b22a0a001c0050022000c3db87bd102e003c04b82d4801f02dc1a580011456022c52f80070e26004497586b700a6019405384fb15020f8402692668007004405b834b00020014515830b118e29dc0458a5f003a05d4003871306f2280497586b700a6019427d8a810e1e000c40780a707c201c4a5b80691506185c11a40038e1e004c11f84fb0d6e0044185882d0f8201ac9338043065e03e408386210c4606bc03f80030ef604648624005803a022c0098001016e0d2c008801b101e20b40028ce5020601b41b68d011986025c9758d050cea014a002c01b10321efc00e801300020044045830b000a00e4007813b004a370a002c011003620643df8379101e206c000808b000a009460c92eb00a650ec0388d86804b000400380b70e2600440819311042e245c22092da800b004c008801b061600740008005020604ec03b802a800b004c008801b10321efc1bc880f103600040458d9f1832087c988902500e203cc6c3943b0009006e00e808b0026000405b834b000e0044014801b006226346cf8039043e01c46c38127007600b426484cf006a009401b805320fa11047604037824e1c440088013043e0c2ca1d809f058a331c40e882308a218743dc873f26220cbc19680ff01ea08ec0d58082804b022c00e8029003600c401c8071060608bc0128001011600da01ac08b000201c46c381271b3e02dc1a5846d08e6027c029907d006a0c0c01b822e806b0044009821f20da37ba016c08b003a00a4000801b0062367c0388d87024e0044009821f000e013c0168047007e00d2027c007016e0d2c70f8ec2807f022c00e80290002006c0188d9f007201c46c3812700220c2c05b834b000e1c4c181822f26b204f47808637058a00de0029024806b02dc1a58f5d1de64d6409e4031802200a418580130002040c91d813b005701c46db4029800202dc1a5801101163394081923b00e233c200dc01d00364bac02980710116000401280391b62003c91d402580020044045942d1b4a08846c3401b812e006c00080110116348c081923b0051007604580010022002c6b68a530206009491d801c804b004400080b70696335c529808b1ada040c03b801d80e235ca009c001001606d2000c0130002012c00e80970d6e019436a8050803b0074009800121a600ac012808b009600e4008801b16c2344c6908379099a2f8c97586b700a601940388095222200da00ec0b7004a022c1a5801129fa004c000804b003a1adc04b401d804a022c0258039000e02dc009800121a60d2c66584cd0ab603640388ce327c23362009c025011602dc1a5801122d200441858013016e022c0158001004a012c01c80070e2600c457986b50e42033c03888f115f2185c1624013804a022c008801d0026404200ec025011602dc1a591690021004e012808b12fa11ac00086b700ca00d4025808b000e02dc389800125d6022435b8065022a009400889c91316368400e8012806b0094045804b007200441bd8b010c3e015a015c025011602f40458025016e00ac523834b143a01540008011006a085c10d89f314ba4bac8b780532222296a01ac08b004a00ac523804b00720044003855b06da018c01a87bd109601ea01ac0b70022022c012802b148e0db4031834b143a01540008379262227cc079804f000a296c8888a5c805700048698025011602f2000c025011600ac000803501790006038802b004a022c0258039016e0d2c0088001006a016c1bd897d15a63f6c18580cf058a186c5814035804a022c02585151f9a3522000c02501160002015c071004a022c01a80111ad202dc015821f06da344c1a58ccb0d1225d45238d6306f6049c5798379180202dc1a580070e2609ac4888901016202e4763808f28bd00d60158035007e01c4012808b0022012c01c821f0d12001c2ad828d10a249346c2405b804a022ca7f8010807f00d4012808b00e2360201ac0250116000429880250116012c01c84cd005602dc1a58011000e156c1b68035143a018c38893f70bea2114423803f10a2207c3378424807f02dc008808b004a087c1a58a1d0d122114428924d1a8500d601586890022087c05b80070a62) (q (ReplayFast.packedGroup 2 0x1400687150886233c00c800920da0434308400b802a001e00380050e2a002c189839b01d6354439387050cca4d34802400d801a0014974904301a90036003800d002e006c38480dd011a0044822800f0041006e002802480234c7c007c0a52115001e94080050e2a0ce4393866b05ae0122002c5772502) (ReplayFast.packedGroup 0 0x12810006000400580070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33217 : (runProg 6 (evenMask 217) (s33217,get4 s33217 0) p33217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h76 h84 h90 h100 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R Z4781 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1752 100),Z5258,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2484,Z6924,Z2484,Z2484⟩⟩,⟨⟨Z292,Z3828,Z292,Z292⟩,⟨Z1076,(R Z4895 u76 76),Z1076,Z1076⟩,⟨Z1954,(R Z5373 u90 90),Z1954,Z1954⟩,⟨Z2666,Z7092,Z2666,Z2666⟩⟩,⟨⟨Z455,(R Z4177 u84 84),Z455,Z455⟩,⟨(R Z1231 u84 84),Z5016,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2115 121),Z5496,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z7285,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,Z4555,Z663,Z663⟩,⟨Z1558,(R (R Z5144 u84 84) u117 117),Z1558,Z1558⟩,⟨Z2295,Z5755,Z2295,Z2295⟩,⟨Z3469,(R Z7595 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z4805 u76 76),Z882,Z882⟩,⟨(R u100 Z1799 100),Z5282,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2521 57),Z6947,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3973 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z4921 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u124 (R u100 Z2706 100) 124),Z7148,(R u124 (R u100 Z2706 100) 124),(R u124 (R u100 Z2706 100) 124)⟩⟩,⟨⟨Z497,(R Z4255 u90 90),Z497,Z497⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5062 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5547 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7330,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4651,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),(R Z5166 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2339,(R Z5779 u117 117),Z2339,Z2339⟩,⟨Z3515,Z7673,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3757,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,(R Z4830 u76 76),Z938,Z938⟩,⟨(R u100 (R u68 Z1859 68) 100),(R Z5320 u90 90),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7027,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4023 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z4943 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5425,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z7207,Z2848,Z2848⟩⟩,⟨⟨(R Z545 u67 67),(R Z4292 u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1384,(R (R Z5082 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2213,Z5600,Z2213,Z2213⟩,⟨Z3372,(R Z7448 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),(R Z4743 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5199 u90 90),Z1659,Z1659⟩,⟨Z2401,Z5838,Z2401,Z2401⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4868 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1919,(R Z5342 u90 90),Z1919,Z1919⟩,⟨Z2635,Z7069,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z4103,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1193,Z4966,Z1193,Z1193⟩,⟨(R u100 Z2067 100),Z5468,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7236,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z631,Z4425,Z631,Z631⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5105 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2249,(R Z5647 u117 117),Z2249,Z2249⟩,⟨Z3420,Z7553,Z3420,Z3420⟩⟩,⟨⟨Z787,(R (R Z4762 u76 76) u84 84),Z787,Z787⟩,⟨Z1712,Z5224,Z1712,Z1712⟩,⟨(R u127 Z2441 127),Z6895,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4788 u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5262,Z1757,Z1757⟩,⟨Z2495,Z6928,Z2495,Z2495⟩⟩,⟨⟨Z296,Z3833,Z296,Z296⟩,⟨(R u30 Z1081 30),(R Z4906 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1960,(R Z5377 u90 90),Z1960,Z1960⟩,⟨Z2679,Z7102,Z2679,Z2679⟩⟩,⟨⟨Z461,(R Z4192 u90 90),Z461,Z461⟩,⟨Z1235,Z5023,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5511,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),Z7293,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,Z4571,Z680,Z680⟩,⟨Z1580,(R Z5150 u84 84),Z1580,Z1580⟩,⟨(R (R Z2318 u46 46) u61 61),Z5761,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,Z7610,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R Z4809 u76 76) u117 117),Z897,Z897⟩,⟨(R u100 Z1847 100),Z5292,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3989 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),Z4927,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7163,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z512,(R Z4271 u90 90),Z512,Z512⟩,⟨(R Z1362 u28 28),(R Z5066 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2185 u122 122),Z5553,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7347,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4683,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5174 u84 84) u117 117),Z1614,Z1614⟩,⟨(R Z2346 u125 125),Z5790,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3524,(R Z7695 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z4850 u76 76),Z958,Z958⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z5324 u90 90),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R Z2607 u122 122),Z7042,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4039 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z4947 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,(R Z5439 u117 117),Z2032,Z2032⟩,⟨(R u127 Z2856 127),Z7215,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z559,(R Z4303 u90 90),Z559,Z559⟩,⟨(R Z1393 u123 123),(R Z5088 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2224,Z5611,Z2224,Z2224⟩,⟨Z3378,Z7497,Z3378,Z3378⟩⟩,⟨⟨Z758,(R (R Z4747 u76 76) u117 117),Z758,Z758⟩,⟨(R u1 Z1675 1),(R Z5203 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2423,Z5854,Z2423,Z2423⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z4877 u76 76),Z1032,Z1032⟩,⟨(R Z1923 u117 117),(R Z5346 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2643,Z7075,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4127 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,(R Z4975 u117 117),Z1205,Z1205⟩,⟨Z2071,Z5474,Z2071,Z2071⟩,⟨Z2905,Z7244,Z2905,Z2905⟩⟩,⟨⟨Z644,Z4440,Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z5109 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2267 u36 36) u60 60),Z5711,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3427,Z7563,Z3427,Z3427⟩⟩,⟨⟨Z800,(R (R Z4768 u76 76) u90 90),Z800,Z800⟩,⟨(R Z1735 u36 36),Z5228,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2449,Z6899,Z2449,Z2449⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4792 u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),Z5269,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2504 u128 128),Z6933,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3840,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1093 30),(R Z4911 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1968,(R Z5383 u90 90),Z1968,Z1968⟩,⟨Z2693,Z7107,Z2693,Z2693⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4211,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,(R Z5517 u117 117),Z2131,Z2131⟩,⟨(R u57 Z3034 57),Z7300,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z689,Z4591,Z689,Z689⟩,⟨(R u127 Z1586 127),(R Z5154 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2322,Z5765,Z2322,Z2322⟩,⟨Z3500,Z7625,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4816 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z5300,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u121 Z2548 121),Z6980,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3997 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,Z4931,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5405 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),Z7170,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z519,(R Z4279 u90 90),Z519,Z519⟩,⟨(R Z1366 u28 28),(R (R Z5073 u84 84) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2189,(R Z5562 u117 117),Z2189,Z2189⟩,⟨Z3319,Z7418,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4733 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R Z5183 u84 84) u117 117),Z1638,Z1638⟩,⟨(R u126 Z2384 126),Z5799,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,Z7806,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4855 u76 76) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1876,(R Z5331 u90 90),Z1876,Z1876⟩,⟨(R Z2612 u122 122),Z7054,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4059 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z4953,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u36 36),Z5457,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2869 127),Z7220,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4371,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u30 Z1449 30),(R Z5094 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2236 u123 123),(R Z5621 u117 117),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3385,Z7510,Z3385,Z3385⟩⟩,⟨⟨Z773,(R (R Z4753 u76 76) u84 84),Z773,Z773⟩,⟨(R u65 Z1694 65),Z5209,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z6887,Z2428,Z2428⟩,Z3609⟩⟩,⟨⟨⟨Z269,Z3809,Z269,Z269⟩,⟨Z1050,(R Z4883 u76 76),Z1050,Z1050⟩,⟨Z1931,(R Z5363 u90 90),Z1931,Z1931⟩,⟨Z2652,Z7082,Z2652,Z2652⟩⟩,⟨⟨Z436,(R Z4147 u84 84),Z436,Z436⟩,⟨Z1212,(R Z4987 u117 117),Z1212,Z1212⟩,⟨(R u100 Z2075 100),Z5478,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2925 u128 128),Z7261,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z650,(R Z4455 u117 117),Z650,Z650⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5120 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u124 Z2271 124),Z5720,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3434,Z7584,Z3434,Z3434⟩⟩,⟨⟨(R Z807 u76 76),(R Z4773 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1740 100),Z5236,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2463,Z6904,Z2463,Z2463⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R (R Z4796 u76 76) u90 90),Z873,Z873⟩,⟨Z1791,Z5274,Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z6939,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1106,(R Z4915 u84 84),Z1106,Z1106⟩,⟨Z1975,(R Z5387 u90 90),Z1975,Z1975⟩,⟨(R u100 Z2698 100),(R Z7132 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R Z491 u90 90),Z4231,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),(R (R Z5057 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z5543,Z2151,Z2151⟩,⟨(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),Z7314,(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4627,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1591,(R Z5160 u84 84),Z1591,Z1591⟩,⟨Z2330,Z5771,Z2330,Z2330⟩,⟨Z3506,Z7639,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,(R Z4820 u76 76),Z921,Z921⟩,⟨(R u100 Z1855 100),(R Z5316 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2564,Z7017,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z337 7),(R Z4011 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z4938 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5420,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2818 126),(R Z7192 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4287 u90 90),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1372,(R (R Z5078 u84 84) u90 90),Z1372,Z1372⟩,⟨Z2198,(R Z5568 u117 117),Z2198,Z2198⟩,⟨Z3326,Z7436,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R Z4737 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5194 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z5808,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7823,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3783,Z194,Z194⟩,⟨Z974,(R Z4862 u76 76),Z974,Z974⟩,⟨Z1897,(R Z5335 u90 90),Z1897,Z1897⟩,⟨Z2623,Z7061,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z4083,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z4959,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2057 100),Z5464,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2885,Z7227,Z2885,Z2885⟩⟩,⟨⟨Z621,Z4399,Z621,Z621⟩,⟨Z1484,(R (R Z5098 u84 84) u117 117),Z1484,Z1484⟩,⟨(R Z2241 u123 123),(R Z5628 u117 117),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3412,(R Z7529 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z779,(R (R Z4758 u76 76) u84 84),Z779,Z779⟩,⟨(R u65 Z1701 65),Z5215,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2437 127),(R Z6891 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3619⟩⟩,⟨⟨⟨Z288,Z3824,Z288,Z288⟩,⟨(R Z1072 u117 117),(R Z4889 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5367 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2661 u123 123),Z7087,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z450,(R Z4163 u84 84),Z450,Z450⟩,⟨Z1224,Z5012,Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z5489,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2930 u128 128),Z7274,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z654,Z4531,Z654,Z654⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5140 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2279 100),(R Z5743 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z811,(R Z4777 u76 76),Z811,Z811⟩,⟨Z1746,Z5240,Z1746,Z1746⟩,⟨(R (R Z2478 u46 46) u64 64),Z6915,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4784 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z5259,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2485,Z6925,Z2485,Z2485⟩⟩,⟨⟨Z293,Z3829,Z293,Z293⟩,⟨Z1077,(R (R Z4898 u76 76) u117 117),Z1077,Z1077⟩,⟨Z1956,(R Z5374 u90 90),Z1956,Z1956⟩,⟨Z2667,(R Z7097 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z456,(R Z4179 u84 84),Z456,Z456⟩,⟨Z1232,(R Z5017 u117 117),Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z5500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7288,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u30 Z664 30),Z4559,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1574,(R Z5145 u84 84),Z1574,Z1574⟩,⟨Z2310,Z5756,Z2310,Z2310⟩,⟨Z3470,(R Z7596 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R Z4806 u76 76),Z884,Z884⟩,⟨(R Z1817 u67 67),Z5285,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z2522 57),Z6953,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3975 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z4922,Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R Z5394 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u124 (R u100 Z2709 100) 124),Z7154,(R u124 (R u100 Z2709 100) 124),(R u124 (R u100 Z2709 100) 124)⟩⟩,⟨⟨Z499,(R Z4259 u90 90),Z499,Z499⟩,⟨Z1341,(R Z5063 u84 84),Z1341,Z1341⟩,⟨Z2164,Z5548,Z2164,Z2164⟩,⟨(R u127 Z3257 127),Z7332,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4655,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),(R Z5169 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2342 u125 125),Z5780,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,Z7674,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3758,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,(R Z4832 u76 76),Z940,Z940⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z5321 u90 90),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7038,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4027 u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u7 Z1148 7),(R Z4944 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5428,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2849 u63 63),Z7210,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z547,(R Z4295 u90 90),Z547,Z547⟩,⟨(R Z1389 u123 123),(R (R Z5083 u84 84) u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2219,Z5608,Z2219,Z2219⟩,⟨Z3373,Z7459,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R Z4744 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5200 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z5840,Z2402,Z2402⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3799,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4870 u76 76),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z1920 u117 117),(R Z5343 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2637,Z7071,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z421 65),(R Z4107 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,Z4968,Z1195,Z1195⟩,⟨(R u100 Z2068 100),(R Z5469 u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7240,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z632,Z4427,Z632,Z632⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5106 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2255,Z5708,Z2255,Z2255⟩,⟨Z3422,Z7559,Z3422,Z3422⟩⟩,⟨⟨Z788,(R (R Z4763 u76 76) u84 84),Z788,Z788⟩,⟨Z1720,Z5225,Z1720,Z1720⟩,⟨(R u127 Z2443 127),Z6896,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R Z4789 u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5263,Z1758,Z1758⟩,⟨Z2498,Z6929,Z2498,Z2498⟩⟩,⟨⟨Z297,Z3835,Z297,Z297⟩,⟨Z1082,(R Z4907 u84 84),Z1082,Z1082⟩,⟨Z1962,(R (R Z5378 u90 90) u117 117),Z1962,Z1962⟩,⟨(R (R Z2687 u36 36) u60 60),Z7103,(R (R Z2687 u36 36) u60 60),(R (R Z2687 u36 36) u60 60)⟩⟩,⟨⟨Z462,Z4199,Z462,Z462⟩,⟨(R u57 Z1239 57),Z5024,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5513,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7294,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z682,(R Z4576 u117 117),Z682,Z682⟩,⟨Z1581,(R Z5151 u84 84),Z1581,Z1581⟩,⟨(R (R Z2319 u46 46) u61 61),Z5762,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,Z7614,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z4810 u76 76),Z909,Z909⟩,⟨(R u100 (R u68 Z1848 68) 100),Z5293,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u121 Z2541 121),Z6967,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3991 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),Z4928,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5400 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7165,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z514,(R Z4272 u90 90),Z514,Z514⟩,⟨(R Z1363 u28 28),(R Z5067 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2186 u122 122),Z5554,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7375,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4695 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 Z1620 30),(R Z5175 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2377 126),Z5793,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3534,Z7727,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R Z4852 u76 76),Z961,Z961⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z5327 u90 90),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R Z2608 u122 122),Z7046,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4049 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4948 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,Z5454,Z2038,Z2038⟩,⟨(R u127 Z2859 127),Z7216,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z569 u28 28),Z4331,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u124 Z1427 124),(R Z5091 u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2226,Z5617,Z2226,Z2226⟩,⟨Z3380,Z7499,Z3380,Z3380⟩⟩,⟨⟨Z769,(R Z4748 u76 76),Z769,Z769⟩,⟨(R u1 Z1678 1),(R (R Z5204 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2425 u63 63),Z6884,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3591⟩⟩,⟨⟨⟨Z247,Z3805,Z247,Z247⟩,⟨Z1044,(R Z4878 u76 76),Z1044,Z1044⟩,⟨Z1924,(R Z5347 u90 90),Z1924,Z1924⟩,⟨Z2646,Z7077,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4128 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,Z4976,Z1206,Z1206⟩,⟨Z2072,Z5475,Z2072,Z2072⟩,⟨Z2908,Z7246,Z2908,Z2908⟩⟩,⟨⟨Z646,Z4443,Z646,Z646⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5110 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2268 u36 36) u60 60),Z5712,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3428,(R Z7568 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z804,(R Z4769 u76 76),Z804,Z804⟩,⟨(R Z1736 u36 36),Z5229,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4793 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),Z5270,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2505 u128 128),Z6935,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3854,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1099 u54 54),(R Z4912 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1971,(R Z5384 u90 90),Z1971,Z1971⟩,⟨(R u124 Z2694 124),Z7124,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z488 u76 76),Z4215,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1274 121),Z5039,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z5532,Z2136,Z2136⟩,⟨(R u124 Z3117 124),Z7301,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z693,Z4595,Z693,Z693⟩,⟨(R u127 Z1588 127),(R Z5157 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2323,Z5768,Z2323,Z2323⟩,⟨Z3501,Z7627,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4817 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1852 100),(R Z5307 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2556 u117 117),Z6986,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4007 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1132 7),Z4932,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z5408 u90 90) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2813 126),Z7186,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z531,(R Z4280 u90 90),Z531,Z531⟩,⟨Z1368,(R (R Z5074 u84 84) u90 90),Z1368,Z1368⟩,⟨Z2191,Z5563,Z2191,Z2191⟩,⟨Z3321,Z7419,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R Z4734 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R Z5184 u84 84),Z1640,Z1640⟩,⟨(R u126 Z2386 126),Z5802,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z7808,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4856 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1879,(R Z5332 u90 90),Z1879,Z1879⟩,⟨Z2613,Z7055,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),Z4063,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z4956,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),Z5458,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2874 u117 117),Z7222,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z599,Z4383,Z599,Z599⟩,⟨(R u30 Z1455 30),(R Z5095 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2238 u123 123),Z5625,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z774,(R (R Z4754 u76 76) u84 84),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5211,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2430 127),Z6888,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3610⟩⟩,⟨⟨⟨Z270,Z3818,Z270,Z270⟩,⟨Z1051,(R Z4884 u76 76),Z1051,Z1051⟩,⟨Z1937,(R Z5364 u90 90),Z1937,Z1937⟩,⟨Z2655,Z7083,Z2655,Z2655⟩⟩,⟨⟨Z440,(R Z4148 u84 84),Z440,Z440⟩,⟨Z1217,Z5002,Z1217,Z1217⟩,⟨Z2076,Z5481,Z2076,Z2076⟩,⟨(R Z2926 u128 128),Z7267,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z651,Z4459,Z651,Z651⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5124 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2273 100),Z5722,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3439,(R Z7588 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z808,(R Z4774 u76 76),Z808,Z808⟩,⟨(R u100 Z1741 100),Z5237,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2472,Z6906,Z2472,Z2472⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R Z4802 u76 76),Z875,Z875⟩,⟨(R u100 Z1792 100),Z5277,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2512 57),Z6940,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3875,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z4916 u84 84),Z1108,Z1108⟩,⟨Z1976,(R Z5390 u90 90),Z1976,Z1976⟩,⟨(R u124 (R u100 Z2700 100) 124),(R Z7135 u28 28),(R u124 (R u100 Z2700 100) 124),(R u124 (R u100 Z2700 100) 124)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4235,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),(R Z5058 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5544,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u124 (R (R Z3121 u122 122) u123 123) 124),(R Z7322 u28 28),(R u124 (R (R Z3121 u122 122) u123 123) 124),(R u124 (R (R Z3121 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z703 u94 94),Z4631,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1592 127),(R (R Z5161 u84 84) u117 117),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2332,Z5774,Z2332,Z2332⟩,⟨Z3508,Z7641,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z4821 u76 76),Z922,Z922⟩,⟨(R u100 Z1856 100),(R Z5317 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2576,Z7023,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z338 7),(R Z4015 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z4939 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5421,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2821 u117 117),Z7198,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4288 u90 90),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1373,(R (R Z5079 u84 84) u90 90),Z1373,Z1373⟩,⟨Z2204,Z5569,Z2204,Z2204⟩,⟨Z3328,Z7437,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),(R Z4740 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5195 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z5823,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3784,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,(R Z4863 u76 76),Z977,Z977⟩,⟨Z1899,(R (R Z5336 u90 90) u117 117),Z1899,Z1899⟩,⟨Z2625,Z7063,Z2625,Z2625⟩⟩,⟨⟨(R u1 Z392 1),Z4087,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z4960,Z1182,Z1182⟩,⟨Z2058,Z5465,Z2058,Z2058⟩,⟨Z2888,Z7232,Z2888,Z2888⟩⟩,⟨⟨Z625,Z4403,Z625,Z625⟩,⟨Z1485,(R Z5099 u84 84),Z1485,Z1485⟩,⟨Z2242,Z5629,Z2242,Z2242⟩,⟨Z3413,Z7535,Z3413,Z3413⟩⟩,⟨⟨Z780,(R (R Z4759 u76 76) u84 84),Z780,Z780⟩,⟨(R u65 Z1703 65),Z5216,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z6892,Z2438,Z2438⟩,Z3620⟩⟩,⟨⟨⟨Z289,Z3825,Z289,Z289⟩,⟨(R Z1073 u117 117),(R (R Z4890 u76 76) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5368 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2663 u123 123),Z7088,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z452,(R Z4164 u84 84),Z452,Z452⟩,⟨Z1228,Z5013,Z1228,Z1228⟩,⟨(R u57 Z2089 57),(R Z5490 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7279,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4535,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5141 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u124 Z2280 124),Z5744,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3446,(R Z7592 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R Z4778 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z5242,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6918,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4785 u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z5260,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2487,Z6926,Z2487,Z2487⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨(R u30 Z1078 30),(R Z4904 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1957,(R Z5375 u90 90),Z1957,Z1957⟩,⟨Z2670,Z7099,Z2670,Z2670⟩⟩,⟨⟨Z459,(R Z4180 u84 84),Z459,Z459⟩,⟨(R Z1233 u84 84),Z5018,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5503 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z7289,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4564,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1578 u63 63),(R Z5148 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2313,(R Z5757 u117 117),Z2313,Z2313⟩,⟨Z3471,Z7607,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R Z4807 u76 76),Z885,Z885⟩,⟨(R u100 Z1845 100),Z5286,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2524 57),Z6955,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3980 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z4923,Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R Z5397 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,Z7156,Z2735,Z2735⟩⟩,⟨⟨Z500,(R Z4260 u90 90),Z500,Z500⟩,⟨Z1352,(R Z5064 u84 84),Z1352,Z1352⟩,⟨Z2171,Z5551,Z2171,Z2171⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7337,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4659 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R Z5172 u84 84),Z1600,Z1600⟩,⟨(R Z2344 u125 125),(R Z5783 u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,Z7675,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R (R Z4834 u76 76) u117 117),Z942,Z942⟩,⟨(R u100 Z1861 100),(R Z5322 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2590,Z7039,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4035 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z4945 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5435,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2850 u63 63),Z7211,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z550,(R (R Z4299 u90 90) u117 117),Z550,Z550⟩,⟨(R Z1390 u123 123),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2220,Z5609,Z2220,Z2220⟩,⟨Z3375,Z7481,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4745 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5201 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,(R Z5843 u117 117),Z2406,Z2406⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3800,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4871 u76 76),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1921 u117 117),(R Z5344 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2640,(R Z7072 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z422 65),Z4111,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,Z4969,Z1200,Z1200⟩,⟨(R u100 Z2069 100),Z5470,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2903 u64 64),Z7241,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z635,Z4431,Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5107 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2264 u36 36),Z5709,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3424,Z7561,Z3424,Z3424⟩⟩,⟨⟨Z798,(R (R (R Z4764 u76 76) u84 84) u117 117),Z798,Z798⟩,⟨Z1729,Z5226,Z1729,Z1729⟩,⟨(R u127 Z2444 127),Z6897,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4790 u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5265,Z1763,Z1763⟩,⟨(R Z2501 u128 128),Z6931,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z298,Z3837,Z298,Z298⟩,⟨(R u30 Z1087 30),(R Z4908 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1965,(R Z5379 u90 90),Z1965,Z1965⟩,⟨(R Z2689 u36 36),Z7105,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z473,Z4200,Z473,Z473⟩,⟨(R u57 Z1242 57),Z5026,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7297 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z685,Z4577,Z685,Z685⟩,⟨Z1582,(R Z5152 u84 84),Z1582,Z1582⟩,⟨(R (R Z2320 u46 46) u61 61),Z5763,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z7619,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4813 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1849 100),(R Z5294 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3995 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),Z4929,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5403 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7167,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z515,(R Z4275 u90 90),Z515,Z515⟩,⟨(R Z1364 u28 28),(R Z5068 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2187 u122 122),Z5556,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7407,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4699,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5178 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),Z5796,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7743 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4853 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u100 Z1865 100),(R Z5329 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2610 u122 122),Z7049,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4051 u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1165 71),(R Z4949 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z5455,Z2044,Z2044⟩,⟨(R u127 Z2860 127),(R Z7217 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4339,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5092 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2228,Z5619,Z2228,Z2228⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩,⟨⟨Z770,(R (R Z4751 u76 76) u84 84),Z770,Z770⟩,⟨(R u65 Z1689 65),(R Z5205 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2426 u63 63),Z6885,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3596⟩⟩,⟨⟨⟨Z267,Z3806,Z267,Z267⟩,⟨Z1046,(R (R Z4879 u76 76) u117 117),Z1046,Z1046⟩,⟨Z1925,(R (R Z5348 u90 90) u117 117),Z1925,Z1925⟩,⟨Z2649,Z7078,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),(R Z4132 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1207,Z4982,Z1207,Z1207⟩,⟨(R u100 Z2073 100),Z5476,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2911,(R Z7251 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z647,Z4447,Z647,Z647⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5112 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2269,Z5714,Z2269,Z2269⟩,⟨Z3430,Z7572,Z3430,Z3430⟩⟩,⟨⟨(R Z805 u76 76),(R Z4770 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1738 u36 36),Z5230,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2459,Z6901,Z2459,Z2459⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R (R Z4794 u76 76) u90 90),Z859,Z859⟩,⟨(R Z1789 u36 36),Z5271,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2506 u128 128),(R Z6936 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z3861,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,(R Z4913 u84 84),Z1103,Z1103⟩,⟨Z1972,(R Z5385 u90 90),Z1972,Z1972⟩,⟨(R u100 Z2695 100),(R Z7129 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4223,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),Z5042,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2140,Z5533,Z2140,Z2140⟩,⟨(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),Z7302,(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4603,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1589 127),(R Z5158 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2325,Z5769,Z2325,Z2325⟩,⟨Z3503,Z7628,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z4818 u76 76),Z917,Z917⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5313 u90 90),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2560,Z6988,Z2560,Z2560⟩⟩,⟨⟨Z334,(R Z4008 u76 76),Z334,Z334⟩,⟨(R u7 Z1135 7),Z4934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5409 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2815 126),Z7188,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z535,(R Z4283 u90 90),Z535,Z535⟩,⟨Z1369,(R (R Z5075 u84 84) u90 90),Z1369,Z1369⟩,⟨Z2194,Z5566,Z2194,Z2194⟩,⟨Z3323,Z7421,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4735 u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R (R Z5187 u84 84) u117 117),Z1649,Z1649⟩,⟨(R u126 Z2388 126),(R Z5803 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3551,Z7810,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u67 67),(R Z4860 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,(R Z5333 u90 90),Z1893,Z1893⟩,⟨Z2619,(R Z7058 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z4957,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),Z5459,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,Z7223,Z2878,Z2878⟩⟩,⟨⟨Z609,Z4391,Z609,Z609⟩,⟨Z1461,(R Z5096 u84 84),Z1461,Z1461⟩,⟨(R Z2239 u123 123),Z5626,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3388,Z7518,Z3388,Z3388⟩⟩,⟨⟨Z776,(R (R Z4755 u76 76) u84 84),Z776,Z776⟩,⟨(R u65 Z1698 65),Z5212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2433 127),Z6889,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3611⟩⟩,⟨⟨⟨Z271,Z3821,Z271,Z271⟩,⟨Z1054,(R (R Z4885 u76 76) u117 117),Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5365 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2658,Z7084,Z2658,Z2658⟩⟩,⟨⟨Z443,(R Z4152 u84 84),Z443,Z443⟩,⟨Z1222,Z5006,Z1222,Z1222⟩,⟨Z2080,Z5485,Z2080,Z2080⟩,⟨(R Z2928 u128 128),Z7268,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z652,Z4516,Z652,Z652⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5138 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u124 Z2274 124),Z5733,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z809 u76 76),(R Z4775 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1743,Z5238,Z1743,Z1743⟩,⟨(R (R Z2475 u46 46) u64 64),Z6911,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z4803 u76 76),Z877,Z877⟩,⟨(R u100 Z1796 100),Z5279,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2516 57),Z6941,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3881,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,(R (R Z4917 u84 84) u117 117),Z1109,Z1109⟩,⟨Z1977,(R Z5391 u90 90),Z1977,Z1977⟩,⟨(R u124 Z2703 124),Z7146,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z493,(R Z4239 u117 117),Z493,Z493⟩,⟨(R Z1282 u90 90),(R Z5059 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5545,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u124 (R Z3123 u122 122) 124) u128 128),Z7326,(R (R u124 (R Z3123 u122 122) 124) u128 128),(R (R u124 (R Z3123 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4635 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u127 Z1594 127),(R Z5162 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2334,(R Z5775 u117 117),Z2334,Z2334⟩,⟨Z3509,Z7654,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3754,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z924,(R (R Z4822 u76 76) u117 117),Z924,Z924⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z5318 u90 90),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7024,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4019 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z4941 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5423,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z7200,Z2825,Z2825⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4289 u90 90),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1375,(R (R Z5080 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2207,Z5578,Z2207,Z2207⟩,⟨Z3335,Z7439,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R Z4741 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5197 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z5825,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3786,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z983,(R (R Z4864 u76 76) u117 117),Z983,Z983⟩,⟨Z1902,(R Z5337 u90 90),Z1902,Z1902⟩,⟨Z2632,Z7064,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z398 1),Z4091,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,Z4961,Z1184,Z1184⟩,⟨(R u100 Z2061 100),Z5466,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2897,Z7233,Z2897,Z2897⟩⟩,⟨⟨Z628,(R Z4407 u117 117),Z628,Z628⟩,⟨Z1487,(R Z5102 u84 84),Z1487,Z1487⟩,⟨Z2243,Z5632,Z2243,Z2243⟩,⟨Z3415,Z7541,Z3415,Z3415⟩⟩,⟨⟨Z782,(R (R Z4760 u76 76) u84 84),Z782,Z782⟩,⟨(R u65 Z1704 65),Z5219,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2439 127),Z6893,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3632⟩⟩,⟨⟨⟨Z290,Z3826,Z290,Z290⟩,⟨(R Z1074 u117 117),(R Z4891 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,(R (R Z5369 u90 90) u117 117),Z1951,Z1951⟩,⟨(R Z2664 u123 123),Z7090,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z453,(R Z4167 u84 84),Z453,Z453⟩,⟨(R Z1229 u84 84),Z5014,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z5491,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z7281,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,(R Z4539 u117 117),Z657,Z657⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5142 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z5753,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3447,(R Z7593 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R Z4779 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),(R Z5243 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2481,Z6919,Z2481,Z2481⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4786 u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5261,Z1756,Z1756⟩,⟨Z2489,Z6927,Z2489,Z2489⟩⟩,⟨⟨Z295,Z3831,Z295,Z295⟩,⟨Z1079,(R (R Z4905 u84 84) u90 90),Z1079,Z1079⟩,⟨Z1959,(R Z5376 u90 90),Z1959,Z1959⟩,⟨Z2673,Z7100,Z2673,Z2673⟩⟩,⟨⟨Z460,(R Z4191 u90 90),Z460,Z460⟩,⟨(R Z1234 u84 84),Z5022,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2121 121),Z5510,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),Z7290,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,Z4568,Z679,Z679⟩,⟨(R Z1579 u63 63),(R Z5149 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5758,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,Z7608,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R Z4808 u76 76),Z887,Z887⟩,⟨(R u100 Z1846 100),Z5289,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2525 57),Z6957,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3988 u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z4924,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5398 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7158,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z503,(R Z4263 u90 90),Z503,Z503⟩,⟨Z1358,(R Z5065 u84 84),Z1358,Z1358⟩,⟨(R Z2183 u122 122),Z5552,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7338,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4675,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5173 u84 84),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z5789,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3522,Z7676,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z4849 u76 76),Z943,Z943⟩,⟨(R u100 (R u68 Z1862 68) 100),(R (R Z5323 u90 90) u117 117),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2599,Z7040,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z363 71),(R Z4037 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z4946 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5437,Z2030,Z2030⟩,⟨(R Z2851 u63 63),Z7213,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z553,(R (R Z4300 u90 90) u117 117),Z553,Z553⟩,⟨(R Z1392 u123 123),(R (R Z5085 u84 84) u90 90),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2222,Z5610,Z2222,Z2222⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),(R Z4746 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5202 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,Z5844,Z2408,Z2408⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4873 u76 76),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z5345 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2642,Z7074,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z424 65),(R Z4123 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,Z4972,Z1203,Z1203⟩,⟨Z2070,Z5473,Z2070,Z2070⟩,⟨(R (R Z2904 u54 54) u64 64),Z7243,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z637,Z4439,Z637,Z637⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5108 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2266 u36 36) u60 60),Z5710,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3425,Z7562,Z3425,Z3425⟩⟩,⟨⟨Z799,(R (R Z4765 u76 76) u84 84),Z799,Z799⟩,⟨(R Z1734 u36 36),Z5227,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u127 Z2446 127),Z6898,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z4791 u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5268,Z1765,Z1765⟩,⟨(R Z2503 u128 128),Z6932,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z3839,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,(R Z4910 u84 84),Z1088,Z1088⟩,⟨Z1966,(R Z5382 u90 90),Z1966,Z1966⟩,⟨(R (R Z2690 u36 36) u60 60),Z7106,(R (R Z2690 u36 36) u60 60),(R (R Z2690 u36 36) u60 60)⟩⟩,⟨⟨Z484,Z4203,Z484,Z484⟩,⟨(R u57 Z1244 57),Z5036,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z5515,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7299,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z687,Z4579,Z687,Z687⟩,⟨(R u127 Z1583 127),(R (R Z5153 u84 84) u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2321 u61 61),(R Z5764 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3498,Z7623,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3735,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4815 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1850 100),(R Z5299 u117 117),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2547 121),Z6978,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3996 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),Z4930,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),Z7168,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z518,(R Z4276 u90 90),Z518,Z518⟩,⟨(R Z1365 u28 28),(R Z5070 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2188 u122 122),Z5561,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3317,(R Z7413 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),(R Z4711 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5180 u84 84),Z1637,Z1637⟩,⟨(R u126 Z2382 126),Z5797,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,(R Z7753 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4854 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1871,(R Z5330 u90 90),Z1871,Z1871⟩,⟨(R Z2611 u122 122),Z7051,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4055,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1167 71),Z4952,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2045,Z5456,Z2045,Z2045⟩,⟨(R u127 Z2868 127),Z7219,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4343,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1447,(R Z5093 u84 84),Z1447,Z1447⟩,⟨Z2233,Z5620,Z2233,Z2233⟩,⟨Z3384,Z7508,Z3384,Z3384⟩⟩,⟨⟨Z771,(R (R (R Z4752 u76 76) u84 84) u90 90),Z771,Z771⟩,⟨(R u65 Z1692 65),Z5208,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u63 63),Z6886,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3606⟩⟩,⟨⟨⟨Z268,Z3808,Z268,Z268⟩,⟨Z1049,(R Z4880 u76 76),Z1049,Z1049⟩,⟨Z1928,(R Z5349 u90 90),Z1928,Z1928⟩,⟨Z2651,Z7080,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),(R Z4140 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z4983,Z1210,Z1210⟩,⟨(R u100 Z2074 100),(R Z5477 u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2914,(R Z7254 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z649,Z4451,Z649,Z649⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5119 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2270 100),Z5719,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3433,(R Z7578 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z806 u76 76),(R Z4771 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1739 100),Z5232,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2461,Z6903,Z2461,Z2461⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R (R Z4795 u76 76) u90 90) u117 117),Z864,Z864⟩,⟨(R Z1790 u36 36),Z5272,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2507,Z6938,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z310 7),Z3866,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,(R Z4914 u84 84),Z1105,Z1105⟩,⟨Z1973,(R (R Z5386 u90 90) u117 117),Z1973,Z1973⟩,⟨(R u124 Z2697 124),(R Z7130 u28 28),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4227,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),Z5044,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z5535,Z2145,Z2145⟩,⟨(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),Z7303,(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4623,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1590,(R Z5159 u84 84),Z1590,Z1590⟩,⟨Z2326,(R Z5770 u117 117),Z2326,Z2326⟩,⟨Z3505,Z7637,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z919,(R Z4819 u76 76),Z919,Z919⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z5314 u90 90),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2563,Z6990,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z336 7),(R Z4009 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z4937 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R (R Z5412 u90 90) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),Z7191,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z538,(R Z4284 u90 90),Z538,Z538⟩,⟨Z1370,(R (R Z5077 u84 84) u90 90),Z1370,Z1370⟩,⟨Z2196,Z5567,Z2196,Z2196⟩,⟨Z3325,Z7428,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),(R Z4736 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1653 u94 94),(R Z5193 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2390 126),Z5804,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,Z7815,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3782,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z971,(R Z4861 u76 76),Z971,Z971⟩,⟨Z1894,(R Z5334 u90 90),Z1894,Z1894⟩,⟨Z2620,Z7060,Z2620,Z2620⟩⟩,⟨⟨Z387,Z4071,Z387,Z387⟩,⟨(R u71 Z1174 71),Z4958,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u36 36),Z5461,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2884,Z7225,Z2884,Z2884⟩⟩,⟨⟨Z620,Z4395,Z620,Z620⟩,⟨(R Z1473 u61 61),(R Z5097 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2240 u123 123),Z5627,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3390,Z7520,Z3390,Z3390⟩⟩,⟨⟨Z777,(R (R Z4757 u76 76) u84 84),Z777,Z777⟩,⟨(R u65 Z1700 65),Z5213,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2435 127),Z6890,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3613⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,⟨Z1070,(R Z4886 u76 76),Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5366 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2660 u123 123),Z7086,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z444,(R Z4159 u84 84),Z444,Z444⟩,⟨Z1223,Z5007,Z1223,Z1223⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R Z2929 u128 128),Z7270,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z653,Z4523,Z653,Z653⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5139 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z5738,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z810 u76 76),(R Z4776 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1744,Z5239,Z1744,Z1744⟩,⟨(R (R Z2477 u46 46) u64 64),Z6913,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z4804 u76 76),Z879,Z879⟩,⟨(R u100 Z1797 100),Z5280,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2518 57),Z6942,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3898,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,(R Z4918 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R Z5392 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u100 Z2704 100),Z7147,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z496,Z4243,Z496,Z496⟩,⟨(R u30 Z1305 30),(R Z5060 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5546,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7328,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4639,Z705,Z705⟩,⟨(R u127 Z1595 127),(R Z5165 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2336,Z5776,Z2336,Z2336⟩,⟨Z3512,Z7662,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z926,(R Z4823 u76 76),Z926,Z926⟩,⟨(R u100 Z1858 100),(R Z5319 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7025,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4020 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z4942 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5424,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2826,Z7202,Z2826,Z2826⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4291 u90 90),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1379,(R (R Z5081 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2212,Z5598,Z2212,Z2212⟩,⟨Z3339,Z7440,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z4742 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5198 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2396,(R Z5832 u117 117),Z2396,Z2396⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3787,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),(R Z4865 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1908,(R Z5341 u90 90),Z1908,Z1908⟩,⟨Z2634,Z7068,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z4095,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1189,Z4963,Z1189,Z1189⟩,⟨(R u100 Z2062 100),Z5467,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7234,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z629,Z4411,Z629,Z629⟩,⟨Z1490,(R Z5104 u84 84),Z1490,Z1490⟩,⟨Z2246,(R Z5639 u117 117),Z2246,Z2246⟩,⟨Z3417,Z7548,Z3417,Z3417⟩⟩,⟨⟨Z783,(R (R Z4761 u76 76) u84 84),Z783,Z783⟩,⟨Z1706,Z5222,Z1706,Z1706⟩,⟨Z2440,Z6894,Z2440,Z2440⟩,Z3633⟩⟩,⟨⟨⟨Z291,Z3827,Z291,Z291⟩,⟨(R Z1075 u117 117),(R (R Z4894 u76 76) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1952,(R Z5370 u90 90),Z1952,Z1952⟩,⟨(R Z2665 u123 123),Z7091,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z454,(R Z4168 u84 84),Z454,Z454⟩,⟨(R Z1230 u84 84),Z5015,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5495 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z7283,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4543,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1553,(R Z5143 u84 84),Z1553,Z1553⟩,⟨(R u124 (R u100 Z2285 100) 124),Z5754,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3449,(R Z7594 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4780 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z5244,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2482,(R Z6922 u28 28),Z2482,Z2482⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33217 ok33217)
