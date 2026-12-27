import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35782 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 882806691967041556) (lf 90117)) (node (lf 2214846487) (lf 8855211858086892765208) (lf 7674728333653995716650) (lf 2214846487)) (node (lf 69823350956091) (lf 8634085132875273601078) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 111061680865316) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10268844169) (lf 3162479) (lf 7969786155846221561878) (lf 10268844169)) (node (lf 160531650748420) (lf 1080989265095950360) (lf 8781532989073698357310) (lf 160531650748420)) (node (lf 125907571876035) (lf 1053967670016032832) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 8191029983444245594120) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940557) (lf 837764098019508268) (lf 6125057710773940551712) (lf 14026940557)) (node (lf 8633913991695749628042) (lf 136354743943196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 8855491109851092566092) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 7969885227341442498568) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 48929945346057) (lf 112159514869836) (lf 936849888569327652) (lf 48929945346057)) (node (lf 6863008549520194945170) (lf 15302295638) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192781) (lf 136354744500320) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204243140798) (lf 882806691430170636) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204359) (lf 3277119) (lf 7969885233938512265236) (lf 1204359)) (node (lf 12819095703) (lf 1116994972370288664) (lf 7305766433879904206896) (lf 12819095703)) (node (lf 140200686117039) (lf 1144050657008795702) (lf 140200686117039) (lf 140200686117039)) (node (lf 1745053) (lf 111063425695806) (lf 1745053) (lf 1745053))) (node (node (lf 24740957888517) (lf 3219847) (lf 7969876227838769135638) (lf 24740957888517)) (node (lf 10846928735012479320070) (lf 1035926880811532316) (lf 7969885260326791331908) (lf 10846928735012479320070)) (node (lf 43435608825923) (lf 9371864833728054919240) (lf 43435608825923) (lf 43435608825923)) (node (lf 15504007367) (lf 7969714090555602108424) (lf 15504007367) (lf 15504007367))) (node (node (lf 10403111059) (lf 119858848129114) (lf 7010528447911373914144) (lf 10403111059)) (node (lf 3288719403) (lf 9371765739143089799212) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 1080983771564343386) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773452495) (lf 7453151215494289850380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119309428007063) (lf 139652204912766) (lf 8191327236412815376420) (lf 119309428007063)) (node (lf 105015642841239) (lf 139653279023230) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609906933904) (lf 1144042963514409066) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260681) (lf 8191264172823892541452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 7674539171474529533974) (lf 2483134469)) (node (lf 88521357631641) (lf 9371846792941266337816) (lf 8191327243009885143088) (lf 88521357631641)) (node (lf 35738356162593) (lf 1144016568389910586) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862863) (lf 5903588682303826657288) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 647199) (lf 702645113813434392) (lf 6272613645666841002010) (lf 647199)) (node (lf 1515687) (lf 9371810766343270563868) (lf 1515687) (lf 1515687)) (node (lf 1035941177416278150) (lf 1026940575230410824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2040039) (lf 7231889363602151653384) (lf 2040039) (lf 2040039))) (node (node (lf 117108257235077) (lf 1008906381418037302) (lf 999900283084193824) (lf 117108257235077)) (node (lf 12819226791) (lf 136350985273388) (lf 12819226791) (lf 12819226791)) (node (lf 14027432077) (lf 1035947767908483158) (lf 14027432077) (lf 14027432077)) (node (lf 132507191877809) (lf 7305604284502109274124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 1144034161448697946) (lf 8191210143922015158310) (lf 50031738724379)) (node (lf 106115288719513) (lf 1116994974383554614) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307415701) (lf 111059801817096) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227925) (lf 8191029990041315360788) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3490139) (lf 828753600967917590) (lf 188423)) (node (lf 8265006124671490523280) (lf 1035911484024733720) (lf 972886383511928902) (lf 8265006124671490523280)) (node (lf 5033746499) (lf 8633977051981774651456) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 828743704423596040) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1695919) (lf 1080947482513244184) (lf 909828290133966874) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 116558702231580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 9372026963314640552008) (lf 119310502125765) (lf 119310502125765)) (node (lf 199018987479082) (lf 972878683709308936) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 84023517438318590189256710) (lf 1144016569262653498) (lf 7969930276531855818784) (lf 84023517438318590189256710)) (node (lf 16174686381) (lf 116561655791688) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 1144046255204073558) (lf 14966989007) (lf 14966989007)) (node (lf 1144050661371723958) (lf 7674584201973245181964) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 18143888236565) (lf 1026906487148216344) (lf 7305703380186586021930) (lf 18143888236565)) (node (lf 1531963) (lf 1117004869988352054) (lf 1531963) (lf 1531963)) (node (lf 136904298930389) (lf 12349259798) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 7305649324896429572116) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 972878684514615316) (lf 155659)) (node (lf 4228112411) (lf 136351522684952) (lf 7969903260431649685546) (lf 4228112411)) (node (lf 69823216705567) (lf 1035953270835429430) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967070923) (lf 111062083518506) (lf 14967070923) (lf 14967070923))) (node (node (lf 1138699) (lf 3309935) (lf 909828289865531414) (lf 1138699)) (node (lf 99517413499043) (lf 1117019161626460184) (lf 8191246185913173721150) (lf 99517413499043)) (node (lf 125907840344261) (lf 1117019164310814784) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 7453178234893030866952) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879587985) (lf 981879286095626284) (lf 7010501426313609642016) (lf 11879587985)) (node (lf 24741897609229) (lf 1117021360918183964) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 1144050658485190732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332299202606) (lf 8191264170624869285896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 48930482233353) (lf 1080976069815566412) (lf 7453340379872779288612) (lf 48930482233353)) (node (lf 101167217918116) (lf 1008926175378800730) (lf 101167217918116) (lf 101167217918116)) (node (lf 62128917192721) (lf 8855491120846208843872) (lf 62128917192721) (lf 62128917192721)) (node (lf 3187075) (lf 972878683977744396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3408193) (lf 7969903248337021779988) (lf 1335435)) (node (lf 1318945) (lf 8633941001194523066392) (lf 7305793455477668479024) (lf 1318945)) (node (lf 140200551866551) (lf 8486367067296275890234) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 130854635290686) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 7969885235038023893014) (lf 81000834017446539126980612)) (node (lf 11745419427) (lf 1116992773615435804) (lf 8191291225207982391364) (lf 11745419427)) (node (lf 56630151028807) (lf 1053958874459881544) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 6493992579054663139336) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 16644472971) (lf 7231916398394055458848) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 1116998272247398444) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 126459139752038) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762365821102) (lf 6272568601973985820684) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119307280490633) (lf 123154631229526) (lf 7305703377987562766374) (lf 119307280490633)) (node (lf 135801968320663) (lf 136355146793066) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 1117021365884239974) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 8781587004781436207116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 7231844335302459260950) (lf 9463472261)) (node (lf 88521223381137) (lf 1117004867975086104) (lf 936853188446388286) (lf 88521223381137)) (node (lf 175926222913568) (lf 1080989267377651770) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144037465621479630) (lf 6493884492663606050824) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1187975) (lf 837753102903230488) (lf 7453205266386399789082) (lf 1187975)) (node (lf 12416491657) (lf 8043681221830785957916) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 8855446071655795523656) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974501) (lf 828759097586614280) (lf 1974501) (lf 1974501))) (node (node (lf 117110136348821) (lf 136351656796214) (lf 8191210140623480274976) (lf 117110136348821)) (node (lf 62126769446957) (lf 8855473077860397006892) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 1035951066443415638) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 6272613637970259607564) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 1144037459983581280) (lf 7969876236634862157862) (lf 85232590957989897410068490)) (node (lf 136901614297241) (lf 8265006136212335362102) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232775720983) (lf 87970325725196) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 7231817312605183361044) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3375457) (lf 7674593214670058078230) (lf 1237127)) (node (lf 2886000675) (lf 8265123213309972791320) (lf 972888582535184458) (lf 2886000675)) (node (lf 15235326147) (lf 1117004870659440704) (lf 15235326147) (lf 15235326147)) (node (lf 15101321433) (lf 7674512142180183867400) (lf 15101321433) (lf 15101321433))) (node (node (lf 2214731789) (lf 1143997877564981272) (lf 1071957876719599642) (lf 2214731789)) (node (lf 129204361732267) (lf 136353670201372) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614601) (lf 1008918473160179788) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411765419) (lf 7305766411889671651336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 100615985504407) (lf 1144019867797536832) (lf 7453232293481722200100) (lf 100615985504407)) (node (lf 16174817457) (lf 1080973873812209736) (lf 16174817457) (lf 16174817457)) (node (lf 16040714443) (lf 1117015867520712794) (lf 16040714443) (lf 16040714443)) (node (lf 136905708208312) (lf 7453232280287582666764) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1279039888305635348) (lf 1116978479695626264) (lf 882806693443436586) (lf 1279039888305635348)) (node (lf 172627285327898) (lf 125358554136630) (lf 172627285327898) (lf 172627285327898)) (node (lf 136903762026649) (lf 118757322850326) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178789) (lf 7305658332095684329492) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 7969849205141493235732) (lf 548883)) (node (lf 6375858207) (lf 8264961083723387158552) (lf 855785096081817648) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 8855473083357955145782) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843419) (lf 122057602613296) (lf 1843419) (lf 1843419))) (node (node (lf 614411) (lf 3441009) (lf 1071957876451164182) (lf 614411)) (node (lf 15369347237) (lf 9371999915328597213208) (lf 7969930293024530235454) (lf 15369347237)) (node (lf 125907840311429) (lf 1117024661869035584) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 6272613635771236352008) (lf 15369789637) (lf 15369789637))) (node (node (lf 1204243) (lf 1080958477897957420) (lf 7969732118148251156512) (lf 1204243)) (node (lf 95119232770189) (lf 136351522848812) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206375243971) (lf 126458065109078) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090799) (lf 8781587002582412951560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84122774184073) (lf 14228217942) (lf 7453367401470543560740) (lf 84122774184073)) (node (lf 101167217803412) (lf 1144034164200161370) (lf 101167217803412) (lf 101167217803412)) (node (lf 123709085573321) (lf 9372026976508780085344) (lf 123709085573321) (lf 123709085573321)) (node (lf 3350935) (lf 7674701295563557027852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3522881) (lf 8191291198819703324692) (lf 1597603)) (node (lf 53328528777233) (lf 7527172385566955733016) (lf 7453376415266868084784) (lf 53328528777233)) (node (lf 140200551833759) (lf 1117002671233499194) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 114362765934666) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 95118293049477) (lf 3539327) (lf 8191264178321450680342) (lf 95118293049477)) (node (lf 15503581351) (lf 9371783744745506291740) (lf 8781587036667273412678) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 981894675970048072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 828753600028393480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182728842672787832836) (lf 864791193341919286) (lf 7969786161343779700768) (lf 10182728842672787832836)) (node (lf 7449468967) (lf 1117002670293975084) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104460) (lf 139653279285374) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 7305586270103599759372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119309428072601) (lf 131950455947350) (lf 909828290939273254) (lf 119309428072601)) (node (lf 9076626847213796245654) (lf 7379535399074901999670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368595) (lf 1117024664687607914) (lf 14564368595) (lf 14564368595)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 7969714098252183502870) (lf 10000375941)) (node (lf 106113677861009) (lf 1035944472729141272) (lf 891820490707484740) (lf 106113677861009)) (node (lf 869299194036617376) (lf 9371981919621785370682) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144037465621381278) (lf 7674476113383164837896) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1302667) (lf 83571944112152) (lf 7453232287984164061210) (lf 1302667)) (node (lf 1450121) (lf 8855337961075482624028) (lf 1450121) (lf 1450121)) (node (lf 48933166964745) (lf 1144039663100477512) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081609) (lf 7453277314084833198088) (lf 16712081609) (lf 16712081609))) (node (node (lf 7822230220957885309074) (lf 116560715931706) (lf 8191237162221244547104) (lf 7822230220957885309074)) (node (lf 11216124835161333678096) (lf 1144050656337707052) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302214727) (lf 126459138850902) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7231844329804901122060) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 136354877988966) (lf 7969885243834116915238) (lf 120409073901723)) (node (lf 12416622745) (lf 8855301946572114755638) (lf 12416622745) (lf 12416622745)) (node (lf 1540282755513507862) (lf 108861046964236) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3424537) (lf 828750302298767380) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 7305676347593705472022) (lf 40133852274697)) (node (lf 11476983971) (lf 9371927857734559154200) (lf 1071971072872398928) (lf 11476983971)) (node (lf 14161633475) (lf 1144019866924793920) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 5903633718300100444168) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473609) (lf 85770967367708) (lf 7674728324857902694426) (lf 3288473609)) (node (lf 102816082649251) (lf 1144000075715493916) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564270277) (lf 1026940575498846284) (lf 14564270277) (lf 14564270277)) (node (lf 130857655943338) (lf 8191210127429340741640) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 819742003801809030) (lf 1008916276754251848) (lf 828759099465662500) (lf 819742003801809030)) (node (lf 12550840499) (lf 136353133527116) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 9371981937213971415130) (lf 1712209) (lf 1712209)) (node (lf 210015244632126) (lf 7969759128750899150860) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 86322065875085) (lf 7379472332187444281368) (lf 972878685991010346) (lf 86322065875085)) (node (lf 855786745484361882) (lf 1144030865799495734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903761928345) (lf 122056126218266) (lf 136903761928345) (lf 136903761928345)) (node (lf 3162407) (lf 7231889370199221420052) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 7969876226739257507860) (lf 1138821)) (node (lf 14966595743) (lf 954865385784950808) (lf 936849889374634032) (lf 14966595743)) (node (lf 140200686117051) (lf 1117021362663014454) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843413) (lf 14497022040) (lf 1843413) (lf 1843413))) (node (node (lf 1663115) (lf 3539313) (lf 8191210135125922136086) (lf 1663115)) (node (lf 125906229502117) (lf 774704903586414620) (lf 8781623061066245931070) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 7231844327605877866504) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 105565196968000) (lf 7453232291282698944544) (lf 10134659219)) (node (lf 96768634470540) (lf 8043600165833586163756) (lf 96768634470540) (lf 96768634470540)) (node (lf 129207314800843) (lf 139652204838998) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 6272559594774731063308) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 101715631349911) (lf 128657088667754) (lf 7674755351953225105444) (lf 101715631349911)) (node (lf 101717107957911) (lf 126459139489894) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906966728) (lf 136354878750822) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3383707) (lf 7674737324360576057356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 828747003898052630) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 1026930676404387864) (lf 7969903263730184568880) (lf 87046200935750735069642768)) (node (lf 9371810785588751483038) (lf 1008922877246570554) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451407) (lf 130855843250256) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 7527046280383705464964) (lf 112159246352395) (lf 8191327228716233981974) (lf 7527046280383705464964)) (node (lf 12416508069) (lf 1026926278626246684) (lf 8191327260602071187536) (lf 12416508069)) (node (lf 127007083520195) (lf 1080973869248593992) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581))) (node (node (lf 117110136283283) (lf 100064618528822) (lf 891813892027105312) (lf 117110136283283)) (node (lf 16040468655) (lf 116559775973420) (lf 16040468655) (lf 16040468655)) (node (lf 13758980293) (lf 136355147055210) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792661942320) (lf 6125012663782550487052) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7969822190145161576584) (lf 1008926172627337306) (lf 1071957877524906022) (lf 7969822190145161576584)) (node (lf 12416639157) (lf 1026922981836144694) (lf 12416639157) (lf 12416639157)) (node (lf 14295916693) (lf 82472499068936) (lf 14295916693) (lf 14295916693)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 7305649325995941199894) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 1144030863786229784) (lf 999906881764573252) (lf 8264866511433774596240)) (node (lf 106115221553312) (lf 954873085050814528) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690018337) (lf 5903624711100845686792) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433735) (lf 1008889888475185176) (lf 7453277323980437848090) (lf 1433735)) (node (lf 32438747504683) (lf 8486421093999130017820) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852041) (lf 8855491107652069310536) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117024664420122824) (lf 882806691161735176) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 8191246169420499304480) (lf 1237015)) (node (lf 12953460911) (lf 900825490670551104) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 1080992560946430038) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 7969714092754625363980) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539944263818) (lf 136355549110384) (lf 7969930279830390702118) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 8633977046484216512566) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348761) (lf 12349243412) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 7674566191972782178324) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205143286557491204) (lf 3391851) (lf 7231916392896497319958) (lf 9740205143286557491204)) (node (lf 1315075282931302404) (lf 8855446045267516456984) (lf 7305793463174249873470) (lf 1315075282931302404)) (node (lf 42336097181763) (lf 8634085138372831739968) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709622460577) (lf 7305586267904576503816) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5436219409) (lf 125354795687964) (lf 8191264180520473935898) (lf 5436219409)) (node (lf 6862972516324592599178) (lf 8634085118581622439964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013001) (lf 1117015866581188684) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856929895) (lf 7969876220142187741192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13745439023113) (lf 1080973870792310856) (lf 7969786163542802956324) (lf 13745439023113)) (node (lf 12282388643) (lf 126458065748070) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 1144050659424714842) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204310257855) (lf 7453277316283856453644) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805813389) (lf 8043555118842196099096) (lf 7674701312056231444522) (lf 10805813389)) (node (lf 102816283967642) (lf 8634058111277509328950) (lf 102816283967642) (lf 102816283967642)) (node (lf 1117012018828214424) (lf 111061412429856) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3309863) (lf 7305703368091958116372) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 891813891221798932) (lf 155653)) (node (lf 4228128799) (lf 1116987275788779544) (lf 7453376411968333201450) (lf 4228128799)) (node (lf 35738356211743) (lf 8855446061760190873654) (lf 35738356211743) (lf 35738356211743)) (node (lf 190221820584010) (lf 12349390886) (lf 190221820584010) (lf 190221820584010))) (node (node (lf 13490069641) (lf 3211631) (lf 855785094336987158) (lf 13490069641)) (node (lf 11611185315) (lf 136354743910424) (lf 7453376422963449479230) (lf 11611185315)) (node (lf 117111747289283) (lf 136354744238144) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 5903651732698609958920) (lf 15369789603) (lf 15369789603))) (node (node (lf 10805715081) (lf 918828891312324652) (lf 6272631663363885400096) (lf 10805715081)) (node (lf 1417261) (lf 1117019161894895644) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1117021364139409484) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 8191246156226359771144) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 18143619751945) (lf 981896878281670732) (lf 972878685588357156) (lf 18143619751945)) (node (lf 101716973740181) (lf 126455917625430) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 1144039664711090272) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203706269886) (lf 891813890684928012) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335431) (lf 3309887) (lf 8191246162823429537812) (lf 1335431)) (node (lf 14966579351) (lf 9371783742546483036184) (lf 7453340386469849055280) (lf 14966579351)) (node (lf 140200686117023) (lf 7379562422871689527354) (lf 140200686117023) (lf 140200686117023)) (node (lf 1679517) (lf 114361960628286) (lf 1679517) (lf 1679517))) (node (node (lf 42334217805837) (lf 3416479) (lf 8191237156723686408214) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 136351522717724) (lf 8191246189211708604484) (lf 10847144907794593103878)) (node (lf 47833655337027) (lf 116561655021640) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577847527) (lf 8191075019440519381000) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 15302295563) (lf 7305676353091263610912) (lf 12013723795)) (node (lf 3288719399) (lf 7084387488397454164012) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 136354073313370) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9372026984762366017742) (lf 5682272791614206427148) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954912905) (lf 119855827861590) (lf 7453250308979743342630) (lf 88520954912905)) (node (lf 100617327796375) (lf 1080990366486626406) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609772716176) (lf 136355549839472) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293449) (lf 8781559983183671934988) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 6272613643467817746454) (lf 4630618117)) (node (lf 106113677910173) (lf 8265060162915189489688) (lf 882809992917844030) (lf 106113677910173)) (node (lf 175926223028272) (lf 1026943872825819194) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862815) (lf 6051162634893771505672) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 647215) (lf 702645114081869848) (lf 828750302701420570) (lf 647215)) (node (lf 1368201) (lf 7527172387765978988572) (lf 1368201) (lf 1368201)) (node (lf 1035941177349128326) (lf 9371927884122838220872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892553) (lf 7453250292487068925960) (lf 1892553) (lf 1892553))) (node (node (lf 117110136316053) (lf 1035927978913873974) (lf 1071957877122252832) (lf 117110136316053)) (node (lf 16040452263) (lf 1117012565898772524) (lf 16040452263) (lf 16040452263)) (node (lf 13758931085) (lf 1080983764853276758) (lf 13758931085) (lf 13758931085)) (node (lf 16174948529) (lf 7453178237092054122508) (lf 16174948529) (lf 16174948529))) (node (node (lf 85231410240267290920763402) (lf 1035951068658057312) (lf 7305793449980110340134) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 7379562420672666271798) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295802005) (lf 114358336749576) (lf 14295802005) (lf 14295802005)) (node (lf 3293461) (lf 6272586620770541846548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3277151) (lf 7231871356900223533078) (lf 319495)) (node (lf 1335331) (lf 1080947480969527320) (lf 999907981276201030) (lf 1335331)) (node (lf 13356277955) (lf 1117002671636152384) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 7231790284410349322248) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7600842271574581133446) (lf 136349643497496) (lf 936849887898239002) (lf 7600842271574581133446)) (node (lf 90068884532267570048622602) (lf 1008922875233304604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490512069) (lf 1144050658216755272) (lf 13490512069) (lf 13490512069)) (node (lf 199018785882154) (lf 999900281473581064) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 84023517546408279848181766) (lf 900825487650652224) (lf 8191291205416773091360) (lf 84023517546408279848181766)) (node (lf 106114751766673) (lf 981894682009878600) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 139654620758102) (lf 16040730831) (lf 16040730831)) (node (lf 16712130777) (lf 7969732107153134878732) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888236557) (lf 8486204919017992585240) (lf 7453277332776530870314) (lf 18143888236557)) (node (lf 34638576050203) (lf 9371864823832450269238) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 107762206408726) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211553) (lf 7453223277486374420500) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 999900282278887444) (lf 286731)) (node (lf 6375596059) (lf 6863008534118911098904) (lf 8191264189316566958122) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 1080989267109216310) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070875) (lf 118758665027626) (lf 14967070875) (lf 14967070875))) (node (node (lf 106507) (lf 3342703) (lf 936849887629803542) (lf 106507)) (node (lf 125906229436579) (lf 9371981900930087698456) (lf 8781541996272953114686) (lf 125906229436579)) (node (lf 117111478853765) (lf 9371981922920320254016) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442819) (lf 7674539163777948139528) (lf 15772442819) (lf 15772442819))) (node (node (lf 14027071633) (lf 1008900883859898412) (lf 7231862355198526914592) (lf 14027071633)) (node (lf 26941055082509) (lf 9371999917527620468764) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 119860995244118) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090855) (lf 8781559980984648679432) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10330573015638421454868) (lf 1080976070084001868) (lf 7674701308757696561188) (lf 10330573015638421454868)) (node (lf 101167217918100) (lf 125358956773466) (lf 101167217918100) (lf 101167217918100)) (node (lf 101553901350691461298487312) (lf 1117021365481586784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195139) (lf 999900281742016524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3440961) (lf 8191264177221939052564) (lf 1597579)) (node (lf 53328528793629) (lf 8855301930079440338968) (lf 7453367408067613327408) (lf 53328528793629)) (node (lf 140200551866543) (lf 1116998273186922554) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 111063962566726) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81000834017453136398098442) (lf 3441023) (lf 8191246163922941165590) (lf 81000834017453136398098442)) (node (lf 12282290339) (lf 9371765730346996776988) (lf 8191327254005001420868) (lf 12282290339)) (node (lf 56630687899719) (lf 1080980472224153672) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 828752500516749320) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 139650057429118) (lf 7305703374689027883040) (lf 1220629)) (node (lf 4228243499) (lf 9371810775139363586092) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 128658163007594) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762097385646) (lf 6493929530858903093260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 119309428007061) (lf 15301959766) (lf 7453277330577507614758) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 136355549446256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569923) (lf 9371999958209550696550) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 8191327223218675843084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 7305631311597431685142) (lf 10000343173)) (node (lf 106113677893785) (lf 9371864807339775852568) (lf 972881985465417790) (lf 106113677893785)) (node (lf 106115691389089) (lf 136354744188986) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708908190) (lf 828739306377019400) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1302673) (lf 900803497418096664) (lf 7674566195271317061658) (lf 1302673)) (node (lf 1515685) (lf 8265042150715703230492) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 1117015866312753224) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711983305) (lf 7010555456314998652936) (lf 16711983305) (lf 16711983305))) (node (node (lf 117110136283269) (lf 1144014369970962486) (lf 7305793446681575456800) (lf 117110136283269)) (node (lf 11215908654132681342992) (lf 1117019162968637484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465223) (lf 1080987063388209238) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 6493974566855176880140) (lf 2023603) (lf 2023603))) (node (node (lf 102815008792731) (lf 16644866183) (lf 8781532975879558823974) (lf 102815008792731)) (node (lf 12953526453) (lf 1026926280371077174) (lf 12953526453) (lf 12953526453)) (node (lf 48934106488855) (lf 93467883945996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 7305604288900155785236) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3408225) (lf 7969741119849947774998) (lf 1368199)) (node (lf 11476967587) (lf 1026940572009185304) (lf 999910180299456586) (lf 11476967587)) (node (lf 13624729795) (lf 125358554218560) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 7969660047360073564168) (lf 15101321425) (lf 15101321425))) (node (node (lf 3288473613) (lf 819740903416971292) (lf 7453340374375221149722) (lf 3288473613)) (node (lf 102815948431523) (lf 1144030864054665244) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270279) (lf 1080976068271849548) (lf 14564270279) (lf 14564270279)) (node (lf 129207851638955) (lf 7453340364479616499720) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6715326495144419672198) (lf 116561655423048) (lf 828755800930730020) (lf 6715326495144419672198)) (node (lf 16174686353) (lf 136352865091656) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 9371954915616207143002) (lf 14966972615) (lf 14966972615)) (node (lf 2089087) (lf 7674593209172499939340) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305635340) (lf 9371648634557661675544) (lf 891813892698193962) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 1035944474742407222) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930377) (lf 93468823470106) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195173) (lf 7453232284685629177876) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 7305793440084505690132) (lf 548899)) (node (lf 10805829787) (lf 1116992773347000344) (lf 882806693846089776) (lf 10805829787)) (node (lf 106115691405495) (lf 1117019163639726134) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794261) (lf 13154844740) (lf 1794261) (lf 1794261))) (node (node (lf 1155211) (lf 3457393) (lf 7305766419586253045782) (lf 1155211)) (node (lf 12148056197) (lf 1117024659184680984) (lf 8191291221909447508030) (lf 12148056197)) (node (lf 125908377182341) (lf 1144050657679884352) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 6493974564656153624584) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 136350985707564) (lf 6494001599448057430048) (lf 1543675923)) (node (lf 97318390243469) (lf 6863008545114027376684) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 128657088397398) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735783) (lf 8191327221019652587528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094462613) (lf 119860995645530) (lf 7674737337554715590692) (lf 101715094462613)) (node (lf 1499191) (lf 125359359426656) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 1144050659827368032) (lf 114912724066449) (lf 114912724066449)) (node (lf 3449251) (lf 7969849200743446724620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 8781587009179482718228) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 954873082366459928) (lf 7674737344151785357360) (lf 53330676293661)) (node (lf 7084410014100092207262) (lf 9371846811632964010042) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825498701903) (lf 122059347443786) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 112711552966797) (lf 83571943604235) (lf 8781559988681230073878) (lf 112711552966797)) (node (lf 15503646887) (lf 7379562406379015110684) (lf 8191327255104513048646) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 1008916274136924232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128805) (lf 7231871349203642138632) (lf 16175128805) (lf 16175128805))) (node (node (lf 99516071190675) (lf 900819990092513334) (lf 8191147090228696973344) (lf 99516071190675)) (node (lf 7449600047) (lf 8265060173910305767468) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 1080990368634110054) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723713616) (lf 7453160222693544607756) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6789122479188201341064) (lf 16644104278) (lf 936849888703545382) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 954865387798216758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 1144050660498456682) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 6493929535256949604372) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 8191075027137100775446) (lf 11074117765)) (node (lf 123708011454617) (lf 1053958871238656024) (lf 909834889216999492) (lf 123708011454617)) (node (lf 106115624272048) (lf 1117024661466382394) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144036915530023070) (lf 7969624018563054534664) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1433739) (lf 83572212547608) (lf 828755800259641370) (lf 1433739)) (node (lf 1515657) (lf 1117002669220233244) (lf 1515657) (lf 1515657)) (node (lf 48933703852101) (lf 8634112164368642523208) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040049) (lf 7674638242969750470664) (lf 2040049) (lf 2040049))) (node (node (lf 7822230218758660702340) (lf 102263910219834) (lf 7453376406470775062560) (lf 7822230218758660702340)) (node (lf 11216124835161333661712) (lf 125356540854326) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6375989323) (lf 131956697071702) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 7305631306099873546252) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120409073868947) (lf 136355146457194) (lf 7674755353052736733222) (lf 120409073868947)) (node (lf 16711622837) (lf 1116998272918487094) (lf 16711622837) (lf 16711622837)) (node (lf 1540279456911376406) (lf 111060070252556) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3162395) (lf 7010483405318030360596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 7453250300183650320406) (lf 9739988966106397196292)) (node (lf 12013887651) (lf 1026943870544117784) (lf 999917876880851032) (lf 12013887651)) (node (lf 15235375299) (lf 8486484164185122619456) (lf 15235375299) (lf 15235375299)) (node (lf 15101272273) (lf 6493929528659879837704) (lf 15101272273) (lf 15101272273))) (node (node (lf 5435957257) (lf 85771235803164) (lf 7453376403172240179226) (lf 5435957257)) (node (lf 129204361715875) (lf 9371927859933582409756) (lf 129204361715875) (lf 129204361715875)) (node (lf 119310502109321) (lf 1117012568046256204) (lf 119310502109321) (lf 119310502109321)) (node (lf 129207784521898) (lf 7305793433487435923464) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 819742003734659206) (lf 125357748445256) (lf 7305703376888051138596) (lf 819742003734659206)) (node (lf 12148170915) (lf 1144026467618766924) (lf 12148170915) (lf 12148170915)) (node (lf 44535523156041) (lf 9371999951612480929882) (lf 44535523156041) (lf 44535523156041)) (node (lf 210015244501054) (lf 828759097855049740) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 10537361557) (lf 7527046284777389129752) (lf 999900283755282474) (lf 10537361557)) (node (lf 104466155454634) (lf 1008906378532274230) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117015867454554312) (lf 12349341728) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211559) (lf 7453250299084138692628) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3162431) (lf 8781532965983954173972) (lf 1204357)) (node (lf 10671579287) (lf 837753099346460696) (lf 972878686393663536) (lf 10671579287)) (node (lf 106115691372719) (lf 9371999931821271629878) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843405) (lf 14899675230) (lf 1843405) (lf 1843405))) (node (node (lf 1155085) (lf 3252619) (lf 7305793441184017317910) (lf 1155085)) (node (lf 125905692565637) (lf 8043555121041219354652) (lf 8781650082664010203198) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 8486421118188385828936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 196819964190790) (lf 7305631303900850290696) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 10403094675) (lf 109963243479112) (lf 7674593220167616217120) (lf 10403094675)) (node (lf 95119165653132) (lf 8486322023603420708908) (lf 95119165653132) (lf 95119165653132)) (node (lf 129207314768067) (lf 1008926177526284378) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 828743704692031500) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307817394327) (lf 131955623551088) (lf 7969903257133114802212) (lf 119307817394327)) (node (lf 105015777091735) (lf 128658162745450) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265082710607389065360) (lf 1144040764491153510) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 7969885229540465754124) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 7231817313704694988822) (lf 2483101701)) (node (lf 87046201075363972919820304) (lf 8633977029991542095896) (lf 8191264192615101841456) (lf 87046201075363972919820304)) (node (lf 9371810785588483047582) (lf 125358554169402) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105784551419033653416149022) (lf 130856782774366) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7527046286980976582794) (lf 9060401163) (lf 8781623039076013375510) (lf 7527046286980976582794)) (node (lf 11208532105) (lf 8486367050803601473564) (lf 8781623070961850581072) (lf 11208532105)) (node (lf 927851487757353094) (lf 136352864321608) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712081639) (lf 7969741112153366380552) (lf 16712081639) (lf 16712081639))) (node (node (lf 99516339658901) (lf 100064886964278) (lf 909828290536620064) (lf 99516339658901)) (node (lf 11745452199) (lf 125358554054700) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 136355549708400) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723467824) (lf 6272586616372495335436) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7969822190145161560200) (lf 1053962168901124186) (lf 7453340380972290916390) (lf 7969822190145161560200)) (node (lf 101717107974297) (lf 8486340043499488362550) (lf 101717107974297) (lf 101717107974297)) (node (lf 117112149942421) (lf 87970057289736) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 7453160227091591118868) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 7453223278585886048278) (lf 13221798021)) (node (lf 8265006124671624773784) (lf 981868287690981400) (lf 1071964475802632260) (lf 8265006124671624773784)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 6051198663690790535176) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695879) (lf 1008889888743620632) (lf 855785094605422618) (lf 1695879)) (node (lf 32438613270563) (lf 8855355975473992138780) (lf 32438613270563) (lf 32438613270563)) (node (lf 12101460473106039095364) (lf 1117021363870974024) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1925227) (lf 891813890416492552) (lf 1925227) (lf 1925227))) (node (node (lf 47832447000599) (lf 1053944576715079738) (lf 7674755349754201849888) (lf 47832447000599)) (node (lf 16174686383) (lf 105565196566592) (lf 16174686383) (lf 16174686383)) (node (lf 7449862223) (lf 136355146186838) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 8191075021639542636556) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618171440365453450) (lf 6346382606463792283672) (lf 8191291208715307974694) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 8855337975369133785142) (lf 136902151184537) (lf 136902151184537)) (node (lf 48934106505241) (lf 108861583835156) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293467) (lf 7969714097152671875092) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205143287027277830) (lf 3441003) (lf 7305703369191469744150) (lf 9740205143287027277830)) (node (lf 160531650748450) (lf 1117015863091527704) (lf 7453367415764194721854) (lf 160531650748450)) (node (lf 11953832472922519257092) (lf 1117015865775882304) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976446263456) (lf 7453160220494521352200) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 7969930273233320935450) (lf 9731940489)) (node (lf 8633859947400709554314) (lf 1117015863359963164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 9371954907919625748556) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574827) (lf 8191237149027105013768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48929945346069) (lf 136352864723016) (lf 882806693040783396) (lf 48929945346069)) (node (lf 12282388627) (lf 16644735156) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 1035953273654001760) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773386943) (lf 7674638245168773726220) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537312397) (lf 8264916047727113371672) (lf 8191210146121038413866) (lf 10537312397)) (node (lf 855786745484361882) (lf 8855419040162426601526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454455960) (lf 114359947362336) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162411) (lf 7453277320681902964756) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 909828289731313684) (lf 286725)) (node (lf 6375612447) (lf 9371720692151699734552) (lf 7674737340853250474026) (lf 6375612447)) (node (lf 69823350956087) (lf 1117015865104793654) (lf 69823350956087) (lf 69823350956087)) (node (lf 190221820583962) (lf 111061815083046) (lf 190221820583962) (lf 190221820583962))) (node (node (lf 13490135177) (lf 3244399) (lf 882806692101259286) (lf 13490135177)) (node (lf 12148056227) (lf 1144039659879251992) (lf 7674737351848366751806) (lf 12148056227)) (node (lf 125907840311491) (lf 1144039662563606592) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 828747002958528520) (lf 15772475619) (lf 15772475619))) (node (node (lf 11879456905) (lf 116559776407596) (lf 6493992592248802672672) (lf 11879456905)) (node (lf 26941055131685) (lf 9371981903129110954012) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 9371999943915899535436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 7674755336560062316552) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 48930482233365) (lf 1008918475777507404) (lf 999900283352629284) (lf 48930482233365)) (node (lf 99517816152213) (lf 16644472918) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 8855473106447699329120) (lf 53331750363153) (lf 53331750363153)) (node (lf 1148553160883421374) (lf 909828289194442764) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597575) (lf 3350935) (lf 8781541973183208931348) (lf 1597575)) (node (lf 14966841503) (lf 864774697110732824) (lf 7969849220534656024624) (lf 14966841503)) (node (lf 105015911309487) (lf 864793388808405050) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008926177527169180) (lf 118760007204926) (lf 1008926177527169180) (lf 1008926177527169180))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 7453376400973216923670) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 6863008536317934354460) (lf 7674755369545411149892) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 1008922878186094664) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911047) (lf 8781370829800298774536) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 16644472967) (lf 7453250305681208459296) (lf 14161207443)) (node (lf 4228259887) (lf 1116994973712465964) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 125359359688800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762366017710) (lf 5903633720499123699724) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715631349909) (lf 119856096297046) (lf 7010555472807673069606) (lf 101715631349909)) (node (lf 105015642742935) (lf 136354878357606) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 1144046262049292400) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7969930265536739541004) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 6493974572352735019030) (lf 2483200005)) (node (lf 106113677910169) (lf 1026932875427676184) (lf 891817192172601406) (lf 106113677910169)) (node (lf 175926223028256) (lf 1117015865373229114) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612367) (lf 6124949611188743929864) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81605370723245044590002182) (lf 98966248153112) (lf 7010483408616565243930) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 954873082634895388) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 1026943873765343304) (lf 1646665) (lf 1646665)) (node (lf 16712081637) (lf 7674611221371986198536) (lf 16712081637) (lf 16712081637))) (node (node (lf 99516339626117) (lf 1080963975187660854) (lf 7674701306558673305632) (lf 99516339626117)) (node (lf 16040583343) (lf 1117015864433705004) (lf 16040583343) (lf 16040583343)) (node (lf 936861435992506508) (lf 136354072313942) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 6051252709085342334988) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590831888008332066826) (lf 1080987064931844192) (lf 7453367402570055188518) (lf 85232590831888008332066826)) (node (lf 12416639129) (lf 864791189785149494) (lf 12416639129) (lf 12416639129)) (node (lf 972894631594852500) (lf 122054918258696) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162391) (lf 828747003763834900) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3318163) (lf 7305658333195195957270) (lf 581639)) (node (lf 2617548835) (lf 136349643096088) (lf 1071965575314260038) (lf 2617548835)) (node (lf 13624713411) (lf 9371846814931498893376) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 7305577260705321746440) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187857) (lf 136349643530264) (lf 972878684917268506) (lf 1187857)) (node (lf 90068884532267569981440010) (lf 125358553923612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311039013063) (lf 125358554316876) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407411962059) (lf 1071957875511640072) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517546408279781031942) (lf 136352327852096) (lf 8191327234213792120864) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 125357748813896) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893198023) (lf 8486511200076538052698) (lf 13893198023) (lf 13893198023)) (node (lf 16712130745) (lf 8781388846397831544844) (lf 16712130745) (lf 16712130745))) (node (node (lf 15944730714125) (lf 8633778871607937433624) (lf 7969786166841337839658) (lf 15944730714125)) (node (lf 172627486793770) (lf 116560447062070) (lf 172627486793770) (lf 172627486793770)) (node (lf 136903762026697) (lf 111060741341206) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244321) (lf 7674584206371291693076) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 1071957876316946452) (lf 548875)) (node (lf 4228112407) (lf 7084369463003828371480) (lf 8781559999676346351658) (lf 4228112407)) (node (lf 96114251527134608856825886) (lf 136354744156214) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066955) (lf 104465416306736) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 221195) (lf 3375473) (lf 972878684648833046) (lf 221195)) (node (lf 12148121765) (lf 8855491081263790243864) (lf 7674755366246876266558) (lf 12148121765)) (node (lf 125907571875973) (lf 8855491103254022799424) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 7969687068957837836296) (lf 15772442787) (lf 15772442787))) (node (node (lf 14027202705) (lf 1035922481624170540) (lf 7453223284083444187168) (lf 14027202705)) (node (lf 97318390292645) (lf 1117024659453116444) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 123159530176598) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 7969930263337716285448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573011789929414664) (lf 136353133191244) (lf 7969849213937586257956) (lf 10330573011789929414664)) (node (lf 828761849185206420) (lf 1035947773143072858) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912858317001) (lf 9371999954911015813216) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227907) (lf 1071957875780075532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3473729) (lf 8781559987581718446100) (lf 1335443)) (node (lf 35736342732825) (lf 1116998270905221144) (lf 7674728336952530599984) (lf 35736342732825)) (node (lf 140200551866527) (lf 1026930678686089274) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701915) (lf 114362497499206) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 95118293082253) (lf 3473791) (lf 7674755344256643710998) (lf 95118293082253)) (node (lf 15503515811) (lf 7084387479601361141788) (lf 7969930297422576746566) (lf 15503515811)) (node (lf 56630151012419) (lf 136353670561864) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941383) (lf 7453223270889304653832) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 15944596496403) (lf 837769595577647158) (lf 7453277327278972731424) (lf 15944596496403)) (node (lf 7449468971) (lf 954873083708637228) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 131956697890928) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372022478413690945710) (lf 828744804203675660) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715631349897) (lf 126452897726550) (lf 882806693175001126) (lf 101715631349897)) (node (lf 9076653869361651925158) (lf 139654621200510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 1117024664419172454) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 5903633724897170210836) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 7453205264187376533526) (lf 11074084997)) (node (lf 123705863938201) (lf 116558433796120) (lf 999903583229689918) (lf 123705863938201)) (node (lf 106115691323553) (lf 1144039662160953402) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479582) (lf 7231754255613330292744) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1433745) (lf 918817895927611416) (lf 7453223280784909303834) (lf 1433745)) (node (lf 1351817) (lf 1026930676672823324) (lf 1351817) (lf 1351817)) (node (lf 48933703852103) (lf 9371954905720602493000) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 7231916385199915925512) (lf 2040037) (lf 2040037))) (node (node (lf 6641530511650192507012) (lf 1144014370239397942) (lf 7674728328156437577760) (lf 6641530511650192507012)) (node (lf 11216124826914795126800) (lf 1117021361991925804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 136354475016278) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 828750301761896460) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 16644866187) (lf 7453376409769309945894) (lf 120407060603027)) (node (lf 106115288703129) (lf 8486367065097252634678) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232641372183) (lf 96766418878476) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 7453178241490100633620) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3440993) (lf 6494019608349008805910) (lf 1630343)) (node (lf 12013838499) (lf 8855419023669752184856) (lf 972891881070067792) (lf 12013838499)) (node (lf 14161600707) (lf 136353670496320) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 8191020976244990836744) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435957261) (lf 116558702632988) (lf 7969849208440028119066) (lf 5435957261)) (node (lf 129204227498147) (lf 1008892084881113116) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013061) (lf 136353132757068) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857656139978) (lf 7674701293364533772296) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 711652314142883974) (lf 109960223178824) (lf 7453250307880231714852) (lf 711652314142883974)) (node (lf 8855301943827497320592) (lf 1035940076561678412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714439) (lf 1035953273251348570) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 828755799320117260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397525) (lf 6715389545532692463640) (lf 909828291207708714) (lf 88521223397525)) (node (lf 105015911276699) (lf 1080980471016194102) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622395033) (lf 111061009776666) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227941) (lf 7674593213570546450452) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 7453367392674450538516) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 9371765728147973521432) (lf 891813893100847152) (lf 10805829783)) (node (lf 106115691405487) (lf 9371981917422762115126) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794253) (lf 13557497930) (lf 1794253) (lf 1794253))) (node (node (lf 1269899) (lf 3482023) (lf 7453340372176197894166) (lf 1269899)) (node (lf 15369412773) (lf 9372026936926361485336) (lf 8781587032269226901566) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 954875284610973768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909249589412) (lf 828750301493461000) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1812111379) (lf 1144008872681259052) (lf 7231871362397781671968) (lf 1812111379)) (node (lf 792728653582860428) (lf 7084369473998944649260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416439491) (lf 131955623329878) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192058031) (lf 8781623031379431981064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280507029) (lf 123159530528864) (lf 7969885242734605287460) (lf 119307280507029)) (node (lf 34638307581975) (lf 136354475704416) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353741) (lf 1053968771943579750) (lf 132506252353741) (lf 132506252353741)) (node (lf 3482023) (lf 8191210129628363997196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3227973) (lf 8191327227616722354196) (lf 1089541)) (node (lf 53330676293657) (lf 900803494129762328) (lf 7969885249331675054128) (lf 53330676293657)) (node (lf 9371810785588751548590) (lf 1117004870256787514) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 52232909938767) (lf 118761215164496) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 6346382602072256233604) (lf 100064618266635) (lf 7969930271034297679894) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 954868684588318748) (lf 8781650087062056714310) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 125357748043848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999717) (lf 7305658325498614562824) (lf 16711999717) (lf 16711999717))) (node (node (lf 117108257235091) (lf 116560447463478) (lf 855785095008075808) (lf 117108257235091)) (node (lf 11879702699) (lf 8855355984270085161004) (lf 11879702699) (lf 11879702699)) (node (lf 14027432139) (lf 136354878619750) (lf 14027432139) (lf 14027432139)) (node (lf 202317723713584) (lf 7674521151578461880332) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7969714099905612644488) (lf 139647305891926) (lf 972878685722574886) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 837769592020877366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530389) (lf 1144050660901109872) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 6272631657866327261206) (lf 13221601413)) (node (lf 123708011454609) (lf 1080980469002928152) (lf 936856486981271620) (lf 123708011454609)) (node (lf 106115624272032) (lf 1144050657277231162) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843297) (lf 8190984947447971807240) (lf 1843297) (lf 1843297))) (node (node (lf 1695883) (lf 981868290710913048) (lf 7453250302382673575962) (lf 1695883)) (node (lf 828759099600830600) (lf 9371846795140289593372) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 8855473093253559795784) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974473) (lf 7969786148149640167432) (lf 1974473) (lf 1974473))) (node (node (lf 7822230220957683957892) (lf 981886982677020730) (lf 7674737335355692335136) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 900822192135667770) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 16644866134) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 7453205258689818394636) (lf 17114800375) (lf 17114800375))) (node (node (lf 6862900449933387776138) (lf 1144042957541720170) (lf 7969903258232626429990) (lf 6862900449933387776138)) (node (lf 136901614280857) (lf 9371810780636921724982) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777753) (lf 114358605185036) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7305631310497920057364) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760533807327459983364) (lf 3408231) (lf 8191120063133374562326) (lf 79791760533807327459983364)) (node (lf 15235113123) (lf 8486511163792654336024) (lf 1071975470918910040) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1117012567240949824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 828744803935240200) (lf 15101272225) (lf 15101272225))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 7674737332057157451802) (lf 3288604689)) (node (lf 129205167055019) (lf 1026943870812553244) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490495625) (lf 9371927886321861476428) (lf 13490495625) (lf 13490495625)) (node (lf 1071985919098699946) (lf 7453367386077380771848) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1253401) (lf 125357748478024) (lf 7453277329477995986980) (lf 1253401)) (node (lf 12148170899) (lf 123159530864736) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1117024663613866074) (lf 62127843434573) (lf 62127843434573)) (node (lf 140204310388959) (lf 7231916387398939181068) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223348365) (lf 954857689203441688) (lf 1071957877793341482) (lf 88521223348365)) (node (lf 104466155454618) (lf 1080963973643943990) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008925627771322520) (lf 104464342564896) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227943) (lf 828759098391920660) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3211583) (lf 7453376399873705295892) (lf 1335429)) (node (lf 12819095707) (lf 1026922979822878744) (lf 999900284157935664) (lf 12819095707)) (node (lf 106115691372703) (lf 1117024661197946934) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843357) (lf 15973417070) (lf 1843357) (lf 1843357))) (node (node (lf 24740957921293) (lf 3449251) (lf 7453367393773962166294) (lf 24740957921293)) (node (lf 8412526040113556504708) (lf 1116987276057215004) (lf 7453376426261984362564) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 8633995070778330677320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 196819964190758) (lf 7453205256490795139080) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 12013707411) (lf 14228553863) (lf 7969741125347505913888) (lf 12013707411)) (node (lf 96768634421388) (lf 8855256905078282829868) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043708269824413548682) (lf 125358957035610) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485263) (lf 7010429357724455305228) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 101715094462601) (lf 16644735111) (lf 7969930278730879074340) (lf 101715094462601)) (node (lf 101717107859607) (lf 131956697628784) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 1080992568731107434) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211529) (lf 7674755338759085572108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 7305604289999667413014) (lf 4630585349)) (node (lf 87046201075363972919787536) (lf 8855337958876459368472) (lf 8781560002974881234992) (lf 87046201075363972919787536)) (node (lf 9371806279240076607646) (lf 1080980471284629562) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 105785658228184424395685918) (lf 5460866824533992112136) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 7527046286980775231620) (lf 119856096296967) (lf 8781650060673777647638) (lf 7527046286980775231620)) (node (lf 1368229) (lf 8633941003393546321948) (lf 8781650096957661364312) (lf 1368229)) (node (lf 8486430125394151096454) (lf 1144024264971305032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974503) (lf 6494019600652427411464) (lf 1974503) (lf 1974503))) (node (node (lf 117108525703317) (lf 981884783653765174) (lf 936849888300892192) (lf 117108525703317)) (node (lf 12819226795) (lf 1080980470345105452) (lf 12819226795) (lf 12819226795)) (node (lf 14027432133) (lf 1144046260975550576) (lf 14027432133) (lf 14027432133)) (node (lf 16175194321) (lf 828747003226963980) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 1080983766665396314) (lf 7674701309857208188966) (lf 1269787)) (node (lf 136901614297269) (lf 8633913996089433210934) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564368581) (lf 104462731952136) (lf 14564368581) (lf 14564368581)) (node (lf 3178773) (lf 7674521155976508391444) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3440987) (lf 7674584207470803320854) (lf 1105927)) (node (lf 8265006124671624773776) (lf 1008889885857857560) (lf 909835988728627270) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 1026930679088742464) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 6124985639985762959368) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433759) (lf 125354527252504) (lf 882806692369694746) (lf 1433759)) (node (lf 58827831877675) (lf 1117004868243521564) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101460473106039078920) (lf 9371999941716876279880) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076604459) (lf 909828288926007304) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47832447049751) (lf 1080966174479351866) (lf 8191264183819008819232) (lf 47832447049751)) (node (lf 12953460909) (lf 136352328220736) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 1144042956669141078) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 828752500785184780) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043618172539877081226) (lf 7379400274593406222360) (lf 8191327237512327004198) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 1117002670965063734) (lf 16711622809) (lf 16711622809)) (node (lf 53332287234073) (lf 114359142055956) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 8191075026037589147668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9731907717) (lf 3457387) (lf 7453277321781414592534) (lf 9731907717)) (node (lf 1315075282931302404) (lf 9371954879332323426328) (lf 7674728344649111994430) (lf 1315075282931302404)) (node (lf 112713432342723) (lf 9371954901322555981888) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 7674521149379438624776) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715085) (lf 136349911965724) (lf 8191291202118238208026) (lf 10805715085)) (node (lf 8633913991695816810634) (lf 9371954881531346681884) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270217) (lf 1035953272311824460) (lf 14564270217) (lf 14564270217)) (node (lf 69826572574823) (lf 7453376393276635529224) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619768329) (lf 1144024265575612488) (lf 891813892295540772) (lf 18143619768329)) (node (lf 12550824099) (lf 119858847760470) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 1053967672163516512) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204243271902) (lf 7969786150348663422988) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 720662262378037388) (lf 1026915283241369624) (lf 8781505956480817807402) (lf 720662262378037388)) (node (lf 1564735) (lf 9371927874227233570870) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 118757993938976) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3195179) (lf 7674638249566820237332) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 936849887495585812) (lf 548869)) (node (lf 2080595991) (lf 125356406407192) (lf 7674755355251759988778) (lf 2080595991)) (node (lf 69823216705591) (lf 9371954895824997842998) (lf 69823216705591) (lf 69823216705591)) (node (lf 190221619118106) (lf 104465013653546) (lf 190221619118106) (lf 190221619118106))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 891813891356016662) (lf 7379382255801213173892)) (node (lf 15369281699) (lf 8855473066865280729112) (lf 7969885257028256448574) (lf 15369281699)) (node (lf 125908377182403) (lf 8634112159970596012096) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 7231817306008113594376) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940553) (lf 94567328825388) (lf 828752502127362080) (lf 14026940553)) (node (lf 26941055131661) (lf 8855491083462813499420) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1117024662674341964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 7969903241739952013320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48929945329673) (lf 1008918476045942860) (lf 1071957877390688292) (lf 48929945329673)) (node (lf 101716973625493) (lf 139650057355350) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843385361) (lf 9371981940512506298464) (lf 62127843385361) (lf 62127843385361)) (node (lf 3162371) (lf 936849886958714892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3375425) (lf 7674755343157132083220) (lf 1204363)) (node (lf 8191210140627843104918) (lf 1026926278357811224) (lf 8191210149419573297200) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 1026926280639512634) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 122058542137406) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 7674737329858134196246) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 7084369465202851627036) (lf 7969930296323065118788) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 125358554284104) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 6272631650169745866760) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013756563) (lf 16644472843) (lf 828759099197227040) (lf 12013756563)) (node (lf 7449485359) (lf 9371783753541599313964) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 136354475966560) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 6051207673089068548108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307817394325) (lf 123154362794070) (lf 7231916401692590342182) (lf 119307817394325)) (node (lf 135802505322647) (lf 1144040761269928038) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916739) (lf 139654621593726) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 8191291194421656813580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 828750302432985110) (lf 4630683653)) (node (lf 123705863954585) (lf 8855355973274968883224) (lf 909831590682116158) (lf 123705863954585)) (node (lf 1441187619047604256) (lf 9371954898024021098554) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612319) (lf 6272523563778688778248) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1187979) (lf 819738704393715736) (lf 7305631313796454940698) (lf 1187979)) (node (lf 1450149) (lf 900805693153017884) (lf 1450149) (lf 1450149)) (node (lf 44535120453701) (lf 8634085142770878251080) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112393) (lf 7969759126551875895304) (lf 16175112393) (lf 16175112393))) (node (node (lf 117108525670533) (lf 136351656763446) (lf 7969849211738563002400) (lf 117108525670533)) (node (lf 1450033) (lf 136354744074284) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1144034160575987798) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 6125039685380314759180) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 136354475335776) (lf 7674728331454972461094) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 8043645207327418089526) (lf 16711622839) (lf 16711622839)) (node (lf 52232775721031) (lf 81373255860236) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122439) (lf 3342687) (lf 7453232285785140805654) (lf 1122439)) (node (lf 2885984291) (lf 1143997876692238360) (lf 936859785516154954) (lf 2885984291)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 7453151213295266594824) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1140957193) (lf 1143997877296545816) (lf 999900282681540634) (lf 1140957193)) (node (lf 102816082665643) (lf 1080980469271363612) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 136353670594636) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962027) (lf 7231979435594699227144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 100615582834835) (lf 136352327884864) (lf 8781623044573571514400) (lf 100615582834835)) (node (lf 12953460881) (lf 1035937877538422856) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 8855446081551400173658) (lf 14966972619) (lf 14966972619)) (node (lf 16711884985) (lf 7231871351402665394188) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143888187405) (lf 8855139800492854706200) (lf 855785095679164458) (lf 18143888187405)) (node (lf 172627486793754) (lf 981901279213862966) (lf 172627486793754) (lf 172627486793754)) (node (lf 119311307448473) (lf 114359276273686) (lf 119311307448473) (lf 119311307448473)) (node (lf 3277089) (lf 7231871355800711905300) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 7674701299961603538964) (lf 286739)) (node (lf 6375596055) (lf 954863186761662488) (lf 8191327239711350259754) (lf 6375596055)) (node (lf 96114251527134608588390430) (lf 1144039661892517942) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999919527894007962) (lf 111062486171696) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 352267) (lf 3408241) (lf 999900282413105174) (lf 352267)) (node (lf 11611185285) (lf 1117021360649748504) (lf 7969903271426765963326) (lf 11611185285)) (node (lf 125908377247941) (lf 1117021363334103104) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 6125039683181291503624) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7674638256168252833928) (lf 1053936880133685292) (lf 7674584212968361459744) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 1144050655263965212) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 15302557782) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090831) (lf 8191291192222633558024) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954929301) (lf 14228185174) (lf 8191210142822503530532) (lf 88520954929301)) (node (lf 99517749035156) (lf 136354073051226) (lf 99517749035156) (lf 99517749035156)) (node (lf 132505178595533) (lf 1117024664016519264) (lf 132505178595533) (lf 132505178595533)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3506497) (lf 7969930269934786052116) (lf 1597587)) (node (lf 53328528777241) (lf 9371810764144247308312) (lf 7969876242132420296752) (lf 53328528777241)) (node (lf 140200551833775) (lf 8855337977568157040698) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001999) (lf 122059079008326) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112711552868493) (lf 3506559) (lf 7969903249436533407766) (lf 112711552868493)) (node (lf 12282355879) (lf 1116994972638724124) (lf 8191291226307494019142) (lf 12282355879)) (node (lf 56630687883331) (lf 1144030867007455304) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 7969732104954111623176) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182728842672787832836) (lf 864791193073483830) (lf 7674638256163890004000) (lf 10182728842672787832836)) (node (lf 4228243495) (lf 1026930677746565164) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 16644866260) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7231799293808627335180) (lf 1974385) (lf 1974385))) (node (node (lf 119307817394313) (lf 128652189450326) (lf 891813892429758502) (lf 119307817394313)) (node (lf 9076653869361651925142) (lf 7084387493895012302902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 981901281160872082) (lf 1144050660230021222) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293453) (lf 6051207677487115059220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 7674566193072293806102) (lf 13221568645)) (node (lf 106113677893777) (lf 1008922874964869144) (lf 1071961177267748926) (lf 106113677893777)) (node (lf 106115288670369) (lf 8855473085556978401338) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161129118) (lf 7453115184498247565320) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1695889) (lf 116558434230296) (lf 7305658335394219212826) (lf 1695889)) (node (lf 1515697) (lf 8633977032190565351452) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 136354744303688) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876169) (lf 7305703361494888349704) (lf 1876169) (lf 1876169))) (node (node (lf 7822122132367603810436) (lf 900822189384204346) (lf 7969876233336327274528) (lf 7822122132367603810436)) (node (lf 91882494649641645491191824) (lf 1117024660526858284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449747535) (lf 1144037459110920278) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 139653278687358) (lf 7674737338654227218470) (lf 120409073885339)) (node (lf 136902151184565) (lf 8633941017687197483062) (lf 136902151184565) (lf 136902151184565)) (node (lf 1540282755513507910) (lf 104463000387596) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3326231) (lf 6272613642368306118676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3490145) (lf 828755799991205910) (lf 1122313)) (node (lf 15235063971) (lf 1117012564556595224) (lf 999913478834339920) (lf 15235063971)) (node (lf 15235342531) (lf 136352327450688) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 8781316786604770230280) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 2214731785) (lf 116558702665756) (lf 7305793443383040573466) (lf 2214731785)) (node (lf 129205167038635) (lf 136349911531548) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399365) (lf 1144026463994560588) (lf 14027399365) (lf 14027399365)) (node (lf 130857656139946) (lf 7969849198544423469064) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 819738705199775878) (lf 981894678989979720) (lf 7969759141945038684196) (lf 819738705199775878)) (node (lf 12282405043) (lf 1080976072835465292) (lf 12282405043) (lf 12282405043)) (node (lf 16040845519) (lf 136354744451162) (lf 16040845519) (lf 16040845519)) (node (lf 210015244632158) (lf 7453250294686092181516) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 88521223397517) (lf 6862963498122637312024) (lf 936849888971980842) (lf 88521223397517)) (node (lf 105015911211163) (lf 136353670414390) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930329) (lf 114359544709146) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309861) (lf 8781397857995132813332) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 7674728321559367811092) (lf 1106053)) (node (lf 12819112095) (lf 7084387477402337886232) (lf 909828291610361904) (lf 12819112095)) (node (lf 106115691405471) (lf 8855491097756464660534) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794205) (lf 13960151120) (lf 1794205) (lf 1794205))) (node (node (lf 1400971) (lf 3506545) (lf 7969849206241004863510) (lf 1400971)) (node (lf 99517413499013) (lf 1144050654995529752) (lf 8191327250706466537534) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 918844280918343752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7010483398720960593928) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 100067638829110) (lf 7305658338692754096160) (lf 1812127763)) (node (lf 96768634470564) (lf 954863188103839788) (lf 96768634470564) (lf 96768634470564)) (node (lf 129206509461699) (lf 16644735062) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485287) (lf 5534689831825006821388) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88520954929289) (lf 15302557835) (lf 8191246171619522560036) (lf 88520954929289)) (node (lf 170428463505430) (lf 1144037462735044704) (lf 170428463505430) (lf 170428463505430)) (node (lf 123709085524113) (lf 1080990369707851878) (lf 123709085524113) (lf 123709085524113)) (node (lf 3514795) (lf 7453376395475658784780) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3162439) (lf 6272586621870053474326) (lf 872488965)) (node (lf 87045020344130017658339344) (lf 8265042148516679974936) (lf 7674755358550294872112) (lf 87045020344130017658339344)) (node (lf 9371810785588751548574) (lf 116560715497530) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 69825364451415) (lf 122059750096976) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7526974222789667537028) (lf 105562176487435) (lf 8191291199919214952470) (lf 7526974222789667537028)) (node (lf 11879637157) (lf 864776896133988380) (lf 8191327257303536304202) (lf 11879637157)) (node (lf 113812943986883) (lf 1053952271081717832) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504023753) (lf 7453232278088559411208) (lf 15504023753) (lf 15504023753))) (node (node (lf 99516339626131) (lf 116560447496246) (lf 882806692772347936) (lf 99516339626131)) (node (lf 12819243183) (lf 1117004869317263404) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 1144040763417411686) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792661942320) (lf 7969669056758351577100) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7969822186296669536392) (lf 1008926172358901850) (lf 999900283486847014) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 8043618185729653817398) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916741) (lf 81372987424776) (lf 14295916741) (lf 14295916741)) (node (lf 3260687) (lf 7231799298206673846292) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 6493992586751244533782) (lf 11074183301)) (node (lf 7084274890716363292816) (lf 136353670168600) (lf 972885284000301124) (lf 7084274890716363292816)) (node (lf 106115624206496) (lf 7527172407557188288576) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690018385) (lf 5534689829625983565832) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1302663) (lf 981868290979348504) (lf 7305703371390492999706) (lf 1302663)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 9371981927318366765128) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040009) (lf 855785093397463048) (lf 2040009) (lf 2040009))) (node (node (lf 7822230220957885309060) (lf 1008908580441292858) (lf 7969885240535582031904) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 136351925567546) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 1144040757645852758) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7674566187574735667212) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 136355549077616) (lf 8191264187117543702566) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 1026930678417653814) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 122055186694156) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 7453205263087864905748) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205138888510980100) (lf 3424615) (lf 828759098526138390) (lf 9740205138888510980100)) (node (lf 8338730055520019054755) (lf 8634085116382599184408) (lf 1071978769453793374) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1026943873228472384) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 7231799291609604079624) (lf 15101206689) (lf 15101206689))) (node (node (lf 5436088337) (lf 1008892087766876188) (lf 7674755346455666966554) (lf 5436088337)) (node (lf 129205167022243) (lf 8486511165991677591580) (lf 129205167022243) (lf 129205167022243)) (node (lf 14564335817) (lf 1026943874033778764) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768341) (lf 1035937874518523976) (lf 7674638258362913259556) (lf 18143619768341)) (node (lf 12550856883) (lf 15302557876) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 9372026973210245202010) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204310388927) (lf 7305703363693911605260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805813397) (lf 774702704563159064) (lf 7453340383171314171946) (lf 10805813397)) (node (lf 104466155389082) (lf 1144014369366655030) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117015867454554264) (lf 108862389141536) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 7231916391796985692180) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 7674737328758622568468) (lf 1597573)) (node (lf 14966579355) (lf 8855274908481676066840) (lf 1071957878195994672) (lf 14966579355)) (node (lf 140200686117047) (lf 9372026953419035902006) (lf 140200686117047) (lf 140200686117047)) (node (lf 1745101) (lf 107764890763326) (lf 1745101) (lf 1745101))) (node (node (lf 42333143965709) (lf 3187075) (lf 7674728322658879438870) (lf 42333143965709)) (node (lf 30239724199971) (lf 9371720694350722990108) (lf 7674737355146901635140) (lf 30239724199971)) (node (lf 8412670172896167501956) (lf 1117004871196311624) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911075) (lf 7674566185375712411656) (lf 16040911075) (lf 16040911075))) (node (node (lf 14161191059) (lf 12080701526) (lf 828755800662294560) (lf 14161191059)) (node (lf 1433647) (lf 1116992774689177644) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 1035947775290556506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485231) (lf 7305577262904345001996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307280507017) (lf 16644735115) (lf 8191291207615796346916) (lf 119307280507017)) (node (lf 105015642841255) (lf 16644866228) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609906966672) (lf 136355147186282) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227913) (lf 7969903243938975268876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 7453178242589612261398) (lf 1409392645)) (node (lf 87046201075363972785569808) (lf 1117002668951797784) (lf 7969930285327948841008) (lf 87046201075363972785569808)) (node (lf 1581121) (lf 136353670447162) (lf 1581121) (lf 1581121)) (node (lf 140202833862875) (lf 5682227753418909384712) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 385055) (lf 123154362793995) (lf 6051252716781923729434) (lf 385055)) (node (lf 1450151) (lf 1116998271173656604) (lf 1450151) (lf 1450151)) (node (lf 1035937878814244998) (lf 8265123239698251857992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16711999689) (lf 828755799051681800) (lf 16711999689) (lf 16711999689))) (node (node (lf 99516071190661) (lf 1008906381149601846) (lf 972878685319921696) (lf 99516071190661)) (node (lf 16040452267) (lf 136353670332460) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 139654621462654) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194289) (lf 7010456379322219577356) (lf 16175194289) (lf 16175194289))) (node (node (lf 32437539397651) (lf 136354072715354) (lf 7969849215037097885734) (lf 32437539397651)) (node (lf 12953526455) (lf 8855274924974350483510) (lf 12953526455) (lf 12953526455)) (node (lf 14564368533) (lf 108860778528776) (lf 14564368533) (lf 14564368533)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3473755) (lf 7969732112650693017622) (lf 73735)) (node (lf 8265006124671624741008) (lf 125354526818328) (lf 936857586492899398) (lf 8265006124671624741008)) (node (lf 5033730115) (lf 8486403099391829803072) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 6493920521460625080328) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1695903) (lf 1035911486239457304) (lf 891813891624452122) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 9371864809538799108124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 1117024662405906504) (lf 114912455614661) (lf 114912455614661)) (node (lf 199018987479114) (lf 936849886690279432) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 84022336846697872777953286) (lf 136351925231674) (lf 8781559994178788212768) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 918844287226576968) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 136355548889174) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 7453223273088327909388) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 702645110525100056) (lf 828759099868315690) (lf 1286173)) (node (lf 9150449853405433594008) (lf 9371846809433940754486) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123709622493385) (lf 87970996813846) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391773) (lf 828752501322055700) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10268778629) (lf 3539307) (lf 7674638250666331865110) (lf 10268778629)) (node (lf 160531180961796) (lf 1035953268822163480) (lf 7969876249829001691198) (lf 160531180961796)) (node (lf 117111478853827) (lf 1035953271506518080) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 7969669054559328321544) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456909) (lf 1144000076588236828) (lf 8191327230915257237530) (lf 11879456909)) (node (lf 8633913990596238000266) (lf 1080989265364385820) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 136354744336460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856897103) (lf 7674737322161552801800) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 48930482233367) (lf 116561923891276) (lf 909828290805055524) (lf 48930482233367)) (node (lf 12550824083) (lf 123157382692950) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 1080989269927788640) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204243271870) (lf 855785093665898508) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846491) (lf 8486276976612030644248) (lf 7453367404769078444074) (lf 2214846491)) (node (lf 35738356244535) (lf 1026943872557383734) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 122056528871456) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 855785094202769428) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p35782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183c200875107e22ef2a21c3952111213e412884ea883227c3e95409864603ac9aa8307281150fe089817702bd50f610a80e2a59f025c967543b867e1cb2a1cc06305454e460339390a86f03e42a680c48f6f1edc06253f580c64fd260fc6f9183d2ab6086856101c520fe41f80a8954b2a942028aaca86b0d64071543386b6038a41bc8370f35226644c883310621122a09c05f282550c60ef8256a85f0f141d6542d86060d2aa15c00500e54df69be80c4a8530ca49aa54279072211e4508846a84b025c19a80e28a430264290542382120962a10c1c111854dfe062937f02c1507e1d2843c8a4b0264292407b80f64edc11e541b84120234a0d541d872a4d8aa0dc117072a4ec2a0cc2e5001e070aa08d4110a49505e01b80a8a82b4ed43ff541386a24bec9aa5411804a038a3ddc7bb0189503e02f817d02c150362e693b0a8171ec40625359a6b20a8a9fbd3f70189502605293d7a7ae1fe2a00c05f2801501e1f1840aa80b4ed4404540380be01eaa00c03b00e54ffe0be80ef06464d8a9fec05f26e54fee2208350a6c7017c9c588650ff20a84007800526c54e2e02f87a30f9a4e2a9bed37d05494fe63b6840ea7ef1edc410c88710414fd608b8207011e0f8c1ca81c327c24fce9c087d6a6d3005406293690f154fc64328802a7df03842d053ed80d2088c0b653eb841202349f553bf82324efa420c82510814fae20581c310464fa643287da907f20fc06253e78f6603129f2d3b7046d4f8e9da87aaa7c3045c0af46058c5218129efc33708710b7e04782de9027228c40953dd910e20029edc0a527b3200c9ebc8650f5d0c4e04980ff06264e9a3c4c78910a54cb622981a508ad216e451885a90234cb440853d58f7203129e9c2cb06394be63fd92f906954e8e13493a326a94f4622187998f3220429e7c2b707594f363188772a797087421e53c9858e114a9e3c45926f303f49bc53c58ac6038a9e1c56f0c9d4f0607d8790a697032c068934aa77f01a4110839b02d506b60d6844b0206095a9dec89f0ff54eee04780c526fa4d529dcc89b0fe94ede3f293b591361e7a9d5c06327554ece32a823aa7630184062937f02c9229e4538810a75f042c33c825ea75b037c21e53858ffa4e141a652f580964bd29d5c03900e51ea645087a8a6a34d441a653a982024e9e02980b4a74b023c031826927264e8e17093a18fe64e7e45087fca6fb4df43fa539d80c64e4a582c1ff03c60314053883f8f62227c3d347f181d60c2c1a647918126012405a478f8df62c123c4c0c50f221eea003c7f10ff21e243c7879b107e001a3dac7b50189001e0038076a737031425987b51077226c41d539984424e5e034839b02e14e563fc8865107d4e4e13482a2a72313ec0434c4f85ba313a9c7c0e3004e05b29c6c11726f54e2e039800302bd4e26052834b270f1ea49c2c8a1100d4e0e04c855d01c54dee9bd80c4a703226c3e4537f8f924df644d87b4a6f71edc979815e90171e3c4054007800e12ca9bcc09303ea4d2a9bbc89f0f894dd6030803b01de05f49b9c073269f03149a7879aa6e3221c3ec535fa6be1fc29b7c20702bd4db644f87f0a6d722843ea4837913e20da9b4c8a10f654d9e226843883b302540ec5365823205aa3e5c7cb110e1fda9b1c15f00e64d863e2935f913e1e6a3dfc8a10f7d4d5e04b9356a6bb1e3c3fc535b915221e64518878a6b31fe4062878f0f714d5e19e82fc83bb02540ee535584d20a820eec12103b94d4e1a59351818a20149a7c89f0f614d361638458a697014405a5349819a10f2449c8ad0e6a1e563ca8892a68f0a549804437812a077221ac43701ba10d29a2c0df08714d0e389877ea683094499fc36708b14cf61178660a67707040f453398956173a99bc36f07154cd611284392667038432853318eb20f0c3b4482784da00ca3ccc799104d1e5e4378797105e1112997c13b26554cb63cc88270889203641388a710194cae1b8932987aa0e2a993c3d1264b0dc40a1838aa5631bf425592b0a647056c1cb532187b21da298fc7550efd2186085845890332184438881890b3229c42c47938f26203c1cb531d8ea64c6e016802f0d1d4c6613a833f05f54c5e2ec931582b61742989c33d05f14c4619d82fa914b1dbc39985a3914a229c44645998b32033c2d1530f803600bc24b530d87ea0fe4985c09704d60cf417d530988320fd2982c61926094c1e30d930584b6096410b8452a6070e1408e814ca6030f2c1c452ff8232053297ec34d25f71fc497cc89f1009206e44f881aa5ef033c06f8258897701b425d52f580ce040c0d18086a5e7221c3e552f186e20e22137c0d501b600ca136c26d04de1d4a977c06d0aca12ea976c7550c914bae3b381b10bf94ba60818215032e095a973c11f0b5d4b962b092e38432192a970c02f08ce11a40aa83850ea54b7e0818215032e0962279c10300ce06bc2798086a5bb063c96dc119029d098606480d704b9096e13080cb04b54b663aa8768a5af15842d052d582120db2968c3390e55193604c846525a1137e2af806d09be118c25e46498c9a037c32452d3843219c42b0864ea5a314cc2ae851ca59f0cfc17e52cd84e20be22cbc5030c0d16462c8859701c54b2e45388a4a593169c2d48032a58f0d2439d52c587fe0f92961c27106760ad2960c6290c054afe2bf858319f1) (ReplayFast.packedGroup 6 0x10fc116863703be44b491d81030432095a274c325234643448338f69011e08241f18061022e03ac18382e30ffa200c45088650f66201c3ed80c50386077c0f181e522323fac08181a325ea0d2c21f82570432475ca1b855723a613a48e64eeb8f723bac858c2d323d93bae1928eeb207e0e54134808f00c64d543fa889b0ffe0b841829095a19a0b248704eeb84d2023c19283e305ca1ffc44d87f500c60c949aa82d317792fe61048063072a4f823e2c67125c91ee616991b085470a8c7104639805e187c0aa4635811a2fe2151c2a31c0915d6047809305ca0b8c1338303274e45a21a7c117041203c402f83e3011e0c941a781c90386077c2ba91d70c7205f488c80fd0c6918e610480f100be0f8c19293e10f8a227c3cd805f011e4e2c432880328560b9231ac175030211e48ea45758aea4ec40b286390f9a510c20845758c6e18d49fb8410869f017c04787d70fb2226c44387c910024f84171817d02f20c0c88c93791fd50a8e1a7809300c60cbc2ba8bbd072a40fc83e8e7b20e6023410480f107c609a417287ff0ffa200c44d88a110ca1e7c3f687f50f661f8c403881d0fb60a8c06286970a8e1ee42ff8eeb21624254826844127f610341a5872f0e021dac18183052166416c3958053019a037405a864f03be4eca84ac0f1041203f410c9095087e43ac12b8175034a4eac7dd50eb811a077c0fa81c3022a3eea84ac21901e20cbc206834b0ed60c0c32793790cde3eec857818727553bae07880c50a8e50dc31c85570ab642b420690a52166040426f8441213a413401e8077098a135c857873d0fa719e42d047b981e202340e481c70222000c08a81df00e63eec0ba8051029a0e1c82d830504f115d619780630aea3a2486c90d5207e03c40478269041a4ffc9aa936321921fd40bc889b1f9a1ffc9bc830305c115d61978063011a1f4c7044479843219bc12c43f18e8e1bca1a7c47907e217fc3dc8bbd1dd646ac8d18eb721a2419c7b48325011e0f8c02f80f10412045c01b830705c61ffc3fe880311362284432879f0f921ecc403881d0f5e0314a0b80a503be078c0f291191fd6069484a91d7069e10fc12d866f0ce247548e9818109b201d21a7c325081a0d3c3b5857525a6474a84ac0f100be0c9406294370c7218d48e9840d02c210fc0c0825b0cf24752775c395288e40fa3dcc479274211e41f8808d04121ee48d591a31d6e419c7b4832507c6017c0788117006e0c1c17187ff0ffa200c44d88a110ca1f2440e87af27c20594a038411014a05d40be81810c6e10fc0ef911923aa475c600c66f04b51ee6104808d00c60cbc3dc8ed123c641f47bc83e304d2045c073803705ca1ffc3fe889b11421e343fa87b3002a0a9c062882388b612b434b8547103f48c4261c06d09851ee61978063011a1ee43e9c3e304d20b943ff889b0fea4d523dcc32f041202342ff90731d863dbc9ff80f1224a4d8c0c09209103e1f4c104832f01e24d8c0bc8ff3030248240ba91ed27fe449401b8063011a482c41187b90cf21e049038755286e0f7c3d88387113e45b43f4894b84ca0c2c13c47b9a4161ee419780630412023412d81df1296506c2a3862b0aae15346009203240e513408584e50b41252e31a8629018a30043d8944d113e300c3d383490149208e078909504120cbc9b1818124124ffc8928063011a3bac4a58679240e50dc2a687b128364df444f85cd0d2e1e6c9018077098a135425f846323fd207e1978209011a17fc21f87b924161f4e10c866f0fa6192a3dcc117065e018c104808d212a103c40f8823113621943e487b902ca18d40625095865e18e431b941a9dd70cbc775941b0c7218ac6034eeb8c6e18a46034479a376488c87591f71dd642547c780630646023413480f1040e045c01b830705c24e943ff87fd10061a5c44d88a110ca1e343cf87b3100e1ebc00a8077018a0d340548479094215e493d928309be4a321f8d44b07e24e8686890d91e864354031832f01160c1c9d143f1a896023410494490412023419783f123c641f41f18269022e2fe60e48bc7a7ba0b921f8c3f1087e4fa47044bb7898a2ebe3b385fa963319bc3fcc2190ca11f4e03185470ad615bc9be92030d3248322b9d2f70ca10fc61978209011a0fc42b987d301e24fa458c811727fe4d8c892817503020864904866f04b6097c0ef80cf038a19443ea876b1142207420747d39d860f8c1fb8bae8ae70cbc0318209011a110458c81170ff23b0c7b7912501e24d8c01b821902ea0604904866f04b6097c0ef810b038a481c3eb87d50fa6226c450889f0f3e1ecc3d38077018a15cc05347f9865e018c104808d07c61fe258cc32f00c602348398f3307c64d5418393a105c50fc61f88bb717f22f1ca268bfb06920c6458c544d8e1a1e0aa25d44b21a20e5481f544b811a0824a239449a356468c8338f69064a0f8c08b830703920b8c9eed3dd0fb1511e104808d00c60cbc1ca907d1cf641cc79980f107c609a401b830705ca1ffc3fe880311362284432879f0f66201c3d7807300ee03141a6834b014a02a411684c50a8e1cbc2bc8527209a42b4a22c10b0b39510e4328822a7d30cbc0318209280e2f3c9aa47f9a6aa07249f487f8979f1fd444d881e976f183c3a4878087e30fc437983f70e9a183c5db8bc708022ff25ded44323610fc65fc8c1b179e)) (q (ReplayFast.packedGroup 6 0xcac20547b380be07fc078818300720784201479f80c650a23c8c11700c24dba31ac1ff271506b610b81ac8a47025c98c451f812e4c4228ec097262513ce02b93028983026428e40bd812602f205cc093017112fe04c851e897b026429142b580d60ad2180c09706010be604b82f885f7025c17d42fd812e0bf2256c09725990bfe04b82fe891301b425e416b80d205aa0b9c06902e5021e0338086816f024c05b40b5812602d205dc093017505b6034816c83af02540eb41d5812a07520edc09503b5103603684be854701b4260419383264efa0e3c46b25dd067602784f2832f01ac96140c5818a3882096d2f905c103161518197033a031486c91ab23c63de40468209065e0f8c13482e5100621943ed81c7242e04b49d0416f83264a32096c069042a06640b540c5864a031409690d11e864354864808b060e09a45e3412d841204b4031816f1d863dbc89280f1006e11040f1927b1fe6100c0ba928c88074f94039416f864a01a4134840d0f2205ba096c08d064a468c75b91191ed20f8c07881e3006e0c1c24440c5a1d611ec10a832500d2023c0628fcd21a23a247a1803900c609a4078830705c21ffc3fe880311362284432879f0fea201c3d791cd26aa0d2c0528175025a100c0b5802f23890316047847b042a0c94034820907c64d9413482e50ffe226c062816b02ea06648ff40c5864a023c1f1826905ca1ff445087b30ffe226c3fa879f0f1a018c104802f022218d49d180f1018a4e4c2a38697274e079401c801500ee12b426284bd1f2d4e9e34b85471e4200dc00a8077095a131425e901ca747399c0f28e4ea6cb023c7b48feb060e04540f282e327ba070a23dc21500d2063c9b2419d8546067486c91ab23c6023410483e3065e09a4172880310ca1f6c90b847b274344b49c58ffb03264e2c9468ffaa717023408a81e1038511ee0348215033205ac00d811108f506760cb82a3033a43548d18ec3041243ac892844124f63fcc94692e5832647b203dc65d09b201ea969c68b00654a3608c928380d205ba93dc0f1030607849f293aaa1d73bac870c19923d906760cb82a321d6067493d840d1d1243243d88fcd0dff064c870440d84d2018c0ba808f064a01a410483e3251a0b943ff87fd113622843fa87b30fc6201c40e9283032a064c934913b1dba03bc220823d27f64e4c062840d0af6196437f88a4a5070f8c104806302ea023c1928e671fae03c4220823d27f603149c9840d0af61bfc31988a4a4f70c9475b90d1223203c410483e308821f547f58193236106760349283033a3a2486487b124f63f323fdc051029a4d2c1c383168f63110410180f104d2018c04783250126060c9d5879b0f3e227c44d87b10ff61f9440480c505c208f411b93fb06060c142bd81df219a4ea487b419d80d24a3493d819ca51b0c94047826907c60b943fe88a10f661ffc44d87f50f3e1e341048063022a18d40f08e9d01e200e40629393002a01dc2a3869708b6129426284bd22a50676192808f04d20f8c17287fd1142207440387b30ffe226c3fa820900c601a47338fd701e21104062939327f610342a386970e5e1bfc3b5902d0e56033406e819d02d54a0e19280691d6e434488c80f104120f8c22087d51fd649ee08c816e8fab060c0f087d5046d43ae0478325032e0a8c87582691dd605d40cc818f23fe226c3ff82e507c643828ffc79f1dba40148e6c0f1275547161348063011e1ffc3fe889b11421e343cf87f50f66005403b9393018a129426286970a8e12f4879447b81fa024c31a81df08f543ae1518eeb216706648d84eeb842a05c6034817097f303f4049847b816e186c12c419d8222006c1f1808f064a024c17286350ffa077c45080b5100e50b20cbc1970339071e04681110232070c0f28ffa833b0b4c90b4197854611ec8588325011e09a40cb81c7033a3d0c8648307178f0b843fe88a1100e1f620cec269064a06747c2913b01d60c1c0f188348f23044408c86350f22078c0f08f208f233d540f28fd6833b09a40ce8307060a0b247af419d833a0c9404783e305ca1ff445088070ffe226c3f687d91eaa03ac41a81e50f22012c7eb4835811e0f8c172880310ca1ebc31a800301491f6619287d88f23077c7aa81e51fae04640a68387221a010413c41c7838e0b4c87041c784d2023c031832504120f8c17287fd1006228443287b30fc61f6c3c88635038e044408a82d3064a01a4802913b032203d4220823b02d60314111862b24d51e4607d81df0f220c0c16987fd1142201c192913b0fb303d4220834a8faf0b843fe88031142219440387af0696029421f9430832f01a40cb821502e118d6047820907c62f1c0e1447b864a468c868820907c611ec88c844101ea0f8c192863523611f5604787e70fc6221c45088010faa506231ac08f059245a4133830525f20b9223dc08f00d208540cb816b005a009c00d8111024604647f5847b1ed203ac183803f03ca12269ed82e288f701a40cb8103010e11ec96f861b016d11ee2628103011e077c0e187d70fb2226c443883510020b941718013000a099c181916901720b24293838b053a122423d91c485470a8c31a87c985a6491a31aceeb21b246ac8f1907d011a08241f1811700c60cbc134839505ca18d43ff87fd1006226c45088650f9220743ed8bf902ca501c20881c302ea) (q (ReplayFast.packedGroup 6 0x419c9cf843f0e624f9c88c843aa2ff40ac0078e21237647547eb817522fd47fe0ef81c4a2ff07ec8bf51b1860a46c28bfc051016a45fc18b51d78ece0f7a8eac17502f241349cc913aa38b08840b851bba056388489d826723630b2c886517f870e014c05b861f02ad457e2a791198a9a457c3bd915ca0573884702800f2056446470a516d84da0a7288cc175223140b62b68463091140ae8b68e1522fe014c07e80f104d20c8422581a5033206c481587f326ba4e7c3d182e1239a500c8b483032052136405c853f204d40ae07e821701e209a40318321011e0a849ce83930d2e46243cd879d277a1efc17082e506060f8405a843303be0d148158115007204ba815d4411f7640b4103811710ce07142a7855b0bfe409c3e2902aa31303c48e6940322d240a426c84d1204e137c80e517f84ce45fc0d28fe2a2db446470a516981e24734039803d2029099e0788321060a099a88cc0fd21f3085c22590eb84be187412b4fe39fc60c147004fe381e209a4190826705c23f8c3ff93b5239938867108dc0a1c31dec21c50d1868a1df2859c0e1086542c61109095823205aa833c321270a0b827f5c46309c6126a7c7c77b0ca13de63bd834508753da6016812307160a723e5c79f0f961e4275bc34501c538861698e1497f31a4c24d47ad822e07fc3d587a70f5a4e04a2087e702be070c11b839307c210fc219457b847a15ec1a84bc7a76a01ca41ac1ff03c200e4201481d80a2055c30f80bc84cf099c01d87fb85c2505403947d98082099c3eac0a527b20b823e4c08f060a099c09647b9821609623d8c831088911a623484670ea51bfe03993610f2115d60d28574869f186c12e416580e603163ce87bf025d003e062800f02ca43648f1922304d20cac1f18393069d18e6432865e8c670c8c250c0eb00820c2c5e3416582ca3822208c10b0b350eae9a791cc85c704640b6423b89d60a8a0b2c00f04d20c8c0b280c5072608ec7a1830705c21ffc9dc879e847709a419182e305ca0b841f183071f1d059600780c507260eac0b2800f018a0e4c20890d523ee3b0c046820909424494220887d0f6641cc7f992e5072621f4839811900a247dc078832300c647b49f6920b04760a8413284e9859645b211dc4410fee4d749b687e710424f54402840f0a9a1f643199207060608ec08081df01691286078832309d2438419180f109d208548fb8209011a0e4c2ba8ff3022a1284132916d059647b2250c2150aea3fcc01c80f10646018c15087f326ba1e8c9ea854700ee1e2c262845b094212ec901457580a207d45fc44e981fa47dc104808d0726098c839811726c605d40bc81811fe6482402881f508f22fe490580df0ff600bc1bd83b50ebe130c9018557281910460078165018a10447108269011e0c8c03183930f3e1fcc3fb935d273e1f9c41082e505c20f8c1818e89219203c43d8844110fa080c7e6840f207e4f5437f811909d2077c11d863327da43e2274c119269605b2208c26906460e4c07e84e90f3e1fcc9cf82e106060c14208918889d30e4c07e826906461e7c3f9939f05ca0b841f18303060a4334208c053076702e431180b482cb003c062839302ca0eae91190d923c60cac1f18269069f0b94171c7ff27720a82131c3ab0e960eca0b2c165216107269ca84b282cb003c19180c5072609a43cf87f3273e0b9417083050f920f8c84a400f818a0e4c86891bb234646ac1f1832b0412003c7b49365060e03ac17187ff10024e7c9f893b527024dc441088070f5e10443fa843f088244648d881a504c63adc01b8877014a077c12d816520ce085412b810b23a60d342bf807682cb045c3c881650392060431b91d50cde475a131cf6901d6468c18390d109d20b24974916903be099c41a400fa1a246ec10491a306560f8c8d580c50726024c3dc8eb701e20d3c83380690aea4464220840b0faa20747f5939f00a2046417282e304c6003c133830300664fac8b481df017a18e41c391b08aeb43441a79067216643441f18209069e419c10a81f901fa0cac12b8575087e2004410840a8fab07fc3ea407b80be01ea096c321025920d619588348c73007c31c4bc781164e22582c08b281120fe045883e9147018c9ac48a180c64df244fc0e91609227602c92e091370c8ca09400780ca001a44ac20126e9222e3119306911318849824887840250fa440c201281d21f610093fe90ef022ca0b487186524e9203bc05f00ed01ce02f807280f3017c03c407580be01d20e1c08d03850a8603182a08153022c05442e1811e0b820e2c08d0389072604681c88967019425940a581160292283c0910a0d12c603284b0896b019425a42a780c60a9a152c06305490596030816482c301840b0416380c2058a0afc06102bd14160488504814f022c05340ab811602aa172c08f05c91426048850885c7023c171486f913a21da42bc89d10ad210e44e8842901f227440747d1913a1f42428c8a310a11f7e45187de802b226c00a47ed91361fb23e0c89b0f81219e44f940a8f0f227c3c34845913e2202419c89f108920c6419883090cb21c44374863912a21f2412c8251115214e41288669007209442947fd90ca22223f7c8650fdd1fae44388628fcf221c3f3478b91421e2a3c6c8a10fd500563c680148f171e2c00a47878f0e0052201c0ef00be100a3fac3e30412) (ReplayFast.packedGroup 6 0x151c2a5845b075501e686c91e30476068483e8ffb02f200e4046820704ce045c2258217065209a403182e500f21e6c9bb936d1f461e1c0b0939d01c2116c25783ab8d2e207a172c44b042e07e407e8257075606c402a82e4875703f412b80b7036214fc172d23909ae48aa133c44b01fa085c0499237018b03cc194806300e61e6c7d1886701b23c8203dc2d3001e01ec8d190d51d860c8c04680f1018a3fcc0c99073040e045c0d0912509d205f40318265280200ec44a879b0f3a1e2c2a3937726da116c0b09439095e1a5c26192028343085c2ba40c5a1aa045401c81a1224a07840c180c48343068490381010072435408a80f1011a0c8c0318093042e112c11d9073040e05e437f91cd07261e6ca20886704ce48342ad920b0ce21f1488c825c84cf151c1a280e3087601b43bd92030aae482a0d0c0f121aa023419180630126099c89281ff03061ecc8e6843f0f36510443386350342153c2a683e1019a032c90690e12415099e07890d5011a0c8c031809301fa068411d9073040e05e41d5423b842e06649cb41a19e16152c036920282b304040fd8541016d01ee6f6807b02020564702800f103a06840c9823b02fa099c182902684cf09a419082e10ffe1fb4165905b007609f211dc19300a207fc080826704760c0c05c853f204e099c0ff80f504d2018c190808f022e0b9401e80730f364db44338787273a151c22d845d0d2e130c71542e58596464211dc0f5020209a40318321011e0b8443890670ffe4e7c34b872f276a4f9c03994030a8e00f426284a90b3a14fc151929c83433e7c0ba8f9c82b340147cb407b9bda0b9407e8e0101ca032c0668e0500c60c8404782d3001e20740ff8fbb02ea099c03d81ab02b206843cd87a10f46219c7d187e7101610fc2bd41a1a8061364165919a82b3099c165919880f705d481581ff01ca032c06683211c6208ec0ac81a100f6136421f8fe3280508ee0ba81ff01fa08ec0da502b8196033419087b3239a10fc7f1cfa30f3508ee07280cf00c60c840478fe30f364db4433939d0a961a5c11d901c9fc70394067940322d21314267901d08c612ea7ddc1ff01ca09a40318fe31f7540a601884989f77032c7cf818302fa4e5c7dd4e01825a4322172c2e5103a05d470041a1a05206847dd500582ea3814169812d1d12432413381a5033206c48668fcd207e40140298039239a044c181879d016a1efc7d0c1df025d0b9670282d3001e0ff47cb8fa11d120b947e68193207e05f413382cb21990b961348321030600e48e682670f361e74866936d277a1efc02982a105c20b9418180b507ce077c40a812f101e044c1cb4fa19f2e3814007881d03fe03d413480631f423f8e0c98e0102fa42b47f190278596416a7f1c321011e0c1401d82e120ce1ffc9cf93b527ce15e403b4e018596099c7004fd78ece17e27d0cf9d1f3f0b2c7f14f9d830605f49cc8fba9f2f3814169800f025a3a2486482170896095c2ba81df1f9a4e5c01c903f02f23d7e08980c5818a4732790c54d1e42089491d4f218a8e153c071834524793c2e2a68f0b044a482a785c5470a9e038c1a2920c9e130d143954efd8ef6194c30886509d6f151c2a6854b0a9e3c2477e8f0b044a01b475b480182c24fcc0e2462b83fe20049cf93710fce4f9c0e282390a8e17fc31586551e123886112864a9b8343442194c018de619fc346829c903b0b4c6e047fb88c6130a3f5c303017104b66fc812d1c4203c47028321001e085c3f580cd02161fec0ba82511f461e6c039881d006e06947c247fb81e209a419087fb1802499c7c28307006e0b8483387ff27e24ed43d780770afe21da600cf21042e03c413483210896064c7d187a70f363004183803710ee419c03b857f1c61300610b826900c6023c7ce8f33040e045c0c08f9f18020f8421c843307261e7c9ae93d50a9a153c7cb8fa09803023c1728801273e4dc49f381c30a9a077c6008fa09e4309a41908f211f0a0c1c7af93bd05c13c8610b82690642112c7d18f5f1e4205e49cb8f329ebf1e6c3d380f1060e00dc43b80a520ce01dc0f2857f204d1fee078826906421fec133821701e20c842258fa30f3601cca01881d006e064c7998f9d1ebe1f2c26c83870726475c7cf4fa384d24db49de82a105ca0e4c1f08432903b03c48e68073006e3c823f5c12d1c4203c470282690642003c40e87eb02ea06943fdcf85060e00dc3fd47eb842e03c413483210fae3e8c7c2821704d2018c047844b0326097c7998655040e06047cf86790cde3e747d0854d27aa1edc9ae93f10fd60a84172839302b60f8431e876b08693e8e13482170fae099c7af82cb1f093e5e3bd8fa2903b04b47108e051fae05d440e817501e209a40318321011e06640d89005060e3c847998f9f022a00e48e682070f36219c9bb936d0f0e151c0b0939d08b6172c34b84c31f2d4016134832110e20b8434b87ff276a46227ebce0504d2388400782170fae04b487c8f848faf03c4190808f060e00dc3eb481d84d20c847c29005060e4734a0a82e0825b38840788e0504d2018c190808f001e40ac8dd817523aa3f5c89d819322fe413406680cb019e0404103811722b604b41c9879f0fe64d749b5939f27aa0b842a6915f06060c148ae910d0ca60e1c40e91198bfe47fa096c193209a081c8d8826900c60c8404782e1025a)))) (q (q (ReplayFast.packedGroup 6 0x24da475c93b11d6188449b49418dae17d249dc1c1128217fc06a80d1012a192c49d86291be13f3e30c89369f8b094c22c4f49a5961dc278dcfd11f8a078c78d4f3f84b208bc861492987b224a279cc7090ffa4f5278ccf231e720e5479f494d812e253478c81e303ca3f3a78cc94d0126025c78c81e11e9143062818602a0e70b7428191f720e60e548d14fc38126025c18c4929879624a26f5c69f0ea525a60e090da902f025c04a8dea88af218c40b419988a6066422b494d8126025c04a8f3b2182079c7e1493192d22534200893092d30ffc20389689fa72704203893c9f8f026404b87ae9e9f0a3418d4f1d9f8e3c747e981e51e9d1e4e3c988aa9f8f3f1c8625389812602548618f3d03ce3f129c2c2c508b14dfe01b807527c621da9bec02701a205ca9bac70d0e893f1e7e381e71e7d3c760f081e31e392556316895484e709cc13a8752a6df1d4c13a83f8a6cb216c4358660a6c7023c19093d4a6c31944065859ea6bf509c28453598cde19429aac10d0b3d4ca603182650f0d4c662aa84610d3212d2989c11724114c46048855310cd4c1e19782110f694c1607580f51c814c0e32c865d1e1d09e61328278a5f30f34977c13f07214ba610e83ef03a94b9636d82faa5c30424969c21701c54b36084821901c54b0e92b84d524d94a762b682a2a4f71d0c2af859ca47b0cd4186923b84d60be291cc04d010d48c690680e3012a0fe2917c179030e42027f7c323064e3fba915c4d909aa4282357c6af056948a610381170385488e5e387aa8c57039c01b85750ce2166c0ef862aa41b025c19e80e2a4171e2c3ce520980c24dfa903d41505bd480e13482de979f016c019440f8d0e1d7c3a9432b865609a41ca82a7179e103a8ffc21b024205ca24fc565093d478e10e83ef067a10ca8ebc3ef0a3947563ac83bd0ed146ee42f88630df61b7a8d8c337087946ae965876ea3370b440dc489391261dc28ccc66123232194457518986ba11628bfc3d522eb04ec1c55169851a0e228afc143079a0e2a0abc11b03a905460ab801b02a145763a59328a25b1f7c4355125877a0eba88cc33d087544362b7872aa1f30f6c3b4449f88d6122224ac495003e127a87bc0550a76119424b50e18e9e1a5286cc37107f1435614c838ea1a30dc41c750cd879a0e42864c295071941f614a8390a0cf02140dd505b86de0e3281fc2ef07f140ae33f86eca04f21ac32f500586d211627fdc6830d0200ca7f9c149071d3f8e14a83889f9b0bbc3774fbb84d60bea298c091011614c27d1c35d08a514c62c085309f3f08cc0f54f9d867a0fbc9e54f978f6a002e00594389ef702442aa88669e87024c07e80e289c3118c27084ba9e43015405b4575821615d241cc7a910713c2e07980e701e23dea41bc4b3106e01da205c3250882102a77ac6850dd93b46075852d008602a2761ceb7246a135c9144eb7899613449174ead809202da744c3390e82158c393463f812a190431f80e30042075a73dc21b02420752715c5ed0cf53856093837103a9383e2208203080538261e281729c0b08341ca815e9c0303b4021852f015137b610b825e9ba708840b64bbd8d1a4b4a438c5ff0c95208e2b0865090431a3c3a9481f88de11b43a9481d8a8207e405b47ff80a205623facbbd248d1f8e23484968fb320843fa47d784ca50049af82a08fab0dbc1c4400f801e0b3c70a47c5844605aa3e0c7430b3d1ece38e877c8f5f1c34378463580d250f2315c527014d15ee073803700e515d6338825c89db089421944e987c608240e144df882e038a258c337044a2ab2257c14f02ae04741c443ab8e561ca434286f2874f117425842e58e1e038a170c11902e50b2611c80a70f521f8a11dc4690935068601b81e30805064e1d383a10ea504be2b582a2825b19fc37940c5825e1f043d5400f801e3852055d3b70471003e0078e0e80f30c243ec400f80f2003c7028323018a03d405590d51e8609a418382e10ffe4ed40968fcd032640fc1698e89006e05f4039412d81ea079c01f812c815702ac704832304d2374c01b81a0815702ac1698ec2835b14bc05340ab847606b416481ad006a05d413481ff011a03d4114832300c605dc0bf82d31c9e399c783830703c61f6402182e11d5a3bd49cf93f1070e17049f387af02a602ac013802f0a4e125c276810f1d6e3c1211dc23b035a0b261698e4f1cf600fc0c98e66847709a4191806305a6045c04680f51c9e0c1c0f1862b05c106b6134832303420b4c72741a181ea078c096c3070fa90316702832300f2003c06290d51e864324134830701d6085c17087ff27e24ed43d7812d1d1200dc039807710ee419c0ba857f0fae042c87b412d859206b486681df0fb103160968e0880f7186c24b4079801e0b4c03d91ab21b2478c7688079225a0684062823b246d099e2af84ba8477068407781ff011a099c039879d0f7e08ec83e81931ff604540f081308477023408b823a84cf0404194826900c600d401e922b0a7e02e418182e110e21ffc9cf8697276a4f9c26f9403095248c211dc32904d2018c039879b26da219c3c38823273906860c1817d1ff6064c83e40c581de07fc04981a120fa08840c98ffb007203bc0ff808d065220d4039843f0f3603140668fa28343045c04681a100760b2c8ba41a1865209a403180730f364db44338787273a) (ReplayFast.packedGroup 6 0x3b8a6f8cee102fe39d24eac9c913aa398403480671b9705dc73a49d580d227240338e94939327240be81831f6927267e88179208d270606d80c90c2a166a4dec179211526ee30f859a937305f48a049b58192036c2d0859b0e86222a4d7c06900ce3a0475181771cd926a6771908f02f2402a4d2d2630d3249da4ccd1ab10d1265e036926293271dcc31cc639115d260e2218981906222c249dc767127524be49f8235125d25fe4b888cb046a258a4aec17d03063ef24acc6210c46125a49dc6d71275254e036806900ce421c76d817d2271254646f88cb095623424a7c299129b43841c4493d80d601a41b783b092771b4c06d80c90b42385a49bc6cd093524b606d80c912fd24a60358069083e098a205c2030815001e0039438901b203422249158e9a1d4413b491184ca243e1989438921b012407d80869217007c012802b00624b242e2490984de1222483c56d091124161a0941e920714ec480c465098123fe3ae877e91f70c9c07587b4909b141c38387fd109923de047808d1d8a0fbc74548f588e61d4a479c0c9018e119402c8032831f063c0b642a786520a9a400c12502e5045e103811703c205dc40048638ad21b9423984be90bf218c42f48ef8c3a075a475c069271d1c4e389875b0ef9234e3ac83c70ed122f61dd9336902f1d7420f87808f5b085c906469fa3761a7a368c37502720e3a34fc62d0c0518be20284448bd7015405e4553a4b63b94265926487c70f8c00743f18126025c14c831a87c7024c04b835d07030a3418a42db851a0e42044c5e90ed1003e007895f001e24a404486d3120225744ab80d5018e1b5c4a785a10b06024c04b8f8723de0c1c1849219058e4602044c0890bc22542044c92912a624b49be80d501a603443b487570eaa0fc44ac872d087a25844ad87052122056c464825323361142007c92911d6022416d800f07c61da41f88381121d0f8e2f0890487031b6c06a80d301a21d5c3aa890d0e5a10f448a8705080e493a007c9290c3a4df406980d1012e003c479838111f60b741f187690eaa10f447f840723cd0f8e04b85ef1186056c83743818132025c09688f8801f24a430e80d501a2025400785ff03820e043b4875507e2194c87383e305ba26bc31b89d487c7025c04a90d28703009c00c85e10bde053c33a9388801f24a449e861d0132025c04a838107c60b74007855307e21da42f085eb0bde026404b812d26fa024c01580190936186c3088673134a260c46b815b037d0fc604c809707e1154e30889ba87c7034c06880270032025c8f3843d0c321d543b485ef0cea053c4a643818c220ff47e9875508aa1da4337878085b7022430e8929122623f430d8093012a26340518611070226fa044c08912520b6c30f8613137e244c1f1862111f90f8e4c68093012a028c1c0c1c11e790b6e044899e83431d6c9a1409d86163db2044c089013a18844c8409d813a022449482db0c26068447942db811226420d0c0d501a202544d2864b1b950276044809d0c26264204ec089125202740d082db134a24f43b48099012a025c00786010702024c79e86270056006448389a911e626bc36b80a30c5a04b44c089b509361df44cb85448703034406380950bd226a44798f3f11a50b6e4d28907012e025416e88f30382434a0d0c92901aa031c04b86210c460684369859f13320b6c48489b9137a260c16e858123dd0b6e06a80c70b3e026416d890b1222240c2c0850324cd0b6e04c809705ba47b416e8601102d06860448099012e04b44d540a18afe1cca04ec755134a26a431689b4811324a449e88eb26fa035406980990126025c04a809d0342189c04486170142264c3aa877d02b61da431085f50da21afc27b84f10e4e1b6c00781bf0c460b6a044c62703be24a449e843f26fa035406980d1018e0264049802b004e006404b8029012a05d412581fd08aa188c22c813b027a10f430b83810b5e1d543be87530ed21cfc34f85f10352167c2618727092e1b6c007855305b606fc2e680891f0506fe0df8f350a523cba16dc9870c52260a0dfc52b0a5a427a044c089012e01840ae85cd1db6039c01b807308061e6c89191170652219a0d0c09d03be24a4475843f26fa035406980d1012600ac00c8095037e1d543b482db0c2e192c7c590e70efa18844a08175049617c40fe8623132e06a424b83e302ba450407487ad03423bec787804303590f8e8298e8103fe068216dc7550ed20354068878108aa192c12586d705b3184c2fa41bf92524df406a80d301a210f432884550496025c04a90e7249a101c1f188e902b641d204ec8eb1252035406980d1012a24dc325809d0eaa10f405090e7249a101c7e981c111fd028605089b90c622702050c6290c6e272204ec0d501a224dc32588eb12524df4063802b012a1da447785e50bd212ec12c893b1326056c81c809d11ee18a447a409d841602640498089012e07040df8909117a26e4317822f20863c94826904b05b20b6c04e80a1132b11849b4499391ae18a446d493b812a439c49d942111ad24ee0ad908e91df24a406a80d1126e192c04a88ef132a24ec4c94dcb8382439a4cbc0d5018e25fe39e85a0927b034c01486c1056924ee0e0862921cd24de3098905126e1854309897e926f02643098093012e23bc0518dcb132e0b74096899891d73f3c475893d0c26)) (q (ReplayFast.packedGroup 6 0xf143cd893b26da50e20fac06b23b20c8c03490b501ae03240ba817d22c2096412f81df03ea10fc2508fa493a33edc35d86bd13a212ac4d94fb78d76468c005884d0d76035c064806d1f6e4ad48ab4fb780da01a4854817d11c60f444924ddb87a20552426c84d00da376a7bcc5371e3d21364c484c5099613444129017205e16f44264f2585963f924aec06b1fda0c8c078826500d23ef406b89c11fb22574100887d280250741c9879b201e4db47bc94390d3240ca4e0c0d701923c92426c4d1098a132c4128fd3205d209606d80c90b3616843a1892d0a7a406c7fb80f1104a14d480a482580d63f9c34c83310ab201a47db80db0192166c29385a10e5e036406b805d0042008c0488461109a1b6c36e8ff105f60c0c9a889c1040e188c0eb8fc88017262426280db019201b400590072006166c265853d2001002e4c4800b2626069c41253139312131406d80c900da4c4c930926d0996166c29e9256a6271aec8d14825898a1aec03685fd0b8226d4863400b898a1aec034800b02ea17744a984cb104a17f42e092bba10a22160be9136904b42340be913e80171aec0348067001606e4471400b898a1aec2f985c100ce01b42628989218e24b42a980db019216843a1872f0b36035c035806900ba3dec9289259235a421489b85590d32194419880ef04021dac3848885104a4ee400587ba9ef7149c036806b00d20174265803d235e421c89c9215066203bc10080730f361e743d18f7b0f52202c92e83510a6e08cc0538f82a18f497c7a9c4cb24a92fe6012801717f13d0601b9223014d262626286bb0b0615f44a889d7131217cc26a806d1e8216f495140c583ce03127a0c9d7098a1aec2c1857d12a226242f980db01ae25124d6c9ad218e07947a949ad83ce07847a0498989aa136426280db01ae01b44d692a11312192a95ac1a503ee09624c4c615004a005c4c4920d8d9212628fbc17d2295479e30a897ea357144c37649d78d76275c8d1c5d71365275e4a8806700da3c0c26286bb01b6035c78089450be525462c186bb12a2275a8cdc44b04bd431635d85fa9fa71aec2f94f258362097a4a8c4c7099e1aec06d80d700ce254477d89451e493ce60d585fa9e4b019c26384cf099a3be471fc4c50be5275634c8708932f081c989497f81ae008431181d692a3009400b84c512a21b2424d4951899a036c06b85bd128a26b249bc06b00ce3aec02e8f15218a0cc479c492f925e39040f28e82925f079c0f08e3e818b031405348b980ce022c04888b91c9614ec76e48379176482239fc33106463b9439f8ec88d77035c064806711be24bc4cb8767106e131449b85e904be275426784c71db217044a0897f0d7625424eac5e90ece254c7924937898a01b40338025002e275476d893712f927562628067004a005c26784c713a924ce4be8eda906f24bc41b86d7119617a44b54837925e1d9c4cb80d70192008400b817504be25044998fd302a6179448d40138026001441b499787b224a449788df132e17a479251238c2a192a79fc4d52135265e49789971e7e17c446f806d004a005c366849b12fa25aa83ad3c907213cfe49488df1e4b1b5c369897f1195265e36b896b00ce009400b899713ab24dc76c499791be01b403384c71db525e60338ed8928701b44a184cf09aa404a4a1c06d00ce39942638e62928301a403389d4925305d44948941125d24a6497876712863f4c49488df01b6035c2f286511236265c03384cf1dc5250e497876711be25e44a18933099e13540368069210e49440bc85c1200524ce49789790bca1d9c06d80d700d224cc4b6815b211e2516309864a928724bc4bc85e5128624cc79f896c928724bc3b388df00da019c792858313623cfc4a286bb128612ac76d4f3f82b63cfa4d8c6d313613cfe497876700d2019c73a4f25927e269c034806702b639d24bec4cf09aa49424bcc92f02ea25024bbc4cf24c524be4bc897711be25f44d68f2507b20f1c49749ad80da019c78984cf256524be06b80c904be01a403386c10da625fc8918e6d1cfe3a84497815b072a3bbc7bc90c5135939b60368069099e42a40be915692ff23642c188e092fb1b5c4bc897701ae032403488cb1cda0f641e3825f12fe24cc828815b12d925e64bb83dd1e7d25de46f919b07ba3c943b486d701b603643ab87550da61cac8d18e8120ea13644bc89770dfa25f28d1c96d099a265a8cdc6d7222d3f4e3ac83bd12793ad6036806b00ce133426c8eb491bf3f4c1ee88dea18b01b40338f150d323c0249dc0d700da01a485a92ad072a1a649488f792575237e49d90c51fa6036c06b80c900da01ac034806704be1b5c16782cb0d821b4c2d091171e1a42d48ec92ad233a458491f817d12fe0c8c45988df09522252888d05f1d5e05f4888512380d601a40338ebb20d605f488e5117a22e448c4d385dd12d9448e2ec85db12e1445e46c88cb0bae2342862c3d91fa53a06036806900ce3c4c74085cb1e0542f636b892c9fa724ec0338f251dc624ec7928fd2a0eb01b403492bd256a172c85e504d80d201b406d80c90b424ae485b92af09a2172c4b650438dfa22927e9c06900da49cc931908f09a2172c7e7c6d712d93c9606d80d71e4939b606d80d700d239b479f81811e4a423a79fc0db01ae49cc792c7690eaa1942736c0db01ae019c3b487550ca2) (q (ReplayFast.packedGroup 6 0x268e0068025002e13142de849a84ff0694262800d001601b44d18e6d203e09fc32a865b1faa23362de92ea84ff01b40338e651f921d9c0348fb9041e1534079806b1fd2131402e8025002e233479287b50f761fb49dc880304fe1264293858b0e5e1b6434b82cb287209947f0427f8d263f8401d826504fd233603680671cca3f242a680691f721314012801720323f540be86150932233434988bf112a3f8280cc767098a06c42fc8ff98c3217ea7f8c26505413f26035806d1fd20c8c1678ff89e4b036c036808b01223c7c481901c9cdb069400684c5004a005c7e44e638dfa1a6a4ddc6fd136f10143b849a3801a19cc26280db01920e1e29e859a834b1314006800b00da009400b85bd092e186c29e86150a7225fc1c381a52006497c92e90df1fe218040d389b70cb644e21c3c067004a005c2de84970c2a25fc29c853d0c363b7c7308edd1d0a3fc430081a7136e196c74a41a5898a009400b800d0b7a125c30a897f0a7214f40058069099e422c93390e30b9a18044d1400d898a036c0648025002e00340d283871376376e29e904c937701b4033893b91c23b6c26b925091c313442648ed8870f069400684c500da019c8048ee124c20e1c45dc4cb24ad069626280250042005c45d861b0c3a186424b81a511c205541e8814e834b008400b893b02aa06940a7493b80da019c49d8e6509ae404a49dc4d10992398a45dc00d098a036c064806900ce166c29e861f0c4622ec4709117133a06d41ed826091c301b40338e6b2042132c80c48bb898a003406d80c90b36188c30f8021002e26ec0aa81a587aa2672006c00b0c4e131403680250042005c7f7800d034a22ec49d88e11e4a4ab48ab84d51cda196c95088d90b86125c3118dda9e4b01b403484d709b24a7c85385c30b92263a49dc627034a22ec033893b09a213342e384c9131e170c77b493b80d601a479284cf23b242d48b0817d000624ea45dc0d701924ad20d2c021002e19ec30e8619034a053a001c55700ba083c2e688bb01e20c8c43392090f36000c03949b1898a036c06485a10e5e26c44d9400d80da00348cf902109b2407a8cfc4d1099e40ba006c06d00ce003473251978cee06e27f7c06d1fde406e80d84d12297133c936501ba4c23ff626c925e9e4b01a40338ea11e1a39fc32d8efb8b9a269a470c62700da01a40338e9b1e024c0c73c85c9134d002e26288e11e4a002c77d901b099e132c2688ffca16f0b3c92b4ffd9ffa4aac33592a6a14709a4451501b91c23c940058efb098a01b480d90a309ae13647fe929ea14701b426292ad09aa3ff4950504da41a167280dcefb1e4a2384005866b203540d6185922310ed40ce16b92c4a04700dc37f501b898a01b495984d709b24a8c1c392aea02b49cc1679240a01f0834a0e4efb80163c9447084c500da019c77d900f1e023bfc2698ffd1de5403e03384c5201e3c342638ffd1df1403e03384c5099a13247fe8ef69fe3009400b8ff09ffb009400b85c300f53fbe03680671db63b842668ede9f6f16740128017241912a61918265061620fc05484a90f564ee4a1c4efb9e4a2384005866b098a01b40338f131e0613342648f0f1df60e1e01280170a7a170c24b400b9e4a19cc00588e1098a019c1c38fb71e1e3b8c26381ab0ece3bec2e085f89f6f19a47924dbf8ece26ca1c3c00b03eb019c0368dbe80173c94470800b03ea186426584d508ee19cc03680690042005c86392af214e06ac3378153029e45541c381df01de05f41008fb7232507d679288e1001619a40fa4feda27a133c89c4fe5a296133c8a641f5898a009400b81f51fca133c7f68fef0b823fc64dd84969fdf06ac0d391409fdb4aa433c91509fcb01b401280172546498c7e4c5c1092e06ac4dd41f583ea01b40348021002e03bc7e492a324c642ac2e081ab0402054c0a7838703be3edc8cb4fc983ea1314267867301de01a40108017255249bc85b85c1035608045fc814f233e077c7dbc0ab280107d626280250042005c0ba8fb70b8207d424b4fb780da01a47db84cf2546426c33791f69f6f3edc954909f0cde05f48a64fb78cda19e4851817d22a13ce692a866d24b13ad6036806b23a23ad48e7495da32a13648c948e18016257403680671cca3ce480f900309b240843b389c712ba01b40338e651e72407c26c90210cd2408a466c06d00ce399426c9021128613140128017092e12642f188cd0afe1b244704f3980da2574811866b1e4b002c4e8c6bb138d25764e884cb099e002c2628f39104a40c426884cf01ae032403580691f7a401c7f6902f12ba23640be8fd904be112c1df900f072a24fa4aecf2507ae0b3c4ae8ffc9e73274426884cf1e7219ac334902e9e7340d433990309b87019c0358e5d064636de1678e5e93a3019c6db483d82fe172c468400d9cd61334734400980d2019c72b820101b603242d0806b1cba01b4732805d0e8624b472f8e6f1fde03d42ac8699001212d400680112411002641e883b25e61ed400481608017195400549bb8042005c0fac623029d002e00581f50d76267426280db019226ea0fac98903e921361678ed283eb019c6e1400b898a002c42681f50d763ce249dc2cf247d07d67db84d1109a002c4c484c50d76036c064806b13a241342d091d90596467401d8265059e48fc078832303ea238c03987d707ae) (ReplayFast.packedGroup 6 0x7bc81e808d041213a40e281c320e217fc1f0890305f24294181854926a610fc06049c188960302476c30b01491e86107815e8b1702ac3b381b111c50c3e0fa806d001202ac2c5830f0ece06c43d0817911c5200e1a484488f4301b40348f3f214d162e167858b08961e823d2c0db01ae03240d88679034b069412c47a180da131406d80d7019201ac03486770b36188c30f825925d605d476180f10f4a135c84d91c30f4249e23d2c0f100da01ac03490a923a24a1c3d0c323201d162e26280db019219dc1a7c23f0b350c3e18784d909ae4a7a187d2a109aa4ab211fc0d70192188c1a740c18cea2702055c0ab00da37da055c00903ea00e4262806d00d601a4077818311da0c3c5d780ab018208048439065214e41ec26a84d91146473484d90a90f3a1e843d287670f1a1f9c401823f0b16271c2f188e28b1701a4036806b20ca009400b8bf9092e416429382650b160d2413e40ab83ea00240c1803900da01ac03480ab239e429c7af9232815707d4004818301de00e445180aa975f0c3c0fa80ef001200e403680691b6e228c1678baf210d228e32a88a29ba308042014db791da01b4167925e861f23b40fa8009030603bc06b80c900da01ac0348021002e077c0f381e11b6e473c8538f9921ea080405a81d506060f846e88313061e464c902940104ca0ca49034dd18042035c0ea83e100d201b4853806b239e48cc6e191cd283a1e6c94293bd25d2480c9024db78012077c0fa84d51b6e079c0368dd101ae00840eb80c9002e185405b4dc380da0084191832f0652488497491e09b6f07840ef818301de01b4064806b00d2017400b89ad219e437c81e90ef016e080429d90f3059e02442a490d7239a0c8c9a74baf840236da476c8ed040201a40368205215607fc81e866b098a036c06491e70b3523b600484c501b6035c064806d00422ebc2cd8dc30c3e188c30a81d7135a23b26e1c0db019213146dfc5410b352ebe0fa8009030603bc01c8baf178f2f1c3f24baf8caa07d4004818301de08e406b81df004201b40048baf135a18440eb4baf83be032400b861b016d26162e488d09147196c4c442c983ce0b22254c08f04d21e2a164c0e9014d0696311859a80f7009400b861900f505660f382c8818b03a4062400d8c3e2612005c5d713a10026262806d00ce002c00684a91b7e228c0ac80091b863992004c4c500d2019c3b38baf1b86395c72c85cd001205d42fd415981b636fc06484c51146168425481a5001601b4035806900ce017400b8e611db63ac473a8ed90aae083c2e6845d125a1d0c2a98ec90d3212d44208ddd02b2392a451c4a9034a01b403388a31db63b642638ede9147069425488a29cbb01b40338e5b9d323a7c2638e9a9147228c00681ab1b7e2eda726c4c71d7138f672884c71c99378e76684c71da53776045832301d61eea6dfc4a9034a003403680671b7e3b6c76c84c70ce63b7a31ed2e91d09161e033806d1db601a473a85cd0aae036c06c884110a612d431e86970d321dac2c38ee49b7f12a40d2800d0042005c33986190c3a228c0d5814e928701a40338e77117f131c73e48a380ce250c73445878e7a1caa254c00d098a01b403584a90b0e46bc4518fe88b0f00346df86731b7e12a400684c50b0e22fc0368baf1b863f525d7c1b1175d22fe254800d098a01b48019139034e26d22c3c0db1b7e032426285a10e5e166c2c3803d09520034005806d00ba08a407782051bba254c496874300e649947bd879b0ab60cc445f88669bbb081407780db0192166c036806900ba370c7dc817d1f9224b4812855b00e61e6c9888867203a022c7bc4dc383562eba6dfc58709aa12a400684c500da497c80f88a383561d9c4514db782fa02ae05580729147008400b85bf029e18742fe489f861602a22c3c4a9034a0034262806d24a21d9c80981ab114512a62c3861b09512216191889e8b0f161c0ba84cf0996069400684c5175e05d4262806d00d2431c84289b51109161e26581a51c26002c00681a50996161c0358db703563f9c16780031fed36de00581a50996161c4d1c5cd11a11e26167922c8b0f01a46f144a9898a00340d284cb099e12a43c485870ece228e2df85f88b0f133c26581a5001a131406d80c900da01a486390850b0e166c0be88258cf244da3c4c4c5001a069426584cf095205d40d58587899e132c0d2800b098a036c064806d00d601a48639085235a16740018743242512a680b86731049069600684c5002e00940d2827f8b7a125a0d2c1a5001a131413f85c103563f5a13fc00b04fe00340d285870f1212a42e68dbe8953149c0348fbd0a7e19e478b8fad040a12a41678fb2895301a40338e5701ce00dc0358fb100ba12a41658fae8f13161c033827f098a11dc00580690f12173472b88251f791e262c3800b04fe131423b8789104a37723c4c0670aae01a47348e571cda14cc29f820f1cce38f406d80c90b42019c0358e5d00ba24b43a18e6f1cbe4c6441d88fa8b0f002c13f8557034a0034262806900ce133c72b85cd1346123c2c386550cb64bac72c458780ce39b43498e5b1b8601a472b820f0a4e01742c3878901f236da3c4c7890b15161e2c388a29cdb022c0488e3d0a76399a451c06700d639741328dc300d2395c107805d0f76214c31e88a30ed61cbc06d80d900ce1a5c37e872b1cdd))))) (q (q (q (ReplayFast.packedGroup 6 0x8e4197832903be078476b863d1d7d008e0338069015639d40358eb100e20024095870711c23b64770845d00461f343e792f30ffa210425a81b31d2a22cc100862b0caa19b42c38ee28c57019c0348e75040201c40358eb1098a036c064806d00ba1684496873f0e86154c764855901ea1eda25ac07100ce3b6422e88e11dc201a473a806b1d62131406d80d7019201b433c85a1125a1cbc39f85530ab21a6438484b50ed617349ac8ee28047019c05580710e0e238477084c501b6032431586790b36019c05585411c9614d4011462b80ce02ac038870711c23b8400480691cea044c09584c503663a5410081610b9a18ac862402380e2019c0558edd0aa2024429380090e0e3b64023845d11c23b840348e75022601ac75884c501b6032402e87c300463a5433c85a10e7e1d0c8f38ec91d0a03ac10393e68e0f14f43834023811601ac0338eb101b2017401188470f521e2c254850704ca3afc36d8eab05f60c0c18680a901d63b223e1c03f0116044c10082c901d21eac3d39381002a219c14f815e8e0f02ac03880090256131406d80c900d2019c2cd862b0cf219c477081b71dc6171c468462b80ce01a40558e7500e2002409581b31d2a20f44688ee10b9a19b477140c181b6032429f8fb6815702ac07780f101ce01c4267862b24323dcc06091268c5702ac07780e700e2132c26884c501b6032431587430b3a1684383853f104a495a383cf4d0cf23e22315c0ab01ce01c426784c500da3fbc86381c31f0d11e606480170172162c18187c30fde09f20e1c025002e150c13f40ab801200e403980ab038611e47f784c5004a005c29c827e88f3002403884cf00d2422c089806b23663fbc3cd8039098a499c0488461265246040fac5bd17f1070e05581c30f3a1ea43cd8845001200e403884d1098a036c06c80c900d601a401180c103ea41848468f2d0cf2166c2d0892d0a4e14cc3978743212202a484490770ab21a6419387070dba0c0c36d82fb20dd07d6262807109a2036c06481f5070f19e41c34311a4ee49ac36e91f283eb019c03880090256131403481b7136a19c44d1927283871e6c9bb879d001200e403884d102561314035806900ce01740d988b3062207d489f908d236a13a44438201022649a42a8846103850c460338009025601a40d988b30f364ddc3ce8071099e00e4035805d227a422c8d988870402044c0b084a3094e070e0e1878a83eb019c004812b00d206cc262879d0f5201c4267803901b60324339859b0a4e14fc18881f50c4e237c4714311a08e0b2479641f580ce00240958069036622cc3cd937700e2044c0fa9141061f083c2e6816083eb0024089879b26ee1e7401c807100d6017444088870402128c2e684a70f1646dc0e1c29f10cd02ae3cd937700e2133c26584d1001201a492b9255210a044c05586791e7244dc2e68880815701c4265806b235a133c92a87a310161e6c422936d098a036c06c80c900da019c01185a1125a1cbc3a185532426156434c8327069a4e74383830325ca47a2038c009098a036c064806d00d601a40fa80ab00e246bc843817903860c3c4be925f0cf2166c2d0892d0e5e1d0c9329215064e03c48e687a310160d4421f823e861f02ac0e1867503ea01c403684c5001200e40558069210e05e40e1830f24be03cc089806b235e019c02e802308f2498c107854d0c561f5c90a8323239a1e6c433808f011602348f58f8321be0b5418891d68faf01c40fa800900d201b484381790226131401c80ab03860c3c92f80f308f2498c107854d0c56035c064844d04ba077c0b2462b80d201b4843806b235e01741319245065e0e5445a937a88f301c403684c503ea002401c80ab00d2421c0bc81c3061e497c31386bb1312271a187c06900da421c06d80d70192017433c80c10b3616844968f830a661cbc3a192650116039c92e8073242a0c9c2aa879b0f3a1e8c43387a91016083c1a89263087e18aa0e1c1f5001201a40368071210e05e405580670256131480d9261036e26d4338898524c501c605581f50012131406d80c900da01a40128017059e0c3c03881c3245e48d426c9233209a01b40608f7701ce00e429384790f3a01ca23cc0e700da01a483d806b235200e401087a9014e02a416581df03ca45cc86b83091b8647843eb92e9072a48820e1c071061e02ac00481f50072070c0bc811308f2030475a91cd0f3a1efc2a1858b8192005c7d080b689d3009400b85330c9a184c24b4479838605e401c84c500da11e475a91cd0f3a1e34165895d12963e6426c8f9a88f3036c0648025002e376a0e1c0f1007201b42628069215213640c390a700e61e743d187a91016030479881c30a4e02a418582cb20b1070e034806d00d6419419180db0192009400b859d09321cbc349834d06164162060c0c9002e2072038c4c5061e00240fa80ab059e01b403481b10f4a0b2c2c5817900e2429c83d90591382424c23c8f31038603040f78115207911e6034806d00d605e483281b10072032402e808b061608240ef847904f242ac3f6854d260d082618588ed0f561fb413c40c180d201b40359065064613143d290a70362032402e8017038607bc060903d0fb64dc4046820910161edc2bc8549069a4294181853b0171070e06b80c90cea0962060c06900da01ac832832301b6036402e802303be) (ReplayFast.packedGroup 6 0x166c2d085270a7a150405581170e863dd40f38f408157036c064859b0a4e1684035805d1ece24b43a1808b0592472c8d387a70ab20c9c433402380e2002401c8003000206c40ba8023015603bc05f816500e6133c265806b238e00e408980db01ae1e6c3ce937710661efc18788810b16476c25184a70a4e14ec32591d30bfe14120b2c0ef0996133c01c805d022e0b2c039878900ba045c267803902261e6c3ce93770f7e22042c584a30a760b3c91b917701224ca208bc20101de044c8e683230f364ed49bb936d110212ac2538f96817f0b2c08980bf01de133c06d80d700d63dac7b094010f364ddc9b6830f110238147d384ab1f221944488877b1f5102fe07780390226079c0b2404581160112055c4cb099e00e4089806d00d601747f2911b01563d5c04580e70596443c022c265008a5004251920a815702ac165910e815701ac88d803900ba099423c853b059e456c897809108c2482c8e6404584ca022c07394010f364ddc9b6932902c2129405f94388047133c26581b1098a036c06b80250042184430d807b0c3a19a40eb84c1229a4aa487892a50b9a180408b4003898a02ac0388023099e1344265800300f64a9a001c07101560024089802302f2019c0958069000606d44d1866b098a01c426884cb255613a406081ce800702ac2628071004600240bc81130ce2000c27480c1008a23442e681ce800702ac3388009004605e403884cb09a201ac8e492ab216e000c75b4045801202ac33884c500e2008c0bc8113000213a40608045039f01c4004803909a2000403591dd1f564adc80a808b08c247343cd932905964682022c5cd008902ae004802302f201c400081cf0b9a02aa0e7c071039e008c268800902f2133c0898001025601ac03480670d76238c0da82290cca21cc41881f523b20f5c4b282cf247e47343cd93771c0a11120fac6bb098a134426580db0192166c035823f0a7a112c1e091c924fe0e544a341cf938e3bec35d40238012008c0bd80710b960004055c8d1008b0f744d94023801201c4095806900ce008c02281b50156129c46840ab8046019c004812b00d201140da88b31d4201ac75d800100e213140558393072a3bbc0e78067001204ac03481b51d4201c42628f0d098e228c77c807b11b1073e100806b00ce3aec08980db01ae032402e82cf1daa0c8c07a87b724121f9c2e68e81039e168449686510e5e1dac49b41cf81b2035c06480670caa08f411c843f03be078421d863f1d1902ae459820100ce044c02e844926f603d41264045898a019c03880451e1a131c77c807b01550576167800081570004038804508920024089802300ce3c342a580ab01b6036406b80c900ba09740ef81f5070e3bbc1a7844f072610cc1f0815d0f6e48249b885cd1d0248a497181cf1d19057603380451e1a113c107815d13ae269a227c00100e201140338f0d0012044c011854b01560d3c06b80c904ba07d412f844900ba4dec10789d7078a24fa224c06b00ce3aec191824c869f019c1a7438780ce035c06480ab04ba07d40358ebb00ba0cbc1ca820d26f60d3e07c824d859e3b520fac08b011a394c0f78e8c815701ac0338ebb00ba113c2258ed51dde0c8c07c8395041a4dec45983c111690116011806700d63aec00080710012131406d80c90156166c0fa844b1dde01141ca83c10c3e24d20fac0710192002401180ab098a036c1a741a58892199c432882e8157044c06b80c900ce008400b86550ce23c4c10785570b9a0c3c46887cf049a214c478863b0bfe075c74681e50c02394c7838537016d008e0338071001213140ba81771d42008c77c84c71e1a19dc022c0db01ae03240d2402380ce00240bb8ea102ea131406b80c9004a005c011895904b1008e262807a800300240338001004601140bc817b1dc10116011807100d2019c73a84d12119008e004812b000225040338071098a01a40118e750996133c84280451379008e004812b000225040ba8071098a035c064806702f202ac01185cd1dc619bc12f89290bf502ae0338009025600044a0817500e213144bc84c71dbe19e44da40238012008c0958391123d011606d80c9070d008e26281f4802b13140e1400180e200240348067015639d408980231dbe152c25a820f0b9a18ac76480450c7a000403380ab098a00240348e750226008c7f78edf00e2152c2638ed9096a083c2e6862b1d92161c3e387bf002a01ac758805d0e0e2fe475582650f16118429c8edc8e0f019c0348e75022601ac75880d7019204c40ef870704ba11341318ed7072a24e2383c5e311a118f603380ab098a008c7f78edf00e2131c76c8025002e09fa000c5870f8e1efc055806700e2008c76f84c71db200240348e750226022c00088b91c96149c2c5462b80ce01a473a806b1d620c8c07c8836896b0054055806700e2008c76f84b51fdd161e00a80ab00ce01c40118edf1fde00240348e7502260c3c25acee30cde25444e840158156019c0118edf00e2152c00480691cea044c0358eb10256036406b80c900ba06cc74a88b3040203dc45188d9096a4e04702888702c23b5c1c984a30b9a3b8c00a87b70fce08f411c843f03be078421d863f1d090056459806700d239d4089806b1d620174191829f1d920054022c045058e3aaa25ac06700d239d4100806b1d62017401087e50f6a)) (q (ReplayFast.packedGroup 6 0xb2c82f889f27ae244200ac00d000601c400484c500d2002c26884cb2142019c26790b501823cdc0958015036a41440f381830c3a230200ac00b09a201a426786772169002e0348067098a39fc26684c91cfa39dc03d89b10b8e002a006c06900ce000c0008071098a011400a80251ce21e94466800c804b131406d80c9004a005c05f84c50996133c06b80c900d2188c02e904f0362096202ec0690f4a14f48244015808a000c0008071001202ac01c84cb099e02a4061852700d201ac02e861512fe005429e853520c63cbc81d909d059e022c2a8888520f1005630f8527098a01ac034800d20d23cd4820853917f2022c1648115215a005482e40c3815213140e18541001902a6262818301de133c01c806901b603240358025002e166c006906909321a4c167905d20fe0994a00879d0f521e34054827d0fd63cd205fc59b04fe0032055c067000601a46dc40a983ce23b2022c673098a01c4001807b001b01a44a184cb099e427a001c00d000600045db8767098a0112023c1ef016d011630c85f8804700fc0ac40158f4e1184994400d898a011403d800d000600040d8802300ce36ea006c00900e200040018023008a02ac00a84c5004a005c45189a7095617344e186bb0be60034293857f09321acc4e2400d80e2002400080030046011405580151146003200ac4c5036205d40338025002e005424d84990bc6149c05f80c301b23c1474f804701ea2132023c11300ce213410084610aa2024406d80d700ce017419180a9008e173442380c51e1d036626281750362005401280170936178c05f80c30932149c08980db01ae019c02e80c11c9e3904048855108c20b3c1008e4901ea0c8c05480470b9a211c72a80c590e21412061c06b00ce3ae40608e44817f005c26280250932149c089806b00ce00fc062803f0136005c26280250932149c08980db01ae0324033805d017e3a7c74e85a10aa211843978117059e3a4c98280c3041e081c1068ea31d063a5c32880d90ed61dec44189d51d49045e19183311d261d047524015836205d4089806b00ce017400a808b007e045c7828eb91d3e1544230820103ce03a409881650f7a4ddc3c3829f110d045e00a84c5036205d408b8527091e0b3c01f811300d6019c0ae80c5818a3a3a0aec09b098a019c02e80bf1d263a7498283230aa21184061820f1d4619b47e940d980ce017401087a90952029c74881df25d1030e02e80bf007e026c045811300ce00849bd8047072a1ea42548e97014e3a440ef92e9125d02fe01f808b0226080407480bf059100560d881750226131406d80d700d6019c02e80150182045c7278e411c8a149c048855108c208041678e4901ea0c8c05480470b9a211c72a85050cda21c200ac067002a3942055c045000613140128017015609fa05fc7ab0f524e0402381610186128c3e140ab8a720112054c20101ea4822022c0710002000c01180450362002426280db0192019c05486730b36188c30a861f12fe24bc05586bb0b9a23c2055ce3f000502a62a084c501b60324339859a808f1f1c05493e6808b01c4011804500ce05746f18323000600040d88e5d01ea08040ba80090226017406c8047114608f405583d7116d011e02283230362397407a820102ea044c06b80670042011c70283950f9a4e04a2187e5081608dc1f081df03c20754745404780ce3bdc023845d0362397402281751dda0f5c100811300ce017445b80ab047a08dc32a81f5017e3b1425493e681b3019c011815d00e2378c00180010362397422080d90a96155c7768f0f0cd202fa06cc067004605740388de3000600040d88e5d088210fc0e78e3d008a0c8c07a820102ea002406b80c900ba008400b80d9098e228c773823f0472077c0f080b51d0e0c0c0ea92e907c23b0413482df27e24d8a11fc2010226019c02e87e501564e04047808d110e3b04743839323c503660d88e5d0882011419180f5040205d4089806700ba3bdc776845d008e03649f384a91d8a05940fac0670042077c0f092e91d15036621f80d901ae019c47b83c5086505960898164839f01c4011804500ce05746f18323000600040d88e5d01ea08040ba800902260174045803f03ce02ac11c82370caa228c2208eed017e059643387bd026102fe03380db01ae15642ab8f111f1e3c3a055c7e50fc24e0443380a9894e0582022c06b00ce39347594023800600040d8817500e2002426284cb004602ac02280c101520b3c89440a980d6030488a811301b603248e6879b26ee0c3c8a8866d1b7d0116055802300e2132c0048039000600040d88175098a01ac02291151e8e0b2c08b80e72202149c16790352225011600082cf0156008c0018001036201c400480bf008a039c0788f4a808b131408b85330a4e06c40ba811301b6032402291cd0f364ddc18780a902ca3d6c397866d0b41045e06d80c9004a005c2cd85e3092d02a68e6879d0f5200e408b80a8808b00e4089805d1e960114165910482cb00e408991cd06461e6c3d1880b069a045c7aa82cb012211849948f44822f044c8e6879b26ee38143ce87a9007201740108045014e0c1c0ef81e50596442488192e9217d02fe05580710996002401c8003000206c40ba811300ba3d4407380450596442a055c02300e2132c004803902ea000c26280db0192017407782010ce6) (q (ReplayFast.packedGroup 6 0x18841784e3d850a0a4c0194ca387ae4012178cca305e234ba707c5e5198538167a4888c921f0ddc48781ce93070d244c14df78a7234dc3254c87813250423c4c789190e36426f1d1990ee5377631482351bb717649b292c09b8705b44ccc2bd0761198637d89990cc1350e31686311a85296e316863114b522669b789048e77226439d4dbf86924b1c2cb84429a9317d43b44d37a63e15bc29c485f896e11d22c9c15b0c52181449f85d08b1b16342c946df90be1b7a215c42b263e0cfc16f4ca399460bc43108b7699b318846534ca386e20f4c66c4bf98c521982526c81f098526d65268ca30bb228ca178c6170c460bc22cbc79510590bc6178863f0d8a165a363c0df0b350bc62cb862106e20bc40f989b485e31b1c178459797f2165c1b886211a6e349a2cbc5970c4235246914dbb824a4a0a2cbc5970c42352469c459786e24d1c2cb4db98eb61dfa2cbc3710c42165c69b8b3e8fc3037c2cf45979b720dc43108dbb1a9231b452b8ce7069204ec281838f261a06f43f082d705be0ff4221882910b6165a6ddcdb906e2188469b8ce70b021b3c0ba8599195a17f42ee8e349b730dc43108d371a7536de49f92c09b0b0f448ba4d4986e234de1e98fe29a6715742904cd987120e2c0f9930c949b175c2ee8a4c99af18c43db489790ca225a66ac5810afa32aa669c6fb136d32361fc911907e9321e37c8d8697f31b3431f4bb7819e19425d7c6fb0edd0bc617883f896fb0b5c3704b0587ae06ea31fc62116f50bc6482801d00620bc424b863e94e700740188496944f121434a49e593ca349a004ca570012345a4f2cd170bae32b24ebc16d04c5275634182870d29274616681b6938b16042c18b5e938715f44bc47f38c0a18a43f949c18a4226f62b38569117126d614a838e93631be437049a7934e2e443148b86934f18c43168b7c92bb140c4ae43f787ea0fdc04b837e8cbb025404b83f68caf195c949865d2291195e32c86572289268e8a392910cb64a5a1bfc37d06fe00ca440c88112f5262620c8454930b140c4bc497f81c2192a4bdc4190f011a7e281869e92f318a43f992c092e301849c6496b8b0215f466c49638c62410a4aec6372376180a4acc57f256125461bb842907e9252e1a48734928718c499e493f90ae217249cc3a507f524de0f681d6926b014405a492f846619821adc35b05a924b63af89298d121d4a48dc05101fe02d2488c6370c5a3532487c05d07e524161fc83f5067a0bea47fc059093122ce38288b326b61dc247dc3770eb21d4a31fc63f05f523de21d83f28c7f1a0c31f48f580b6126a44fc2b3113d23c617d83f291db028c7c548e18c621dba46fc75907860eb246cc36908a523363af83b09183037412b48bd86d21d121b5c36b286522e63aa877c916f014c05e48b588e223d2459c7050dbd228e1bb841307e9227e3af81ce9137014c05b488785661ac2442c347062d220e08080b68e0f157438348818e964c223d8c7b1116121de148831690e71194315485987e608740eb4853800225c2426c6d50be5211654785db19b5210635886d8907b08cc1168a728aeb15d455c483781be10ea41ac23313c920be1df8262904b00044bd48198002258a1f4c81907d1207619e87fd843a10e23f9c85b204d1fbe017801f02a51fb601684368b27164c07147eb8166161a3f3c36106391f9612080e28faf15a419f87d68fc31b8c42f86068fb71d6c35847d7860200c429247cf875e086c09081d68f87042c2d047bf8f4a2dea3dec7671d29161e1ae85868f6f1bf43b74427884e0eba3d5cc8d0dfa321a3d2c6cd16ed1e3690c91270cb648723c5c6fb0e0a33521edc24507b611523c4c6fb0e0a36123c3c6fb0e0a34ca39fc62d0c62342a392c6371a911c8e9618ee08e13216443447078ad21d12009c01303711abe06e825e8ce31be469b466f89561a6a335c401189518fe13586948183030466c463d89220a6e14d86948c771bf43b8462b85221a522c5c0011235161e148831c8aeb08bc513433b800225aa0f4c2330cce44b40f4427184e20cec18045398eaa1e02299c35f0639148e19f87288a3f088c0b944e982323da2270c0631609008e0748022896b022c47d44ad80c64c1a195c20d065512a62b09360894f03c444d40418082227a13cc03b04f106b607681ac8947043493d4479866e4b82164c183106900fe01f82c8831f08540c7444f87b60222225c22112091126078930488170d0c3574387880a1dca1a7c2190ae90d361e5907c861f039c43b42df86e20fca153c13b11790a7e373852284ff0cec256427da40a48042658ec484d3014c14e424d8d7a1b5424440078d32001a11fc56f04730cfc07142378ad613820fac5810cbd073e1bb83ac838717843b44165883e23fa0b0c0f1000d05763a883b082b3060c01c8e0e82630dc41fa401382e20b840dd40078026001a08bc56f044a1dec32740d984d20a9a062c05702a9030e0608cd70df23372060c6fd0df6334a05fc0fb1d5902ae344803281530fe421e407b8d4a241a038c10727210176138851e808b1a2c28886ec804b088421d40158e460384392400d85de0c5a005c78d0fe500262ec8d2680071a64487400181b603240358069098a002403880010006003400584d10072132c267906b214242d406082cf1e6e420407380150b3624b429390bb0d32) (ReplayFast.packedGroup 6 0x3f540f18fca9e7b3d340f08f3ca03307948615017868a1ca26f8cdf1031205f48464e739ce606240be90809ce739cc0bf8ed4a02b00ac24c40a5806e02925e3c037178d2ab633f8f351559404e13982f89203159c480500f8bfe075a7fbc30706420d2a7f7c2730a393fb619788669fd311842a884b280eb00dc03a4fe78196037c2ce4fdd80363f727f0c22302e10e761d2839d08a13f7601784989fb70c841a84af7a35e0e549224abb8dae24324f1caf713c608d455d4ac995aa2b2c3168ac89347195c4d14f2f82423cba7ebc04b25fd3f4e025815298fb040c12f4ab782e24a0c0658a258036021a2b2c56508d6130a4efca25046a08cc4ef4a25944a08bc55b49eb93d631f4517822f158127ae4f58afd045a29f24f5c235046627aa7e7c90d05a9105620a82df284a114a7e0c14307213ef674b803302660e2a7cfc3bb0eba0dbc8ba88d1123e107c8af8057075e4b7422a49af8ace13024b7c7070e1e1bb2495c245083a1142490cafb0d9a2bd248fc3b7266d23461db87d4914f3e7c1ff87dd8fba229c1f348cb80b63c121fbc06907ee0484019416186460582173c2f505ce0bc20e2c21726cd045608a81ff038909d617e82f904ea1bb2291c6e90a452316899912b0b9a41123d1c67f0ddd171e38686ee87bf17a496c406d923e24ac473885300da01a446288d107be1aec96c86270f021df43d185c70f461aec0008853135e196c490815b0dae232a490c069217a42d23d1c0d70192466a1efc853118a1e8c1ef815b11c524768da839524951e8e2ec88e287bf2344462839300020324035806900ce005c73f906b211a0f7c21f82cb059e417c840803b064603c403b87a310160d2c181830b07663cda468c8d11233162c2f2891c922f184c4b748d191c617dc42980db01ae032430986210b7e192c49082590c522342462c8c50c4e3ef2462c92b118a205c48b48c590a624ac7de88c51f82032406b825f00d2246411a8ddf0b9a254c3b389249f83214c2ec80d70192245c40b891904be08d44d7c06d00d241442e69156925724ac4d980011f9d24ae4298925125618c435d48d180d226bc4688fdd02fa3f02468c1790306414a3c9c793279919661bb83b08b93234435d45c78b92171c32c904a9f93039c8114fbf93023ae27dec6bb12493ee62fb8e6a9f4f0f1413149b9a11e26e477140038ab20994001496d800225b2302c1c10c09239e4298925123e1aec3aa863112552346473863111a13ac61eb81b8938f1d3c3a383b090a7214c4e346999d621a6476d48538dae214a3ebc6e90fad010607580408947139c251418f8232063a104c75907923e9a0e4c0e70411000e34c81c900053ede74b917e9f670164987814e9f631d543be83450a713ebe02580869f531d547d3c5ef0ed13e8602c84969f3305cc7cbc37507153e3e12a8f769efb0d242234f7b88a63de619c92cc9eef108c21080e29eeb4024770817921190d5e18e831b06ae0c027b8c62d0ee53dae06680cf0e513da606e80df0e5118ce377827f0d610ed690d91831f1218cc8da42b9875e0ae41da4f67a4e617349304f6382ce0ec207dc0fb01712d562008b549ec31d3c3a383ae8d071a0c1438f5f855609da7add36b0f393d560fe91ff03653d460688650941710045054f4b8aba166a38ac70b0e2a0c027a4c05902a53afe75f8c92881f0dbc2074dcb8e223cd43a249c993923a546e58e609167140c4594f47812a025c1fc409da3be02748b547ed8fda0be27a2d1f124360c1c7c44f41a48649643b6925a9e0b02647824f3f844a0fd279ccf3923ca3df418491789e733ce4182830b1ee13ce67b1830722dd2c4e202840116253cd619a83390ddd3cc619a82f88d8f032c3634f2f843605b20d6c04303593c9613582fe9e2f0dc41c54f11843604840b54f07843a10da782c46500653bee07082f89cd73bec7ed8e6b02fa3efa1b2c36506393bee7698e7f03064142769c17702f23a82762c33d06013b0e23884c09ba70ec46e983ac9a8b24446a286311ad13b061a2872c932f17344cb4ebf98aa0ffc6104eb98802111275bcf13241e490425391dc9d6b3b4c91684cb24653ace7f68e9497831c1c290487da11a3b8490d91b510fa44fa52ecbc114b92ec62008bb09d5b0ec4752c1250ea53a8e06680cb08713a1e743926e9d3b1bcc38882f89d3304dc0194e9786e60dd40194e9386f20dec0194e918ac2166a747d0e923ea46e492793f521212976615840717a51cfe39f8a5c9d171b441c7837300653a1e938876d24913a0e0a483909d0304ec1c84e7d8ea20eb25dac401080a2ed273bd2c5187d29a6925921b088244fa511c3ff1445297668686371a35296e52d8a690c6e29726adca710c52299a689c7610ea52f0620284011781045e08b822304c532be3ac87e496df047408f875296d3033c06f825e8fcb0dec1d6424984921f92439cb6f0afa2da226fc6170c460bbc33f86f30dde15a443984c0882b105426f4ca99a3229642ed8cae908b21146ad4a539a26294c2ed8ca89cdf345c52b85db195939b67dd82de9cd3427c73b84cf2135399e06680cb0875399615583b09cbf118c2064c878ad2321a72ec637262939561e590049ca3056c8464e4f9c7a0e22337c6f90cdd39361e784549c8b26043b84e41880a1ec44db4e3f8496328a055c687015524b6496803285e3)))) (q (q (ReplayFast.packedGroup 6 0x16c45f1931710ae21b45fc45b18ba62dca0dec6190c262a444e181bd0b62140c42e8ce31b26179c3718a9690bb17942f48ccd14821b8e314822f1bb516c67078d78837b2a444e186130b6216fc30f86190baa1314542893f02ea17ec0de8d6b1ae215f411784ab0dc62ff40ad8b9110ba1b1c7ea81710cca412a42ec85d079e096c6fd485d8716422c42ac37525051b8e2e98b908ccb4bdc7d745d3877a4cda0dec175098a140c33286291b0e12ac42e8607037a07046238a7d180e056c2e9885510f21b8c16b83f906e22e5a53ec75906ee228c47d89eb04b645448a98a71903e103242ec85d10de19bc3698d908ccb430442e885b10ae21ac99c8d870afa08bc332493f8baa29f449f85e91af236bc28186291b6e4ce249fca7114b62a2c860893f26712a1654886130c3217545788a7d15e617a435a8a8495e715f44c28d7894fb364c2f48a7c95e313140ba86c10bf52a464e1861f0c2618642ea8d8d1a0a35cc6d985e50bd233745488d5d0afa08bc314866510da215c99c8dab0d6a368256fc2991789270e5858b0f0c3e2b7c3098af30a06186457e85d50bca2b544e18af0978b3a2c870838e920727ac12d913e8e132ed45e246038e12180a3ccc6f3063615a4481444787fe4b143cc8446a2ff35146c9473b8afe1cea8bcc03105f20bfc19f8044a2ef144c3d751739d92486426a9212a2df06a4620516b87a23a028adc2ef0635454623984bc8fcf0a3c3f3514d828a43428a4c70d0efd109e0b48377084d0b9638882e4a28b3a5c1c743bb86de0eec09f838c809b015c02681b6a2670a348124f7d86de23441db93cf08a5165e1a48f7d0b2e1cd2897c02f003e0532803cb4f168a160459b4f758c52376a6bbd08b200e05e476f4d618c5235826a0cd410c6235926b3cd671a8635da0c3cf75225e3ed40c38e74a25f06040bd8e60a25b1d243a883aea2570afc228512985ba12ac8f5511b9e263c543b68eeea2332f2c26a8f0091b3236436c51178d0a19fc36c48dfa09a237a045c08b06420c1c9a84c278652309a795c10d25ad37c66f88f2a9d17121c24985c31d1543561ba813721a9445637c8732a22747fc1fa502785ba409a887c2250ca1442e17786f2a213144c3794937852e052c1c747ed84261fb478b811b126d43d63a787470759285e1a292d2942b03d487a4a0b941628542028407142d441600a872b0ad21bca881c6a5253944060cd816ca1eb0c9c3da50f38cfe1a523e9c10b0e7a158c3e950f18b3a186c2d04fad821a3eb2877c6e9203519b6336864aa1b30e5415046e58dca12fe2928615097d428e1fa8300a0af1df43a386ec9f5b0ce49e24f3d803e021a1d3c4c7074d1d063a085a09e3709cc18044e589ca3f523e9c4f70fa53bf62b684c29df308840b9445f88be141a752c34500f615b401580e29bd7048c7524c85844a3bf2628c067020a038a101c203064a219a626c19b27d92f3e2348bce985318842fa4c27811e428a60ad2fb0549303e07c8331099e001a351c6a31bd52f2e5e58ef9099e4a9a5e5c4c709963c325dcc389266e015c0a74b2b86c24192593cf3d1e3519ae3358c82964730a462883ff18292c866078c8507fe3132589cb131796101c6134b13880a10045dc4a2f985210142008bba9447288c58a8b23080e2caa511cb1316420ffc5934a159416288c5174a0b94162852795d13f1d2a06048234ebf94ba3afa0c4c181030e06247d64f279e4e0c241828f2a9e4f3c9c1839056a1af4aec76c50cf82fa058a863c21502d94316073937ea17f01640aa50bd83a204c285bc3f9043a0fca7e5c2470cf53ebe33b84109417282c50641d5824e0752620c1071f5d2ec62028bb097ef31045fb83ff18e13dbe1e482629c130074018849a836b06ec70481b49e9f0b741a48fca92b70b744ad4f3b8126025c7a7495b8132024c04b809501463dbc79d85030382256a852c613004e006430b814e8dbf140c36f8602a143026404b80950c1e1d3437943e39d4e0f8a78fc3ab0de13aa689a817d210539260bc8ffe9c8f035406886130bc2192a4cac551132926b64d68f1e9c87391c7548e43060a3922754c30706123aa284fc0d301a2003c219509b8132025c3794f518b82126a75ec0d51ea13a9e04b809521b1391e7238ea706163af283fc28d1d0124a63ad8928a0a341443b39046a0f7025c04c812c8537124c14d507985de0034838c31b20d303fc05b5065851a0c5a722c4011c8a3ae2831c5691e11417653d858114910c3e9f1830ea0b3040c91c50538a1a1bb2827d40506a114de29b81010aba1672826c2bf08a5008e10280229ab70ad416a4ca384a6328a582c24b1609296e52d8d5b14f941261e588d89ef70f3c7bd48818432084c4404f7b883234dc29c8f7b263d3e8e1ec8fa29ef73dec4c4488587fe4b1422182d711094116218816ca0872dbc0194ead875a0ec41108ead02d9410620f8fa2a07b10642295029803a40a281dc051017940d608182589ef315bc7bc4f3f843e3cfa477c441064a1282258c8b909624c7a07dc61111dd012602480faa04f101c1f2501f8df61b8280cc56f202d3cf680f90191e7940961dc87d4a0471c2c77a501f83ce3cf273ec32f0549322e3a48e7c9853322c61484071799001e2ac8006a03b0054393856f0f01406e19f83009fab157c1514fcba58a0ffc9e84f1f9e3e) (ReplayFast.packedGroup 6 0x19744bd444f8c3e18844e885e90bce178c2ea844f1b0233fc6aa8ccf160215f43098d6f03821fca8e3c5670ad21df28e1cf77188d457e1eb93409fb3019c03481b693a3050c866915f079a4cdc9e4906d13a1210615e88409eaf1bb4379833f20252e2619e907e96ff03848d7444fa2be1d2c2278143219a0f349928295189507967f091c50a7107860f081e503c63f620f0cdc703c23d5a4d3c9a716fe2e228ddd1bb1f0e03e47b951bb81d603b490c4f5d860a3d728d7c77d087925c604689708c1b18342b38ec2a35b45047c581e321cd46a60688ea70871265e0468996a34f01942ac939aa3471d4c2d6c5ad0b5600ca856d2750e62486a585cc1d19220ffc62941bf837e2c2c799852f2159194e3bf8652a33f085c12e519b879a1142560c67f158236da36fc6f90dbd031606290bf0d292ad655a919987921d6404445438a863c827e6d10b0ad23f327adc0df098118ae33f862a935b12ac4d64115822a3d6c8704e499c923b5a700c2ef06312e5e13f9357075920e62d68128874f0e9c41c8e00847f025c11f43ed843a0fb40ea4161899e0582558c0e7000d2aae06580df0b412a965528aab1561285e229845904a2285a5bfcb970c6e2dfa65ec62d0c5232f2821c41907e527fe033804b208527ce3a386ee92b3280450289ff13ee25644f951939e2e4cdc21a516f8d16146c37a515380960b342574f798efe3de43c051518eba0ec20eec1dd03f944660fe86171e0d440636b85f6a1c300e4077818300e54366166839083bb185c0ee4e0f821a16826d4cccb0bb228fa5c8cda91c1d0ede40b841f076e2e42867c3b9266d1ec63d8863aa18b299465d85dd1a993d7e176868d1ebd204604082d48fe32bcc35843e783820ffc40883e6808301049c387f098672ec461950c18ac6168280ac0192029412e10b8a669caf05fc72b4155805e007c0aa4ac18e363bd21a0d12d06820572552caab15490a3e141828f00652aae5558ac1080e2a9a1f3c3ff07cd2aae20083ff155531e61198eb895f349249088731249d2b2e1198e44870f412c1c34a77857e09c418a4835906a31e457c822d14ed28ae53c8a2b0466279a559c9dd156608d4565509d817e0b52590c197056a0d0c3d14b1396262c8283fc74b0ea23c6a836c1231df1415629590c4824f049c0ed5041880e1dca674c61f19d133ae30f8ceaa03335146bc437f81be038406a837f1d2610ca7fbc135028200ca793c10b1e4d2af61088abc834b18840d2432f865e43627ebc201219d3dee0758ff69dff3a9c7bd4741821a1d021d3c54b074d3b4e10a910099870f4483f4cbf8ef640620c8c1911fad24ae1df904080eb039c03a41c5866e0712291c5690a4504560f0811489f30f04495421b89f245ba109c1ed0425077610d81dc932f155c4cb44e9803613a20bdc17b1da532c66588cc30c6232fa11cc6ed0de615b411c4ef781fa3c82023c0fd008d209e02b88269de7184c0a84ea9805e4a0a1d4c02f25060e8c1d4881e814b0c1c0524bcb85a2486a55ec33327f1134e19f86e91f7505763a4815c8993134c5e584d1099a132477b44d3957a3aa426b84d31dfd3aa694f84d91de52af675492a0926724cc92f4a298e8e1d3c5384835906a08bc11a8abc906b20d451449938c62264a825d191125d41161df8c469f5f056c85a4ba986ce093c22c479382b61e4a2b9c2190ae51e4e203879297372ea43668b9a8f9f1d744a8837708521f3a417c2b3105d3d4637e8a4e9e531d5c87c4f278ac6285a754d119255921de1ae88769d1735740cb83f29b5b47d47c68307243d36a66d48dad0e0a36c26d4c6fb0dfa36a2707cdaf1b6a1be46d94e059d523b5a6fcd143212205f477247418ac61d026efc7050d39376e07186450e3a415a6e8c7171de937063ae83ad208a0ec2344c6850d120c026dbc6f30dda343619f872a949f381439949b5936a329452785db1a1936ae2e087ee9b1b01647a8409b81363c9c7944d7785ee09da0a9c0590b824c3c0a94d73a7da14e26b5c2d51abb0d0415a4d4f843a10ea6a3c3bd0fa934161e78cfa8fbb070411683ff0fba4cea67dc38919eb1d2c3b44cef82b6377a597cb310d9a2cba638c755089d319620f8f7c988f2e443c0497b88322e444bd4b2d988e2cb436b8b3e988f175c59c4c0788024f3227bc4f70b312ff60be817f1ca52fe60be8dd097c744bc347931b003a05325e0c75b0c821c843be4b9188aa114c7bc877e970f22a45b9c81307cd2c2e0df909c8fdf01643f7849a8137026c7939055061641b257ec09b060e0272579c81f09752bc600e802d029d230606688c09523016411d4a8b81fa02ea542c3cd071129f63ad878094cf37043c04a4b87fe101c6324a418aba13023e0c0df01961f024cac0911329270e02f832326e524fe10b825d019a10ca496c2dd1361115e370845707c9220ea1d8ec107e521761e99168881f0dbc207892c8dc73fec14c86948ccb046c0eb45b180a2220a109c11b0426075a0dec051016d0696309861f152206f467781a50a06351a0d2c1bd1ac6187c0de8cef1386184c2df86190bca17a40d285d3170d06966a78cbd0afa299c2ea81a5170e0f3c1c5839106ea4a0c1668d770cca27220d2cd4f14ce08bc12d8c71034a37ec6fc8347178216620dec9c30b7e187c30986190baa06f467a8d0919f617a43148a4b045e)) (q (ReplayFast.packedGroup 6 0x227e20983bf113d243e3ae8429121e1f3a7b8c11907610eee14983ba84ab095499f4dc986e24c041e58da985264c3478b8cd98236053a64ad0ad24d9235646a8c9499830f5c7e24cb386e20f2c8b44b87880e3dc40e08b869867085c9a48258984732c4316863719652ec61e582da8e37037c87847198e321c6c0714a4b97622f0c5d88a4b18452f7e94c927f237e46344b99286976330cc1ff8bb117bd2ef65de8ef487d30b741f44cb584e60bfa638c4291b523cbc0984c2d846625d60518dc88e2717a41ea92d8827b1c3409e914883431c4c4a281a08e431c843698cce8c0f192c53343e98a0607041f486068c1b140c7ba413d8c1a04f2390cb65194e333c39083cf25b217842ea8eff12ea31c466c8acd147233146168cb50b26184c66045938382164a4bacb6512ea1c8285ec3cf25b2205c72383b692eb25d41db8bd6a03b107c3ae83c1188d36e680e877e92ff43ac85e47218e42333c96c83d316c91c863908c5c921f0e9c48747218e4233646538acd199e468c65385e9147208b465a8df316ca10b41de817119de2f5a390cc5d19b22b346538ccf0bc2331411987211be61d9c6674447845a0b741a48446927f251449f931e928b08944bf8432927f1d543bd901d01ba37da390c721194e33648d191c304b606c40cd86d90eb60acc1d8836f16d51c866538cd92346470c36c893f1b72336449f8ca70e421d6c3c082191289470e30c8ca6a34717a42f0825a84af033c06f8256800300043bf5177889a3de27c2c6bb0de914b6296852b9f0a14ac2948f809f0b494c2978f848a5b3e1c933852d24a9455620f909f1eed451639387829e0f3c1c21b86438c861e02892c1491e2d0cd63aa88b91f620cd45334ddb9ce644c2406c3ff046a203499149159d260ec2156c2ad122909060dd81b7048205ca4a0c149219d1fc63a687510fe10cd606f8726861b2bc41c7404d9282106432e8371076e206409883cd150a47fc81e89891e2e0c34026826b066a09141288133042600cc17d851b1bb542f620c83cb218a40f44c490bd06ce09627ecc3671fb143ae30890c5883204c440c8371079640f44c4916906b21fb211fc0a31eb10006000823ea15f00048e150938002468a2d6c0010b59178e00085e2942f000450b48278002209a7bcc0011ef10a3e000828e9fef00047fb437f80020dfa11cc0010471376e0008dda9e4f00047934c478002311a1b5c00106d52b7e0008adea08b00048a246e380021b8a055c00101552f160008bc4881f000420742e580020b92752c0011d49410e0009382979f00045e748cb8002232a7d6c0011f593fee0008ffa9fb30004a1a44b1800212c277fc0011dfd2ab60008aac9eef00047bb4f8f80023e3a7dbc0011f6d105600084149f7b00047de424980020922782c0011e093a5e0008e969d270004749458d8002163271ec0011c791eb600087ac9e8700049664ec3800248c223cc00108f13a660008f4281c70004071459180021642019c0010065393e00092c890eb21e443a4deb858e1d126d4c3710eaa10a48924ca5994a42ba66ac61516c510b61b8842d1e7e14e2652c767211131961b883d122d1144e386851322ee46ac13a8747067a45225dec1c70d612ac674085f493970b7422b48e78eba239a4d0c74b0e9e0dcc4c7d1490a3a171a4b6c30120360cf43bf49198bea4b6248bc35d05b6069c22c46339ba21c5c0e3863291cf000420f904491c71d74632460d867a09d43068fee827b1ebc09e85c691ab335465243b780021d741db47b3a5ea1162306c7491d8618343d948978e3a22e2029c0bd0bd6014c879485387a24bc2401c56f0ca11cde44b87368f2f1d4c35dc0011779199e09985c98002393a1d3c001050a38f434591a28677097400940c98192200a09ec68b135d035e6d490c4819320b43ca894a80db213c284406b8f2e199a034c5cd074d019e00081451d31005e6f5816c8003005c09e83d911ce25b4036833b0192238c06b806900d6019c0008df1030e052430c825880030cec09e85e110a61aec31485e50002245a035c33b11c604f403585e110a61aec314861311a901ae471813d25b201ac2e4406d8676238c036433b8676239e36b813c91c704f4471898f11ce24643b4498f827a263c2f89092931f04f447186bb10a6005c96c89d1134218c44c749b383ee37c24cec331156125ce22e800292a70f344a3c25308a901b630c806c904b0a6418e413d827a20924a0c3cd1e2e069c4c4493da20e461432d9180924b3a54771865b1dbd2476265915491c717bc00b806900ce094c0dc481986e2410a2e4c5c910a51de6393877c8bbf18842fb458b8bfe1302130c2cb21a104f636789ca81b702e40fe401781b6272c36b8017104a0f4c2c540db8d9e1b3441240b381660c7200bc973002e238c849897300d2019c4ce85e71fb206e409e826100d725cc30c899c802f005c4b9892480432474846401782ea0084035801701b625040a7806900ce37c44b9861d0bed036e06b80c902ea43aa035c1752126035c064806900ce01ac12f82570bbe05240c3406ba12625cc40c80db01ae01ac03480671be2254c2ef8853046a411c4d9815b0b9a251c4dc8263127a1de4328509392e6209257bc751071525ee3ab876892e71b3436b800112e5259657b90929033206436b89648fe70bdc1fc45e38832) (q (ReplayFast.packedGroup 6 0x1343aa87210b060f8c8af8c47215e108c70b87d30ac612c422c4cc7a1c6078c7c34cb789aa44da4bbc97724dd27465cd884593a2211264ec10b0b3d32161c4838b00ae4b6a60bc3390e4d2f6631891430ae649da5bfc15b1bc12c1e5c88c8493a31b3c36b8d9e908b41ac422844f13a234e2567cf17072248b41898b2693a341dc2f489d094a7495c52987228347068c9c24a53859a3f544b5cee1099649823e9d2d70b421f4c5bf488189ee3f5429a8474908b41ac44088450baa0f3c9988d0525b21da4529874b0c3202a61c58271058e1164229821704b203347dd80a90c26084a440d06b11020f2c4b54a8d80b23634017814e92d725ac54686191a712a3666d8b09151e36c46c58583045e49b451d913e92d717e430c8d8b19b636c45848a8f045e417c6f94881910225ac54683cf26623e5c60b8e511ab125ae5678d7d079e35645838cdd1b122a341178f97182e056c82892f70f86422c4b5861f1a012b3e66e85f4910333741e788811a0a4b643b48757002a0b1c22c8c9514774bdc3e14881910241dc51d85bf123d28ee5678cdd198e28ec11783cf196e3e5c5ec815b20a24bdc3e1908b12d6187c64e4881910235f63ac836f11a20f3c7be841d057a472a440d0810d9a2204138907691030f3c66e8881001e35f436083cf0b06417c70b84591d1212c2840d07704e21b341e7907719ba4204736c37125e23c5c9868e6d0272184c0eb50819afa41fe2c1905f08b211548d88aab1c2d417e97b87c30b06385a659c94f05322ec682f839094ef0d745d88cb3051a29dc2574cdd879e41fc68292d90ed21d2c3ab838b002a49d430c88bb0183030466e48bb80ae053c017840d24c21b34166849b117541fe2f090778d9a34aa398d09121161cc483b4afd879e234448f836f0eb22bf408c8998a0d7323c3668c808f7b1ef47504a81950219bc53f434386861dfa513c63d07e20a644a78389027e41aa31ec299071e18f43a78a268c7b0a641f8838f208a1d3c31e4e159c2a48a25c4c3d12191214e14a885289231d3c1ba83730d2a12142488032891b1d2c80d8b890efd120614c83f1129e0e24240848d1d2d41b61fc90b70cc941ae2428e969f9f121c74b4cd1a39e053a642c01524e931de1b0883c9573065c16a43fba1460fea06dc17123fe4a34065821501b520f618b831d032e3f3a371c6d10dc61a543a789368aeb2ae441e857518ed199e1b8866692ff01344bf441988324552052c0e701492ee63908cd097130fac5c448df874241b23ccc7990ddd0f0e1e188de839300dc0e4499580ca2652045c0eb0115270e07889c295fb0dbc5dc4af58ade321220acea708291b961a38afc840703d4101465d88e61b92003c331000d0fde32e83f695bf0fc456f46e387e21b8a556d07b15592ae655c89e1046a2bd245dc8bb1dc1113e1e59201089d417e02c84ae9f2f4a347cb928284e332cc1384533815e14ca317c22d0c5d23de85b88f694ef01440258a7705a909c61ae8bb10796052c1384381863a0c6c13cc355060109c6146831704e245a414682d5121a021c1c080cd20fd002e84b905f210241ac73f832504ca002c13c52a188d2127602c849c8017002ca1c51c98eb6472294fc75308d216ec7d051c9815647228d4c0d323510e6e15983ad076208841cd527b82864cda92fc5a10a89495614980590721492630c8be4a483103c71e83909b5336a4978504ba0961e02918c3d11d2e48c22d4c3cb0ea216a42d385c8a46f0b5c13b42e7a1820b9a919c6fb11c1419e1e89066a4633ef401685c8a45f094c4a983cd010a06ea8e6c3cb1f1f1d6c5e08f8e837706e40dd8ef88ccf0f443338f169d630f44129895300260884758503d85264be2156c2ad1c9d33061ae8cc09b3703743254d418ac2158c8d74b238df6366a0ddc1bb023206e2156c2eb05590b9e2b1872885bf1d845b741cb886a096c113413182620b7c0e582e701c529d611182210f01045686d92471dae493489a8fff0c020452517cdf114e907460e891cc931328bc5914881931240f444094228e4b35043168724a41b0f44906522d87da0874914c1570715122e245847f1d2d488e9098293050a4842909c3890722051474b521180ce3a5c1c5520f819a0962906c0850286179c0dd81b7042a09726a7c37125e2482c6a7930ca4170dc49788fbb07e5482606e82fb082d0c361b9830c882f105c16f489b91360c5a903c0fd063148162438032a2d70a548b55203890e0dcc2075201852a3f02736c0dd082e39b27c7cc47215e3e3c99f51f79c7a43420d5c1a7035611528f4c0cf06d9479e3d1812d0e3a13028f2cb6f029d478e09283aea3c30a5481250ff8836098a860c0cd01c2167a430d35510c2167a7e4cf6b21813eae6f88a5b1f563c4c85c8fc921fd477e1e0841d23b705a41314a7594b649ca4f1c9e3045a08cc53a489b91360c628ebcee12012060c89f51d3819e037c12e51cfa6362dba321c75d0862190a522c9e1148a028c4fe51cd8b5a183a121c24308a909d613a86f0a3970e6c1d851c99c9e1d4a5dbc0cb176d470e2d28752836306c40cd83b08d130cf434451a3885e038a1cdc36f073605b408c838a881f052c20750eb843a038a856c11b03b53d8e40b856f02c9103e09c8032878b0efc1b3845087771d7c15983c510720eec207483986f63d8a0e6c1cd1071) (ReplayFast.packedGroup 6 0x1b74398815b11761c9c65f92f70ac6116416889b91d6617340be8eda917749948fa84ab17760b7458d4731a10e40e484884ab0e4e32fc4de86130ac6423c652908b0c02160c6b246dd8d821be436e815b18111b7637b8755188e41bc36e9089137a35847bb83670e6121d63aa83cf217a0f8c62383fd0d82113c13886cd03463bfc43a88ba9397052c2e083891d2e1e1e3a784748cdf103c1c541a3889e0f3c85e8f970eaa3bfc36086cd04e20f8c62383fd26ae068c1ed8d53069b172c0ad906f210e12ac1a645cb977e30448948b1c87b704bc94e88b8869b313c5a441a394c6287c5008a8705ba12ac22b91eb0dee04bc45c4161834605842ea8e6f23aa34141e78f970ed24b643a5875719520e2c00a8057029e00bc20682cd069a1e2c84892651dca172c0c08a34869b1e1c1ed8ee482c305843378cad07960d340b0866f0bf22c1c4e589d986de1d7c7be841d0566472a4e5cf97211a264652b896b9a2e056c5f7434d87960d32467d1c510073f843c0434d82c219bc1a691cd11c60f8a1a6c5f90db20a541a684af003e0164025840d0d4f25ac92b466f8d8219bc46786a7079e0054338c0c31c3919be46786a7079e29dc6e486c115fa3e5c4c886710cde2f9468c8c37080e2762337c15b0cdd19c600a88030ce242424c8c3cf14ee372452c8a0f1432101c4e548cf919e266a45dca6113ee22ec50d4875950227f453f88751439233e3aa83cf1dfe1a9c4678c371322311c1fe89d9879e1b0453b8d1111762ce2467c6a7119e0f3c57e8f970eaa0f3c77f8afd0d821b341f18a77188e4d5c337815b20de24b661d82dd167519be5f58bb3162e19bc43ac8751259233e1e787551dfe233c50c8c4707fa272e1e786c114ee29444fa88bb8df2272a353c6a715fa22ea4cdc6cd0e4122ee68a8d3d14aa0f3c7cb8bed02b61b04401c0150f0e4242353c3cf15fa3e5c3aa8eff15ce29545f68d15133630f40ad8c47245a40e40e086111a4105861e5816086c72ba452b8d27045e37f20b0c16106c61a9c656816106c61a9c40184550bea26d497b87c31175200e4da85f513b244fc226880293b326d42fa88930df649d47e488bba4da160c6934893952e364c1178b0e9007116497b90171ac23252353c9b50bea1da467d874b0eae0e2c00a88bb018649d21b1c1611a7626d42fa876919f61d2c3ab838b002a22ec93a823d8f1633820b0c9b50bea08f40b0836308aa4bdc084825901ba086453e914486c717d44da823d25b2108c20f844d02e244fc84683b706c632b21dbca651a9a08bc57743638532160c9368d611e56157c7b3429994f6056c602416188a6116490d842108464bdc12c8d61020649b464a8ee1197e1c9c93986970d4e1a942a691b502c2498211ed2d9152627646af83b71f2e394460e41a3834608f44a983cd1f8a0a641ab880307fa0d1c1b14299879a3f144a9833704a63e7c2118eb1058a0e243a583e31f1e3144320867b1d121df211ec1a305320d5c11e84a38d7234ba1b1cd3f0df6224a11ec3cd1f8a094c32a8b91002a450c36c861b069a05d409f81a9032a41a4772823d21210a661ab8953079a3f14129804d05321c845698c310c360d8c5678c9f16624d5c09f82dd014641a47b6429992a6108c1e6804d1c2a200c1ab8fc504a6186c14c8bc10eb62ba44cf8ce7215e15fc08680ff198e44f214cc3571a2e0d5c1e682531f8a254c401804d08463854697861b066e128c94e8e890e4e033c14c903d069a02d40d48eb315d2339c2bf8cc689470f3469a8ce70df212ac2bf9265094649c248bc2dd167d200e1ab8d3a86c70d8c14c4357879a3f1410485ef19f60b1475841a383460d5a3c7cf69100516262be8d0686af0f342f989e51c31068e1e6835725b23ca400a81a316790f6e26b84d124b6397c93241a3879a0d5c68290f90e960e2c0d192d91e5200541ed8589018649d409f83cd22be0a3416380b5165a4cb49858dac8b13341496c85830a86175c6888d190df249c445285990c2a1cfa2a1ca5324da14f42cc43db879a341487c874b0716068c09f8cab079a05d42a1915f051a0b1c15e80b507b5150e2eb8d1487b749d4770921b236a3e2419880f1209e15ea1abc3cd06ae23442c4891e86af0d5c2a183db0d6a2bfc5718ac50b062bac37d8733111a4b2c4708ae087b7150c5718357002a150c1e68175122e0f6c0d58e4d08a64cac1c8819b247a0adc70a8ae70f1e3a3a48bc357002a150c1e68917079a34046ac8ae71ac21e3c93b92710b062b1c3188ad48f1f1be43c74d619c1e1f0c22c45438d82150a6a1c05b1fd533766a58d910c6e359a5e3cd431ac2359a2a1c3570a8508f607782011f1a2f1c11e45438a8600541e68b3d8f1238722a1c3cd0a86245e99592f10b13069c9a64543879a150c66e8d5905460f349168d01002a05d481e83e3122e457c91893570b4200c40178e171aba3be42c18589018642448dc90e924ca47d493b8329132d25f64be84c71db1150e00a83cd207a0f8c48b923100620bfc66e83cd122e32ac81e915f016a34049168d590546168470b83cd122e150c2268b3d1a7a1e1c6d64d5981c24eb2680c3cd044a33760d59074844b089488780e108790d5e1ab86cd1a490d5e1ab86cd1a59150e22c91ad05a2196c75943578d9a337214cc04d079a253c14c8a2714e6150c1ab4cdd879a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5841338a3b0cf224ec2644a3b838e4a7451486ec927701ec0d583cb0bf235f42298763127629642068371103d24ee1e585528cf30a5451d807b0796116433c82671faa24ec3534a3b84ce01ec0d58a3b158e1b6250cc2f9029e3c5a20cc4c9038e1a9477a42678d7206c63608d2e80f70f2c0d5816106d20d9c1ae8359058e23441868bb107124bc41c890f30e961d3c79884af003e01ec13386d91a0a17d40d886751c9906c60d884190e3a108c32091ae84cf0f8c1ac836706d21b042fc8ccf09920afc4a982670c363f9a03dc1c700f61bd24a9caab0e82410c77a42b19942326431b8c9683633cc46ac8f090ddd06ae1e581b111a22a141b98a95207a06c446883e3150a3a5c1b983cb02c206ac16a83571432094412282b116421b621abc6c10f1506ae0b0903d03622a143a7837506e60f2c978835d1e622cb459788d107c63a5c0d58ccf0db20d5c75882130992071c35286f486af058481e81b1150a0dd41b983cb25e20d747988b2d03561b643a7874b0ea223442f9835712a506ae0d881ab1a092cb68798f0502590d5e1ae8f310c360f8c1e586b91f1e333c59791b11fce3d5c0e38552835706c486681a706ba40f41b380b507964bc454283731e6223441f18e9706ea1d3c3a5875102c206ac36086cd06ae393452c8b2d165e11d42a985170e423c22597cf050de52cb602286f522de125428b90af221e25be2a98b2f12663e2c8c2830923e506c60b081b11caa09148af8ca306d241241468285207a0f2c36982bd0be6298c0998385031e2cb41f1923105ca1aec45e804512de1042596c413076214743a38acf213625bc50b42b18e320ac477a851701c50a2e2ce8563208603547c24239a53a1bd2109c5990e8201120d8c2951a5e0f2c1638fc5057a0a3414a903d02ea058436d81ab0d822b1c0d8915f08a609141f180b5246200bc22d868b1df22cb499092d914c608e46a184950516149c30a8db725da084c2a3899709a224cc59e879b1066141c935499795c229545a48bb31d1a3c047298ed51cfe3c4c0758323132d2ece2679260969348fc78690b5255a43ec95c83231e16265a11cc68b048a2ce40e38238967b3b8c7859402967313246534b2d82c240f41638ac7057a06c41f192310d1600bc14683cb08a61b040d58285034e4cac52c851d165a0a2c3794b2d87960a5458ec553194d2c6e95f8d3a962f007c2064b0791a20e2497884530e9e085c3dc87451b961c3421e4afd8a361892579c63d1dee2092575d26122963b82573d1050ddd2b86499927295ab0cfc17c4ad1959e4b44882868b04dd2b3e37786f101321aea563c3cf08b12b1697a8390952b0da435e878a950f1c8c6674a8180b2479253eceaf233a133c8ca48bb80b2126a3dcc6770f710f361e688bb08a9145628a860e8a6b14d47a5416182c21b4c53bc6c91a5d29b629e849494c74cdc0db4a61996e44f252cc3db1ab20a8a52acebb23a2133c8ec4a51a49a423c1ca91b6946b4a7423a41b79f3206da4e8c1bb08a905860b0843f13a1287e017801f029d2876257839086573b1c75d8e7f1dde446c1954a1b819a037412c40699e8a42349398f8924c249b4034925694330f347e2919b0be606ea507c4851299280675383712125058621f816093fb3e5c1b78c8493ef1d7ca1742679f5a099c35849f5897613224e5c36f0ebe0eb420e836f0ebe472a4cdc391027e4bc45138825062e02dc0668f1a92fb1aa440f826f15e50a2e46584650516126a499cc23196232f466648bb8716237c0d948758cea17d23eac039006e371a0d8d33106de1d640d847d39ac21ece15184c8847b3b342638ece8187030c11e41ab8d823f541ab903d035616646b0876901aa15743a48747246214f423a479389aa132c853478b9ad6114a0d5d15f1556358496b856311721e2c16387d525e20e448d881aa8f172aac3b1845908a6069c99585d30fa51e2622c8c3308a50ae60b080a905711cc66af8d750c6e36d236ed239010e052c1c8467185a21ecc1c842b98c320ae22eeca970df6293a2e5d379267e02d22a9c93312fa3d4c76f42b9889e0ae42a1c5430bba175c532454394f6176c6a644d189a23b7c2668eda89a313447fe42b98796113c2fd8e1884e3166426441a38c3e1662054c3cf034617548ea8d050ed24b643a58619089e02a20d1c3cf089e18640d182710ed24b643ab801524ea030c15c42718c321b044cd8270857333246708a3d15a232e4117878b17b109c600a83cf089e35f42e586711992338451e8bdb19721e4c61741a3879e068c682876925b21d5c00a82cd24ea0af41638ee114a6150c8da921b181e397c93041a3834609c40d186c1002a172c22783cf1afa1b0415c8e4d08a64bdc15186c1079e113c2a945cb879e16fc78b42b98d8208946ac82a3079e1b0422787630572085c22c8553858e0b441c885c10aa641fc3c4434d978e337215cd1b1235e483c22c42718d9a354c22782710d820f3c2e58e4d08a64bdc08483590546096490582fd042a184c1a688d106de1d6415c45cb889e09c436083cf1afa39b49ab844f1f2e356430982a3069b172c1a689e7152a29e450f8b8714d9068e0d1844f079e42f47cb87551dfe1b04366827107c60f6c62385a9084248b443a86dd1aa21be470e8727137a4bdc22c82d1058e272c4e446dd8eaa311c9ab84210d82) (ReplayFast.packedGroup 6 0x490424586130c3e11d469984fe83030d741e5839112364bc41c4837306b20be400786d711a2131421f802106560604509432b9e2a446c1958c1f183513ae1e5800f071223441f186cf0dae0d1c1b983750e9e1d441c885d50bee170427592410c2611d428087c11722296c71d47c193fa1f0439a89db1ac6364c7ba8d7893b71bf46cc47c19abe363c7ba8d748e631b0c00745dd93da276c4f789fb13f22e1c502422587960e4400786cf044a052c697443d8e9e1d2c38e877d0ace1bd2112c36707960e243a7874b0ea223441f18391001e12bc74b848b044a42bc25b91c708e908961e5838911a20f8c0078391095e122c1ac835d0d863e5c978837306ea115421e8613143211546ac822507fa246c30f85bf0f8214846f887430e6241742ee4a1985f22b424fec89110ae35546d38d6f181a39745414297a472021c02583908513484c1448297242127760fb8f169397392484149699a3625a4571499d812626724d9c0930132031c06a925e933b026406380d521e2151215bc3ad056e11424a6c5c10aa5106620c8fa4927704dc0a283831ff61d4a45ed29109aa49fa034c8bd00d2132c26a9284917b49f477384cf24f11726017849a879f4164562400f8b920f2c1e7800f07220b1422c824b20b117261e583cf001e04ec0a292f5267e021a21ec8d125e210f21e7c00f0c3a003c1e68c29001e17241e787690e960e2c68282c703ee2b1a44cd0b5245639fa444c599117917260078623001e22641e5861d01ae222492a85c90b321f4c3108693261e125c46883912506118c49d8a3f03be10fc53e81ab1e1a42d401d8bf903ee458249dc889001e188444c88d1261e4a0c4d9839091db3b5491f84cf246922fe79b8bfd1eb122f651f8cbb17ba21d47d7488991120f2c14a894c913304ec5824889801e188c2e4800f0c3a166431083cd1cde22241e587229113003c30e85990c2e1c844998649257221d666f8c9f0b02332a3e9c6210c4612522e4c5c9001e188431186c90929172600783cd0c4218742fa85c8879b092c09d83cc8b931b242e4800f0c42187471f89b507961b4c35e8a53199d172600783cb072207dc72a400f8796003a20bc5c904e6226420b86648b930dc448292090cc9134e0ad809a882328f45188581146d040e3a885a7081e0e3a034cee9098e3bb2007c069089e003c36e836702061162054c03106e61722007c069089e10fc054800f0e5e187c72a8369209218643098889160e085c97b84110c96031c07e828d05260a1445e85a904ce1b4c35e82bd0e1a4a74017868b0bf6035c0b681d7132e061c1c285c30ea611d4264876109a624cc1c98eb68f27495404c846504cd030e7978262801f01a400780c30b860e4233cc6490356296c95c40c380d202a40078679222e4954227828d052a0a1406183e304ce16a423287931e2e0e2c3a58f568f27003c2e180688cf3003c03485bd0ed21d2c2e1838a883313642678f9a80db01b43dd41ab835629e42bf8a42801f02a4034800f0cf243cc66786d90e1e187c30c8599083119e60078069089e0a54149828501861b641f18267005e19e40b0861f0c320e142cc897d0992333a33cc069089e3fe2007c069001e0e442df8d048473071c11c400f80d202a430f86cd0d82113c1468293050a0af41638793001e02f47278ac708a63e5c133868b0cf2184c30c876925b2286c97b92ed0e560a8c3e98933108a060477146798bc21d8c27b92f70ea60a8c1b88678908b27c451888ed13b91e4e2278d7c815301a430c80a88ce31514338473195261cc44dc417982f2421a0dfc1bf15ba30d459b8cf305ba070481b411f9cd21e4c08f47438a5a340a007cea7001d105617d82ff019a037407084148a8729945378637152d0c4e18993c681871b6415e89ca815301a405483910b8602a41c480c30e8634143a780690d2a333c30f844f0a86035c391474380d21c3e2df83908cf330cc2a98720818701a405483910b86030a2c9ca0316862c7c5928b451682164c54e40c38152030c6828069089e035c1c4861f0b321d3c34a8a868ce314b45f0411f917e39e2054c0690152395422790490ce2047c2fd80d70c3e4bdc2088295199e113c10b8259018e0a14149826708c62baa338c069015239542279049023e17ec30f92f708220da414a86bd0e8a0a8c76084c90e4119be32484c915c1150e3a186c70f72116208fc6d30153047c054893a823f0a54061897b023e333a06bc54301ad030e034844f0bf602a6034843f01522112060c0c301810d5e309861f0a420ae697b845884cf3a5c33741ab8afa160c523416195ee171208fc43f05722112034c069079619c4166806880f70264288923080d30f2c0b081ab13fa01ec1338e5520922c1c10b829505260a1414687b910ea0cfc3a286d30d7a1c3c388870d253a39bc74c84c906ae28cc0c3814f0236047c01382e504aa2edc312860f09a601a21abc2671caa01ec0b081ab07962c1c1469049052621d414a8285067e085c3dc86bd0e8a4a7426486d31cde1c3430d86150ae62b82133c07b03560f2c0b082670cf223441868bb106ae43cc36c4679879606ac0b0829505260a14146833f0cf2329a49dc2950db1060649d8a190302421c796899d212128667c49261133a49d249dd1b50302418219fc49509361194022802f0d161bcc19f8a188cf3)) (q (ReplayFast.packedGroup 6 0x184c017928304b6108c30f89c9017a0d62211c435005e4a0c345825b070a184c3a98649082a10845058a5b1c4d10863b18df0882b10d406b85fb07c737c41e6ca0b06250f2e06e80cb06d9075e0eb8c8c86d73c4485883f486b3282c21a825b03b63c744f0411d823a2ec48798391095e012c02692f1086a096c94685f5136a37c45058575228d0c4e3248a5b252d09562cc8ccf0bfa00240d5929083970db46ad411d87120e4408e920321e504761c48391023a4bc41b9840f0c26076c0a5874f0e961d4402682551eae145c288928d0c92072c1b58313019a1c4436e86ef04fe0b52189c0bd05f21b4c2fd835684ab0e241c8811d25e20dcc309814b009a10d43a58255019a032c06782f902d6193c52c80bd0626296c2ee8a0b1f2a47ec184918e8627052c05e92f105f20134309825b062637c4628876906af035c79c859286274bc417c8599009a10d412d840f0c26193c2fd85c10d820ad439582a30dea0c4c2808c5106ae2c4c57c4357869a29445e88c0317f637745fa43139372154c4994255809a4bc4309843504aa0ae6505864914b6493212ac6dd0722013412d928d0b7e37c20c7c2a31df608e20c0c5990aa501360c788e3001e013430e8a53009a003c0c082950c3227e20dfc0a303823c8a0c0c181031e25fc1e5800f07c6013412a91cd0dae0e44980811d0e961d3c1b98e970c2249046238a81215e27fc3c580511e0e10842118d41216219041ae8f31235e10f4643861b0ce21d0c0df873114ad06060c7897f0796003c1f1804d04aa1b5c017801f0c32053c1c8838b0ea21d2c3a78611188e42bc54284210846190425b91af190e11d416688cf09e21e22026c00f030202141e68181031e0134521903d07c648c4007915f089e16a41e58357051a02d415c847d082a1d2c3ad838b06b2038418943599eee114c1ac87b8882b311c85784210846350428585448573113c0c7804d22be40f4918835700620f2c31285ad082a037c70a82b8882b457c7bb93c886af063c00783cb26021d443a5874f188e42bc91684b7057227bc31242b98c8a14520c0c3e3001e1b5c1e58181050a0a5414982b904ce34ba15cc5e307960ae43a58a0507150ae601783cb031e178c7cb874b0716060414685a9050a105440c8293052a003c36b85cb029e1b5423f861f0c26076c30982c705720d5c43086710e8606fc3988a828627037c28583128f733ddc0718c1708aa08643c145e3879606042d4828505260a541f1800f0bc600cc13392111d2e0e2c8f286c32635178e0c783cb07c6311c211842103020a342d48285082a206400786d7005e178c3108ba90bee42bc25b8d41056e2f3c1c283cb0302003c36b86211f2e1ee22f1c3cb03020a4c2f18f97001e063c36b83e313e617dc017814f0f11178e1e5800f031e0f8c0c085a9188e108c21086130d860b1c15c864b0efa1b5439345a987c6063c1e585a9207a01348af9231150a1d2c8b49301279200c42f14a858d1642bc53cc71d0a2e1bb24f9c083058a0ae47bb84528b530604146828507c6063c1e585a913e6488c53c8617218929e65d493c90bc71ddc28e85e31eed27ce1e585a9031e0604146828512fe4f243bb851d13e5178e28b86f48b53060414a800f0dae34bc1e5818f0bc60604146800f0dae0f8c62382850a3a0a4c14a82670b521a2c3a9843d0c263ddc1b386f308b214041148d811aaa2a0c7ba8d6e94b31d3c50c8e9694a717b491747ed9b4e1bec6cf431388fa0c4a17ac37107e60fd417a91ff0fda06e2523c2252135290e36a800e831f063c227891f001d28f617c8ae6946f18646974a31841e439a4fcc6d71a5d27666f88a56831f063c0078619123f1b5c468c6cf1a5d1cc6296815b19d9063e00783cb031e1b5c0c0891f1f2e1cc431087b98bee0b343c4c18714ad1cc61e5818f1e2e247c4688788831f003c36a818e882f1924398418f8302063c0a489f8856f0b3427f42258d162b3c137872a831f003c36b8181052a34bc20b82250826063a112c61f02720f2c20b89d903020a4c1468285017a0adc3a3818f083a106c28e85c315ce003c36b8181052a0f2c163835708b21ee4112418f83020f2c0c742b787960ada50cc5110de50ade15b8180831f063c15e8262831f063c1638450856f0e1415b841d1b850ade15b818f075d105e1e58417140b23440fb84588deb1a2c37a49fd8df22c8a20bc181082e27e64fc858d852a34ba189c58d062615124fdc2cd1be127e636b800e8e6327b4939441791a20f8c0c08385050a0a341e5800f0b5204e492087310dae184c3b087890ea61a2c20b4893961e224c4ba8d0891a30b1c0c047258e4a35c43148d5689d71c946c3432b897211bc689418187960e441c4874b11a20f8c0c0800f010613ac19590af08b207dc15c49ef88fa142c23a49ed9a8a45fc80c87c18c52358a195c00f06561f024edc0090bee02e448dcf39167d1f061e584eb11a24bc43c444eb85a2060600786d5001e0f2c1c488d106e6060416a86c31aba114a0c0c00f03020cae31083cb065511ee6f88a8286571b5c00485f71c3106061e5835d001e1b5c367839112361cc40c0856509c6139c112c5450a5a33fa0c0c00f07960e243a586d7044a08a4978839111a20f8c8bb835925ee3d0c39892d10ea21d3c1ae837305f211ec57384eb056a11341ba81810012) (q (ReplayFast.packedGroup 6 0x10d442a818704ad047621e8357009a10d408e86cd052a2ec436486b921e6005475f8b911cde4a6208ec357143e013421e80b51176047436086d304ce0f3433b84351be2282c30d87ff08290f3650f840d11762ce208ec0b5023a19dc0268357087a10d49468df104af282c126ce6f249504760268ccf06ae287c21e84c9079a095c126804d11821b6496a86a10d52047414991e4879b10f40268ccf06ae10d49468df1141639bc1e6443d86ae10f416d828d095e007c5d88cb3016a17e4360840d194e11ee3398552887b02d433a804d016a10f41c8838b052a0dd494189c9141610d430d88b7082910f61ab83590d9a2a3405a861b06b202d4360928d0d9a01341ab8435194e2c4c7028673087a2c5c2a9443d817a10565228dce87c73afc5c8924e86b317e41abc61901690aee1898adc84ab4a4477784cf250d047666782d50db21aac2a940b5809a096c05a80c71d4e46a414b811d214a078e9be80d501a2096c32781e31c0a26e4498895712aa25820f1c8c711b623a446488c3170e235a08ed37d012602544e48a0b1e3a230a05ac04d016a45a43a58371023a0d642fa811d816a45a4146874b067e09541b982db009a096c207811d0c261da430f8599087904760f180b5823a02d415d83711b510aee05a811d05760d5c1c5874b009a0d663b4835886af454c02683570da60d660048435249629744814357809a10d412d928d1be2282c1ab86c1002a26d48a3929913d620d437d8a2a86af002471242bb816a17d2133caf1009a321484a838501ba032c36081ca816b013408e825b04ce02d41b892f11e2e353c14a836b019a1b741ac86d308f502d6133804d04b610d420a86d3016a0e441c5829505260dd430f8a83017a4a0c06b82ba816b099c20a86d3009a10d408e825b0272052c1ab93c1016a4d2c066816b05fa37c45058a0313d2288453d8a2d151e0b74119912086af04e413384150da6013412d8357188216a414a83e28b53310409c86d3071210841f1c61f15061b1c0b58df086af04e40268267082a1b4c12d8357052a2a0c94189fa86af099c20a86d3023a0e241f187510e960a5c0828cb50c260d5a1f1c1390256013421a825b07121084369861f15060f8c6f887c50c26268c6228d69180a31ec3ee8afa882b099c1acc6d30bf50c4e61a8be119e61f746344267823a013413383711e2e353c09c80dd09a1099e20a82cd082a0a14149826706b20a54026843504b63aa46f88a0b1472184c30f831286b31054142829304ce00bc14a804d04b616a42df861f139202f430983588b533aa41334415809a10d408e825b07220e243a8874b196a1c3c21084150b2e0a5c08285a90ed21b622d4c90d009a1b0406b8f3914d22ca22cbd28d1be110863a792030d2910563b48414862716640d58649062510565058a8f140627a45498a9714f628b437d82330b2d0f8e12d8a2314ba224a189ca5b2525084e07091e8823b013408e9169051a0b6c1b8833f04aa084c2578bb11966007c028831b063a0ba41af85f5251a329c12d8df1141610d41f1840d0aa626d418986150b310f8e360895300120f3645e8eee84ab0a3435e8c76842704748b4837106e60b6c0a582670c260a3419f804d086a0dd412d82552506192420a8df10d82282c52d883d0626084c15f865714a2284219fc297121a041418e4255823a078e2df82da823b095436984210bea047414981e3079a0e2c0a7811b0c2a3214026825b0012192419f8c8d019648e4517433f801217d412d85a884ab047414981e3079a0e2c210814f023618540178c85050a013412d85f5067e1b0412a8c8d1d16032c06f8f3f15560f2c9a59239091226d46f8899684ab1b04149814f005e013412d843504aa26d42f18c4107c50cfe026811d050a0a541498421067e078c1e6838b190a17d40a7811b005e096c2d68c8d0196037c55592391be227d451f45ad8842013408e829303c60f34642861504b60b3420a43cd86e23a5c8bc8a5883c7078c36981e30842047414a8293050a0cfc0268599079a1b042d68e97006610341c5811b0bc6323406592391671178e4da829505260a1419f804d086a172c2eeca4b2495172e16684c88b5b00bc0a78cf507150f3621085f484ab1224483849f01c209d20f1c11d052602f414a828508420cfc026825b0bfa002412a84e9079a3a5c019838b023616b47c4913f21ca078c55945ad801217f412d85a9191a032c06f86c7247227d22d4c4350b510f3612d802f0d16053c78b919308460aec28d83cc8b530b346f882c7057a113a12ac421195a013412d811d052a108414980bd050a0cfc2cc84e904aa17f436c868523ca0b3435484c884ab00242fe8f1723260aec505825485770e2c3a587511e2e272414b82c505760334534802120263d1458a44e989d24a0a210c11d059a10822c9c02114d22f0a210c4210da60474149828504ce1a2c727859306e21d4c35e87608b271084369811d050a0a4c133802f009a096c3099283082914565308e9488473a743764421823a0a1414982670d1600bc727804d08460dc478b875308420a5c285c0cb09a3184c0eb44218c261082227ca6900422832210c02f2506096c32481d701ba037c9a58aab087a10843ab8a5b0e560a8c0228763108a134433c443d805e4a0c06b85fb1be228fc30f867888470a4c14a804d059a) (ReplayFast.packedGroup 6 0x17cc3698aaa85eb349c1c38d230c5a34fa0ddc1b904ce3a9c05a8667005e31941b882dd009a01ec2878d4f01ba075a0dcc2671d4e02d4333837103721b5c19580b505ea06e42f686d7010a099c9788ea70cce31941b8833b0ec211a427f81bb261a47fc8cb41bb816a0b7413392f105ea06e436b833b0ec217b40428ea70cce00bc6328371009a0e9c0dd81d686771b0c0dcc2f50372099c1b88ea7016a199c40f802f009a1aa419d8fd50cee18440eb433b8bde1d820dcc0b505ea1204369826710a64c949788ea70cce00bc1b8804d059a0cec0dc85ab0cef3cfc7e541b98c2219dc0eb81b90442444a19dc6730675120605a826710a64c9424a82f525e23a9c33382cd090217bc3b487490e8e11d465384c91fce1574a2280128b5703ec64642f585ea1b4c240432b88da0caa19dc4950aa632b217ac0b504ce0bd4240804d0dae4bc44298ea70cce0dc416685ab103e1d8c15180cf01be0cea2d5d3250b32135e24a8b1c890302d41338853264a34ba17ac6c105e90e1e6938ae918da34fc1c38bee87e3349c69d858119cd0bd636182671d4e02d4333885305ba00bc01892f1264a0dc424a85990be632b4166897d099109e616681bb85ea085c0dd4267816a0b74026826722d20a3416d87510e9e3f042d586c90d7212041f8894f0d9a289c2f1923108ca118c0cb8279205636dc26b8563019e037c2b790ad037a0c7417082d10cf2013475f8435195a1a8433d90db12ca1fd43008d1f0956342a33dd24917ce18dc5f846798be60cea13cc2dd051a289c2f1916906e61d2c3a882791335135e26b902a8b5702d4133828d1f8216ac33d86790c2a30ec6928ae51a6234745c38be88dbb220403446c78382229a355c96918711a867789289099e4a4a33cc267051a16ac67d804d016a099c1468fc105b645a42d586d30cf61b5c33c86c1162612541b9843503521a8415180e1019e06f4180831a8d4300542cc80690182235494a467b8bde33ea33cc0b505ba099c1468fc10b563cec91886c10ceb12548b4874f0ea2189428d8671946a1bb232bcf9325224a3c82a8eee896f11ac25b8db68bc741c418b45ad8be6279432489ed252d16ae05a8267051a3f0469745a9817e2ae226bcdb701be15bc70a860e86af204c1f28c3a84cf099c36986c906ad099e133861b016a013421a82dd09ae1b3414a8391071204cc3a8874b0e9e0dcc1588ebf0d72165e00a8b911c51135e05a82670c32013421a8b1306ae17bc67d86d7059a12547128ca71b7a135c70f4357946e099a16ec29325dd099e13382dd0d9a0d5c0268b13086a165c79284fc8b2f099c16e86cd06ae0134589843507121d443a58cb509fb381c4968d2a89f724cc060929a887b01a4653435785ba099c05a843d06ae0a64369835889171d1c211429987220e2409f87510e961d3c14c443d8dae0b721abc2dd016a1b4c360835709160a141498fbd012e009c0698a4686af0b741ab86c100621a2c0c7843d05ba1b4c2cc86cd04ce1254257c5cb194d10f616e8cfb06af12bc16e86cd04ce125405a804d06ae122c14282931f7a034406a86510976428436984fa86af0b7425786cd04ce125402680310d1610f41ab86c1031e13ec28d85ab08e913ee2cc85d5086a0f344998cc517722f5c62e838715990d5e0268435095e007c16e86cd04ce1a2c05a83890ea21d2c1ab86491c4e1cfc69844af85ba1b340268b1289170e441c48133027e1d3c1b9909b006510f6345803115fa108a16ec2670b1a0b7220acb911b5e32244db8c12879b0b34034435985260a54142807b06b21d3c3a3868b07162a444ce8fbc86b31bcc56a86ec85bb099c468826714ee0e241b9874f0e961d4405a8391027e04cc133804d086a3afc69782b11a760bfc65683590d72283c69c8b91002a3ef48fe891305ba257a1acc599017a4afc8c58f9123f20c2459f43579eae026428d923085734afc43a42b1a1e63c147ab429980f63d5a133c04d086a02d40a1838b0e96022475f861313da192471342578b1a4bc20b0c25b02c10936117822d18f505862ba8df4816b058448f80b48397037406581ca82c318640b041e38e9a426c7274161816a1b540b041878d761c2c689416183c60b3412681e305260a541468285016a01340b0838b0272061c753840f1c9e187c23f861303ae037406580df1a9e167c35d82b70ea612e436b8760830f04e412d84350c3e22dc9418df1141610520b0c371070a061c2458160849b09342df838a849b078c02680b506ea4a0c1c285e504b60a5427e89c91505078e30c80b50e1e0e440f186d7009a096c978843509f6184c94686491d7e268c3248d4d13da0a6484c41e3809a096c97884350c26165c15c4187886a184c0f140b5816a0a5c03e8357059a287208ecc1d02b6357a05ac0b5009a04741b892f11e2e0a4c0c3824d0da618640a7811b191a0fd406580df1e7e085c878867a849b04741b8804d1e2e4bc414980b5030e17840a7811b191a0fd410b916926963cfc1fc930d0d82287c206829511760dac3b18b6f0dd619cc308861b049a154c519424d937214b42a982b0830f04741b88f1706d64bc41498295009a0d641ab814f143e22ec08d8c8d07ea037c10b8df1097639bc3538a3e823b013421a8357087a04741468cfb1d7e093208ec43d023a0e2c3a58769023a0e2c21e8357009a)))) (q (q (ReplayFast.packedGroup 6 0x89415e82cd058e3a9c1b88f1722ea0dac02683f5026207b42b68553185226d42c94021816a000c1b89175224a00242fe8f1706d64bc414a8ea724460b34010873d0c46277424a8df10e4628ca010c6d90d4a1a8c311846704e232b2001c0b50006488c01086d70d9e2732010c0b50006488c02686210c2e188c79d80970032009c03e8acf133e1b3406a80c70b36125c36986c1162612240104003816a000c36486d30901090635e827881072da458c40699a72245c61f402180fa013421a80b50c9213ec3108069059a0e44740928d0bea26d40104003816a188c05a80030c4211bc041807d009a10d412082670dae139c3768ebf17220fc494a4267816a01f400180830c420904133827b0502330c14686210bea33ea140c0b500fa000c041862104820134133827b0d9a0a02133c46f0dd90906026843509721b0435c859913ca17cc6678ebf16364a42001c04d000601f421a82410dae1b0c1f14241800601f405a826704f61b343e98241056e45a414442b78ea21e1a144c0b500fa000c133827b0c421b34026828180620bfc15b427b809a10d475f86d9172218848b585fd0511099e36086870d72099a120c2410dae0bd2002c27b000a0a0217ac59900fa090436080b508ca1884001804d086a0bd41468cc3067e26d42fa84c91496030494c42f584821b34001803105fe02d4310804d056f10d458984fc8483119423980b500fa000c12086cf09010a2600492988483013475f84350b3209045c8928b252a4a042638874800701f434580030dd9099e3e982408007000c23282970dae099c14482cd19f50a262cc80b50c422ce2133c0030dae02d43108267016a0b34558426788ca0a5c00186d70b3202d4310804d086a2c4c21e4003816a119414b807d04ce1b64262804d0c42145c22d843505120a3416d82f5032e07ec18e93551d7e368c6938ce70b024a148de918b00064a52144c0b508ca0a5c03e82670db2146c026843505120adc7408085058e0af4589864913da4a248e0922725363bc46079292856f02d403e82670512119414b86d9098a1884026843508e20adc27f82c300122c4c5ef42898d1600c48608a3c84cf119434586c30483166431086b9199e090442086b11d020b0c2fe84c884831d2c1c485f304cd01f605a8623016a01f4041804d086a0a249118029012e0064013937d0816185c79d833b04821b044e989bf131a244c4af907312910cee04b80d30ada0eac8118efc851302d431082890da6013436a8ebf086a0cea13cc28d198609e2144c07d05121b5c2b686c105450a2605a807d0c42013421a8289002a3afc25c833b8c2e16b214bc29521e50a2603e846f016a020c2b686a51b6d020e04c846b244501f603e8623016901f603e86d301050906911826f01a61cb2041c07d0d9a020c05a824105ba45d43a8874f06e60dd431086d7092a11d47db826f012e034c3798728848301f436b807d0d9a02d43e9807d0d9a1b0411282970b3202d43108c291671089606680cf0e5507de00a86bb0dce034c112407d809a02d403e81f71d7e10d436a8e8122d6333c3e983cc83ef02d403e81f70481099e2cc87d304cd09068ba8e8106ea04ec166824083ef02d403e91750e9e1d4404181f70d8613c400a84752136488a0fbc0b500fa3a048b587d308f901f603e9169051a0dcc0fb8b2b0e2a09e636a8c7683ef01f48b4874f0ea20a342388083016a07dc19f84f505a211d47e1828883ef0134310800905b64a341818435067609e426284ef03ee07ec6f88a0b0cad09e621a859909d609e219dc94f079e11b203ec04d016a11c421a833b00f9108e34584228677188436a873d0d92002424a8ccf0992099c14b83910712033406581370ea21d2c809816b067501f603e86cf090202d21e7c4ff0ac60f3a03ec04d016a11c431080830012166413c850f059a0a5c1c88389018e033403e8f6b026e1d443a7837324460be459784748a1f013421a84eb9d7e0952238c5df0169020e05a808322ea1d2c275876909d6020c05a916b0da6013436b8e810132488c232862108e2218c21a86c1059a143c36e8ca68a1f16640268553149513ae05a808322d612063108d2e879b1cf41e6447d8b32333c1c3c2cd0aa5020e04180b50132488c01890ef16560e1c16d446d84e2333a1c3c28d0a460bd60fd831a837306e45fb4267856e172c6674083816a0264911803105ea15a413383870dae020c39e83cfa1821b0c3954083816a0264911801f08ca188415b84ff01060b444ed4387816a0264911801f04ce036c01882f508ca18840268435136a09e419dc0210e7a166217ac6e905fd09e621a85dc80430134264890d079e0b4416182cd14d2008479c8b1484cf02d40e8c621037744042fa41b98e12101c5da8c24816b099c75380b50cce06e4632804d037601146a780dd067506ee0dc8615009a02d41338c651d4e199c0dd82dd06e200bc40f86ad0ada11b40eb80dd1a9e1cac3698186837706e430d81bb0372099c75380b50cce00c49788c6506e20b74026833b01ba3cfc0e882f504f2353a19dc02f06e218540eb42f584ce02d40dd81b91d4e199c9928c65009a03746a7868b05ea1d2423a847d0ec617ca195c72509d50bd61338ea7016a199c632804d037206ec99282dd00620dc479f81d11e2e4d2c2ea84690a8a0cac36b82f48657) (ReplayFast.packedGroup 6 0x338c5c88daf01922d4418b82d70dc221ec43f88790fa221bc418888f0d3a1a6c2229115072a13340c540ab80161b3c0b0800b052a43441b8804d02fe000c1e883d305022e440c68059055a121c24786d101560bac1e7841513020f92175c2eb062d0f965448c130c5e2c0a156ccd907ea0fe41fe82d71a6a18ec45488b110f220c44d88c19151e18bc584418d82fe000c1e9828117220584005829507a20634371861f055a0f3e1cb840508fa2aa21cbc63b149e22b43ca894b166215fc59b42ad95122d2c2278b02831b000c1e98161031a0aa62028bee831b002c14a90d100060f4450f830d02fe01341e98281172200540b0837108d60b3c169818d0d2a20943a6805119b232341fa80df1e7e085c2fc8e6f097e4af430791671e2a42ec0be8542831b287c5c883e3091234d431d8a4f115a1e544a58b310ae215fc26485fd0c362cda0b0c04d00060f4c00581610d9e318a0b0c04d02fe000c1e98c8f050232246498bd30df60f44516800b052a4344095837102c20ff41f982d7203e21ec43c87d110de223c7318ddf222a133c266839503190a0635c800a82ff002c026800307a60f44154817f1526324460e8db518a60a04116849284ef19fc13b8b2c85033ae472288290dee204c81987a282ff0134154843500161b3c35c82970cfe1064001829505a60b04167847707a60f4475f828119c6315454b8c931842139c5a8906505ae0f9440a8813101e210c4148397088a05f4116817f09ba2c3c2bf80b31a110a06026800307a60aa475f843500161b3c35c82970cfe106414a82d305820b3c83d83d1079e0ab4310828905022b7c2738480855b0f3c75f84350cfe106483d849f09d6209486a80b321ee02c424b8db708ce037c0b58617086e13bc2fc8e6f055a46fc132918c89df1d8449d44eb967e139e1a48dbf088646947659221105a03cc2678795000e252a24fc3cf1d7e10d433f849f104a43dc81582251e4218f43b08a80893f12041a48e0c89032d2c54e86fd08f90f3e75f8a2d19122f4c31d88ab101e4c8c63742a980160a5c33f8295009a000c1e983d106e2434415483cf1526324460e8db50902124e58686211a75120602c822d1c821bdc8158f05027234ea1e7c00b052e0a548688059009a19fc1b882a920f6000c1e983cf090200cc2438d3e890304e469f43cf809a000c1e983d100161ae414b829521a219fc1b882a908d60b4c16783cf0902124c1a4894b0192223496589b7142639cc2e08bee8927013400183d300161ae414b846d052a434433f837105521b3c1e7848116622d2c58f89bb115a1e540508b370c3e2cfa240c0590dee1bf48158f05027234d21e7c04d00060f4c1e8800b0d720a5c36782950cfe0dc4154907b18c6322437e83cf0c4231b21e7d0d100b20dc40b083fd07ea046c9028cd882c3293c2bf8c690c3e31b2005c04d00060f4c0058161002a2e441e784351d7e38a21e7c00307a6368c00183d31b4e013400183d302c20f3c18b82d71906367c6068cd326b6407a18bc28d06e2013447b8355062d11f623e8a13089e2c7a23ec40513761ec4456822d0f2a252c501444f845a03220b0c04d00060f4c1e8844f086a11bc75f86210c320582239c5a3129511c6310846f80060f4c697446d86e2013414682ef001a0d5447b42a99aee0bdc15488f688d73c44646822107e9113e1b88ea70016000c1e982cb0582434469786d102961aec6bb8e4f1a25002e361800a87e33eec47b43cf879e0fc46d18b47181a369c6418983136d10f626086f288771d842344419893e40b43764239945208e2205c0e105690fc66418c0d080a369a1f1c0e104ce23c21e7c7ed1b45047608e8a92855b3bbc8df9225231a404484b928f21da4a1c078803b0646044c10389948017000c1e98a37001509ee45f91110616376a005c00307a61b6400182d3001502ae753840f23ed002e00183d30016187c697400b80060f4c697862104f6000c16586d10b320b0416783d3009a0f440058ea706e243441b58937055a02ac2fd80d70ea6222435485c30991002e12d83030da2166434b8435199e3afc2fd80d72506002c7779291228e05f40d5427b800601341e983d10c4209ec66743cd8832394a19fca1f11750cee027808683ef1a340fb42f59e6a0db2145ca5f095629fa144c4931f9d0a062dd8d1284f733fc5808da3168e320c541822d06921cea13cd1d30f8506e65528a4b037226b44c441f78d7607dc04b8ace84e305cc0d940b596420ac403f82d4800702d430e800283e7207c1378a4c83db2f4c5168b2909a631ba010c28b0aa5000e05a80031d4e0dc4911916905e21a2c01081ed0dda22d435e86d30ec107b600180b506e245a41788ea7244600840228f1722ea4bc414a9125009a0b1c16682bd03e61b5c36084950b3217d44da81ed04ce0a8c30b866e84cf038441b41f380064bc415e82cd058e02d41b8916905e23a9c9118021008a3c5c09b8293052a0a148ba9125009a07cc36c85f700121d84234881f09fe43040f68e670fc210ea0f6c36b07ea07b46f8844e82630dc475383f5026207c40f6810e83e71b0c4be84950b3217f403ec4c9195900860108003016a3c5c1b8804d0daa1b0c13381f307e9008605a80210da6013436082670c4601f2133cf09068a20da03ec0b50006449401086d30b324bc414a84950d82)) (q (ReplayFast.packedGroup 6 0x14c33f82cb0d9e0a5c83d82d305820b3c1dc83d3178a0722064c3b90016013422782cb0e960e3c1dc800b07a60b040648149026e34bc13bc2970d9e09dc7d08a7308ca0f3a064c2cb0e960e3c09583d107a60ee402680c908d723f4472895f1292259c3ee89be87cb2afc634818d12e9089e5948b2514062c7c54e87dd168502ae0558d80837f30743ee8d7481930324165874b071e0ee4005874707a2013437786ed037e1e0c1f285670062287c17c86191b350326165874b071e40ec02683b907a60f44160800b215a1bdc3bb816f0e1a032411482cf05a61c7c38e8775044e038c087846b0db216442ba446b852e1b3c2e18fb2889f007c3a383e5087a415c37781bf0f0510f600f801d0e3e1c7417c843c8893096c0048fb914ad111637786f10d16130220ad39910050f9e14b86cf0fc50cf60ec821d043e1e020dfc51d067a10cc0188f5a823b105463440c981922ca45928b1f153a0f9c5a140c9823a341c0648c68823b10540648b0d1aea04740df8c52882b2afc5e98c2b18ea028c20a444389da1df221dc28d213a2092208c1ab082110d60438552884716742a9441583823c62098c77702610fce243840e87e30a5c14a86cf0c4229cc33f838f0e960fc4377851d0efd0fc61c7874b0ea23d5c23290ef0e3a185c21e41c987a2002c026930f250607241c783cd8ea21d2c7ab84650c22130448080df14cd072673785f90b32096c7358a3f035629f41e68a5511da40bc8b08f0d03ce07221f2c775135e1bb21f1cf05079f0be438f902a875b185403e43978eba370498d8eac8187030c1fa43958c923eaa1b0c28500161c343088513069e171c3d787470c121df21a7c70d1bd648ec28e80cd289a1b54748433f820e0b52009c00b0e1a37ac142804d067e45d41b08395072e04f43a385c72476147406e944d059a0d3c00943978e1a16542c783970b8e1d1c8a48e210ef90e5e91d851d01ba192ca264395850a0e5428d8422872b0a4c1428fc71f790d863868deb06c20e5c09e83950e8e108c2e3851724760374336851d0f050e5e36a85950be50e5609e8a4109150d86308884c86b7204407140a99f8e0d6c01680a886b74bc4386833f071a04fc0d48133159e09fc1ad82f8867f1d2c3a7898e862f03448d4909b02da3d82183c2bd1ba50c16325877885f71d7421782af07590bae37e847285bf1d7435d87531d5a0aac72742ad8ade36da154d2f11d4e0dbc48742818d861fc2126c5e702860134042920d0196298a116c3ff17fd04f6386813d0ef9061e1ff8c0a80d71a2c3ad8717103e0af43ed400b80161b24035417f846a08b457d406b809a05fc035800307a63afa0bfc17f0c3a000c1e98c0d049a061c00183d3160208b4222882b101e4c8c6aa424d80060f441e98a82830f013400183d3190505fe00183d3009a01ac1e881619b0202ac64140fb964a280c4068b4081572a0c6068c4b101a3552035c00b0d92000c1e980ab00d611b407d8617051a002c1b080b306e20c7486881f107ea0ff4081cd9f19fe36646d388b31add03ee035828d21a2002c1b0831d00a201341b880fb0da2040c28580b68207187c07dc06b051a43440058361063a0144175846d0156000c1e883d3143e053c34782de80d7002c36484710156002c00183d1009a01ac08186c901f5040e1b8888301c2037c1f183f1005a134418640fb800611bc03582cb009a0dc4005871111ee0bdc753800307a6434436881030296061a035c0ab009a000c1e8800b07a61b5436482cf05960b04169806b02c218648688371061a24140bf811b01f5058600183d300161b240b081d78c2634ba0b0c04d00060f441e9800b01561b5436482cf05960b04169806b21a20dc403e801d005a00c40eb80df0a4a058203ec90502fe1992035ca3721a20dc47538761050201ac368814b0d76470a035c61520761d8453885fb01ae096c235833f049a27ac03e857100d50a061b8876121a23a9c83682f705021894368814b02061e5a140c37121a241b417b85fb01ae096c2358ea7008a1034207833f0e8a15c42a0824d00d627aa126cea12262459c88e9157229e11242658006831b28b41268abe8317396c7f284d5123905fe06e82fb216d05862fd80d704b611ac0eb864913da032c8ee92b7257a45948d090b9010e0cc40488555112a3c4a055c6bd001501ae2fe800904b602ac0b08b1f080a01aa0b0c27b150501ae5018b45046a01aa055ca2d04f62ca2005c00307a60134005829502fe02ac6d88c91183a36d40b08c530d722e444db88a91162204c4189027110a2d3a0b0c28100160a54868837100060f4c026817f015632446da8c1d07a22a4c6d88015172226dc454887902c22df418b4161936e22c441888a910f210146d88b4f0dc2390416b8443045a0fe41828307161a07c47b240ab809a000c1e9817f01563afc21a82810b2d02ae00586cf0156188400183d31a7e000c1e980ab0502002c14a914d1d4e434409b8ffb06e21a540b082eb0876019a0b0c04d00060f4c005829502fe3a9c0b080ab0c42453486881371ff60a0434a8b9103160aa414a914d1d4e434409b8ffb06e21dc44568795115221e414a83d30582252c1cb8b4d090a26c491b80668317304c20a8b4b080a260a055c00b0d9e058400183d107a605fc0558a97161e08b46d98c2100160a54868812b0502) (q (ReplayFast.packedGroup 6 0x848b4813d05760d8415e8c8522a104f60029169009a320c69d82bb190a184412d80090bee295c0bf8b3f1be20d24162913081370a5436782971f660e32014c613004309540108a1f08de12740028d2f0dae4b641ed85f50e420aec166847a8043095400291690272052c13d809b0eba0bec16f8dc1027a00a404b80c701a207cc4e686d705861c8480a8020813709540a58139000a45a404d92d90eaa16d42f087530d76034484f8df6813709540029169009a04ac113903b0c32026a15dc005071109ee0028fe28137096c03381bd01350956002838a831704f41a7818a83db07b452b423d97de345c61f880d1a4d07b66918d3912d6339c2818de483c32a4c5248a8914ca29bc53d8a8f0c521b7a0e4c2b51aba0d0a0dfc09b145903ee58f80fb168906f615d825b02de05fc4ba418b8e8e171a0b7caa915de2abc4068afa826333e461a8be1101a33b2092cb29157e31a46158c7507d2323a08fc1e12195026e5018a4913d230b453d406784b604c2006cdb11a0e2d3c5868d7507d2314a002c067000a07ec092400587a6003469783d3001a001403382d3059e0f4436788250bf216c408f8cac801b001403382d3059e0b2c1dc800b0296003436486d50e42170c2df831d016e16c404d400d8772019c0b783d107a6013400686cf089d049600282cf27a504766478c6918de063463d860d18e902c667f8d6f1aaa367c3068d80801b019c00282cb07a61b642e186e2800b001436483d3001a34ba04dc0cf0f6500361dc80050d92019c0b783d307a201340a4844e800b00141e9806705a60f441dc804d02de047404d88d10bee00242cc8889023e0bc40588125001a3242092d2bf1c69047e50f8fb3081a132204dc61d07720474033816f000a0f4c1c182d305820b3c16583d1009a0c344688a1f207604ac7d98611081a01f40c590ad013504763098067029201341e983b902de0f44227800500ce05241c1804d07720f4c1e882cb059e0b4c095816f2076047c03e8031097a1b3c0c581250c3216642fd80d704b604740bf900722c1062e5498a03145a29244f4834901463732092cb29157e2f4c6478c6918de31d4051815b0a063cca08fc44f0162089c3678619023b17ec06b825b04f5026e11381bf01362b4c6318cdb1862111c5ee409b844e06fc08e81ed0136390c0de834902fa1cec189411d85fa4d5c06680e1118204742ce8349023e062c75a817d0479019e03386c907a634bc31080670daa1b2416983d107a60ee4026861904b617ec06b8a831cd64a0c0928fdd0b8906f65548a9d09a62bba0b5d2cf26ae1dfa033c2cb00ce0e3c1b990d1000a0b3c1dc800b091a4192033c2cb21a2001416983b900160f441e9804d00ce0e3c3a583750c421874058816b0c2e2da4056d2e32095019e16590d1000a0b4c1dc83d107a601341c7837500ce096c05680b102d74a0c0048fb8816328845498a03142628b47a78a8e815b019c02683d307a2096c165838f06ea0b4c1dc928303921b3c5e285fb01ae39ac472406785960e3c3a590d1000a0b4c1dc800b07a20f4c02684150c3234bc36783e7118236e410b8432800b0b3c1658067063a05ac0fd8067059e0b2c18e816b015a0ee4005861d071e1d3c002870d0daa1bb429a8744800b0f4c0b58621000a34ba006c3f118a500161dc800b00ce0b2c1c7874f059e0c740b580b11f86411453c861d015a167c1e983750c424194006830305a60b041e8804d0d9e17f400482a32506222453e8a55000a09943f4936d037a09543d683e4837b2c2c19792bf216905ae1e88067059e3f0c83282ed02d602ac1e98d2f009a0ee41e983d1059e0b2c033816b1f86419417680ab063a06f40659095089d05ae22483d302d634ba224c04d07a20ee430c83d302d60b2c1c783f386ea4a0c0e4400188660004533416b8596019c1c78375059e0c7416983b907a20f4c367829715e62b7c79080cb02d60f9e2fc8e6f07cb39ac52b40ab852e1b3c1f98fb280cf019c30b83b9015605bc81d806705a60b3c16583d107a60134309861104b600242fb8a5704f62cfa098c3e5165102ae033861705960ee41c7837500ce0b4c1e883d3009a184494186130891019e16580ab06e211b48a68ff300ce0f9c1e9837105963fcc697406787a60b2c05590d106e211b47f983b900160b3c1698ea70582453409b86bb1aee019c6978ea7229a434409b86bb052e1b3c36484650c3a29e48158599026111b616580ab21a20f441e9846d143e34bc237c2970d9e3e82236c3b901560dc416590d120da0bdc1e8836b1d4e103c06483d3009a0f441dc844f8c32072612d8d550aea2a0c6778c0c8193121c14b40ab87a6032405581c9070605240a283e71a5d07261e980ab0c420724697443d98a62a4c64883f1983a357c4068d8e879f0be428e80dd01c21c7c1e741c987720fc400540ab87720f4c00580c9027a07240558d2e879f194c3c241bf961a314c54981bf192102ae1e782cb077205bc02683d307a240ec064800b027a0724167843d03da1864055443d879e052c16586d10706032404b86bb0b721d4a1e7c3d30772002c064813d039234bc165838f0e9e1d441dc800b0c323d5c1e786ef087a02f4165838f06ea0ee41e89283009a1d441e982cf00160f3c05581ec879f3fbc3eb877e83930a5c367867f083207241c1929e8393) (ReplayFast.packedGroup 6 0x184c08f809a8207040c084413d9a2e34d42558cac8207184c05a40c980060dbc64283b0816b001400080030192234c05a80050002000c0648013020604941b78759026306544cc4125823a351a081c001000a000c064875900260dbc09c81431ba60af405a40c98192000402680b5052a02c40814109800a000405480028193004c06480050002000c05a8109023f047415e875906de0ec40ca88d2823b1d641b78c851331042600280010006478469780c9800a0004001913306de004c0a1814b0272013418b86bb01921d6481d861913da192412d81bd00ce05fc6ff4013800a000400940c99d5a1d4c15581e2816b0014000809a816319ac6d3409ba04a000a034c2ab055e28f2009d337000500060008013000a01a496c81a90dae0f6c3668721028612547d486d3030101a604d8001002604fc0028069051a45a41b9848d0bc501a60008013028629dc0008013028601a4054d1e11a5d01a6026809b0002004c0a18bef1a7234d46368c3f00d234ec37c83ff08ad026e00080130266050c09f8005009a026c899828d22d21d2c1b98f3b0bc600cc17480b101521b3436b8fa90ce902c63868443229102a602680010026050c04d800522d20dcc099813f22660a342f1819705ae34bc14b843b1e0a0d1c81586f718da02a44478bef102639da054c7351a75026e04d86cd0dae1c8400292d90da600047d484f707b6004c0a184950352154a04dc0010026026c054875d06de04cc0a1813f133e0e9c81240a98002004c0a188d10002004c0998143027e34bc14a867f052e11bc539846716420ac43a58276813700040098143027e04cc69786cf052e047c53983e28027001499b8012804313dc2a940138026001416d8001004241f430980a90da61b5c7d4875507b61c8424a859902d6026c1668d2b1a5a34942c1892d04f902a6002802120fa075a010c04d000a0b6c0008021029e34bc36b8fa90eaa0f6c39080c901560cf405d80b4805322e44a2931e8043004c026800505b6000438981250356186401482951789004e0029337000a02a496c80b10dae1c8401084950da6004c27b81ca81f7160c2bf8ad68193474c05640b595ca34a44d68d0e815300840588d2e8027001400080211f52004c05880a90db202148338247036d004e16d89a100260e32054c00500023ea4058802105b617b436c8013015102c6010800505b6000402686cd052a1b3c33f86c9052e2e241e68a73261e1d443a585f3016a0bd41e582d1021206d2010c0050002186412682db07162684000871300421b62014ccff18962c046068d811ade2d1c05186c680430a5c83d82891711000600280210c22184c09e80210052184400086130bee00240269133207606f412d806702fe37f2000c00100520dbc00280c880530084002811d016200a40df85f70012001402680fb1966058207dc25b207606f403380fb02de04c40bf823e837f184c01041bd84b606fa058c021000a02c408ec6d725b2184416c40b1809a00a40a7816080531844010c001000a00a4010836f023a02c436686d30dae4b641ed839709ee0b0c390894d0be902c6010875d000244cc002836f172e00a405885f7001201a470540b18002008489981ab023a01343ae800506de00a409c814b1b820aac0f9840f1c9e22d423484750d022a0c641817f016106ae4e988fd12be244c4c6895b137d0476002802106de0004064d05b052a0322010c029000200140d5811d027a01340108160823b06ac0268029000200140a5811d0d9a1b4c36b92d90eaa0f6c27b87210b8202ac21a411d809a0584026812b08d6001414a86c9084207848b4811d207606f411341ab8052000400281ab027a013400282db024a29dc11e81e083570014014800103561b3436986d725b20f6c390859907220b340f6c5bd0aa506ae00282db009a096c09280fb029e2a0c0b7817f0262028c1c888b71e99053e002907c8053053c3aa800525b200a436b87210c32125400083db0ce606ac668804b0aa5072e1ed8387013506ae0a780050dae4b6433980290e42186424a83db21b2154a0a7c029146d032615e83968053001430c8cb300021864002907d15e240ec17f802106de1d7432182e307621b3c14a86cd0bf239bc15f891a8043287c25e86cd251a07b2000c02106de0014064838506ea00a40a7804b00a206ac18e835f06aa0c6c3f38a1f08de1d3c3a58a81009a000406f84c31a5e1b5c21187208357032401083750052053c025836f2506001402681ab0c22096c09e85f713b106ae01080c9000a01341b7838506e60dd4014814f009626840e58a1f08de1d3c3a58a811a5e1b5c96c83db0e4217d453386410cda154a064c0050052032404d858d027b1b5c48c411f852e479c232812c81930014014809b052a163436b92d907b60b3424a847b0e41026e00283908053184c002802925b216fc04d40ab8196033c303409b809a001401492d90bc2096c010837306de1d2c2ea86cd0dae1c8436984f707b6049c1ba928305b60f3c1c88293116e0b344e481ab0aa611dc3c984990dea1bdc04d873304b628ac08f89e681372244421828b09b500a6010836f06e60134014812b08d602ac30c804d06de0fca014c02106ea0dbc94183730e96001402682db079e113c06491e680430014010802901361b5c96c86110be9026e00280290136))))) (q (q (q (ReplayFast.packedGroup 6 0xc4343806b140201f2002c001000a00240a484a2801300240008613094500260018371000a0024000800b0eb6287c97387530cfa34ba004c00100063a9c1b8800b000a052c09c91c90b7224a2002c0090007000436080670c26004c000804d0052000c005836f0ebe0acc46689f702d246a421c83bb01c20d14140400380021ae469780290006004c93d400380ce18840098029000a09340a1807b0006333c16d804d0002068430f800d0b324afc70b407b85b600043ad86850c6500a600980010052002c1b7875f073500a600084a30002004c014836f0566370409c933680530014000804d0051019e0018d2e80531ae40b04013809a0ee400283d100060582002ca3700071ae4000c00507a6000c1b892f11e2e00a4000932f026e026a000c00500060f4c978828506e2217478b8001075a004c00280030052019c3ac86d307a64bc4149837110ba3c5c75380010156199c03d868b008a22746db82250ac60ecc2a240ab80260014014800307a60474978406798e20a9c0554029800a0f4c0018f1725e20dc442e8001001610ac0148fbb0c4618548364029800a0f4c0018f17001610b417092d925e20b1c36b86cd07b61b4c1b8885d1d4e000402686230c36185430f85f51bee199c0d380450ef631ac5728d251a1e34b459d823306922312001c0010c46000c05c802900ce00143ac836f07a60ec40ca91d48053000c05c80db0052032400240db800a1d641b783d30272050c06d8dd2817300142e98002805302e4014800507a6000c3ac836f0dae4b6408181090bea065403383b0821300141e9836f0d9a1c4c1cb80db857a351a05cc00507a6000c46985e104120492001c029000a0004026800b0da6000c30a893f066900a600286d70026036c00080292266001436983d3017203263ac83d300ce0322081c5d30009036e00080292266001436983d30dae4b64001801301b500a6000800507a61b34026800b0da61b5c96c87550e42040c146885d1e76187c30a82db0c360dcc09385f5027e06a40e48a5905aa0b5c1a380290dee31ac08483fd06ae223c69687390b063492084d2d90baa14e4313810906ae223c69687390b061aaa084c109023e160c39b865e823f061c6244109845a310a081c00500160f4c96c86d70da6000430d861f01b717d405cc3590531008630a8416800b00148f080208157409414983b922660dc43ae842912a20aa409083ae8013098478b400580420014429837100023a9c055861b0c3e1b3c00485fd06d626446f440058002188c00240ab852a12441c740a9895628fa002c01314ee00840008615000a41f4095804d0d9e000430f800313ca34ec61f8c6d15d2348c6938cad0382160c0f44021802634ba002c04d0002186c1e883b902c2000430d83d1009a1b3c30f8e6f0bf20012009c61f0001001612d83628007186c000c0050002004c1b892f11e2e361409b80210152026c00140a980420004002801325e20a541b88d85224a1b5c30e811e80430004009800525e20a548928d2e80270004002801300060dbc15390cf204a04dc04d801300020014054800280270004002801305b645a41b9828d004207ec1c040138002001400986cd0dae187431080ab054e047a05acfb10e4d02b606380868157004c36686d7000200843e986210c2e270430e8755000a4b6402685f507b602ac8ba8e8102760b7405c837306ea0adc1668f5504de02b2009c001002602a64a080a8802702d414a80131a5d02d605a800500023a0402681610d921b3c00080051d023a0c2fb8391028a036c004859911122c6c71a4021800200140268013016a040c001913306de478415390cf204a051409b8285062e1aec01089f9092a16642fa818f0b96026c6564103816a000400281031f8e185c9118031021226840c58388821344cc1204103816a004c0008005009a040c098913319860422098c103016a004c000800502620a9c4fc811e82630004002813122ea1d3c3a5875105ba04ec7408103016a004c0268d2f059a185c7ab80ab005202644de80b90e3e09247aa4131820602d40098005009a0426084811f923234ba084c6d702c1040e05a80130002001402686cd052a4784367916b001217ec21e83910b324a3444492bf24d902d630e800081371d641834067857a4092009c6210003001400092f1052a026c00980218da634ba009c09b016a000400292f106e245a4033930d05263c5c66c8ea70026074c71e802100060a5469787590dae4a8440f81310b3212ba033c09b000a0084001800125e20a4c75380131e2e0dc40338759074e04cc08e40b58c22004a010c09b0026001400092f1052a019c36986d725b20f6c16684950e421844010406780ce026e309801380020dc40028f17002602d4001875901364bc409891d4813702d4002800125e2004c78b828505260dc48b4807d0136000c3ac82bd019102d600080051e2e4bc4142829306e245a403e8013013641b414a86d30dae4b641ed82cd092a1c84010875525b23ea48f2829f0cd222e204dc3711d4e04e472786bb0ea623ec3aa800a8027004c033c001000a095a009c00500020dc48b492f1009a22dc992861904b606f40098001000a4bc41b891691e2e013430c8295116e4c940de825b0b7e1f3c27489fa802719244f6806702fe4502000c0050002000c08180b50026) (ReplayFast.packedGroup 6 0x47c2047c54724361cbc209843f01e2023c8f880a1060618843118353092a07e4383880724ae3e2493487a91da1028620981e926ad023e078805f03be0e4c04784a706423f6c8da8807100a112c3d48867211a02941038f8903de4392014c3bf0142236200bc00701ae17ec1df843f0726005c4868f890052106c20e8413206a44fc07480af0d2e1d7c15981a1236a0304181835d24360c8c0da40c1877e10fc1c982f923e203649dc88091ef62f2a057d035200a1b62014c3bf01ae17ec4868f8901421b6439783692436114407592df005201848464017800e035c2fd83bf1dc2017c00b86d90e5e0da490d80f10052107480285fb01ae4bdc12c82a302160324028c61316f500a690d843f0726492c228832514364bdc2b98351054649cc402880b24c2084440d93110aae2af4934936324ea47c4374872c802f0efc1c9875f0566227c0d080a10836107402891f10a3a1a24180835d1d5a005c014875107da21f43748af50d4a3c9c30780c880a3028420e83bf056646d444f8ee1087e0e4c3cf93b926da20243cd80af227e438480481c905c6055c0a68ef300a20e52057d42304b203f490d8f7b1f1102861df82b3236a1d7c0d0889f0d2e10fc1c9924b105e06dc73e8f2f06ba3cc43fb90e50fb247c2003c3bf000e070c5bb4007a66217d4310800680e3192400a80c1126649da003c23d023e10741df8759034208fc0038071015e09dc8c44071877e08f43ac811f083a1b04003824107620dec11f93310bea184c0ec8649087e01c41b3844d05a20a1449a814d006a269c0b78ee3228246b44dc840280e3047c11e8007077e10741fe8071206a1162038c6d3047e0efc3ac86c104820ec499885f50c2607642ea843f05aa13cc30f828504520282003c3bf083a4cc42fa86130c92106c36986c100e20d748c492f70f863a6481a85bd05461cac8dd8553126646dc7719263000e49da038c6db047e10741df93310bea1d6430981d90c92106c0d086d30d8210fc28e8239051201c41b3844d05a2187c0a985990176154c49991b71dc647cc7c59185235a0ca4073807880e31b6c11f83bf266217d43ac861303b2192436986c1087e0b5455d903515ce1d3c4e38dd30322006c593808700e22484072893d0f1a0a043e4809d04d90a263ac81a10da60a7400d8ae70e9e374a142c6491392296c771914121ce0b24805423d857e4cc42fa83bf0c261164369811f04521b041fe93310bea175430f80a0823f0a241df811f047e0efc11e8fa3266217d436986c1087e09fc15e82bf050a114400a861f25ee15cc3e18a8b0c2646ec4d3831105010a261df811f077e08f499885f5057e114497b82850c3e184c29042858da60abc36083bf047a0afc22892f70e5615cc15e823f1f4609fc99885f5087e1b6c30986ef1ec218d407289a7050348748f987c9230902d605a88b884ef286ca11830104ed09f63a6829b1c9d09ee897890a84ef481c44d41ab868206aa139c2d7136109268f187528143269c05082491b0502863b98de3115a33146bf8d7b19ee1e54050426f92b227c2136ca9b153218dc54f424d8cfe093487941c38eb2070a130c06921fe28f212bc67f15cd095633f91aa849f18c432f91910f6d09365398a3c848f4cc41238454823f047c22a42499bc62e82123c19b1edd089e37e8da083d307a422c8453049e106c113411f823e07ea0eec2e303b9090e7b086f2815f0d747d19189023a02bc445421582ca107c10a83c50019090600b931b02d908fe1bb84130785045e40b8f63083e059497181170c95054e32485991fba054c0b689c90822296c8b190fd20620b24787423d83d241340fd411d86320c74135811c845b1cac13a84c100621a2c51e422781c60b943838274842b191c40b41cd86f20732105c51708fe217a0fdccaf13ad07ce1958f510699045e895811683d3107412141e38eb21d343a88eac83c3187c24c85c483930dec08c81c883af160c4b141d38eb21da20d3c75d034d073e2f4933082830ae46c7858919bd04d609a81411fee0a3c7498f5e839b0a0c7af41cb82ce07320e4c2b3119906fe02b829c837b143413a41b785661d7c228882f0fca431a0dacc15069506c621891da835710e489641a78852073a0d0c02d06f20aac6e94197809e126a0c7c29d04d630020c5c2ad0dd9061e70082c722b5060625c84b682430d74090416f82de28c481c416f840e082c847416b81f203c476f416185a227420a7c64f2786414a090c3d70241052e006905282931a2c53c41458ad2197209fc68b143104ee000916c827310fc4f14137840e25c2099c0e1158104c617790790036007c30981310e9e216481f4131a2163f3426040a18dfa0282092c0e1268904861258458818b2dbc062411f842a098a08ec4131d8904263f293ed04c5040e1e08fc481b70efc16a839d03650326324927324c249b477084cf126502e6208926c8157107c3ae8c4680cf0914128806681370bbc3cc407d861e15ea03dd07900aa456a035c5d91285004e234801280cf41ec006404d8862468a014c6851779004e1368820801b1c7c38e80e280171664936400984e625b2002c5010259000e5a080a319d90006000800306e200141dc875f0566233499b91e10232374c99381b0800b0004360800b000a00043ad800306e23a9c1e88c650cce361416e92f11e2e)) (q (ReplayFast.packedGroup 6 0xd9c7ec90430c32159c2868e2b1a5e1ae4163824c82270efc4a383bf0002001c04b8027013203440b6824280a30ddc2098f4700020efc0288947000d04264f6814124dd01461df80511c360ddc7a388e70212228a028c3771e8e239c000823f00a227b2084c60b0c91026e35c88770b0e0d7414886210b5101ee33f84df05de43cc04d910900f504161ee83de81fb3efc60340ad803202b207dcb5516b103c608987a081cb019404885510f6903661918ff081933b74061cee30c023a12060c6d301731b24059c001173d02be1358001053902a60968133247502962718e5e8143085c10c8538811f2da411286af0e5502367358189011a05ec0c28e70811b062472b8e588117006c2e4407196d21f0a02cc337263d015e151840d019e3cf201ec05f00ca3b6a00bc55b0ab2498a005c007002e1af436085fb01ae00f4311800a807b096c072401780e21d740d08721002e069c003803d00ae01642fd80d70db246d4397806301664984046890d1882012c97a8087020a3e24936913f24364dd42a580a512da022c8f8408d8eba02cc06b85fb0e421a9c31087ee80b34b642df85f480af1d7405780a107b6015c025805905aa154c03cc741096100f6038875d000e01e496c80d70166498401e8621027901e62fa86210bea184c2fd808f059a0b44486800704b6005c054843103c61b4c2fa875d034e0cf40468b270b7a0c7403c40a98eba042429c4079921a16648dd8721034e1d741c981fb085e3fbc03c808701c600d44de80b9236648647c384e123dd01e606783050db6096c7f7857500f1023e2fd83db0da617d4060872080e301c404740a1a25e05347498f70811f074c06b80a880e317ec3608c29011e17ec3ac8017000e01c40c8804b225e2452038c90d00e20b44166831c80e317ec3ac81a103c61b4c2fd85f50c26096c48687590c3e16f42cc807106ee030c47d8dd307620ff498d8f2f164e0fe437580a10a5602e456140a184b644f405089ea817303ec2958ada814319240f9926e80e317ec3ac85f50c3e184c324807104c6271c7518fef010e007c05c8439147a441406f8521014102e630f864901c20d142608445014101c62fa861f0b3216f4324825b121a17ec7978b270172037406f82210e5608b403881a51d0e03ec56d85210a5502e60fd816d1d462892047c5f50c42001c00b85fb03c6032436987590bea096c30980b91b5644bc078808f051e13cc7b8408f8bea192416a861f0b3203642a98933011e26e496880df05c503c63ac81a10da606fc16a83cb03f60b8c32c93de8173001c00b85fb03c603242fa86130171032651482a311f6038406f843903f502e600385fb0da617d430f80c8816704bc94e877c815f035c2fd803d225e103493040a980a2105a00bc0170da62e7a01ec0d70bf6096c89f818d076e05fc0548138802f0acc36c8017007a1c8496c83db0bea0b0c057803d05661b6496c808d8c3e17d203bce9500fa3d3201ec00705661b64059803d0eb218846a4403d857a0afc16185990566096c05c8151225e103447f855314723bcc2cc85530c9201c449981311dc6450492c926f24c626e490e90ad00be03bc01e80770a960e94873879b249a023410140b984b6166407885f5136a475c05c40f184b603c420683a90c26272406c40f18c26032612d85990c92036406489331dc6402c075c183228102ce00382bf057a02cc12d861f0bea26d4072c575227d032632489a712ee3b8a00bc01705661b6496c80c90be9005e15986d90eb2005c6a440c985660b0c36c80170e424b641ed80c18c3e02be2cc81ec80f3449c883911f1e9a0c8403c4017802e18842d282b30db21d643a88a710b4e0af416182af0556001c30f80e505f202ba00bc0170c42187c15986d90eb20ddc53888fb057a0afc16182ab000e096c075805d002a1a3c5f180c9003e272405e80c081d7001c30f82b30db223ec3ac837714e20b0c345861301cb166432480e50aa624cc70d40e581b2096c1bb88ff13923cbc1d283f481b319242cc841114b649ba064c3771e5e24e2055c5630e55005e30f8621055e0aac17c82b30db21d6415e82bf0586001c06480ab0c26096c2cc87590c9201c405781db0aca0a8c2068e5f103e0ea406f912f22e614541cf801708820452064c007055e0aac17c82b3057a0b0c11c8613015d03062cc841104de48643728f86815f166432480af225e40ec47f896e815f192412d8599015e154c4998ee3201645049378183082102be12d8fdd0bd6076c59385751d662b248a040ab86f64c72050cb9b134e0c42010c6c90042002e0a0800a800f001c367800701421b345bd40a1800e186436683bf0bf6035c30988e7082d023e8db918524ee498c4b99258800f001c36b8b9e802f07641424007877e02ac00b8007146d00a6016801b0539005e00383bf087e17ec06b801703be00a420e8413011e1b6434b875f0566068405080af121a0774466837b22323f4c0a3808706ce0b341da40af877e44fc05291b51dc21164077835d1e623f648f88547184d029610081ff211a3cbc87240a1877e46d4209841b087e0e4c226921b06460a949dc88090142243482c83b4814346d490d83231dc20b54078834b060648ec1348f44811f107420d81df077e10fc1b490051752486c071808f1dc2243482c8f8923060d9425080a10642) (q (ReplayFast.packedGroup 6 0x4ac1c5897b16f21b4c083897b25b204ac3b487490c32184c19586490b8a187c3a5838b0e8e2e9c0b38b8d16da2e8c34f85811736229437b86ed0c9a38da083c1070ed21d2c095838b02131b345c0410782561b5c366817b0ed21d2c1c5874912f64b642558b770c32184c2e281670c92269c72f85d7256503f63668b5281f711e47bc40b180022eaa04fc00102cd016619c80588123277c117811480eb02849d7406d814231f2035c05b027501a603485270b0202c438187010caa18c4035872f0ed601d432484a90bfe027c1178231045601b488786511c46087c11184071bde04dc6f3406d8ace15ac7188e2d01220194230806c813f1dac32a80750c9217fc03485270e5e12a42c080b10e061c0437e863100d6077c3318dfb10d621b443487f90ae61f7c42888572596159c2b581750a621dcc8208e311c5a102403284610a122124427883b27021eec259809f0bae1e442e8407580d2149c2c080b10e061c0437e86550c6201ac3978e370b32131403a8dff0cc63274435855f0aba216c7178e330c0a11849af8fe880eb19542cc84c5045e08c411580750abe15747178e3308c202448d340758b3213142cf9355020e04047088dc51bae017c03a93b5096902c631888a480d71cbc3b586db0df601ac254878f1c7101ae71d82e71c6d01a603480b100d60462058c127016201a408488a92466367a035c12701f601a43ab80fd246622a4457885b10ca18140358a6b01122e2a07ec0fb016201a407e8111173503f607e8c8081f703ec03481a50c3e34a2058c0b1024e1b0407d80690c6204e443588a900d641046038d2918fe30240e78a7e827303ec034885b0c0a35b2093c615034902c60d280fb00d2040c34286150c621dac32a8649021221ac454806b0ee641041fe81df07c235bc54180b1181a07043af83c121ce076c09382488213216c3028d6e81f701a40d28cd71152216c30286150c3e347206dc6150c9101a636781a502121004397863101b6160c0eb85d702ae01a432f86f710d6216c30280fb001e04e45cd82550d6a2e3209ccb9b04aa2e3a07dc6f701f631d412a8c8e81f71bdc07d86b50f5503ee12a86b518e5036e0d281090802077c1f0876b0caa036c4548cd701f605fc35a8c5e81f7003c5b586b516cd036e42d8605034a042420081df0c62036c0a9806b045e04e443492cb0ede1bdc07d800f029e2d8a07dcc5b04aa318206dc40107c21dac32a81b702fe292c07d80db18b1042631893cd115222bc0848865036a24bc4c98583034d06de0078cd4836b4f344588831115204242eb8c79034f069c007861f16c1069e62d861318b106960db81b5034a069c35f8cfc834b077c0d286c1036906de0da81df036e1ad40d241b78d9606d667f81b7034e06d20dbc72f0caa327c0a085d713261004634800f16e106d635b8102834f335c454885b0c0a069c679861319cd069e66b88a910b618140d386cb0c2633c20d3c6cb19c906960d281a719361bf45658c57001e2d7a0d3c58303ae175c4c9840118ce003c5b641a595b2075c56141998c3e022a04fc09f046207aa0c8c6cd02f500ce2338032831b169c10541478246051a0c4c08b165d00ee01d93fc83031a2c0c041858d0a07da0bfcccb19c630c45698c6301fb08cc07e417b80022d920b3cb950d9a2e4a0b2c6cd078e1b5c005408987aa0222001c00315dd055e37d806882a700040a8ca070d9a28220a7c2551735051e1cc9282827b00045b54051832a014209cc5d90c62198203dc29100f504d6018801f053904c634c8ee4825b085c81a412980022dd208fc19f0be904660008b76822f149c24a40518232014208ac15b154d044635f800e821307045b9410380022e9206dc3bd24f502fe00086190f4902a630c8b7a80d318c431c88e080cf1d343a7812880a317047a44047898a015c72f840d1faa00bc9418898806716cc24d40218bfe1922003c00120f6001c033862b0d9e161c02a81cd12561b3483d8103077e011c01984870be62794010404780ce0d7427c81750c5619fc36786b9083221dc1748587052224ac366907b02060efc02883930222059c02385270fd6185430f8533029e14ec0ec89e50be6038c934816f24c2439484692730a8e1804230850502be4bcc425404782ce0dec01780670c56161c02a86c90d9e0d7414881cd12561b3483d8103077e4c3c2cc827d026a042409481cb008e02fc06d40678d9e41ec00080070d9a19fc83d8103077e014436486b900ce01a408a91df050e0de434189d505e6045c08f85190c2a184c054411f823e02ac084861f13ca17cc20b41098c92042208fc649205606f43268108822f3f641ad4067a0f6040c1df8165022e019c10a4115877e1b2435c867f00a2098451e841b1e6a0662089c0331d263992081c0010206001c08181130002014400c80270c3a41ec0a681151f86047c36989cc823f0144089841b083e035404c8097075609d208ac093012a107c1df81c5164e23e2081c1130836107c1df80511982094c081809908b20da413a80d50132025c1d5410384a60efc22c81030412044c20e841b06d23f6408a8fad0abe164481586d90ebe1a1444341158226186420e8fd906ce0da408182531982082420d841f00a209d438c856f1c56186c36c80a981520932081c10304a633041048113083a106c20f805106d2) (ReplayFast.packedGroup 6 0x8495e40078276001c30f80b0800f02a40018b91002a0f5c03d80b30d9e0772001c21900f604ec30c80b90006001c36c4003817205042cc813b0002000c1ae83670c4202ec10e4003816204ec05c81410b32049c00f8001010a000c12586d90136014c10e40038006007c1eb84510162356406f80e102761d8436c911704ae3e741f582f70ea63fdc087880100fe069a042c0b90276000c0588127003e0f5c04284511e12082c36c858b2055021609d8003003e094412280e3041602c42c581330db1007e05f85fb01ae16640a08e348007007c1eb80030d1604ec2d3802b0c3e02c4042818d08fe11d4376818106d2285a042c0030d1604ec2d38671010a04ea00fc001027602fc00f826b04f6021624380b2800704ec00084650c32000c135827b003f08642fd40038276119430c81570aca000c04285e70405000e2328003017218ac36c4003827618841eb86190a2202c411080210492159400f8103017a000a0abc511017208642cc4003a4c63e2c1158002829303749994121816201ee000807a823b04240f940b1843204ec0908001016204745c2820b045216044c2862912f205ec0fa850110da374442b81030456173a058c0c10161048600080bf02cd04760008b708223082c09d410f82b6393a084c87103a60082057c23302f2400a03ec7bd1d3e08f474d406b84b60442009c255019208cc006d26321be180492e40098d821a4c15e81cd00b60f243ac80090e9a1d3c11d801307be0612004c3c90d260af470181cd0a4e00043ac81750012426c03583030506061c147800d179e232c2418121203a13e40ec90bf03aa36dc0c588df03e6151c064816f00f901ae02d80010eb202bc035818f159e00cc64592d920c5003600484190002426c1e482bd1c06073429382090eb205d41818283030e0a3c4658483008a188c0f9853d0ed242fc0ed8109036200340a4810f10e23b4c12a816f02ce0904064807d8faa01f40e58f7282130f241048db7031604948e9810880131a4c15e875904ee1d44035811d0012187c47a411d823a0762004c69304ee1d643a8806b06ee055c004831882af1a4c15e81cd06f2232c3ac875100d60ddc18c8463090600041e4820906023b1406680dd01c21684328862303e642fc807825d02132c9c12a81f70212055c11980c284ef1a4c02d8759233208ea086c5990a4e383c08680e106da0c0c03e426184c24002002c001000909d692182392489060e76b8183046208cc06f92430ff649120c1d1351dae38140c190951ffd09ce58981e325164a5411e929884df0134131406982ce01a45d5426d844e1d4a135c6210275095612a926684d3496c11c926484c3398411c9002817f02fc0544259975607bc5b84255a4de180487142539cce099c2d0424d8ac221c2124c9110f82364a09ec4a50279091e263813c8487161409e42418aee04f211fc579027908f6266813c8473132c09e4233899e04f2118c4d5027908be2c1813c845b136409e422b895604f2114c5d70279089e2ff85ae844717fc21b41db8bfe076a0b0c60f02c1088628d8160843f19140b0414ba136052a036c0bf00d902d606080b483ef2ad455f41cd8eb207320c6c68b031907661e08246800b2e7c5bd8613175a05845bd86c91756001430c816680f7187c5bd40698b022dc2002c63f154600145ab8069170900160028b5d00f605ec3168baf115221e40ec407b80f602ca002c62d154608cc5bd861f16e2160434f817b173e0bbc00281f6843b028c6ea42198d9e02ca10bd1390ece455a10ac57d0279019e03386ba83bb05040ee41e987de20720f1c1e303d108461bb87528417184c0b04207a4b2494c30090dc8407132427f813c83f71b041ed41f980022d6a0fbc6030cc5007600e801f0d1d07ce30a816083d71ea40f541f18aa604f20f7c57f027905860b0800103dd026e1eb809a83df1b345c541ed83e205520f5c527007d078e0f187050df236920f4cd9513fa365a0f1c2271b3907762cc927082f700045cd413d82f61b3409e41438286059a0ecc6b910ee09cc08141d78d9a04620adc37d0fe5027604e815b1eba3dca0a5c0df0295074e3c0856f0efd05f678190ab02fa4562012c02507ed073e36b83c70386002a0e6c3c9107104e663586cd18d903f609c80fc807704e401d41cb8272270a0e4c1391429071609c93fc838304e425641bf82724f9a0dec1390f6906de09c93d4836b04e445041a7939206cc0a94143938a21ca044c089028645720d2c62d0c6e2fca0ccc21d043e14e20c8c5e1008d05fe000800a82c300045c7415b813a1b941849170827700045bd40a9800202a2051cb711546028c5884139827604e20abd2472276110490b414f879247ca09dc0010d9a248a09cc001124d049e04b809901a6035478f41119be2054a084d215248a110489c4107819a4fba023c3d9008d03f60318fec808f1b4c000933101fa1b5c0848107032204e4093804702a2075c0888166820f1b3496c8ba0808f1b5c0ba8127020e25ec99886cd170205ec0ad84ab0bb6011c854928d204104e600086cd173904ae0cc8fdc8063103415180310815049e000897b024e18645bc4127824e25ec000816702562db45cc86cb0d8a2d9c2cc85d70afa38d2095c00112f6187c5bc412792f604560008b828223094c998816108b1041e08387690e96)))) (q (q (ReplayFast.packedGroup 6 0x37c04484bb024605546dd81270ea63f848ff80411c2e006c34284bf004b004c0b0401b800e4a0c017817101be022425d8047003600b406e817d004a4714775928d23fe06e4042812b03a5011e0aa8007250605c400d80cb016e187c30d81ba8083001c0aa80890081010e20682a3005e037c0b94041833e2ada003c085023202fc06681550192046c036876b00f602fc000800702a602f41518041008636ac97a81f08087385c0aa811b0192054c15180ef03be1dac04180af0182023c021890d033a074c0768f40808726a44e5876d1dc901060aa80c9017e046c0608070800f055408d806d0ed602fc020820b0042001c8a08637034a044420280c1038644d2003c1550192046c0038041043601b43b580bf0416008448680431e5a3ed484781e70c42011a021c155000e010410d81771bb1010670b807b02aa032408d800700ae243416182d1059a380c8dd80411bc237cc0bb8e1302aa17046ec404180c6091c84391391f0648548be82010a5e010c191830b008208fc41f400780020554064811b00da1dac03d89c91b56435c0038e1703e208c409782a3253a3b8c77281850eda060a003c0c102aa01ec27280010192046c4e48dab00da1dac05f8aab020e070c0558823039e37e43b6800680db046404480bf018201b40d180e5045e07bc67440e58182352c10a8cea815317d40aa4091849a02c2036c15500da01d6064811880db02240aa80bf0bea033404480eb00f60604072822b012202fc0aa85d5000205d42fa806d015208d40b3406d82ea055403680751db6385c0f885c1015d033606080cc81d700045d040e580f6035e0008b988123044404880c1017e043c066c61f01f902c606081f30b31024603d80bf02aa17540ba8b7f01d6035c06680c101ca022411781810456385c843859900e202c431180908347068c70b41ad966608bc59a40fd82aa032408d85990822385a076c247210e3e0c931820d01da06b42a682c30f4e03f470141d3a486091c92241cf84ea3b5a0e6c1e324c9072e065871a8293052488641578cb6027a0a1c001028504a610a812882ab012c05140bd82ae02f203ec07d045a08cc058408d8b42383c19f405382aa023445d400f801e467a027c00f00a50026007804e8007002400141c3801e094a086c00f021901f603e80028373003c0dc41b183f6000a02cc059000506ae0e78002804b003c012414f829e000a0ccc1990005069e44b8002824b003c0924191801e07a203ac00f00ea000a036c00f00da000a048c00f0121063e007827880e3003c038408f801e023a05ac0b5000502860508002831b003c0d5418b8386000a0c3c00f07950616007826683030f6c001417d83ca000a0bdc00f06fd05e66b9800282db003c58941659c8e000a0adc00f0ff9055e0078e6682a7003c5b441519a6e000a0a6c9bd0005051e45c8002828314e4001413b801e4cd209cd31f000504ce2f88002825b17bc00141278ec6000a090c7590005046e2f280028223003c0fc410f801e04e2082c00f04b9040e007843281f3003c12f40ef801e096a075c00f179903960078bd081c31d9c00140d7801e2f22066c00f17a903262f48002818b003c1094083801e020a05ec00f1bd902ee00180ef00721b34039849503d61e7205cc2c31c0502ce00185d50ece085c3de8239226d02c610b80028153000c1ed822b042d028e0eb8002813745ec23b8eab013608c42729180813745f48bd82391d55023634880c4800f001c0758ee2801f000400787be81131b5c00140879cc208cc80140478c6e18b4576400f8006011c2de800e810b1b34001400f8006011c2f4800f05a21d9c310819108b204b4229400f8006011c2f281910da6068c00180850d82011c3b386210bca003c2f4819103e20a8c20680df25ee00bc0b689c902a101e603c8002810b000c2df8046801b0034103406ba5ae04bc0f840699c1207c2029caab04f209c2006c0c904720032025c0030dae012a027ca67021242cc438404b8006013c366804a809f000c04486190c3e1b4c36081050d9a2e645d08167173a2e040a18229049d012e001820b0c42186430f8047009e014c96c87690e921d2c3a387570eb2171400086d304f6166420682030096021c0a680cb019e399c112811b0b1636dc646827280a71884027800104f6014a027c6210c32170c035804f0006051c000804704b60b4c034407b8d82000a027c0030b8616dc035876508d207840278621008e186412d807b011a054a03dc0030002187c7ee90150c320594941406b80061da43ab80a50da6000c30f90290ed21d2c31080470eb21d5c3a392d91fba082c30c859900d6013c19d8f05019a032c1128e670dda403c1fd827280d7000c30c80470ed21d64941862100d5014e30c861f018216640294069811a0542029c0030dae0b4c360840d04050016115863702f9000e002800100a6000c5ae40538276082c03d80b11622014c08180b9170a2eb45d5863705d61eda029c07b162202c400180b3170a2dc45d6863700d22eac1a4895d02f61adc13582590146014c6e68dd7043a0f2c55640698d6602ca002c1210009007e19280f901c9001e80582e31371000e05986b900022e7c3648121000e02a40018103000201ec00f85d517562e145d6816700d2093a00fc0151722054c00f8b850bb2059a00fc1110492) (ReplayFast.packedGroup 6 0x4cc00f80850192006c00b8021092a397c06d8e170a9e001c0aa81330466421c07980c902ea0e4c931820f004e00bc37f81c521be0cb40c891ea805f022c7048e17046601bc0aa8001006a00e401b849b00663c140438f8303da0092013ce170a9e03cc0aa8133046605d40038fa7248a0af4199803b22f9008670b80f302aa04cc118800700de05d409081f1210a0a8c8818a71025e151c92d837724b204941078fa724860af4199803b0135005e00d8155000a04cc00f8085018205d42728599020e2aac41180ab004209a400b8541004d005e00b85990a4e017c0378155021a00dc073857b0f361e749da93770f52029c0ef818f016600bc8439263242a083c0e4402f800e0e4c11c9259210a17347eb40279f0208e47c1402182aa04cc0648a6c803705540028133010a032400d8a6d0041008e801913901763e0a010c01b000e03040aa80050266041c05585990a4e05a441184e50336065400f806f010a02cc13090e10f361e7441987a9007e008401181cd24a23e0c36d853708be4972011c2390a823e02010c547002e16840808f8c80370554002819b032a007c0378133000e048470b823101e6006c0f89001226e0a8c538812f21c2151c1d188df24b24ed470181c12485006e00f8155000a04cc70b823303360654003806f010a03240ba81211cbe125403e80870a4e438405d879b1f0620cc02a853b093600cc11d925d08b60ddc2a485050042006a00fc0c102aa00140648133003e00845db802300d602140f984948047007c0028155000e04840cf8023006204ea011c155000a067c0168006803f001c0608155000a03240998027044a005494e802f1dc6021400f819503363984011803d0b421cac68692d103e20abc16a8e0921ea016c0c4403d8002158c4928166804705540cd8133253a032400381211e12237c2b181f1092a08ec29380550045007e0aa8133253a001c76d8557010a030400a86db019205d41c98e75041e17340b181150f8e4e0409e8847003e3c2483185631dba07c408b8506803f001c0608ed71f4e0abc15f80ab0e563b2470b8569003e3b72017c007024203040028155033e0b0c4e3815d04c608440928f08804f009c1668027000a3b8c7728085057a0b1c764802f000e380c1918063024220e47728ee30ab60554099839302d2066c74a80f5040a06fc0da88470262071c052840d14e23f5476e8ed908b60ddc70b85290a0a088c0614027800e03040aa8005026605d41c9802705a23aac7718ee5057e156c701806304ca0cc415087f727724bcc01e819b1d2a08140de80f701d2385c72585410b3100f60038121072639d44e3815d04c61e44108833702b63a12013c00702aa00140ba8393004e3b9490f9277230e067c0d49091201a03c43e6935d01b202e2013c08502aa0014099800702420e4c0138ee305aa3b242ad8327005e066c1d183a51d2a29c476b80f5040a00f422081b728862af2017c0c102aa0014064813302ea39d401781e30db628ec0038ed9041e01842ad839303e23b6c2cc845d0b9a149c0b187c72702211c25a85071c9614dc76e402f841e0184193855b000e0e4c72f84951db617340b19381096a06f4725853f02d500a60308065210d009e0138029060600140408155035e067c0038121018204cc1c982c31c06271c0ae826306620844092809f0b4224f470b878d1fe2090c11792fc8053012431193c0804f00140aa819f010a03040998027060602740178e170286025c040807f02aa067c00381210081009e0028085004e0c7404b808102aa01fc0cf8007024203040648133005200bc020c04104fe45e441c81128083001c0908155019204cc1bb842704760ebc1d88545084a3b0c286805c805f001c09080c1020e2aac017803186ee0b0c1d8402f800e04840c69012804f00140aa80c1019204cc18a8027005100b61618fa68053166470b81290359009e0028155033e021400380c1004e0abc4e386ef03c5009e002808102aa06a403f819f000e030409980271366078c57386f11ec2019c28690ea804f00140608155019204cc0cb813f03c5008e0aa81331c2e01f40ba802704663b8c49280231c95009e9318f830cb6008a00dc0250c4639ea004c007000202b40054005810a022400288dd02fe001a002c007000200144e7800a800b035c003812100020684004801b00160064013802b018e034406980d5015a26ac48488eb01f2001200dc155041617d2004c00700023af40054007818205540938007003604cc03d8043008204b4064819523fe0214014802f0c4600b45558107009e2004091808b0ea64c6c81f8103001205b40e74009801202c2016c08500f600045cc8007010a055400d80c9026601ec02180411c2e07c4045817301be03740cd851f1df20504395807d005a380c0968157134900be0038155003604cc03d8043025a032402084f709ad00a6042802f010a001c0aa801b026601ec021802d025a0324020800100520b540b98135155623d40f8402f82aa001c00d813300f6010c020812d0192061c06281731c1e022c0f8402d80f6001c0aa801b026600c409680c900820214016817301ba2aac03482b4805b02140aa801b026600c409680c9008200b404582b5020e07c2014c001010a00a416a401b82aa006c30e81d08037001c0b880890396001c941802f02e2)) (q (ReplayFast.packedGroup 5 0x2fc00c9123028d006600d80050ef6002c0068495000e01ec0f98121073e2a4423482c31cbe022c05f81550bea089c0d98753028a006200dc0070016003424a80bf024205540008263058617d400d81b30c46014a00dc00b001a12540028141017e001c09080a1023900660078017017e03040aa81af0f860092007c00d02aa001405f801f0bea05d42b08e170ade002c11b800702a2033c00b808b092a0024090800100f600640a580450d76188c029819700aa003c0d98b27074a2a84098823300450066002800700f600340aa80bf003e17d40ba85611c2e15bc00581510852151c06f80cf002e382424a812112da00741cf88df1c06006c00c86230209006e07b801a803b001400f821f001600340458007024208ec234801d04d9006e03180070726008400d81ff040240e2010c007072641bc86991f5066204da00fc007000a05442148017001600347048495028e069c80d81f3000a051c2b18e1702a2037c0678ea5029a151c005800707260554009833b033e06bc1618175005205bc701801901ee006c8f6814f0c02434a00dc329277500660038393208e447c3e590c2802f002c006808b092a00140f981990c46403a00ac00b002a005c76b80bb1efd005e00c8159002e3aaa00cc00b1d9202ec7b9401782b223bc72540159ffe3f7c6e38fd111de3fd2008c005000e05540cf82c3010209ba006c009000e055400080c90355002600580bf0182055404a80190056026406380d50b420214019849b0192059400484bb0049002e05f80c10016024c04c80c701aa26cc2d08e170a5a261c117898a801700140d88007000a0054218800b017e005c0f8807b0022033c006801b049a02d4879807502a9006e00b81f1017e02c2006c007002e07c400880cf000a02fc0608599002a10c48918007002e07c40088121001601ec0028015057a20e408580cf017e03042cc8429086205540648147016a02c4111800d0a22051400d8227104d004603d8007002e07c400a8005017e0304026806b0021006e0038155019206cc0c9822703e5005e00a800b02aa067c0028007024201fc04082c3009a271c0ae83b1029a11d40bd401582aa002c00280070272440c00a81f1033e00b200ac005028202fc0608aab0121002e005801502aa0254015809901aa0594056820b09760032005c0bf000e0004042800a802b02fc05440118ac6051a002c007000a062c051400580f6001c1c98155000a05d409980c90182007c042801b002e385c11980f30042397c24a90870a4e009c9328149002a498c01786db0a9a083c03981c50f360c7c9bb88330e56057c2b480110a0e4972013c155000a) (q (ReplayFast.packedGroup 3 0x1254293808b000a001c090800f05aa0e8c1d2823b028205e402a8c4d02ea2c9c00a91071e9a01dc1859126801300140038121000629d4005800d0116382424a8009017e2f3c1d081f302120502008c003001a02fc08f8154801f00140038121000629d4005800102aa01440078017001202fc06080fb00b201e40718e1701fe07f45938aff045e059a001c0070032001400d8431001601ec72f800f002e003424a8009017e03040aa85f5002200740f98871002614fc03c800301190076004800f00220064002800700360134005800d0116382409088cb11e60b5407d81b280330014003801b0862003c005800d092a) (ReplayFast.packedGroup 0 0x87bf00960384044808500120044005800102aa000c0288017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35782 : (runProg 6 (evenMask 217) (s35782,get4 s35782 0) p35782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h94 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s35782 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R Z7129 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z4781,Z7662,(R u7 Z710 7)⟩,⟨Z1557,Z5490,Z1557,Z1557⟩,⟨Z2310,(R u58 Z6377 58),Z2310,Z2310⟩⟩,⟨⟨(R u84 Z184 84),Z3818,Z7244,(R u84 Z184 84)⟩,⟨(R (R (R Z890 u20 20) u26 26) u50 50),(R Z4891 u50 50),Z7775,(R (R (R Z890 u20 20) u26 26) u50 50)⟩,⟨Z1741,(R Z5639 u50 50),Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z6761,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4200,Z7398,(R u71 Z364 71)⟩,⟨Z1075,(R (R Z5045 u50 50) u60 60),Z1075,Z1075⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨Z2833,Z6865,Z2833,Z2833⟩⟩,⟨⟨Z555,(R Z4520 u107 107),(R Z7526 u28 28),Z555⟩,⟨Z1282,(R (R (R Z5384 u26 26) u50 50) u107 107),Z1282,Z1282⟩,⟨Z2044,(R (R Z5841 u50 50) u60 60),Z2044,Z2044⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6993 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,Z7154,(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R Z4824 u60 60),Z7698,(R u71 Z748 71)⟩,⟨Z1588,(R Z5508 u60 60),Z1588,Z1588⟩,⟨(R u126 (R u110 Z2393 110) 126),(R u58 Z6577 58),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩⟩,⟨⟨Z264,Z3868,Z7268,Z264⟩,⟨(R Z938 u20 20),(R Z4947 u26 26),Z7799,(R Z938 u20 20)⟩,⟨Z1766,Z5662,Z1766,Z1766⟩,⟨(R u116 Z2642 116),Z6789,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u26 26),Z7425,(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),Z5221,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,(R Z5765 u42 42),Z1921,Z1921⟩,⟨Z2868,Z6895,Z2868,Z2868⟩⟩,⟨⟨Z582,(R Z4586 u42 42),Z7561,Z582⟩,⟨Z1379,(R (R Z5407 u26 26) u50 50),Z1379,Z1379⟩,⟨Z2081,(R Z5859 u50 50),Z2081,Z2081⟩,⟨Z3355,Z7024,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7183,(R u1 Z41 1)⟩,⟨Z785,Z4848,Z7727,Z785⟩,⟨Z1614,(R Z5558 u107 107),Z1614,Z1614⟩,⟨Z2435,Z6716,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z315 7),Z3974,Z7295,(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4990,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1816 u107 107),(R Z5681 u50 50),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6821,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z481,Z4344,(R Z7450 u28 28),Z481⟩,⟨(R u71 Z1172 71),(R (R Z5283 u60 60) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 Z1965 110),(R Z5791 u107 107),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2914,Z6925,Z2914,Z2914⟩⟩,⟨⟨Z609,Z4648,Z7602,Z609⟩,⟨Z1426,(R Z5429 u60 60),Z1426,Z1426⟩,⟨Z2177,(R u58 Z6005 58),Z2177,Z2177⟩,⟨Z3415,Z7050,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R Z7217 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z810,(R Z4871 u107 107),(R Z7750 u28 28),Z810⟩,⟨(R u1 Z1672 1),Z5594,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4038,(R Z7356 u28 28),(R u71 Z332 71)⟩,⟨Z1046,(R (R Z5012 u42 42) u107 107),Z1046,Z1046⟩,⟨Z1846,Z5706,Z1846,Z1846⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z6844 u28 28),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z515,Z4420,Z7479,Z515⟩,⟨(R u84 Z1221 84),(R (R Z5353 u26 26) u42 42),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2012 71),(R Z5815 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3069 u107 107),Z6954,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z653,(R Z4745 u50 50),Z7636,Z653⟩,⟨Z1447,(R Z5462 u60 60),Z1447,Z1447⟩,⟨Z2280,(R u58 (R Z6193 u28 28) 58),Z2280,Z2280⟩,⟨Z3469,Z7088,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R Z7133 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R (R Z4797 u26 26) u60 60),Z7674,(R u7 Z719 7)⟩,⟨Z1569,(R Z5494 u50 50),Z1569,Z1569⟩,⟨(R u110 Z2323 110),(R u58 Z6469 58),(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨Z194,Z3824,(R Z7251 u28 28),Z194⟩,⟨Z895,(R Z4896 u60 60),Z7779,Z895⟩,⟨Z1750,(R Z5645 u60 60),Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z6773,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4224,Z7402,(R u71 Z368 71)⟩,⟨Z1082,(R Z5052 u60 60),Z1082,Z1082⟩,⟨Z1897,(R Z5752 u60 60),Z1897,Z1897⟩,⟨Z2850,Z6871,Z2850,Z2850⟩⟩,⟨⟨Z564,Z4542,Z7533,Z564⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5390 u26 26),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2050,Z5847,Z2050,Z2050⟩,⟨Z3318,(R Z6997 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z7159,(R u65 Z29 65)⟩,⟨Z758,Z4834,Z7705,Z758⟩,⟨Z1592,Z5516,Z1592,Z1592⟩,⟨Z2402,(R u58 Z6597 58),Z2402,Z2402⟩⟩,⟨⟨Z270,Z3882,Z7274,Z270⟩,⟨(R u84 Z944 84),(R Z4964 u60 60),Z7809,(R u84 Z944 84)⟩,⟨Z1771,(R Z5668 u42 42),Z1771,Z1771⟩,⟨(R u116 Z2647 116),Z6795,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z436,(R (R Z4308 u26 26) u60 60),Z7436,Z436⟩,⟨(R u7 Z1141 7),(R Z5245 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,(R (R Z5774 u42 42) u50 50),Z1925,Z1925⟩,⟨Z2875,Z6905,Z2875,Z2875⟩⟩,⟨⟨Z587,(R Z4596 u107 107),Z7581,Z587⟩,⟨Z1387,(R (R Z5413 u26 26) u60 60),Z1387,Z1387⟩,⟨(R u121 Z2119 121),(R Z5864 u60 60),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7030,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z7194,(R u65 Z62 65)⟩,⟨Z795,(R Z4857 u60 60),(R Z7736 u28 28),Z795⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5574 u50 50),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),Z6720,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u71 Z319 71),Z3996,Z7301,(R u71 Z319 71)⟩,⟨(R u84 Z1010 84),Z4994,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1820,Z5690,Z1820,Z1820⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z485,(R Z4364 u60 60),Z7458,Z485⟩,⟨Z1197,Z5304,Z1197,Z1197⟩,⟨(R u7 Z1981 7),(R Z5797 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6934,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z625,Z4672,Z7608,Z625⟩,⟨Z1430,Z5436,Z1430,Z1430⟩,⟨Z2196,(R u58 Z6041 58),Z2196,Z2196⟩,⟨Z3425,Z7060,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,Z7222,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),Z4876,(R Z7755 u28 28),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5606 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u110 Z2481 110),Z6743,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R u7 Z336 7),Z4048,(R Z7361 u28 28),(R u7 Z336 7)⟩,⟨Z1053,(R (R Z5019 u42 42) u60 60),Z1053,Z1053⟩,⟨Z1851,(R Z5718 u107 107),Z1851,Z1851⟩,⟨Z2761,Z6849,Z2761,Z2761⟩⟩,⟨⟨Z525,Z4468,Z7495,Z525⟩,⟨(R u84 Z1226 84),(R Z5360 u26 26),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2019 71),(R Z5821 u60 60),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6965,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4749 u60 60),(R Z7644 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5467 u42 42) u50 50),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2284,(R u58 Z6217 58),Z2284,Z2284⟩,⟨Z3488,Z7100,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7141,(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z4806,(R Z7688 u28 28),(R u7 Z725 7)⟩,⟨Z1579,Z5500,Z1579,Z1579⟩,⟨(R u126 (R u110 Z2377 110) 126),(R u58 Z6521 58),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R Z7256 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),Z4900,Z7787,(R u84 Z903 84)⟩,⟨Z1757,(R Z5650 u60 60),Z1757,Z1757⟩,⟨(R u116 Z2589 116),Z6781,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z387,Z4244,Z7407,Z387⟩,⟨Z1108,(R (R Z5206 u26 26) u60 60),Z1108,Z1108⟩,⟨Z1903,(R (R Z5756 u42 42) u107 107),Z1903,Z1903⟩,⟨Z2855,Z6877,Z2855,Z2855⟩⟩,⟨⟨Z574,(R (R Z4556 u42 42) u107 107),Z7540,Z574⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5396 u26 26),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2061,Z5851,Z2061,Z2061⟩,⟨Z3328,Z7004,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,Z7164,(R u65 Z33 65)⟩,⟨Z773,Z4838,Z7712,Z773⟩,⟨Z1598,(R Z5530 u60 60),Z1598,Z1598⟩,⟨Z2407,(R u58 Z6653 58),Z2407,Z2407⟩⟩,⟨⟨Z290,Z3886,Z7280,Z290⟩,⟨(R u84 Z950 84),Z4978,Z7826,(R u84 Z950 84)⟩,⟨Z1787,(R Z5672 u107 107),Z1787,Z1787⟩,⟨Z2665,(R Z6808 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z462 u42 42),Z4320,Z7440,(R Z462 u42 42)⟩,⟨(R u7 Z1148 7),(R Z5256 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5778 u42 42) u50 50),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,Z6910,Z2888,Z2888⟩⟩,⟨⟨Z591,(R Z4610 u107 107),(R Z7591 u28 28),Z591⟩,⟨Z1391,Z5419,Z1391,Z1391⟩,⟨(R u110 Z2163 110),(R Z5869 u60 60),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7198,(R u65 Z66 65)⟩,⟨Z801,(R Z4863 u42 42),(R Z7741 u28 28),Z801⟩,⟨(R Z1653 u94 94),Z5580,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2452 u107 107),Z6726,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4014 u107 107),Z7326,(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4999,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1827,(R Z5697 u50 50),Z1827,Z1827⟩,⟨(R u116 Z2709 116),Z6833,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z489,(R Z4384 u42 42),Z7465,Z489⟩,⟨(R Z1207 u20 20),(R Z5312 u60 60),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1990 7),(R (R Z5802 u50 50) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6938,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,(R Z4702 u60 60),Z7614,Z641⟩,⟨(R u84 Z1434 84),Z5440,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2212 u41 41) u59 59),(R u58 Z6073 58),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3434,(R Z7072 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7231,Z159⟩,⟨(R u65 Z849 65),Z4882,(R Z7762 u28 28),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5624 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6749,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z340 7),(R Z4086 u107 107),Z7372,(R u7 Z340 7)⟩,⟨Z1060,(R Z5028 u107 107),Z1060,Z1060⟩,⟨(R u116 Z1858 116),(R Z5726 u50 50),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6853,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z544 u107 107),Z4486,(R Z7512 u28 28),(R Z544 u107 107)⟩,⟨(R u121 Z1268 121),(R (R Z5371 u26 26) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z6978,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z683,Z4772,(R Z7648 u28 28),Z683⟩,⟨(R Z1494 u94 94),(R Z5472 u42 42),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2288,(R u58 Z6281 58),Z2288,Z2288⟩,⟨Z3498,Z7110,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7148,(R u65 Z20 65)⟩,⟨(R u71 Z740 71),(R Z4816 u42 42),(R Z7692 u28 28),(R u71 Z740 71)⟩,⟨Z1583,(R Z5504 u60 60),Z1583,Z1583⟩,⟨(R u126 (R u110 Z2386 110) 126),(R u58 (R Z6553 u28 28) 58),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3832,Z7262,(R u71 (R u65 Z233 65) 71)⟩,⟨Z908,(R Z4928 u107 107),Z7793,Z908⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨Z2632,Z6785,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),(R Z4262 u26 26),Z7417,(R u65 Z415 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5214,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1911,(R (R Z5760 u42 42) u107 107),Z1911,Z1911⟩,⟨Z2863,Z6889,Z2863,Z2863⟩⟩,⟨⟨Z578,(R Z4576 u42 42),Z7552,Z578⟩,⟨Z1370,(R (R Z5403 u26 26) u50 50),Z1370,Z1370⟩,⟨Z2077,(R (R Z5855 u50 50) u60 60),Z2077,Z2077⟩,⟨Z3341,Z7017,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7178 u28 28),(R u1 Z37 1)⟩,⟨Z780,(R Z4843 u50 50),Z7719,Z780⟩,⟨Z1603,(R Z5544 u42 42),Z1603,Z1603⟩,⟨Z2415,(R u58 Z6685 58),Z2415,Z2415⟩⟩,⟨⟨Z296,Z3931,Z7287,Z296⟩,⟨(R u84 Z998 84),(R Z4985 u50 50),Z7843,(R u84 Z998 84)⟩,⟨Z1794,(R Z5677 u107 107),Z1794,Z1794⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6813,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z476,(R Z4334 u107 107),(R Z7446 u28 28),Z476⟩,⟨(R u71 Z1165 71),(R (R Z5268 u42 42) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z1955 110),(R (R Z5784 u42 42) u60 60),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6919,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z597,Z4624,(R Z7596 u28 28),Z597⟩,⟨(R u84 Z1422 84),(R Z5425 u50 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 Z2169 110),(R u58 Z5961 58),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7208,(R u65 Z70 65)⟩,⟨Z806,(R Z4867 u42 42),(R Z7745 u28 28),Z806⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5588 u42 42),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2461,Z6733,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z328 71),Z4022,Z7347,(R u71 Z328 71)⟩,⟨Z1025,Z5007,Z1025,Z1025⟩,⟨Z1836,Z5702,Z1836,Z1836⟩,⟨(R u116 Z2713 116),(R Z6840 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z493,Z4404,Z7471,Z493⟩,⟨(R u84 Z1213 84),(R Z5340 u26 26),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),(R Z5811 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6942,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z649,(R Z4724 u60 60),Z7623,Z649⟩,⟨(R u84 Z1438 84),Z5450,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2249,(R u58 (R Z6129 u28 28) 58),Z2249,Z2249⟩,⟨Z3446,Z7077,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3803,Z7240,(R Z165 u20 20)⟩,⟨(R (R Z885 u20 20) u26 26),Z4886,Z7769,(R (R Z885 u20 20) u26 26)⟩,⟨Z1713,Z5634,Z1713,Z1713⟩,⟨Z2498,Z6757,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z344 7),(R Z4100 u50 50),Z7385,(R u7 Z344 7)⟩,⟨Z1070,Z5038,Z1070,Z1070⟩,⟨Z1862,(R Z5736 u60 60),Z1862,Z1862⟩,⟨Z2826,Z6859,Z2826,Z2826⟩⟩,⟨⟨Z548,Z4502,Z7518,Z548⟩,⟨(R u121 Z1276 121),(R (R Z5377 u26 26) u42 42),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,(R Z5837 u60 60),Z2036,Z2036⟩,⟨Z3256,Z6986,Z3256,Z3256⟩⟩,⟨⟨(R u110 Z693 110),Z4776,Z7655,(R u110 Z693 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5484,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2292 u107 107),(R u58 Z6325 58),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3505,Z7121,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7130 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R Z4782 u60 60),Z7667,(R u7 Z713 7)⟩,⟨Z1559,Z5491,Z1559,Z1559⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R u58 (R Z6409 u28 28) 58),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩⟩,⟨⟨(R u84 Z186 84),Z3820,(R Z7248 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z891 84),(R (R Z4892 u50 50) u60 60),Z7776,(R u84 Z891 84)⟩,⟨Z1743,(R (R Z5641 u50 50) u60 60),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6764,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4212,Z7399,(R u71 Z365 71)⟩,⟨Z1076,(R Z5049 u60 60),Z1076,Z1076⟩,⟨Z1879,(R Z5748 u60 60),Z1879,Z1879⟩,⟨Z2834,Z6866,Z2834,Z2834⟩⟩,⟨⟨Z557,Z4524,(R Z7527 u28 28),Z557⟩,⟨Z1317,(R (R Z5385 u26 26) u107 107),Z1317,Z1317⟩,⟨Z2047,(R Z5842 u50 50),Z2047,Z2047⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6994 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z7155,(R u65 Z26 65)⟩,⟨(R u71 Z749 71),Z4825,Z7699,(R u71 Z749 71)⟩,⟨Z1589,Z5509,Z1589,Z1589⟩,⟨(R u126 (R u110 Z2394 110) 126),(R u58 Z6581 58),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩,⟨⟨Z267,Z3875,Z7269,Z267⟩,⟨(R Z940 u20 20),(R (R Z4950 u26 26) u60 60),Z7800,(R Z940 u20 20)⟩,⟨Z1767,(R (R Z5663 u42 42) u107 107),Z1767,Z1767⟩,⟨(R u116 Z2644 116),Z6790,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4291 u26 26) u50 50),Z7427,(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),Z5222,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,(R (R Z5766 u42 42) u60 60),Z1922,Z1922⟩,⟨Z2872,Z6901,Z2872,Z2872⟩⟩,⟨⟨Z583,(R Z4590 u107 107),Z7572,Z583⟩,⟨Z1381,(R Z5409 u26 26),Z1381,Z1381⟩,⟨Z2082,(R (R Z5860 u50 50) u60 60),Z2082,Z2082⟩,⟨Z3357,Z7026,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z7190,(R u1 Z42 1)⟩,⟨Z787,Z4852,(R Z7733 u28 28),Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5566 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2437,Z6717,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z316 7),Z3976,(R Z7297 u28 28),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4991,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1817 u107 107),Z5686,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6823,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z482,Z4350,(R Z7452 u28 28),Z482⟩,⟨(R u71 Z1174 71),(R Z5290 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u110 Z1968 110),(R Z5793 u107 107),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u116 Z2923 116),Z6926,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z620,Z4654,Z7605,Z620⟩,⟨Z1427,Z5431,Z1427,Z1427⟩,⟨(R u110 Z2180 110),(R u58 Z6009 58),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3418,Z7056,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,Z7219,(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,(R Z4873 u107 107),(R Z7751 u28 28),Z811⟩,⟨(R u65 Z1689 65),(R Z5596 u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6740,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4042 u60 60),(R Z7357 u28 28),(R u71 Z333 71)⟩,⟨Z1047,(R Z5014 u42 42),Z1047,Z1047⟩,⟨(R u116 Z1847 116),(R Z5707 u60 60),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z6845 u28 28),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z518,Z4422,Z7480,Z518⟩,⟨Z1222,(R Z5355 u26 26),Z1222,Z1222⟩,⟨(R u71 Z2013 71),(R (R Z5816 u60 60) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3105 116),Z6955,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z654,Z4746,Z7637,Z654⟩,⟨Z1461,Z5463,Z1461,Z1461⟩,⟨Z2281,(R u58 Z6201 58),Z2281,Z2281⟩,⟨Z3470,Z7089,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7134 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),Z4799,Z7675,(R u7 Z720 7)⟩,⟨Z1574,(R Z5496 u50 50),Z1574,Z1574⟩,⟨(R u110 Z2325 110),(R u58 Z6477 58),(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R Z7252 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z899,Z4897,Z7781,Z899⟩,⟨Z1753,Z5646,Z1753,Z1753⟩,⟨(R u121 Z2550 121),Z6774,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4228,Z7403,(R u71 Z369 71)⟩,⟨Z1088,Z5053,Z1088,Z1088⟩,⟨Z1898,(R (R Z5753 u42 42) u107 107),Z1898,Z1898⟩,⟨Z2852,Z6873,Z2852,Z2852⟩⟩,⟨⟨(R Z569 u28 28),Z4544,Z7534,(R Z569 u28 28)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5391 u26 26) u50 50),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2054,(R Z5848 u60 60),Z2054,Z2054⟩,⟨Z3319,(R Z6998 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7160,(R u65 Z30 65)⟩,⟨Z762,Z4835,Z7706,Z762⟩,⟨Z1594,(R Z5519 u60 60),Z1594,Z1594⟩,⟨Z2403,(R u58 Z6629 58),Z2403,Z2403⟩⟩,⟨⟨Z271,Z3883,Z7275,Z271⟩,⟨(R u84 Z945 84),Z4965,Z7812,(R u84 Z945 84)⟩,⟨Z1773,(R Z5669 u42 42),Z1773,Z1773⟩,⟨(R u116 Z2649 116),(R Z6796 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z440,(R Z4310 u26 26),Z7437,Z440⟩,⟨(R u7 Z1143 7),Z5246,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,(R (R Z5775 u42 42) u50 50),Z1928,Z1928⟩,⟨Z2876,Z6906,Z2876,Z2876⟩⟩,⟨⟨Z588,(R (R Z4600 u50 50) u107 107),Z7582,Z588⟩,⟨Z1388,(R (R Z5415 u26 26) u60 60),Z1388,Z1388⟩,⟨(R u121 Z2126 121),Z5865,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,Z7195,(R u65 Z63 65)⟩,⟨Z796,Z4858,(R Z7737 u28 28),Z796⟩,⟨Z1638,(R (R Z5575 u50 50) u60 60),Z1638,Z1638⟩,⟨(R Z2449 u107 107),(R Z6721 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),Z4002,Z7302,(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4995,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1822,(R Z5691 u60 60),Z1822,Z1822⟩,⟨(R u116 Z2706 116),Z6830,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z486,Z4366,Z7461,Z486⟩,⟨(R Z1203 u20 20),(R Z5305 u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5799 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6935,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z628,(R (R Z4686 u50 50) u60 60),Z7611,Z628⟩,⟨(R u84 Z1431 84),(R Z5437 u50 50),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2198,(R u58 Z6053 58),Z2198,Z2198⟩,⟨Z3427,Z7061,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,Z7223,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),(R Z4877 u50 50),(R Z7756 u28 28),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R Z5611 u42 42) u50 50),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2482 110),Z6744,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u7 Z337 7),Z4064,Z7364,(R u7 Z337 7)⟩,⟨Z1054,(R Z5020 u42 42),Z1054,Z1054⟩,⟨(R u116 Z1852 116),(R Z5722 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2764,Z6850,Z2764,Z2764⟩⟩,⟨⟨Z540,(R Z4474 u42 42),(R Z7502 u28 28),Z540⟩,⟨(R u84 Z1227 84),(R (R Z5361 u26 26) u60 60),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2021 71),Z5822,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3211,Z6966,Z3211,Z3211⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4750,(R Z7645 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1484,(R Z5468 u42 42),Z1484,Z1484⟩,⟨Z2285,(R u58 Z6245 58),Z2285,Z2285⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,Z7145,(R u1 Z17 1)⟩,⟨(R u71 Z733 71),(R Z4811 u60 60),(R Z7689 u28 28),(R u71 Z733 71)⟩,⟨Z1580,(R Z5501 u60 60),Z1580,Z1580⟩,⟨(R u126 (R u110 Z2380 110) 126),(R u58 (R Z6537 u28 28) 58),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,Z7258,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z904 84),(R Z4901 u60 60),Z7788,(R u84 Z904 84)⟩,⟨Z1758,(R Z5652 u60 60),Z1758,Z1758⟩,⟨(R u116 Z2602 116),Z6782,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4248 u60 60),Z7412,(R u1 Z389 1)⟩,⟨Z1114,Z5208,Z1114,Z1114⟩,⟨Z1905,(R (R Z5757 u42 42) u107 107),Z1905,Z1905⟩,⟨Z2856,Z6878,Z2856,Z2856⟩⟩,⟨⟨Z575,(R Z4560 u42 42),Z7547,Z575⟩,⟨Z1341,(R (R Z5397 u26 26) u50 50),Z1341,Z1341⟩,⟨Z2069,(R Z5852 u60 60),Z2069,Z2069⟩,⟨Z3333,Z7005,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7166,(R u65 Z34 65)⟩,⟨Z774,(R Z4839 u42 42),Z7713,Z774⟩,⟨Z1600,Z5531,Z1600,Z1600⟩,⟨Z2409,(R u58 Z6661 58),Z2409,Z2409⟩⟩,⟨⟨Z293,Z3895,Z7282,Z293⟩,⟨(R u84 Z952 84),Z4979,Z7827,(R u84 Z952 84)⟩,⟨Z1788,(R Z5673 u107 107),Z1788,Z1788⟩,⟨(R u116 Z2693 116),Z6810,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z469,Z4322,Z7441,Z469⟩,⟨(R u7 Z1149 7),Z5261,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,(R Z5780 u42 42),Z1951,Z1951⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6911,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4614 u60 60) u107 107),(R Z7592 u28 28),Z593⟩,⟨Z1392,(R Z5421 u42 42),Z1392,Z1392⟩,⟨Z2164,(R Z5871 u60 60),Z2164,Z2164⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,Z7199,(R u65 Z67 65)⟩,⟨Z803,(R Z4864 u42 42),(R Z7742 u28 28),Z803⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5584 u60 60),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2453 u107 107),Z6727,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4016 u107 107),(R Z7333 u28 28),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5000 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1829,Z5698,Z1829,Z1829⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6834,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z490,(R Z4388 u107 107),Z7468,Z490⟩,⟨(R Z1208 u20 20),(R (R Z5321 u26 26) u50 50),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5804 u50 50) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6939,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z644,(R Z4716 u60 60),Z7618,Z644⟩,⟨(R u84 Z1435 84),(R Z5441 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2213 u41 41) u59 59),(R u58 Z6077 58),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3441,Z7073,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3764,Z7232,(R Z162 u20 20)⟩,⟨(R u65 Z854 65),(R Z4883 u50 50),(R Z7763 u28 28),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u110 Z2491 110),Z6753,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4088 u107 107),Z7377,(R u7 Z341 7)⟩,⟨Z1062,Z5035,Z1062,Z1062⟩,⟨Z1859,(R Z5730 u60 60),Z1859,Z1859⟩,⟨(R (R Z2770 u118 118) u125 125),Z6856,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4490 u50 50),Z7515,(R Z545 u107 107)⟩,⟨(R u121 Z1270 121),(R Z5372 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2031,Z5834,Z2031,Z2031⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6982 u28 28),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u110 Z685 110),Z4773,(R Z7649 u28 28),(R u110 Z685 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5474 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2289 u107 107),(R u58 (R Z6309 u28 28) 58),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3606,Z7151,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R Z4817 u107 107),(R Z7693 u28 28),(R u71 Z742 71)⟩,⟨Z1584,Z5505,Z1584,Z1584⟩,⟨(R u126 (R u110 Z2388 110) 126),(R u58 (R Z6557 u28 28) 58),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩⟩,⟨⟨Z247,Z3854,Z7265,Z247⟩,⟨Z909,Z4929,Z7795,Z909⟩,⟨Z1762,Z5658,Z1762,Z1762⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6786,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u26 26),Z7418,(R u65 Z418 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5217,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1914,(R Z5761 u42 42),Z1914,Z1914⟩,⟨Z2864,(R Z6891 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z579,(R Z4580 u42 42),Z7553,Z579⟩,⟨Z1373,(R (R Z5404 u26 26) u50 50),Z1373,Z1373⟩,⟨Z2078,(R Z5856 u50 50),Z2078,Z2078⟩,⟨Z3351,Z7018,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7180,(R u1 Z38 1)⟩,⟨Z782,Z4845,Z7720,Z782⟩,⟨Z1604,(R (R Z5545 u42 42) u50 50),Z1604,Z1604⟩,⟨Z2423,(R u58 Z6705 58),Z2423,Z2423⟩⟩,⟨⟨Z297,(R Z3939 u107 107),Z7289,Z297⟩,⟨(R u84 Z999 84),Z4986,Z7845,(R u84 Z999 84)⟩,⟨(R Z1813 u107 107),(R (R Z5678 u60 60) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2697 116),Z6814,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z478,(R Z4336 u107 107),(R Z7447 u28 28),Z478⟩,⟨(R u71 Z1167 71),(R (R Z5271 u42 42) u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R (R Z5786 u42 42) u60 60),Z1957,Z1957⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6920,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z598,Z4636,Z7599,Z598⟩,⟨Z1423,Z5426,Z1423,Z1423⟩,⟨Z2171,(R u58 Z5969 58),Z2171,Z2171⟩,⟨Z3390,Z7047,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7209,(R u65 Z71 65)⟩,⟨Z807,(R Z4868 u107 107),(R Z7747 u28 28),Z807⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨Z2463,Z6734,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z329 71),Z4024,(R Z7353 u28 28),(R u71 Z329 71)⟩,⟨Z1028,Z5009,Z1028,Z1028⟩,⟨(R Z1839 u52 52),(R Z5703 u60 60),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2719,(R Z6841 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z503,Z4408,Z7474,Z503⟩,⟨(R u84 Z1215 84),(R (R Z5343 u26 26) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1997 7),(R (R Z5812 u60 60) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),Z6943,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z650,Z4734,Z7624,Z650⟩,⟨Z1439,Z5451,Z1439,Z1439⟩,⟨Z2251,(R u58 Z6141 58),Z2251,Z2251⟩,⟨Z3447,Z7078,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3805,Z7241,(R Z166 u20 20)⟩,⟨(R (R (R Z886 u20 20) u26 26) u50 50),(R Z4887 u60 60),Z7770,(R (R (R Z886 u20 20) u26 26) u50 50)⟩,⟨(R Z1735 u50 50),(R Z5636 u60 60),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2505 u128 128),Z6758,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4108,Z7388,(R u71 Z361 71)⟩,⟨Z1072,(R Z5040 u60 60),Z1072,Z1072⟩,⟨(R u116 Z1863 116),Z5737,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2827,Z6860,Z2827,Z2827⟩⟩,⟨⟨Z550,(R Z4506 u60 60),(R Z7523 u28 28),Z550⟩,⟨(R u121 Z1277 121),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,(R Z5838 u50 50),Z2038,Z2038⟩,⟨Z3257,Z6987,Z3257,Z3257⟩⟩,⟨⟨(R u110 Z696 110),Z4777,Z7657,(R u110 Z696 110)⟩,⟨(R Z1499 u125 125),Z5485,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2293 u107 107),(R u58 Z6329 58),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3517,Z7122,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7131 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),Z4783,Z7668,(R u7 Z714 7)⟩,⟨Z1560,(R Z5492 u60 60),Z1560,Z1560⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R u58 Z6425 58),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩⟩,⟨⟨(R u84 Z187 84),Z3821,(R Z7249 u28 28),(R u84 Z187 84)⟩,⟨(R u84 Z892 84),(R Z4893 u50 50),Z7777,(R u84 Z892 84)⟩,⟨Z1744,(R Z5642 u50 50),Z1744,Z1744⟩,⟨(R u121 Z2544 121),(R Z6769 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4216 u42 42),Z7400,(R u71 Z366 71)⟩,⟨Z1077,Z5050,Z1077,Z1077⟩,⟨Z1893,Z5749,Z1893,Z1893⟩,⟨Z2836,Z6869,Z2836,Z2836⟩⟩,⟨⟨Z559,Z4526,(R Z7528 u28 28),Z559⟩,⟨Z1322,(R (R (R Z5388 u26 26) u60 60) u107 107),Z1322,Z1322⟩,⟨Z2048,Z5844,Z2048,Z2048⟩,⟨(R Z3263 u125 125),(R Z6995 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z7157,(R u65 Z27 65)⟩,⟨(R u71 Z751 71),(R Z4829 u107 107),Z7701,(R u71 Z751 71)⟩,⟨Z1590,(R Z5512 u107 107),Z1590,Z1590⟩,⟨(R u110 Z2396 110),(R u58 Z6585 58),(R u110 Z2396 110),(R u110 Z2396 110)⟩⟩,⟨⟨Z268,Z3880,Z7272,Z268⟩,⟨(R Z942 u20 20),Z4952,Z7803,(R Z942 u20 20)⟩,⟨Z1768,(R Z5665 u42 42),Z1768,Z1768⟩,⟨(R u116 Z2645 116),Z6792,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4306 u26 26) u60 60),Z7428,(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R Z5233 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,(R (R Z5768 u42 42) u50 50),Z1923,Z1923⟩,⟨Z2873,Z6902,Z2873,Z2873⟩⟩,⟨⟨Z584,(R Z4592 u107 107),Z7579,Z584⟩,⟨Z1384,(R (R Z5410 u26 26) u60 60),Z1384,Z1384⟩,⟨(R u121 Z2115 121),(R Z5861 u50 50),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z7027,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7191,(R u1 Z43 1)⟩,⟨Z790,(R Z4853 u50 50),(R Z7734 u28 28),Z790⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5570 u60 60),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z6718,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z317 7),(R Z3986 u26 26),Z7298,(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),(R Z4992 u42 42),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,(R Z5687 u50 50),Z1818,Z1818⟩,⟨(R u116 Z2703 116),Z6824,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z483,Z4358,Z7456,Z483⟩,⟨(R u71 Z1175 71),(R Z5296 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1973 u118 118),(R (R Z5794 u60 60) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6932,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z621,Z4662,Z7606,Z621⟩,⟨(R u84 Z1428 84),(R Z5434 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2186 u122 122),(R u58 Z6017 58),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3422,(R Z7058 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,Z7220,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z4874 u60 60) u107 107),(R Z7753 u28 28),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5597,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),Z6741,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z334,(R Z4044 u60 60),(R Z7358 u28 28),Z334⟩,⟨Z1049,(R (R Z5015 u42 42) u50 50),Z1049,Z1049⟩,⟨Z1849,(R (R Z5711 u42 42) u50 50),Z1849,Z1849⟩,⟨Z2757,(R Z6847 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z519,(R Z4462 u60 60),Z7483,Z519⟩,⟨Z1223,(R (R Z5357 u26 26) u50 50),Z1223,Z1223⟩,⟨(R u71 Z2016 71),Z5818,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3106 116),Z6958,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z657,Z4747,Z7639,Z657⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z5464 u42 42) u107 107),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2282,(R u58 Z6209 58),Z2282,Z2282⟩,⟨Z3471,Z7090,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R Z7136 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),Z4800,Z7677,(R u7 Z722 7)⟩,⟨Z1577,(R (R Z5497 u50 50) u60 60),Z1577,Z1577⟩,⟨Z2332,(R u58 Z6497 58),Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R Z7253 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),Z4898,Z7782,(R u84 Z901 84)⟩,⟨Z1754,Z5647,Z1754,Z1754⟩,⟨(R u121 Z2551 121),Z6775,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4236,Z7405,(R u71 Z370 71)⟩,⟨Z1103,(R Z5054 u60 60),Z1103,Z1103⟩,⟨Z1900,(R (R Z5754 u42 42) u107 107),Z1900,Z1900⟩,⟨Z2853,Z6874,Z2853,Z2853⟩⟩,⟨⟨(R Z570 u28 28),(R Z4548 u60 60),Z7535,(R Z570 u28 28)⟩,⟨(R Z1338 u122 122),(R Z5392 u26 26),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2057,Z5849,Z2057,Z2057⟩,⟨Z3321,(R Z7000 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7162,(R u65 Z31 65)⟩,⟨Z770,(R Z4836 u60 60),Z7707,Z770⟩,⟨Z1595,(R Z5526 u50 50),Z1595,Z1595⟩,⟨Z2404,(R u58 Z6633 58),Z2404,Z2404⟩⟩,⟨⟨Z287,Z3884,Z7278,Z287⟩,⟨(R u84 Z947 84),Z4966,Z7823,(R u84 Z947 84)⟩,⟨Z1777,(R (R Z5670 u42 42) u60 60),Z1777,Z1777⟩,⟨Z2656,Z6800,Z2656,Z2656⟩⟩,⟨⟨Z441,Z4316,Z7438,Z441⟩,⟨(R u7 Z1145 7),(R Z5248 u42 42),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R (R Z5776 u42 42) u50 50),Z1931,Z1931⟩,⟨Z2877,(R Z6907 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z589,(R Z4602 u107 107),(R Z7589 u28 28),Z589⟩,⟨Z1389,(R (R Z5417 u26 26) u60 60),Z1389,Z1389⟩,⟨(R u121 Z2128 121),(R Z5866 u60 60),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,Z7038,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,Z7196,(R u65 Z64 65)⟩,⟨Z797,(R (R Z4859 u42 42) u107 107),(R Z7738 u28 28),Z797⟩,⟨Z1640,(R Z5576 u50 50),Z1640,Z1640⟩,⟨(R Z2450 u107 107),Z6723,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u71 Z321 71),Z4006,Z7314,(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4996 u50 50),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1823,Z5692,Z1823,Z1823⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6831,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z487,Z4368,Z7463,Z487⟩,⟨(R Z1205 u20 20),(R Z5308 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5800 u60 60) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z6936 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,(R (R Z4688 u50 50) u60 60),Z7612,Z632⟩,⟨Z1432,Z5438,Z1432,Z1432⟩,⟨Z2207,(R u58 Z6057 58),Z2207,Z2207⟩,⟨Z3428,Z7062,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,Z7227,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z4880,(R Z7759 u28 28),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5615 u42 42) u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6745,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z338 7),(R Z4082 u42 42),Z7366,(R u7 Z338 7)⟩,⟨Z1056,(R Z5022 u107 107),Z1056,Z1056⟩,⟨Z1855,(R (R Z5723 u60 60) u107 107),Z1855,Z1855⟩,⟨(R (R Z2766 u118 118) u125 125),Z6851,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4478 u107 107),Z7506,(R Z541 u107 107)⟩,⟨Z1232,(R Z5368 u26 26),Z1232,Z1232⟩,⟨(R u71 Z2022 71),(R Z5823 u50 50),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,(R Z6972 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z679,Z4769,(R Z7646 u28 28),Z679⟩,⟨Z1485,(R Z5470 u42 42),Z1485,Z1485⟩,⟨Z2286,(R u58 Z6269 58),Z2286,Z2286⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7146,(R u1 Z18 1)⟩,⟨(R u71 Z736 71),Z4812,(R Z7690 u28 28),(R u71 Z736 71)⟩,⟨Z1581,Z5502,Z1581,Z1581⟩,⟨(R u126 (R u110 Z2382 110) 126),(R u58 (R Z6545 u28 28) 58),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7259,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z905 84),Z4902,Z7790,(R u84 Z905 84)⟩,⟨Z1759,(R Z5653 u42 42),Z1759,Z1759⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6783 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4252,Z7415,(R u1 Z392 1)⟩,⟨(R Z1123 u94 94),Z5209,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1908,(R (R Z5758 u42 42) u107 107),Z1908,Z1908⟩,⟨Z2858,Z6880,Z2858,Z2858⟩⟩,⟨⟨Z576,(R Z4564 u42 42),Z7548,Z576⟩,⟨Z1358,(R (R Z5401 u26 26) u60 60),Z1358,Z1358⟩,⟨Z2070,(R Z5853 u50 50),Z2070,Z2070⟩,⟨Z3335,Z7006,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7167,Z35⟩,⟨Z777,(R Z4840 u107 107),Z7714,Z777⟩,⟨Z1601,(R Z5540 u60 60),Z1601,Z1601⟩,⟨Z2412,(R u58 Z6673 58),Z2412,Z2412⟩⟩,⟨⟨Z294,Z3915,Z7283,Z294⟩,⟨Z969,(R Z4981 u42 42),Z7831,Z969⟩,⟨Z1791,(R (R Z5674 u50 50) u107 107),Z1791,Z1791⟩,⟨(R u116 Z2694 116),Z6811,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z470,(R Z4330 u42 42),(R Z7444 u28 28),Z470⟩,⟨(R u71 Z1158 71),Z5265,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z1952 110),(R (R Z5781 u42 42) u60 60),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6912,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z594,(R Z4620 u107 107),(R Z7593 u28 28),Z594⟩,⟨Z1393,(R Z5422 u107 107),Z1393,Z1393⟩,⟨Z2166,(R Z5872 u60 60),Z2166,Z2166⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7203,(R u65 Z68 65)⟩,⟨Z804,(R Z4865 u42 42),(R Z7743 u28 28),Z804⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5586 u60 60),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2454,Z6728,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z326 71),Z4018,Z7337,(R u71 Z326 71)⟩,⟨(R u84 Z1017 84),Z5001,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z5699,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6835,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z491,Z4392,Z7469,Z491⟩,⟨(R u84 Z1209 84),(R Z5328 u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),Z6940,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z646,Z4720,Z7619,Z646⟩,⟨Z1436,Z5442,Z1436,Z1436⟩,⟨Z2242,(R u58 Z6081 58),Z2242,Z2242⟩,⟨Z3443,Z7075,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z163,Z3786,Z7235,Z163⟩,⟨(R u65 Z856 65),Z4884,(R Z7765 u28 28),(R u65 Z856 65)⟩,⟨Z1706,(R Z5630 u60 60),Z1706,Z1706⟩,⟨(R u110 Z2493 110),(R Z6754 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u7 Z342 7),Z4092,Z7378,(R u7 Z342 7)⟩,⟨Z1064,(R Z5036 u50 50),Z1064,Z1064⟩,⟨(R u116 Z1860 116),Z5731,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2771 u125 125),Z6857,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z546,(R Z4492 u50 50),Z7516,Z546⟩,⟨(R u121 Z1271 121),(R (R Z5375 u26 26) u42 42),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,(R Z5835 u60 60),Z2033,Z2033⟩,⟨Z3254,Z6984,Z3254,Z3254⟩⟩,⟨⟨Z689,(R Z4774 u42 42),(R Z7651 u28 28),Z689⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5478 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2290 u107 107),(R u58 Z6313 58),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3501,(R Z7118 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3608,Z7152,(R u65 Z22 65)⟩,⟨(R u71 Z745 71),(R Z4820 u50 50),(R Z7694 u28 28),(R u71 Z745 71)⟩,⟨Z1585,(R Z5506 u60 60),Z1585,Z1585⟩,⟨(R u126 (R u110 Z2390 110) 126),(R u58 (R Z6565 u28 28) 58),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩⟩,⟨⟨Z261,Z3861,Z7266,Z261⟩,⟨Z915,(R Z4935 u60 60),Z7797,Z915⟩,⟨Z1763,Z5659,Z1763,Z1763⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6787,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4274 u26 26) u42 42),Z7419,(R u65 Z421 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5219,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1919,(R (R Z5762 u42 42) u50 50),Z1919,Z1919⟩,⟨Z2865,Z6892,Z2865,Z2865⟩⟩,⟨⟨Z580,(R (R Z4582 u42 42) u60 60),Z7557,Z580⟩,⟨Z1375,(R (R Z5405 u26 26) u50 50),Z1375,Z1375⟩,⟨Z2079,(R Z5857 u50 50),Z2079,Z2079⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,Z7181,(R u1 Z39 1)⟩,⟨Z783,Z4846,Z7722,Z783⟩,⟨Z1605,(R Z5548 u42 42),Z1605,Z1605⟩,⟨Z2426,Z6713,Z2426,Z2426⟩⟩,⟨⟨Z298,Z3942,Z7291,Z298⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4987,Z7850,(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1814,(R Z5679 u107 107),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6818,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z479,Z4340,(R Z7448 u28 28),Z479⟩,⟨(R u71 Z1169 71),(R Z5274 u42 42),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u110 Z1961 110),(R Z5787 u42 42),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u116 Z2910 116),(R Z6922 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z599,Z4640,Z7600,Z599⟩,⟨Z1424,Z5427,Z1424,Z1424⟩,⟨(R u110 Z2173 110),(R u58 Z5993 58),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3412,Z7048,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7210,Z88⟩,⟨Z808,(R Z4869 u107 107),(R Z7748 u28 28),Z808⟩,⟨(R u1 Z1663 1),(R Z5592 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6735,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z330 71),(R Z4028 u50 50),(R Z7354 u28 28),(R u71 Z330 71)⟩,⟨Z1032,(R Z5010 u60 60),Z1032,Z1032⟩,⟨(R Z1844 u52 52),Z5704,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2735,(R Z6842 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z512,Z4412,Z7476,Z512⟩,⟨(R u84 Z1219 84),(R (R Z5350 u26 26) u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z5813 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),(R Z6949 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z651,Z4739,Z7627,Z651⟩,⟨(R u84 Z1440 84),(R Z5452 u60 60),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2260,(R u58 Z6149 58),Z2260,Z2260⟩,⟨Z3451,Z7079,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3806,Z7242,(R u84 Z179 84)⟩,⟨(R (R Z887 u20 20) u50 50),Z4888,Z7771,(R (R Z887 u20 20) u50 50)⟩,⟨Z1739,Z5637,Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z6759,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4116 u60 60),Z7389,(R u71 Z362 71)⟩,⟨Z1073,Z5041,Z1073,Z1073⟩,⟨(R u116 Z1864 116),(R Z5738 u50 50),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2830,Z6863,Z2830,Z2830⟩⟩,⟨⟨Z551,Z4510,(R Z7524 u28 28),Z551⟩,⟨(R u121 Z1279 121),(R (R Z5382 u26 26) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,(R Z5839 u50 50),Z2041,Z2041⟩,⟨(R (R Z3258 u125 125) u128 128),Z6988,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4778 u50 50),Z7659,(R Z699 u94 94)⟩,⟨Z1553,Z5487,Z1553,Z1553⟩,⟨Z2294,(R u58 Z6333 58),Z2294,Z2294⟩,⟨Z3519,Z7123,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R Z7132 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R (R Z4793 u26 26) u50 50),Z7673,(R u7 Z716 7)⟩,⟨Z1566,Z5493,Z1566,Z1566⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R u58 Z6457 58),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩⟩,⟨⟨Z189,Z3823,(R Z7250 u28 28),Z189⟩,⟨(R u84 Z894 84),Z4895,Z7778,(R u84 Z894 84)⟩,⟨Z1746,Z5643,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6771,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4220 u107 107),(R Z7401 u28 28),(R u71 Z367 71)⟩,⟨Z1079,Z5051,Z1079,Z1079⟩,⟨Z1894,(R Z5750 u60 60),Z1894,Z1894⟩,⟨Z2848,Z6870,Z2848,Z2848⟩⟩,⟨⟨Z561,Z4528,(R Z7530 u28 28),Z561⟩,⟨Z1328,(R (R Z5389 u26 26) u107 107),Z1328,Z1328⟩,⟨Z2049,Z5846,Z2049,Z2049⟩,⟨Z3317,(R Z6996 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7158,(R u65 Z28 65)⟩,⟨Z754,(R Z4832 u50 50),Z7702,Z754⟩,⟨Z1591,(R Z5515 u50 50),Z1591,Z1591⟩,⟨Z2401,(R u58 Z6589 58),Z2401,Z2401⟩⟩,⟨⟨Z269,Z3881,Z7273,Z269⟩,⟨Z943,Z4953,Z7808,Z943⟩,⟨Z1770,(R (R Z5666 u42 42) u50 50),Z1770,Z1770⟩,⟨(R u116 Z2646 116),Z6794,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4307 u26 26) u60 60),(R Z7434 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),Z5234,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,(R (R Z5772 u42 42) u60 60),Z1924,Z1924⟩,⟨Z2874,Z6903,Z2874,Z2874⟩⟩,⟨⟨Z585,(R Z4594 u107 107),Z7580,Z585⟩,⟨Z1386,(R Z5411 u26 26),Z1386,Z1386⟩,⟨(R u121 Z2117 121),(R (R Z5862 u50 50) u60 60),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z7028,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7192 u28 28),(R u1 Z44 1)⟩,⟨Z791,Z4856,(R Z7735 u28 28),Z791⟩,⟨(R (R Z1630 u30 30) u64 64),Z5571,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2443,Z6719,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z318 71),Z3992,Z7300,(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4993 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1819,Z5689,Z1819,Z1819⟩,⟨(R u116 Z2704 116),Z6825,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z484,(R Z4362 u60 60),Z7457,Z484⟩,⟨Z1182,(R (R Z5301 u50 50) u60 60),Z1182,Z1182⟩,⟨Z1977,(R Z5795 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6933,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z623,(R Z4666 u60 60),Z7607,Z623⟩,⟨(R u84 Z1429 84),Z5435,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2194,(R u58 Z6029 58),Z2194,Z2194⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,Z7221,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),(R Z4875 u107 107),(R Z7754 u28 28),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6742,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4046,(R Z7359 u28 28),(R u7 Z335 7)⟩,⟨Z1051,(R Z5018 u42 42),Z1051,Z1051⟩,⟨(R u116 Z1850 116),(R (R Z5715 u42 42) u60 60),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2758,Z6848,Z2758,Z2758⟩⟩,⟨⟨Z522,(R Z4464 u60 60),Z7485,Z522⟩,⟨(R u84 Z1225 84),(R Z5358 u26 26),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),Z5820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3117 116),Z6963,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z663,Z4748,(R Z7643 u28 28),Z663⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z5465 u42 42),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2283,(R u58 Z6213 58),Z2283,Z2283⟩,⟨Z3472,Z7099,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7140,(R u1 Z15 1)⟩,⟨(R u7 Z723 7),(R Z4803 u42 42),Z7682,(R u7 Z723 7)⟩,⟨Z1578,(R Z5498 u50 50),Z1578,Z1578⟩,⟨(R Z2347 u125 125),(R u58 Z6509 58),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R Z7254 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),(R Z4899 u60 60),Z7783,(R u84 Z902 84)⟩,⟨Z1755,(R Z5648 u60 60),Z1755,Z1755⟩,⟨Z2556,Z6780,Z2556,Z2556⟩⟩,⟨⟨Z386,Z4240,Z7406,Z386⟩,⟨Z1105,(R Z5056 u60 60),Z1105,Z1105⟩,⟨Z1902,(R (R (R Z5755 u42 42) u50 50) u107 107),Z1902,Z1902⟩,⟨Z2854,Z6875,Z2854,Z2854⟩⟩,⟨⟨Z573,(R (R Z4554 u42 42) u107 107),Z7536,Z573⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5395 u26 26) u60 60),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2059,(R Z5850 u60 60),Z2059,Z2059⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7163,(R u65 Z32 65)⟩,⟨Z771,Z4837,Z7708,Z771⟩,⟨Z1597,Z5529,Z1597,Z1597⟩,⟨Z2406,(R u58 Z6641 58),Z2406,Z2406⟩⟩,⟨⟨Z289,Z3885,Z7279,Z289⟩,⟨(R u84 Z948 84),(R Z4977 u60 60),Z7824,(R u84 Z948 84)⟩,⟨Z1779,(R Z5671 u42 42),Z1779,Z1779⟩,⟨Z2658,Z6802,Z2658,Z2658⟩⟩,⟨⟨(R Z461 u26 26),Z4318,Z7439,(R Z461 u26 26)⟩,⟨(R u7 Z1146 7),(R Z5252 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1937,Z1937⟩,⟨Z2878,Z6909,Z2878,Z2878⟩⟩,⟨⟨Z590,(R Z4608 u107 107),(R Z7590 u28 28),Z590⟩,⟨Z1390,Z5418,Z1390,Z1390⟩,⟨(R Z2131 u107 107),(R Z5868 u60 60),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3378,Z7039,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,Z7197,(R u65 Z65 65)⟩,⟨Z798,(R Z4861 u42 42),(R Z7740 u28 28),Z798⟩,⟨Z1649,Z5578,Z1649,Z1649⟩,⟨Z2451,Z6725,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z322 71),(R Z4012 u42 42),Z7325,(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4998,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,(R (R Z5696 u50 50) u60 60),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6832,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z488,Z4376,Z7464,Z488⟩,⟨Z1206,(R Z5310 u60 60),Z1206,Z1206⟩,⟨(R u7 Z1987 7),(R Z5801 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6937,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R Z4692 u50 50),Z7613,Z635⟩,⟨Z1433,Z5439,Z1433,Z1433⟩,⟨(R (R Z2210 u41 41) u59 59),(R u58 Z6065 58),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3430,Z7070,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7228 u28 28),Z141⟩,⟨(R u65 Z847 65),(R Z4881 u60 60),(R Z7760 u28 28),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R (R Z5623 u60 60) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z6747,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z339 7),(R Z4084 u42 42),Z7370,(R u7 Z339 7)⟩,⟨Z1058,(R (R Z5027 u60 60) u107 107),Z1058,Z1058⟩,⟨(R u116 Z1856 116),(R Z5724 u107 107),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6852,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z543 u107 107),Z4482,Z7508,(R Z543 u107 107)⟩,⟨(R u121 Z1265 121),(R Z5370 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2023 71),(R (R Z5826 u50 50) u60 60),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6976,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z680,Z4770,(R Z7647 u28 28),Z680⟩,⟨Z1487,(R (R Z5471 u42 42) u60 60),Z1487,Z1487⟩,⟨Z2287,(R u58 Z6273 58),Z2287,Z2287⟩,⟨Z3495,Z7106,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,Z7147,(R u65 Z19 65)⟩,⟨(R u71 Z739 71),Z4813,(R Z7691 u28 28),(R u71 Z739 71)⟩,⟨Z1582,Z5503,Z1582,Z1582⟩,⟨(R u126 (R u110 Z2384 110) 126),(R u58 (R Z6549 u28 28) 58),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3831,Z7261,(R u71 (R u65 Z232 65) 71)⟩,⟨Z907,(R Z4903 u60 60),Z7791,Z907⟩,⟨Z1760,(R Z5654 u107 107),Z1760,Z1760⟩,⟨Z2613,Z6784,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u26 26),Z7416,(R u1 Z398 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5212 u42 42),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1909,(R (R (R Z5759 u42 42) u60 60) u107 107),Z1909,Z1909⟩,⟨Z2862,Z6884,Z2862,Z2862⟩⟩,⟨⟨Z577,(R (R Z4568 u42 42) u50 50),Z7549,Z577⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5402 u26 26),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2074,(R Z5854 u50 50),Z2074,Z2074⟩,⟨Z3337,Z7016,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7176,(R u1 Z36 1)⟩,⟨Z779,Z4842,Z7718,Z779⟩,⟨Z1602,(R (R Z5542 u42 42) u107 107),Z1602,Z1602⟩,⟨Z2413,(R u58 Z6677 58),Z2413,Z2413⟩⟩,⟨⟨Z295,Z3923,Z7284,Z295⟩,⟨(R u84 Z997 84),(R Z4982 u107 107),Z7837,(R u84 Z997 84)⟩,⟨Z1792,(R Z5676 u107 107),Z1792,Z1792⟩,⟨(R u116 Z2695 116),Z6812,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z472,(R Z4332 u42 42),(R Z7445 u28 28),Z472⟩,⟨(R u71 Z1163 71),(R Z5266 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,(R Z5782 u42 42),Z1954,Z1954⟩,⟨(R (R Z2902 u54 54) u64 64),Z6913,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z596,Z4622,(R Z7594 u28 28),Z596⟩,⟨Z1421,Z5423,Z1421,Z1421⟩,⟨(R u110 Z2167 110),(R u58 Z5957 58),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3386,Z7045,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7204,(R u65 Z69 65)⟩,⟨Z805,(R (R Z4866 u42 42) u60 60),(R Z7744 u28 28),Z805⟩,⟨(R (R Z1656 u94 94) u128 128),Z5587,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2459,Z6731,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z327 71),Z4020,Z7346,(R u71 Z327 71)⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨Z1833,Z5701,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6839 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z492,Z4396,Z7470,Z492⟩,⟨Z1210,(R (R Z5338 u26 26) u60 60),Z1210,Z1210⟩,⟨(R u7 Z1995 7),(R Z5810 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6941,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,(R Z4722 u60 60),Z7620,Z647⟩,⟨(R u84 Z1437 84),(R Z5448 u50 50),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2247,(R u58 Z6089 58),Z2247,Z2247⟩,⟨Z3445,Z7076,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3787,(R Z7238 u28 28),(R Z164 u20 20)⟩,⟨Z859,Z4885,(R Z7767 u28 28),Z859⟩,⟨Z1712,(R Z5632 u50 50),Z1712,Z1712⟩,⟨(R u110 Z2495 110),Z6756,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u7 Z343 7),Z4096,Z7383,(R u7 Z343 7)⟩,⟨Z1067,Z5037,Z1067,Z1067⟩,⟨(R u116 Z1861 116),(R Z5732 u50 50),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨Z547,Z4494,Z7517,Z547⟩,⟨(R u121 Z1274 121),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2035,Z5836,Z2035,Z2035⟩,⟨Z3255,Z6985,Z3255,Z3255⟩⟩,⟨⟨(R u110 Z691 110),(R Z4775 u107 107),Z7654,(R u110 Z691 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5480 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2291 u107 107),(R u58 Z6321 58),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3503,Z7120,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,Z7153,(R u65 Z23 65)⟩,⟨(R u71 Z746 71),Z4823,(R Z7696 u28 28),(R u71 Z746 71)⟩,⟨Z1586,Z5507,Z1586,Z1586⟩,⟨(R u126 (R u110 Z2391 110) 126),(R u58 Z6569 58),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩⟩,⟨⟨Z262,Z3866,Z7267,Z262⟩,⟨Z928,Z4936,Z7798,Z928⟩,⟨Z1764,(R Z5661 u60 60),Z1764,Z1764⟩,⟨(R u116 Z2640 116),Z6788,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4278 u26 26) u107 107),(R Z7424 u28 28),(R u65 Z422 65)⟩,⟨Z1129,(R Z5220 u60 60),Z1129,Z1129⟩,⟨Z1920,(R Z5763 u42 42),Z1920,Z1920⟩,⟨Z2866,Z6894,Z2866,Z2866⟩⟩,⟨⟨Z581,(R (R Z4584 u42 42) u60 60),Z7558,Z581⟩,⟨Z1378,(R (R (R Z5406 u26 26) u50 50) u60 60),Z1378,Z1378⟩,⟨Z2080,(R (R Z5858 u50 50) u60 60),Z2080,Z2080⟩,⟨Z3353,Z7023,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7182,(R u1 Z40 1)⟩,⟨Z784,(R Z4847 u60 60),Z7723,Z784⟩,⟨Z1606,(R (R Z5549 u42 42) u60 60),Z1606,Z1606⟩,⟨Z2430,Z6715,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z314 7),Z3947,Z7293,(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4989 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1815 u107 107),Z5680,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2700 116),(R Z6819 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z480,Z4342,(R Z7449 u28 28),Z480⟩,⟨(R u71 Z1171 71),(R (R Z5275 u42 42) u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R (R Z5788 u42 42) u60 60),Z1963,Z1963⟩,⟨(R u116 Z2911 116),Z6923,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z605,(R Z4644 u60 60),Z7601,Z605⟩,⟨(R u84 Z1425 84),Z5428,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u110 Z2175 110),(R u58 Z6001 58),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3413,Z7049,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7211,(R u7 (R u1 Z89 1) 7)⟩,⟨Z809,(R (R Z4870 u50 50) u107 107),(R Z7749 u28 28),Z809⟩,⟨(R u1 Z1666 1),Z5593,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6737,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4030,(R Z7355 u28 28),(R u71 Z331 71)⟩,⟨Z1044,Z5011,Z1044,Z1044⟩,⟨Z1845,(R Z5705 u60 60),Z1845,Z1845⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z6843 u28 28),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z514,(R Z4416 u60 60),Z7478,Z514⟩,⟨(R u84 Z1220 84),(R Z5352 u26 26),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),(R (R Z5814 u60 60) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),Z6953,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,(R Z4742 u107 107),(R Z7633 u28 28),Z652⟩,⟨Z1443,Z5453,Z1443,Z1443⟩,⟨Z2279,(R u58 Z6173 58),Z2279,Z2279⟩,⟨Z3452,(R Z7085 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3809,Z7243,(R u84 Z181 84)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z4889 u50 50),Z7772,(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1740,(R Z5638 u50 50),Z1740,Z1740⟩,⟨(R u121 Z2538 121),Z6760,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4120,Z7392,(R u71 Z363 71)⟩,⟨Z1074,(R Z5044 u50 50),Z1074,Z1074⟩,⟨Z1866,(R (R Z5741 u50 50) u60 60),Z1866,Z1866⟩,⟨Z2831,Z6864,Z2831,Z2831⟩⟩,⟨⟨Z553,(R Z4516 u42 42),(R Z7525 u28 28),Z553⟩,⟨(R u121 Z1280 121),(R (R Z5383 u26 26) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,(R Z5840 u50 50),Z2042,Z2042⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6992 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4779,Z7661,(R u7 Z707 7)⟩,⟨Z1554,(R Z5488 u50 50),Z1554,Z1554⟩,⟨Z2295,(R u58 Z6337 58),Z2295,Z2295⟩,⟨Z3521,(R Z7128 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35782 ok35782)
