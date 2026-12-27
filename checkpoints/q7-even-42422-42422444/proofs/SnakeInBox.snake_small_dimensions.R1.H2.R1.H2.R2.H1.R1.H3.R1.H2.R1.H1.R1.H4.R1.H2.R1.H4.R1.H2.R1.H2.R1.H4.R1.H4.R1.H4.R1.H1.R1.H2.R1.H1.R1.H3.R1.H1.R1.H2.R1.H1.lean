import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s41741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1007723) (lf 7010456383720266088468) (lf 90117)) (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866543) (lf 8633895976193365557292) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008925627905638552) (lf 1035944469373550664) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 221195) (lf 3277089) (lf 7674728336952530599984) (lf 221195)) (node (lf 3288670247) (lf 8043483061248158040088) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852103) (lf 981883680853655604) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025179297) (lf 8412679184486756958292) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8855491081263790243864) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1008906378532159542) (lf 5302214727) (lf 5302214727)) (node (lf 6912811049) (lf 9150621011627589025888) (lf 6912811049) (lf 6912811049))) (node (node (lf 2214797335) (lf 1138695) (lf 2214797335) (lf 2214797335)) (node (lf 34638307680295) (lf 9150611967044938924060) (lf 34638307680295) (lf 34638307680295)) (node (lf 972894631594852500) (lf 15435874376) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 131407411994831) (lf 6125039683181291503624) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 1204359) (lf 140203773386943) (lf 8191075027137100775446) (lf 1204359)) (node (lf 123705863938201) (lf 16643981323) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624729795) (lf 8265060173910305767468) (lf 13624729795) (lf 13624729795)) (node (lf 120410684874907) (lf 1117015860944044104) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 112711552835717) (lf 3457325) (lf 8781623070961850581072) (lf 112711552835717)) (node (lf 97318121824393) (lf 8855247886883911794712) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 8265096207105371308084) (lf 1663051) (lf 1663051)) (node (lf 15504007363) (lf 9150611997831264501844) (lf 15504007363) (lf 15504007363))) (node (node (lf 29139004497941) (lf 3162463) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 9150395794262824747036) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 8855464076158700388406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 1144042963648462950) (lf 1925227) (lf 1925227))) (node (node (lf 119307817394327) (lf 10470121500) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421737) (lf 9150395800859894513704) (lf 3691421737) (lf 3691421737)) (node (lf 135804653084887) (lf 126458065109076) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584194641) (lf 7674737322161552801800) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 7010483408616565243930) (lf 4630814725)) (node (lf 15235113123) (lf 139651668041804) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 8855491092258906521644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826911) (lf 8043735291414593568844) (lf 1826911) (lf 1826911))) (node (node (lf 647215) (lf 3359035) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 17046896664) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 8855446060660679245876) (lf 129207314768067) (lf 129207314768067)) (node (lf 1892455) (lf 8634085150467459645526) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026328720) (lf 126454307012636) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080987069898670284) (lf 1053944574500208698) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 130857655943338) (lf 999880489391865876) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 85232590831888008332066826) (lf 12080021515) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064422427) (lf 918826688061177896) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 136354072559706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1122313) (lf 3293463) (lf 7969930276531855818784) (lf 1122313)) (node (lf 127004935774371) (lf 1053965467167572064) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 9150422829054728552500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144037465621479630) (lf 8634085144969901506636) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 3288473609) (lf 3260743) (lf 3288473609) (lf 3288473609)) (node (lf 59926672416805) (lf 8855392002071987912728) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 1144046258827952180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805189808295) (lf 1144037465284935770) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6863008549520194945170) (lf 9150539909450900865052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 9150611983537613340730) (lf 14430134419) (lf 14430134419)) (node (lf 61030076833839) (lf 5682227753418909384712) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 33537050976269) (lf 12214255627) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124077) (lf 9150611973642008690728) (lf 4094124077) (lf 4094124077)) (node (lf 48933972287513) (lf 131957099724906) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114800375) (lf 6125039685380314759180) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 155659) (lf 892989) (lf 6125039689778361270292) (lf 155659)) (node (lf 4228112407) (lf 15033491552) (lf 4228112407) (lf 4228112407)) (node (lf 139650796011694) (lf 11543314476) (lf 139650796011694) (lf 139650796011694)) (node (lf 1794139) (lf 139652204494920) (lf 1794139) (lf 1794139))) (node (node (lf 1269899) (lf 3195173) (lf 7969885260326791331908) (lf 1269899)) (node (lf 335911) (lf 9150287705672744402968) (lf 335911) (lf 335911)) (node (lf 48933166964745) (lf 1053941275965325364) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101272225) (lf 8265123246295321624660) (lf 15101272225) (lf 15101272225))) (node (node (lf 5570224147) (lf 3473749) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 92369446043676) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 8265060179407863906358) (lf 7449731143) (lf 7449731143)) (node (lf 8121000009) (lf 9150666047623862812768) (lf 8121000009) (lf 8121000009))) (node (node (lf 5972893719) (lf 10201653272) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841239) (lf 9150638988642703196188) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 2080840) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773452495) (lf 7969714090555602108424) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1335435) (lf 2089185) (lf 7674593214670058078230) (lf 1335435)) (node (lf 1008894837687255184) (lf 2080907) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 120410617757850) (lf 1080989262411497544) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 7527046280383705464964) (lf 3244337) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11342758024) (lf 8264961083723387158552) (lf 11342758024) (lf 11342758024)) (node (lf 99740291179273090748661770) (lf 8855392017465150701620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8634112179769926238370) (lf 1144040763417215060) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 46732801122309) (lf 3318163) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124826914795126800) (lf 7822257242551085383708) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 1144046258962169910) (lf 62127843418185) (lf 62127843418185)) (node (lf 58830516477995) (lf 9150666053121420951658) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 119307280490633) (lf 1116978478823964700) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120623145) (lf 8633913988392851816488) (lf 8120623145) (lf 8120623145)) (node (lf 122609976631495) (lf 17047388244) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175194289) (lf 8191291192222633558024) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 7969759136447480545306) (lf 10000375941)) (node (lf 55528894341157) (lf 1026937272333533268) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 1144046258291081260) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 105784551419033653416149022) (lf 8634031101774372962380) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433745) (lf 3162431) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 1008889885857742872) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058123378647646346) (lf 8634103146174271488052) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798663) (lf 1144039664039788630) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136283269) (lf 3457387) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 17046929436) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670224) (lf 8265096210403906191418) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7315742821) (lf 936836691678330912) (lf 7315742821) (lf 7315742821))) (node (node (lf 120409073885339) (lf 918833289358835764) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178124558541550665770) (lf 1116985074618269736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 131956428636256) (lf 66526426882133) (lf 66526426882133)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691)))) (node (node (node (lf 79791760605864921497911300) (lf 3244315) (lf 972874282441244708) (lf 79791760605864921497911300)) (node (lf 100617059360931) (lf 1053967666190827620) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007486173379) (lf 117659824472116) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332690051105) (lf 8486529206778466173004) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 5436219409) (lf 3195211) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307602444) (lf 9150548914451132366872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 12214403126) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108012517094375590) (lf 1144039664308224090) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074917) (lf 8265123215508996046876) (lf 4094074917) (lf 4094074917)) (node (lf 46734814781461) (lf 8855491099955487916090) (lf 46734814781461) (lf 46734814781461)) (node (lf 13503521126143666798638) (lf 5682263782215928414216) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 88521223397525) (lf 954863185889493046) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094009373) (lf 1144046258022645800) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769369) (lf 17047617648) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 936825693676011532) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 548883) (lf 17114783967) (lf 8191075026037589147668) (lf 548883)) (node (lf 18143888220177) (lf 15436144742) (lf 18143888220177) (lf 18143888220177)) (node (lf 5033730115) (lf 125355869110316) (lf 5033730115) (lf 5033730115)) (node (lf 50033349713947) (lf 1117010363385823304) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 42334217805837) (lf 3227943) (lf 7969930297422576746566) (lf 42334217805837)) (node (lf 3288670245) (lf 9150341748868272947224) (lf 3288670245) (lf 3288670245)) (node (lf 44535120437257) (lf 7822338320538517733428) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913040483) (lf 8412724220483030745172) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161191059) (lf 3424599) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 98966515908636) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 8265096208204882935862) (lf 14966989007) (lf 14966989007)) (node (lf 8121098281) (lf 8855473108646722584676) (lf 8121098281) (lf 8121098281))) (node (node (lf 2214797321) (lf 1008889885857349639) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322647) (lf 774711499716657192) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 125358016593996) (lf 47834326425623) (lf 47834326425623)) (node (lf 8855513644349823500462) (lf 999873890375467016) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1597603) (lf 139654621692128) (lf 7674728322658879438870) (lf 1597603)) (node (lf 1335331) (lf 123151745351687) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1144031964639707180) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241869901) (lf 1117019159478976584) (lf 6241869901) (lf 6241869901))) (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 117657945423896) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 9150548929844295155764) (lf 120410416455883) (lf 120410416455883)) (node (lf 6778560549) (lf 9150666041026793046100) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 9150422815860589019164) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 119859250413626) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 109412288167125515646877738) (lf 666609718516678668) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 972865490711134356) (lf 1080956277062172679) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120606745) (lf 117659019165736) (lf 8120606745) (lf 8120606745)) (node (lf 122609976533143) (lf 128657222615126) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 5682263784414951669772) (lf 958563) (lf 958563)))) (node (node (node (lf 73735) (lf 3244303) (lf 8781623041275036631066) (lf 73735)) (node (lf 88255274414891845003001860) (lf 1117010364392734806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839556) (lf 8855256909476329340980) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123710025195735) (lf 8855401037858544992332) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1433735) (lf 3326271) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 139648177864728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162635) (lf 8634112153373526245428) (lf 59928820162635) (lf 59928820162635)) (node (lf 61029808136231) (lf 8855491115348650704982) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230218758660702340) (lf 3244399) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 8633995046589074866204) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 1144034164602519610) (lf 6107603027) (lf 6107603027)) (node (lf 7584194637) (lf 972881981371777086) (lf 7584194637) (lf 7584194637))) (node (node (lf 981886983818403978) (lf 1008905281906409524) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911211163) (lf 9150503887250951602216) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348761) (lf 128658162139236) (lf 53332287348761) (lf 53332287348761)) (node (lf 958549) (lf 6493929530858903093260) (lf 958549) (lf 958549)))) (node (node (node (lf 92919001391241) (lf 3375389) (lf 7674701309857208188966) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 1080992562489983082) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 126455917625396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 53332555735073) (lf 9150621000632472748108) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14026940557) (lf 3375437) (lf 14026940557) (lf 14026940557)) (node (lf 96768634470540) (lf 8855446045267516456984) (lf 96768634470540) (lf 96768634470540)) (node (lf 114362968260748) (lf 119858981978166) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121016421) (lf 9150639022727563657306) (lf 8121016421) (lf 8121016421))) (node (node (lf 819738705199775878) (lf 3375485) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1482930) (lf 8412724189696705167388) (lf 1482930) (lf 1482930)) (node (lf 102762974708232082422267924) (lf 1144046259230605370) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203907735787) (lf 7231799291609604079624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 720662262378037388) (lf 1035927978913873974) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732412989545260630046) (lf 8633886968994110799916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762043093) (lf 1026932871938015304) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781943) (lf 7969786150348663422988) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138821) (lf 17114587327) (lf 8191291198819703324692) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 16107233392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 17047060524) (lf 13356277955) (lf 13356277955)) (node (lf 104576584816600607743361050) (lf 139652607197256) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 112710479126669) (lf 3162411) (lf 8781623065464292442182) (lf 112710479126669)) (node (lf 3288670217) (lf 7822230218754297856024) (lf 3288670217) (lf 3288670217)) (node (lf 5973352521) (lf 9150503893848021368884) (lf 5973352521) (lf 5973352521)) (node (lf 15772459235) (lf 9150593983432754987092) (lf 15772459235) (lf 15772459235))) (node (node (lf 12013756563) (lf 3391835) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 8264952078723155656732) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 8265123229802647207990) (lf 16040714443) (lf 16040714443)) (node (lf 13282160192310947151912) (lf 1144042963514245220) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 88520954929301) (lf 139648178380824) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161174) (lf 98967321215016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038939215151126) (lf 117661971955796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 7969849198544423469064) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 8191291199919214952470) (lf 2483101701)) (node (lf 11476983971) (lf 136348502523976) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 9150593961442522431532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321693) (lf 139653681070152) (lf 6510321693) (lf 6510321693))) (node (node (lf 647179) (lf 3178809) (lf 647179) (lf 647179)) (node (lf 96218878664867) (lf 126454038577176) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314784459) (lf 9150566944242804670516) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876194) (lf 8855419057754612645974) (lf 1876194) (lf 1876194))) (node (node (lf 99516339658901) (lf 3457381) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833297) (lf 117658213859356) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 128655343566906) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411765419) (lf 76974068629516) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269787) (lf 139649520558124) (lf 1269787) (lf 1269787)) (node (lf 1405189058061467672) (lf 128654135607336) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 8191327264458147414166) (lf 123159932829786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059)))) (node (node (node (lf 1122439) (lf 3162391) (lf 7969849211738563002400) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 139652607197191) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687883331) (lf 7822257255745224917044) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699612367) (lf 9150566957436944203852) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 33538393350187) (lf 8043735262827291246616) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162573) (lf 8855491096656953032756) (lf 59928820162573) (lf 59928820162573)) (node (lf 127008828350631) (lf 1144046261109653590) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 30238650343447) (lf 3342703) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 8265096193911231774748) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 1144037463137452090) (lf 14295916739) (lf 14295916739)) (node (lf 7315497005) (lf 972891876976427088) (lf 7315497005) (lf 7315497005))) (node (node (lf 18143888236557) (lf 1080962875944468532) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 8486511172588747358248) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287332425) (lf 128658296356966) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147479) (lf 7010456379322219577356) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 756688309476966532) (lf 3490077) (lf 7969930279830390702118) (lf 756688309476966532)) (node (lf 1384489) (lf 139653681340522) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 17047126068) (lf 44535120453701) (lf 44535120453701)) (node (lf 12986944728738600452128) (lf 9150666036628746534988) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 11879587985) (lf 3178833) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 8855464059666025971736) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 128655075131446) (lf 5436465227) (lf 5436465227)) (node (lf 7584145481) (lf 1144050659424665690) (lf 7584145481) (lf 7584145481))) (node (node (lf 963870385950048390) (lf 3473789) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1499191) (lf 1144037461124186140) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 14362001480) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058031) (lf 8191029983444245594120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87971467526284) (lf 1053944576715079738) (lf 87971467526284) (lf 87971467526284)) (node (lf 1432179319744348190) (lf 819749695013699628) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123709622493337) (lf 139651667558472) (lf 123709622493337) (lf 123709622493337)) (node (lf 991351) (lf 8191291194421656813580) (lf 991351) (lf 991351)))))) (node (node (node (node (node (lf 155653) (lf 1007707) (lf 7674539170375017906196) (lf 155653)) (node (lf 2080595991) (lf 14228217940) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833775) (lf 9150404810258172526636) (lf 140200551833775) (lf 140200551833775)) (node (lf 9150593986187843240088) (lf 1053958868151468104) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 352267) (lf 3293473) (lf 8191291214212866113584) (lf 352267)) (node (lf 26940786663433) (lf 8412417942723020161048) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416071) (lf 1008905279020531764) (lf 5436416071) (lf 5436416071)) (node (lf 123710025113761) (lf 8634040113371674230868) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 9150666008041444212760) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1026920777310076982) (lf 6375989323) (lf 6375989323)) (node (lf 8121098341) (lf 1144040764222521440) (lf 8121098341) (lf 8121098341))) (node (node (lf 48930482233367) (lf 702645113813434392) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 1144039660147474460) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 15704342600) (lf 117112082825364) (lf 117112082825364)) (node (lf 131407411994799) (lf 7231844327605877866504) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1335431) (lf 1148553160883421374) (lf 765694402843934742) (lf 1335431)) (node (lf 123705863938193) (lf 16644137080) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 8412634126500250615852) (lf 14161600707) (lf 14161600707)) (node (lf 122060489244874) (lf 139653009899592) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 112711552966797) (lf 3522861) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768366002312) (lf 9150395792063801491480) (lf 96768366002312) (lf 96768366002312)) (node (lf 58829174317131) (lf 8412670159695316156468) (lf 58829174317131) (lf 58829174317131)) (node (lf 15504007331) (lf 1144039663905570900) (lf 15504007331) (lf 15504007331))) (node (node (lf 46731190542357) (lf 3211615) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215841098488869093392) (lf 1144013271868014620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 8855491097756464660534) (lf 1712209) (lf 1712209)) (node (lf 59930564976683) (lf 9150666050922397696102) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 119307280507017) (lf 954848891969896476) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691421721) (lf 100066832859176) (lf 3691421721) (lf 3691421721)) (node (lf 122610110881943) (lf 128657088397396) (lf 122610110881943) (lf 122610110881943)) (node (lf 7583965233) (lf 7969885227341442498568) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 7674566195271317061658) (lf 9463472261)) (node (lf 1017911383730471075) (lf 139651668074572) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 117111747289221) (lf 9150638997438796218412) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690034775) (lf 8265096220299510841420) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81605370723245044590002182) (lf 3440955) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 918817891968155672) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 9150593965840568942644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 6913024071) (lf 8855446079352376918102) (lf 6913024071) (lf 6913024071))) (node (node (lf 99516339626117) (lf 3342697) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026295952) (lf 128653330300956) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1008921229322190992) (lf 1116994970222919738) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 129207784521898) (lf 972859991139221526) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 85232590957989897410068490) (lf 12080734260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115739) (lf 1026913080728682536) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 17047437402) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603)))) (node (node (node (lf 22541666164741) (lf 3326231) (lf 936839987327189028) (lf 22541666164741)) (node (lf 100617059377319) (lf 1080987064931844192) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768226848774) (lf 12080185396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144037465621446862) (lf 8855446073854818779212) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 5435957257) (lf 3293511) (lf 5435957257) (lf 5435957257)) (node (lf 33538393350157) (lf 9150539907251877609496) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 1144050656874528820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1108016365720846534) (lf 8486529214475047567450) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 84023517546404981246148614) (lf 3424627) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 1144030864054321180) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1144039662160740410) (lf 14698569923) (lf 14698569923)) (node (lf 13503521126143666995278) (lf 5903588682303826657288) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 85837127663781805736280084) (lf 12214951990) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 8855473075661373751336) (lf 4094124061) (lf 4094124061)) (node (lf 66526426865689) (lf 136355146301546) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 7010483400919983849484) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 286731) (lf 761917) (lf 7010483405318030360596) (lf 286731)) (node (lf 6375596055) (lf 15033524320) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196298414) (lf 112161729380396) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 51133398212635) (lf 1008923970718318664) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1400971) (lf 3227941) (lf 7969930296323065118788) (lf 1400971)) (node (lf 2751782921) (lf 1144000077459849240) (lf 2751782921) (lf 2751782921)) (node (lf 4899528713) (lf 1080962874132201524) (lf 4899528713) (lf 4899528713)) (node (lf 15101206689) (lf 8634058127770183745620) (lf 15101206689) (lf 15101206689))) (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 94568469331996) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8633995060882726027318) (lf 7449862223) (lf 7449862223)) (node (lf 8120999977) (lf 1144046261780742240) (lf 8120999977) (lf 8120999977))) (node (node (lf 2214797333) (lf 83571943997464) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 1144042958682406940) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 116561923440716) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773452463) (lf 8191075019440519381000) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1597579) (lf 2040049) (lf 6494019608349008805910) (lf 1597579)) (node (lf 123156108116120) (lf 112155286896647) (lf 123156108116120) (lf 123156108116120)) (node (lf 8338874188302428700867) (lf 1144026467081486380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 999919527894007962) (lf 1117018059967332424) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7527046286980976582794) (lf 3260721) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96768366002312) (lf 102264782405656) (lf 96768366002312) (lf 96768366002312)) (node (lf 99740291233317385855918090) (lf 9150539922645040398388) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1876069) (lf 8855491114249139077204) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657363) (lf 3342687) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795094032) (lf 8264979100320919928860) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 1144050657008746550) (lf 62128917192781) (lf 62128917192781)) (node (lf 109412288176133265261609034) (lf 1144046262451830890) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 119307817394313) (lf 11275395112) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120623129) (lf 11274879016) (lf 8120623129) (lf 8120623129)) (node (lf 122609976631447) (lf 119861129461846) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507191877809) (lf 8781587002582412951560) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 7969849208440028119066) (lf 13221601413)) (node (lf 55528894275589) (lf 1053958870097805396) (lf 55528894275589) (lf 55528894275589)) (node (lf 954875284410613892) (lf 1144050656337657900) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12913153249393756454942) (lf 8855392030659290234956) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1695889) (lf 3244351) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 1026904284635660312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 8855464075059188760628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 8855473100950141190230) (lf 6912794663) (lf 6912794663))) (node (node (lf 6641530511650192507012) (lf 3506539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 1116978477548503068) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898653840) (lf 8634031091878768312378) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7315742797) (lf 972865488697360416) (lf 7315742797) (lf 7315742797))) (node (node (lf 120409073868947) (lf 954862086109429812) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 139649251606568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603545) (lf 136354475212896) (lf 48934106603545) (lf 48934106603545)) (node (lf 135255098540210) (lf 8781316788803793485836) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 79791760605869319544422404) (lf 3277083) (lf 936856480001851428) (lf 79791760605869319544422404)) (node (lf 127005875298467) (lf 1080989263955099748) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 119858847760436) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018385) (lf 8634103159368411021388) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731940489) (lf 3244363) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 1144031963297529880) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 112162400469046) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108016365720617126) (lf 9150621008329054142554) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074901) (lf 8486484144393913319452) (lf 4094074901) (lf 4094074901)) (node (lf 48933972254741) (lf 9150639005135377612858) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503521126143398363182) (lf 5903624711100845686792) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88521223397517) (lf 963870384875814966) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1144050656069222440) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 17047683192) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114783959) (lf 972854491231846412) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548899) (lf 17114783935) (lf 7674728321559367811092) (lf 548899)) (node (lf 53328528777241) (lf 15435874315) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 126455380754476) (lf 5033746499) (lf 5033746499)) (node (lf 104576584825608357357961290) (lf 139652338729032) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 80999653353768227677749252) (lf 3260711) (lf 8191291226307494019142) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 9150359763266782461976) (lf 2751766537) (lf 2751766537)) (node (lf 5973286981) (lf 8043699249423435006004) (lf 5973286981) (lf 5973286981)) (node (lf 7181475939) (lf 8486511196778003169364) (lf 7181475939) (lf 7181475939))) (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 810733699665920028) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 9150539923744552026166) (lf 16040730831) (lf 16040730831)) (node (lf 7583899689) (lf 9150621013826612281444) (lf 7583899689) (lf 7583899689))) (node (node (lf 48930482233353) (lf 1008889888475185176) (lf 48930482233353) (lf 48930482233353)) (node (lf 135801968320663) (lf 8264916056523206393896) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 131955086458956) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372026984762365821102) (lf 6494001586253917896712) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7674737329858134196246) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 123154362794056) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 9150566939844758159404) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869853) (lf 139653412601928) (lf 6241869853) (lf 6241869853))) (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 119856968712216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 1144031965176578100) (lf 129206509478091) (lf 129206509478091)) (node (lf 59930162274341) (lf 1144046260975435860) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 10469572636) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298454544) (lf 123157785346106) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 109412288176132714901618730) (lf 666609718919331852) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 972861642219094152) (lf 1080956277062172683) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120508441) (lf 123156577386536) (lf 8120508441) (lf 8120508441)) (node (lf 135804653068439) (lf 131955757547606) (lf 135804653068439) (lf 135804653068439)) (node (lf 958547) (lf 5903624713299868942348) (lf 958547) (lf 958547)))) (node (node (node (lf 188423) (lf 3260687) (lf 747685501624156192) (lf 188423)) (node (lf 56627600613411) (lf 139652339130454) (lf 56627600613411) (lf 56627600613411)) (node (lf 1630279) (lf 1144014372990271540) (lf 1630279) (lf 1630279)) (node (lf 140202833862875) (lf 9150548943038434689100) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 8265060162915189489688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 8855473082258443518004) (lf 44535388921869) (lf 44535388921869)) (node (lf 65427854647335) (lf 9150639020528540401750) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7822230220957683957892) (lf 3260783) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 8855355975473992138780) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 8412724206189379584058) (lf 6107619411) (lf 6107619411)) (node (lf 7584194605) (lf 936856482887630916) (lf 7584194605) (lf 7584194605))) (node (node (lf 981886983751221386) (lf 1026919680147488820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 1144030864859627560) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882121) (lf 131956697071716) (lf 66526426882121) (lf 66526426882121)) (node (lf 958517) (lf 693631310845132812) (lf 958517) (lf 958517)))) (node (node (node (lf 6198790635083801870468) (lf 3391773) (lf 7674728331454972461094) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 1117021359509012586) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 128654940913716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 53332287299617) (lf 8855491109851092566092) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10805715081) (lf 3440973) (lf 10805715081) (lf 10805715081)) (node (lf 11611226252) (lf 9150593950447406153752) (lf 11611226252) (lf 11611226252)) (node (lf 112713499443340) (lf 123157516910646) (lf 112713499443340) (lf 112713499443340)) (node (lf 6913040457) (lf 1144042962843156570) (lf 6913040457) (lf 6913040457))) (node (node (lf 963853893275631750) (lf 3391869) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148162708) (lf 8634085118581622439964) (lf 12148162708) (lf 12148162708)) (node (lf 102762974726246480931749908) (lf 1144050657277182010) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192090831) (lf 7305586267904576503816) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 87971467575444) (lf 1053942377423388726) (lf 87971467575444) (lf 87971467575444)) (node (lf 1432179320012849198) (lf 9150395803058917769260) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 119311441764505) (lf 1035940071326974024) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577650871) (lf 7969849200743446724620) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204357) (lf 140204310388959) (lf 8191327227616722354196) (lf 1204357)) (node (lf 10625756950164884652048) (lf 16107266160) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 1035922479140896812) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066955) (lf 1035951066443415624) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112711552868493) (lf 3195179) (lf 7969930299621600002122) (lf 112711552868493)) (node (lf 401449) (lf 7896017195049270280216) (lf 401449) (lf 401449)) (node (lf 48933703852041) (lf 1144026467618357300) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789635) (lf 1144037464882282580) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161240211) (lf 3440987) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 8412526031313100505116) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 9150566945342316298294) (lf 14966972615) (lf 14966972615)) (node (lf 13282196221107966115880) (lf 9150666049822886068324) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 84122774184073) (lf 810733703893778460) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 810740296735686696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441748167) (lf 119860995244116) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211025) (lf 7305793433487435923464) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8191327228716233981974) (lf 4630585349)) (node (lf 12013854883) (lf 17046757448) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 8634103141776224976940) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241820749) (lf 1117024657037197384) (lf 6241820749) (lf 6241820749))) (node (node (lf 385031) (lf 3227961) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 1144034164199866420) (lf 120410416439491) (lf 120410416439491)) (node (lf 15369781444) (lf 9150566962934502342742) (lf 15369781444) (lf 15369781444))) (node (node (lf 117108525703317) (lf 3506533) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030800529) (lf 119857237147676) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085556881) (lf 131953878499386) (lf 123709085556881) (lf 123709085556881)) (node (lf 129207851638955) (lf 936825696562053132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 50031738724379) (lf 139649520590892) (lf 50031738724379) (lf 50031738724379)) (node (lf 1405189057927249944) (lf 131952670539816) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 9076798002144061571222) (lf 125358956118106) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987)))) (node (node (node (lf 1237127) (lf 3211543) (lf 7674728328156437577760) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 139652607565914) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687948871) (lf 8264979113515059462196) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699579599) (lf 1144034165810479180) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1140957193) (lf 3162439) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8265096191712208519192) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 9150639001836842729524) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805726941383) (lf 1144050659156230230) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 47830836387863) (lf 3408241) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 8412670146501176623132) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8486529196882861523002) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 999913474338046032) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 1116991672695062580) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 8486529186987256873000) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 131956831289446) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 7674539165976971395084) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 756688309946753158) (lf 3522845) (lf 8191327237512327004198) (lf 756688309946753158)) (node (lf 26940786663461) (lf 1117024658312331376) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 918833285130944564) (lf 48933166964805) (lf 48933166964805)) (node (lf 12986944727638820388896) (lf 1144046260438564940) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 14027071633) (lf 3211601) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 9150611964845915668504) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 131953610063926) (lf 5436465223) (lf 5436465223)) (node (lf 7584145449) (lf 8634103170363527299168) (lf 7584145449) (lf 7584145449))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 4228309031) (lf 8486529180390187106332) (lf 4228309031) (lf 4228309031)) (node (lf 119311307415701) (lf 14630469704) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735759) (lf 5903651732698609958920) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214846491) (lf 1116994971498381370) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 7527091331768779194412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762026649) (lf 963886874261880904) (lf 136903762026649) (lf 136903762026649)) (node (lf 991321) (lf 5903633724897170210836) (lf 991321) (lf 991321)))))) (node (node (node (node (node (lf 286725) (lf 1007675) (lf 7969687075554907602964) (lf 286725)) (node (lf 4228112411) (lf 14362402902) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192430) (lf 102266124582956) (lf 105015844192430) (lf 105015844192430)) (node (lf 1117015867454570648) (lf 1080980466318344264) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 614411) (lf 3326241) (lf 7674728344649111994430) (lf 614411)) (node (lf 3288670247) (lf 8633778871607937433624) (lf 3288670247) (lf 3288670247)) (node (lf 44535120453641) (lf 1026919677798449204) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101272273) (lf 8855401042256591503444) (lf 15101272273) (lf 15101272273))) (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 1144046256948903960) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1116992771199664182) (lf 7449731147) (lf 7449731147)) (node (lf 7584129097) (lf 9150639026026098540640) (lf 7584129097) (lf 7584129097))) (node (node (lf 1677910025) (lf 810731504870522904) (lf 1677910025) (lf 1677910025)) (node (lf 65425170161703) (lf 1144040759659118620) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761551593620) (lf 16107044936) (lf 118761551593620) (lf 118761551593620)) (node (lf 140203773485263) (lf 7305631303900850290696) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1597575) (lf 2089209) (lf 792716001010810902) (lf 1597575)) (node (lf 123705863905425) (lf 2080903) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235342531) (lf 8633995055385167888428) (lf 15235342531) (lf 15235342531)) (node (lf 122060489244826) (lf 1035953265466703944) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 6346382602072256233604) (lf 3178801) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11812544678) (lf 1144013271599579160) (lf 11812544678) (lf 11812544678)) (node (lf 58829979623499) (lf 8486457135990288580660) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442819) (lf 8855473099850629562452) (lf 15772442819) (lf 15772442819))) (node (node (lf 46732801155093) (lf 3277151) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126824) (lf 100066027552796) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192783) (lf 9150639002936354357302) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076801099) (lf 1144046262183395430) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 88520954912905) (lf 954848892238331932) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120623157) (lf 819747495990444072) (lf 8120623157) (lf 8120623157)) (node (lf 135804250415303) (lf 131955623329876) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510795824) (lf 8191246156226359771144) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 7969714100451206758426) (lf 10000343173)) (node (lf 55528357437477) (lf 963886877550231636) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 1144042959756148780) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690001999) (lf 8412670172889455689804) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1187979) (lf 3506491) (lf 1187979) (lf 1187979)) (node (lf 102816082649251) (lf 954846689523990552) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634004080183119200394) (lf 1144037462734798900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927751) (lf 9150593984532266614870) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670533) (lf 3359083) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961228892078224) (lf 131951865233436) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360118928) (lf 9150503897146556252218) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1071985919098699946) (lf 891800695001890848) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102814874558611) (lf 98965106786356) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1035920280117641256) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 125359358771296) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795)))) (node (node (node (lf 79790579942186610048679940) (lf 3162395) (lf 999890383049900068) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 139653010219104) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 112162266251316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144036915530088654) (lf 9150593979034708475980) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 3288604689) (lf 3342663) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 1144030863785885720) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 102266795671606) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365720846502) (lf 8855464095949909688410) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 84023517546408279848181766) (lf 3506547) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187621) (lf 8855401011470265925660) (lf 3557187621) (lf 3557187621)) (node (lf 14698569875) (lf 8634112156672061128762) (lf 14698569875) (lf 14698569875)) (node (lf 13503521126143666995246) (lf 7453115184498247565320) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 85837127663780156267462668) (lf 100064618414134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 9150620980841263448104) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769417) (lf 17047568490) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 7674566187574735667212) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 548875) (lf 14020074998952721350716) (lf 7674566191972782178324) (lf 548875)) (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 116559775957036) (lf 1597507) (lf 1597507)) (node (lf 52232909905995) (lf 1026938369496236104) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 1663115) (lf 3162407) (lf 8191291225207982391364) (lf 1663115)) (node (lf 3288670245) (lf 92369177608216) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852101) (lf 1116991671688036404) (lf 48933703852101) (lf 48933703852101)) (node (lf 1013431976446263456) (lf 9150566961834990714964) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 7822194192156302082076) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 9150503894947532996662) (lf 14027448523) (lf 14027448523)) (node (lf 6778593321) (lf 1144050659827318880) (lf 6778593321) (lf 6778593321))) (node (node (lf 1677893641) (lf 954846692946640920) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 9150666010240467468316) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 119860458373196) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372026984762366017742) (lf 747672307484622856) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1335443) (lf 2040033) (lf 7674701301061115166742) (lf 1335443)) (node (lf 123156108116112) (lf 116557292929096) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 9150539918246993887276) (lf 1613893) (lf 1613893)) (node (lf 6510321755) (lf 139653278367816) (lf 6510321755) (lf 6510321755))) (node (node (lf 7527046286980775231620) (lf 3309873) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11812544648) (lf 10201137176) (lf 11812544648) (lf 11812544648)) (node (lf 99740291233317385788735498) (lf 1144030865664933940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6778806341) (lf 9150639019429028773972) (lf 6778806341) (lf 6778806341))) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914660876304) (lf 8412553052910864777244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192777) (lf 12482838586) (lf 62128917192777) (lf 62128917192777)) (node (lf 109412288176133265261609002) (lf 1144050660498407530) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 720660063086346376) (lf 11274616843) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557105689) (lf 112161460944936) (lf 3557105689) (lf 3557105689)) (node (lf 118211661586583) (lf 123159664394326) (lf 118211661586583) (lf 118211661586583)) (node (lf 16174948529) (lf 8191327221019652587528) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 7969885237237047148570) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 139652204912724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 100067638165556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12913153249393488019486) (lf 9150539935839179931724) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1433739) (lf 3277119) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 1080947480969412632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9150611980239078457396) (lf 1679437) (lf 1679437)) (node (lf 61029808365607) (lf 9150621006130030886998) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7822122132367603810436) (lf 3539307) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 7822338307344378200092) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 9150539925943575281722) (lf 1728595) (lf 1728595)) (node (lf 7315742765) (lf 999887086058979360) (lf 7315742765) (lf 7315742765))) (node (node (lf 837755303000948874) (lf 981883684142137396) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 94905178115550791936065562) (lf 8412634124301227360296) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348809) (lf 17047486560) (lf 53332287348809) (lf 53332287348809)) (node (lf 991349) (lf 675616912335618060) (lf 991349) (lf 991349)))) (node (node (node (lf 79791760605869320014209030) (lf 3293467) (lf 972886377069330468) (lf 79791760605869320014209030)) (node (lf 127005875364007) (lf 1117018061242564708) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 123157382692916) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332690018337) (lf 8855464088253328293964) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10805715085) (lf 3260747) (lf 10805715085) (lf 10805715085)) (node (lf 96768634470540) (lf 8486484142194890063896) (lf 96768634470540) (lf 96768634470540)) (node (lf 114362968260804) (lf 116560447045686) (lf 114362968260804) (lf 114362968260804)) (node (lf 9076870067985174806694) (lf 1144040763819868250) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557072917) (lf 9150566931048665137180) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632900) (lf 1144042960695672890) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503516619794991923246) (lf 7969660047360073564168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 86322065875085) (lf 1008906381149601846) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 98967589650476) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048137830297584074776) (lf 954875276826345544) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783927) (lf 7453250294686092181516) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114718431) (lf 7674755343157132083220) (lf 77978150488493595035746308)) (node (lf 53328528777233) (lf 15704580202) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570617411) (lf 131952938975276) (lf 5570617411) (lf 5570617411)) (node (lf 104576584825608357357961242) (lf 1035947767908483144) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 112709673787525) (lf 3309863) (lf 8781587036667273412678) (lf 112709673787525)) (node (lf 335909) (lf 98966247473176) (lf 335909) (lf 335909)) (node (lf 48933166948361) (lf 8633995059783214399540) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181492323) (lf 8634085149367948017748) (lf 7181492323) (lf 7181492323))) (node (node (lf 12013723795) (lf 3277145) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 7822230220953321111580) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1144030865799151670) (lf 13893198023) (lf 13893198023)) (node (lf 8120770601) (lf 1144040764490956900) (lf 8120770601) (lf 8120770601))) (node (node (lf 5972959257) (lf 1008889885857349643) (lf 5972959257) (lf 5972959257)) (node (lf 855784546461073558) (lf 8412490009113151242280) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 65426780905495) (lf 136353133035596) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762097385646) (lf 7674593206973476683784) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1089541) (lf 3195139) (lf 8191246163922941165590) (lf 1089541)) (node (lf 2885984291) (lf 123151745351691) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1144034163662995500) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321749) (lf 1080992560946430024) (lf 6510321749) (lf 6510321749))) (node (node (lf 253963) (lf 3506485) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 123155503644696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 8412697181293080428596) (lf 120410282221763) (lf 120410282221763)) (node (lf 107598678076771388835266596) (lf 1144050659022012500) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390276241) (lf 112160655638556) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573325) (lf 125356808634426) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411962059) (lf 720652914045222924) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 972865490711134344) (lf 11543085063) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1405152774043533336) (lf 125355600674856) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 135804116066455) (lf 136353804124246) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007667) (lf 666609713080860684) (lf 1007667) (lf 1007667)))) (node (node (node (lf 319495) (lf 3293455) (lf 999887084515000352) (lf 319495)) (node (lf 88858040197222780681601030) (lf 139652338728971) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 102266661453876) (lf 56630151028807) (lf 56630151028807)) (node (lf 122610245099727) (lf 1144031966787190860) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 8855355973274968883224) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9150620987438333214772) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526599) (lf 1144042962574721110) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 9150503880653881835548) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 8634085135074296856634) (lf 14430150867) (lf 14430150867)) (node (lf 7315693645) (lf 972885279906660420) (lf 7315693645) (lf 7315693645))) (node (node (lf 1286173) (lf 1053941277911760948) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 8043744278822639026216) (lf 104466155454634) (lf 104466155454634)) (node (lf 48934106505241) (lf 136354743648356) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023543) (lf 6125012663782550487052) (lf 2023543) (lf 2023543)))) (node (node (node (lf 684626317392527492) (lf 3440925) (lf 7969885243834116915238) (lf 684626317392527492)) (node (lf 8486322024707362447494) (lf 1117021359777448042) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575865442438) (lf 131953475846196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 12986944728738600517712) (lf 9150639015030982262860) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11879456905) (lf 3457357) (lf 11879456905) (lf 11879456905)) (node (lf 11812577420) (lf 1144037460855750680) (lf 11812577420) (lf 11812577420)) (node (lf 114362968211596) (lf 125356540198966) (lf 114362968211596) (lf 114362968211596)) (node (lf 6913040425) (lf 9150666044325327929434) (lf 6913040425) (lf 6913040425))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148162708) (lf 8855446047466539712540) (lf 12148162708) (lf 12148162708)) (node (lf 102762974726248130400518164) (lf 13690830920) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 7674521149379438624776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87971467575436) (lf 139650191679542) (lf 87971467575436) (lf 87971467575436)) (node (lf 1432179320012849182) (lf 1144013272941756460) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 123709622509721) (lf 1080976068271767624) (lf 123709622509721) (lf 123709622509721)) (node (lf 9372063017957162926262) (lf 7453376395475658784780) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1335429) (lf 140204310388927) (lf 7674566193072293806102) (lf 1335429)) (node (lf 10625756950164884619280) (lf 16643981319) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 1116987273641525292) (lf 14161584323) (lf 14161584323)) (node (lf 122610245066907) (lf 1053965465221333064) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 95118293049477) (lf 3260715) (lf 8191291228506517274698) (lf 95118293049477)) (node (lf 3288670217) (lf 8043591147639215128600) (lf 3288670217) (lf 3288670217)) (node (lf 5436416009) (lf 7896161325630509187124) (lf 5436416009) (lf 5436416009)) (node (lf 15369789603) (lf 8634103163766457532500) (lf 15369789603) (lf 15369789603))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 8633886960198017777692) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1144034164334084150) (lf 16040714439) (lf 16040714439)) (node (lf 13282196226605658472488) (lf 1144046262049177700) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 119307280507029) (lf 819740903416971292) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107989974220062870) (lf 8412526037910170271784) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 123159530176596) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584210993) (lf 7674728314962298044424) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 720660605190799386) (lf 1409392645)) (node (lf 15235080355) (lf 1080976068271767559) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 8855464070661142249516) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241820701) (lf 139654083772488) (lf 6241820701) (lf 6241820701))) (node (node (lf 385055) (lf 3277113) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509461699) (lf 8412724202890844700724) (lf 129206509461699) (lf 129206509461699)) (node (lf 15369781444) (lf 1144034166481567830) (lf 15369781444) (lf 15369781444))) (node (node (lf 99516071190661) (lf 3539301) (lf 99516071190661) (lf 99516071190661)) (node (lf 797232803100295312) (lf 123155772080156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579089) (lf 136351925076026) (lf 132505178579089) (lf 132505178579089)) (node (lf 130857656139978) (lf 720657312494387220) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 50031738740763) (lf 819754097288069172) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 136350717116456) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 128657491050586) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1368199) (lf 3227927) (lf 7969876233336327274528) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 139652607598682) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8412553066105004310580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1008928926708973774) (lf 8412724216084984234060) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 2214731789) (lf 3211591) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 8412670144302153367576) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1144042960293019700) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805726941351) (lf 8634085152666482901082) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 8634031075386093895708) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 8634103149472806371386) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929895) (lf 1071975466825269336) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 33537051025429) (lf 1116991672963498036) (lf 33537051025429) (lf 33537051025429)) (node (lf 855786745484361882) (lf 8634103139577201721384) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332377) (lf 136354877866086) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798647) (lf 7969687071156861091852) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1138699) (lf 3178785) (lf 7969786166841337839658) (lf 1138699)) (node (lf 2751782949) (lf 139654083960944) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 954862082686779444) (lf 4899528773) (lf 4899528773)) (node (lf 123710025179345) (lf 1144050658485141580) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14027202705) (lf 3244369) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1144039659879039000) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 136351656640566) (lf 6376005711) (lf 6376005711)) (node (lf 8121016393) (lf 9150612004428334268512) (lf 8121016393) (lf 8121016393))) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (node (lf 4228309015) (lf 8634103132980131954716) (lf 4228309015) (lf 4228309015)) (node (lf 118761551708356) (lf 15033172040) (lf 118761551708356) (lf 118761551708356)) (node (lf 140203907735727) (lf 7969687068957837836296) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214846487) (lf 1105992) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 8043600165833586163756) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904298930329) (lf 1008922871206674504) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130777) (lf 693635708891643924) (lf 16712130777) (lf 16712130777)))))) (node (node (node (node (node (lf 548869) (lf 893021) (lf 720657306655916052) (lf 548869)) (node (lf 6375596059) (lf 14630871130) (lf 6375596059) (lf 6375596059)) (node (lf 139650796044462) (lf 9150422824656682041388) (lf 139650796044462) (lf 139650796044462)) (node (lf 1117015867454554264) (lf 1117009263874179144) (lf 1117015867454554264) (lf 1117015867454554264))) (node (node (lf 1155211) (lf 3178789) (lf 7674737355146901635140) (lf 1155211)) (node (lf 2751782921) (lf 8855139800492854706200) (lf 2751782921) (lf 2751782921)) (node (lf 5973286983) (lf 1035926877187407924) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 9150548947436481200212) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3422740499) (lf 3424597) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 1144050654995480600) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 139650191130678) (lf 6375989319) (lf 6375989319)) (node (lf 7584129065) (lf 1144042963245809760) (lf 7584129065) (lf 7584129065))) (node (node (lf 48929945346057) (lf 810731505138958360) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 8855491083462813499420) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 16643981384) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 7674566185375712411656) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1204363) (lf 2089201) (lf 999881586956861462) (lf 1204363)) (node (lf 88521156264080) (lf 2080779) (lf 88521156264080) (lf 88521156264080)) (node (lf 14161633475) (lf 8855355984270085161004) (lf 14161633475) (lf 14161633475)) (node (lf 122060489179290) (lf 1053967664244621384) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 7526974222789667537028) (lf 3211569) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768366002312) (lf 100065759117336) (lf 96768366002312) (lf 96768366002312)) (node (lf 99739700883462732043010058) (lf 8634031088580233429044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772442787) (lf 9150621005030519259220) (lf 15772442787) (lf 15772442787))) (node (node (lf 46732801187861) (lf 3293535) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 102265050841116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750395977) (lf 9150666024534118629430) (lf 53331750395977) (lf 53331750395977)) (node (lf 61030076604459) (lf 1144050660229972070) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 119307817394325) (lf 1008892087498440732) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691323417) (lf 9150404808059149271080) (lf 3691323417) (lf 3691323417)) (node (lf 119311441649815) (lf 136353669906516) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194321) (lf 7969930263337716285448) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 7969741122048971030554) (lf 13221568645)) (node (lf 55528894308389) (lf 1008922873824018516) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 9150666019036560490540) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690001951) (lf 8486457149184428113996) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1187975) (lf 3522875) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 963853888912949272) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456714) (lf 8486529193584326639668) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449927719) (lf 9150611998930776129622) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136348821) (lf 3441003) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 136349911810076) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 7896161328929044070458) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584194667) (lf 891800695404544032) (lf 7584194667) (lf 7584194667))) (node (node (lf 120407060603027) (lf 98965375221812) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 1080956277062434856) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603593) (lf 128657893703776) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859763) (lf 7969660049559096819724) (lf 1859763) (lf 1859763)))) (node (node (node (lf 79791760533807327459983364) (lf 3195163) (lf 972870983906312228) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 1035953267681312868) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393151171) (lf 116560312827956) (lf 118211393151171) (lf 118211393151171)) (node (lf 1843297) (lf 1144037464345411660) (lf 1843297) (lf 1843297))) (node (node (lf 5436088337) (lf 3162443) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 8265105198911463276568) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 9150422830154240180278) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071983720075411622) (lf 9150612001129799385178) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 84023517546408279781031942) (lf 3539315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 9150548916650155622428) (lf 3557187605) (lf 3557187605)) (node (lf 8043744303020015894674) (lf 9150620990736868098106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110620845065368920025317422) (lf 5534689829625983565832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85837127663781805736230924) (lf 954863185621057590) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 9150666016837537234984) (lf 4094074909) (lf 4094074909)) (node (lf 53332287234073) (lf 136355548954736) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130743) (lf 882782497342259212) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 286739) (lf 17114783983) (lf 7969714097152671875092) (lf 286739)) (node (lf 1318945) (lf 15301959780) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 123156845821996) (lf 4765294659) (lf 4765294659)) (node (lf 52232909840411) (lf 1035945568885194824) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1155085) (lf 3211559) (lf 8191327254005001420868) (lf 1155085)) (node (lf 26940786647049) (lf 8412471985918548705304) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416069) (lf 139650056912948) (lf 5436416069) (lf 5436416069)) (node (lf 1859683) (lf 1144034166347350100) (lf 1859683) (lf 1859683))) (node (node (lf 12013707411) (lf 3408215) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 9150359765465805717532) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1144026467752575030) (lf 14027448519) (lf 14027448519)) (node (lf 8121098313) (lf 8634112179761805312100) (lf 8121098313) (lf 8121098313))) (node (node (lf 5972893717) (lf 963853892201398296) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 1144050655263916060) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470535) (lf 123158993305676) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762366017710) (lf 936823494652755976) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1597587) (lf 1974497) (lf 7305793441184017317910) (lf 1597587)) (node (lf 123156108083344) (lf 117656804573256) (lf 123156108083344) (lf 123156108083344)) (node (lf 46734412161093) (lf 9150548925446248644652) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 1080990361923141704) (lf 6241869909) (lf 6241869909))) (node (node (lf 253969) (lf 3326257) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 8412679166894570913844) (lf 113813212455107) (lf 113813212455107)) (node (lf 6778806309) (lf 1144042962440503380) (lf 6778806309) (lf 6778806309))) (node (node (lf 117108257235091) (lf 3408225) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 8633913981795782049820) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553310987325458780586000) (lf 116560715481146) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 109412288176133265261412394) (lf 1144050660901060720) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7969714099905612644488) (lf 954855489039663144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120606761) (lf 116559507521576) (lf 8120606761) (lf 8120606761)) (node (lf 135804653068487) (lf 125358687682646) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124760752) (lf 5534689831825006821388) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 882786900221427845) (lf 3211535) (lf 7969903251635556663322) (lf 882786900221427845)) (node (lf 88255274378863047984037892) (lf 1008923973335646294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 819754093060210740) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12913148743045081579550) (lf 1144030867275546700) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1695883) (lf 3309887) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 1116976278525247512) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 1144039661758087220) (lf 44535388921925) (lf 44535388921925)) (node (lf 56631493189671) (lf 1144040763551432790) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7822230220957885309074) (lf 3162479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 8265060165114212745244) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9150566947541339553850) (lf 5839167571) (lf 5839167571)) (node (lf 7584194661) (lf 1071944680097038368) (lf 7584194661) (lf 7584194661))) (node (node (lf 981870491076804746) (lf 1008905281637974068) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911276715) (lf 8633995053186144632872) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 126459138850916) (lf 66526963769431) (lf 66526963769431)) (node (lf 958565) (lf 6272568601973985820684) (lf 958565) (lf 958565)))) (node (node (node (lf 92919001325701) (lf 3326235) (lf 999907975236206628) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 139653412872294) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 125356405981236) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 53332689952801) (lf 9150611993433217990732) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879456909) (lf 3342667) (lf 11879456909) (lf 11879456909)) (node (lf 11812577450) (lf 1144034162320818200) (lf 11812577450) (lf 11812577450)) (node (lf 936861435992506508) (lf 117659958689846) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584145509) (lf 8855491117547673960538) (lf 7584145509) (lf 7584145509))) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 1144034162589253660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632852) (lf 9150666026733141884986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090855) (lf 5903633718300100444168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88521223348365) (lf 1008906381418037302) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148511) (lf 7527082324569524437036) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622509781) (lf 1008918473160097864) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 7969759128750899150860) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1106053) (lf 17114718399) (lf 7969930269934786052116) (lf 1106053)) (node (lf 10625473221738958618640) (lf 16107044871) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6644359235) (lf 136350985551916) (lf 6644359235) (lf 6644359235)) (node (lf 104576584825608357357895706) (lf 1117012562409111624) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 95118293082253) (lf 3326247) (lf 8191327255104513048646) (lf 95118293082253)) (node (lf 2751766537) (lf 810731500642664472) (lf 2751766537) (lf 2751766537)) (node (lf 4899512329) (lf 8855355988668131672116) (lf 4899512329) (lf 4899512329)) (node (lf 15504023779) (lf 8855446078252865290324) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161207443) (lf 3359067) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 8043591149838238384156) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 9150548930943806783542) (lf 14966972619) (lf 14966972619)) (node (lf 13282196226605658701864) (lf 9150639028225121796196) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 5972893705) (lf 1080947482513244184) (lf 5972893705) (lf 5972893705)) (node (lf 1107989974220161190) (lf 9150359772062875484200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038939215151174) (lf 17047322700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372022478413690945710) (lf 8191102041038283653128) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 872488965) (lf 3227907) (lf 7969930271034297679894) (lf 872488965)) (node (lf 2886000675) (lf 126452897726536) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 8634085127377715462188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 1117021358502264904) (lf 6510321741) (lf 6510321741))) (node (node (lf 385035) (lf 3522869) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 125354526933016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206375243971) (lf 8634058110177997701172) (lf 129206375243971) (lf 129206375243971)) (node (lf 15369781444) (lf 8634058128869695373398) (lf 15369781444) (lf 15369781444))) (node (node (lf 86321931657349) (lf 3424613) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833321) (lf 116558702215196) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595533) (lf 126456320278586) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411962027) (lf 720652914447876108) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 972865490711117960) (lf 1116987274916986924) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11511308763640348606488) (lf 126455112319016) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 9076798002144061571270) (lf 17047404630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091)))) (node (node (node (lf 581639) (lf 3326223) (lf 7674638256163890004000) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1117012563684425818) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 837768491569725492) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202699612375) (lf 8265123241897275113548) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 927837190414745734) (lf 3195205) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 26941055131685) (lf 7896161310237346398232) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1144040761269731380) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526567) (lf 9150666042126304673878) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 8043735265026314502172) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 9150593969139103825978) (lf 14698586323) (lf 14698586323)) (node (lf 7315693613) (lf 972886379418288198) (lf 7315693613) (lf 7315693613))) (node (node (lf 18143888236565) (lf 1053941278180196404) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 8634040089182418419752) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426882073) (lf 17047519332) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 756683911430455428) (lf 3473693) (lf 8191246172719034187814) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 139653681307754) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 136351522422836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 12986944728738600517664) (lf 1144042961903632460) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 14026940553) (lf 3490125) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 8634103130781108699160) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 126456051843126) (lf 1695823) (lf 1695823)) (node (lf 8121098343) (lf 1144046261378089050) (lf 8121098343) (lf 8121098343))) (node (node (lf 963870386017198214) (lf 3441021) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1482900) (lf 9150593952646429409308) (lf 1482900) (lf 1482900)) (node (lf 119311307530437) (lf 14227767368) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192058063) (lf 7969669054559328321544) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86321998758028) (lf 12483387450) (lf 86321998758028) (lf 86321998758028)) (node (lf 1432179320012783646) (lf 100067101294636) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136903762043033) (lf 1117004865827602504) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597573) (lf 140204310257855) (lf 7969714098252183502870) (lf 1597573)) (node (lf 88521223381137) (lf 16644104312) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235326147) (lf 139649520042028) (lf 15235326147) (lf 15235326147)) (node (lf 122610245001371) (lf 1080987063388209224) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112710479093893) (lf 3309867) (lf 8191327260602071187536) (lf 112710479093893)) (node (lf 335881) (lf 8412526029114077249560) (lf 335881) (lf 335881)) (node (lf 5973286921) (lf 8043735278220454035508) (lf 5973286921) (lf 5973286921)) (node (lf 15772475619) (lf 8855464092651374805076) (lf 15772475619) (lf 15772475619))) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8855247889082935050268) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 9150593966940080570422) (lf 16040845519) (lf 16040845519)) (node (lf 13282196226605524254760) (lf 1144050660095754340) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 88520954929289) (lf 10470088732) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 8855247895680004816936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 125358553464916) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856716849) (lf 7969876220142187741192) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 6125039693076896153626) (lf 2483200005)) (node (lf 12013887651) (lf 1117004867103031372) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 9150611975841031946284) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241755165) (lf 139654620708936) (lf 6241755165) (lf 6241755165))) (node (node (lf 647199) (lf 3309881) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314800843) (lf 8634085131775761973300) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876164) (lf 8412724221582542372950) (lf 1876164) (lf 1876164))) (node (node (lf 117108257235077) (lf 3228009) (lf 117108257235077) (lf 117108257235077)) (node (lf 1080961229026328744) (lf 125354795368476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353681) (lf 17047175226) (lf 132506252353681) (lf 132506252353681)) (node (lf 130857656139946) (lf 936830094608564244) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 85231410240267290920763402) (lf 12080701492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399003) (lf 17047027752) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 131956025983066) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1630343) (lf 3277079) (lf 8191237162221244547104) (lf 1630343)) (node (lf 100616656707747) (lf 1026943869403299936) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217785703672605851654) (lf 8633913994989921583156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144037465621479638) (lf 8486511192379956658252) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 2214731785) (lf 3227975) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 8634031073187070640152) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 9150666023434607001652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407143297191) (lf 9150593986731289870426) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84022336846697872777953286) (lf 3359091) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 8855392004271011168284) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 8855464078357723643962) (lf 14430134467) (lf 14430134467)) (node (lf 61030076833871) (lf 5460866824533992112136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 18143888187405) (lf 12214919222) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 8855464068462118993960) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865737) (lf 17047535718) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986667575) (lf 720652908609404940) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 106507) (lf 3244321) (lf 8781650071668893925418) (lf 106507)) (node (lf 22542605918217) (lf 85772107743256) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 963869282075738164) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321433) (lf 8265105231896812109908) (lf 15101321433) (lf 15101321433))) (node (node (lf 7674638256168252833928) (lf 3293521) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 9150620972045170425880) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 17047142454) (lf 7449747535) (lf 7449747535)) (node (lf 8121016361) (lf 1144039664710877280) (lf 8121016361) (lf 8121016361))) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691307031) (lf 8855464061865049227292) (lf 3691307031) (lf 3691307031)) (node (lf 118761551708308) (lf 15301640264) (lf 118761551708308) (lf 118761551708308)) (node (lf 140203773485287) (lf 720650709586149384) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 4228128799) (lf 1138760) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866551) (lf 8264961094718503436332) (lf 140200551866551) (lf 140200551866551)) (node (lf 1117015867454570708) (lf 1026937269984591944) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712122584) (lf 6125012668180596998164) (lf 16712122584) (lf 16712122584)))))))
set_option maxRecDepth 524288 in
private def p41741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144042883b23f5488643388dc95bf2b7c10e521f882647ca90ec05103220a1c032800504a9463e8c780c2a4370c048b352198c7e430a90bc0fd2421485677684571c31484e46e88e992de23a2908c08b061a035a263c08d098d483e02880c3109a25b441f8069000a47b28c8c33901ad4436061919102c1237e061884d10a225b44b4883f11be019c003845c91b7443446d520d871a102a265c08d0995482e02e830f01ad482603691bd0439481e3338532a40b0e0c8b95203870646ea900c2e1218547fe3ae8e38a3f713e4028841323f547f602891fb890a117a8fbd1f7018547e647c8530a3ef2144421806890af215c06151f580a205fc0b051f38e4e12b286ec66f21b920e60288838a3e3213406151ef818621344b691b8a3db45ac12b51eb830a45ca8eed1dd018525864ba89610f7947a6028827f007201928f3c843115145868b0806ca3cb05fc06f828305f645ca8f1c66f0a6547863cc8342a2e701448cf8929112a0954007800522e5467e028884710c2467a8c7d18f04b5477e06183f923bb214c466c955119945de06191770439227e494889ea3b7016c2d1817291b325a446c48e591a623928ecc92910d9213e42780c2a2ff0f14061917f037d4376061853321ba21328ebd1bd042d0ace1e282b2a3ab18b42a986430c29474e1888406a3a3020c1594adfa32a21fa542ca85024204945ae4a8595be049c54251cf861e09ba48cc9751231215642a80c2920b25d448251cd84c60e5a8e5c267072d07be07681eea393067c03c51c78a26035a8e2c51f0cc12236075888ca2fb030c8be889a913325b444c51c38cfa16f28e0c2370da209728dfc969112146f643f884392d2210a8ddc053018646440b351b9914a0caa8dbc0e9018523064bf88c0a36b03ec343822ea367226c8ce8326909725bc42551b1a2c60c9a861c7bd101a430c4af51a78106015411b91a7056a223c8d7c96f1135463e8c78890a2bf01548d3488d810e010c052483d808601140fb483b91ca030c41e88569067223444a8833107620fc471915ea35b21440614839818621344288833107220fc46f915fa2be01a28d5c96911bd46a644a892911c5469e11b8256a34b104c2c98464a34706148c45105808a44128d0c05301c20a640c280c3109a21444198839107e21748cfc0650006057a194c329018546764b788a6a33702348ccc50d01ad465e8c880c2a31b4634061519592d221728c9c0e522c9464642e918f92d221428c6c8532202057a194c855065222b641d88aca2bf001c22f41ef810e07bc8af485992da21628c5c0530072037c0bf918980ca45860619161107d21ae4aa886aa2d345a444651878406057a03ac05900e946164b6888c80e70164039486792de219a8c1c96d11b54606061917f90ce45f64b7884e843320cc43e8218a2f701541408255042e22344b6887ca2f3085c0619177a2c221f20e8c08903a145d6085817090bf217c4aa8892a2e7057c032917190b245a64b6883ea1ef022c8b4424d811a43da01fc36d007e09328b7c83b112945b618d839aa2d72254061883b10a945a618b82ce83a702240e95167846e09520e9c11303a545961919163818622948b0c96d1099457e02480a480f3016403c50d5808e43528aec52309d9456e04481d2a2b3146c3325157847608f43e5515582da0e6a8a9c09909e9454621684f4a29f06ec0f1514d8fb6115c2cb514b869e0dca8a4c40701aa198a8a0c80d0cf245044b951478aaa17c40a3857ea28b0d441b951438cea24148a0c975125d44fe10f913d827607ca89dc5550be644e609d857ea26f173422b909892c7258c3de490792d6241a89ac1190f9544ce48f8935118944c6481891792fe245a19ec0f9067944be3de891b12d6258a896c597120624364bf890ca2570f5c1ec835d059922c64b588b0a25300b401786a8a24f090418c82cca24b0c5c1655123862a0b32890c44109d9152e25c84ec8a831504065854aa23f1f442e3854f0ad9447600d802f0895446e2d885a9023916fe21085bea233023428a84210995445e0cc91158216052a889d1131f4e120c7d151138932121c7d05111864e443e446910d92da2292885c51b0b621972884c96d119108a60658228a20f017c23887ef08dd441602c80f3034a01d2881c8e12203255442f50ff86a20dc287ec0cf01a600ca87dc80d126e25ac4bb50f980be145423750f78a2e132a87ac7e10fca197a874c05901f643a2879c0f3033e089a878c51f01ad43be3df87c50b7543b63f187fea1d703cc02c90e9835601d2490c96d1241439e063822ca1cb1a0c871c5110a91438607c8340a1bf236c86ec96d11f116fe0468515098516e62df87c10b714336046841b2199436e28790d980be106423850d78a1e152286ac05901ee01da869c6830a221982868c0590a1e11c2867c05901ee01d2866c4e50a1a130a865c50f08dd43263188803094a1d2c863c613218b203448b90c392fe25c2860c319059d42fe11c82caa17b0b9440688a112ba25e285dc7c90f82099c1cd50b9900618c42528618a16f1b7c85550b58c5a1852859c111023607ca858c11b039d42be5a283e31a7542b62ac855b006542ae11c831504ed42a631688030c86154c30950a78ea218dc26e4dad9b5a173c2e98d7c9b5b35e42f28daca14b36d46e585cd1b0d428e294852d1cc9) (ReplayFast.packedGroup 6 0x4b1e8b482568f7b1ef41e452c5850e486a961d1f308954b0644988cd07f14afe2aa857ca57b08cc8f4916904a94aee28e8470a5730d3c1b852b78d0608ba95ad18525514ace42489010a654ac600c8076a55f1a6435b52ad919e0fe2955c27900ed0fde46683f6a5530dec90d52a780b6035a952c82f06854a8e30481c2837f0f1410281bea543101c94fc40906ae0f6a94ec311244d4a6e0a68155021e0dc294cc69f0e854a5e07a8074a52b1dcc06b529391a6225a948c10b02f1492602d9248a51f1b04238528d803601d2945c03703b2475a944c2570026024a93dc51f24f54a1e20c846ea50b0de412d528387220e243e5528185f61b1c3ce8766a1e30c7c878527f90be096a93ec79f0ed149ee4109268a4f30d2c1e452778b6211ba93ac50f0a8549ce20c859f08dd49c6018844ca4db24d442b883f11ca49b2937c49b00d949b6034800708b9444617d86c70f3a444412b443984ae223c44b88d711ca250c21c845f0b921c6a935c59302cd47e649a91f88f7b231c3de5269863e1e52933c3790809499620c8476a4c720843325261908601a292fc40f012549760858170a4b70c7c92cc51d01ad46ce17c91b30569495e18f8817080d49568df88fca4a7208418f8408a1f743ec23049139226257a917c859230d487e0758076a43b0ef4202520981e213ac05451fd8832113a8fad17100c947ce20f841d0f9547c60329171230d47b618f8817081147964bb89330ce9478e47b8976a38305fc8c3439d8fe60e5a1cac3950f860e728d3c25b2352024a8d2c7fb0771463e466925090a30174428517b81ca45ea8c5c051241142d602a91eca14f01548c750a581be487241dc501107520ce02b88329b5b07f48c542b381060aca4bfc4fd23c525f617e832a92f702148f94979810a487a4bac50b0c9d25ce02b91c092df140c8d2496d9b5a42924b5c05f245d25a60fe91f492c707f48f2495d89f647f2399c301234d01a6028806880cb0144032406b80a201aa033c05100cd01b6028806c8e632004399472f90021cba396c8010e611cae400872c8d6b200439546179006185a309c8030c2511863e786b4837f02040df425580aa095215ac0830569070604081c0838702040e1445f80ae1182049c05708bd01fe03f809289530214254445d80ae1172232c05708c9118e02b846284b3015412c425d80aa097212bc05504ad096e02a825a82cf014c0b3416180a605820b1c05302c50596029816482bf014c0af44a7810a129a255c0850955256629590a686df1f4c1b745718fa215c22bac7d10ae915ce3e885728adf1f442b742b781060ada256c08509590f2640283c88c33200c30c4615900618524abc80321690f3640283cc879720141e5456d8fa215b24aac96b12c524464b58910926f25ac49b494f92ea25ca439c97510e500564b48014927f25a449f48bb92d222ea445c969111524d64b691f091cf25b44a748d592da239a463c8d5118d22de46a88b691472354451487b91aa21ea499c9351265247e49a891e922724d4489490b926a242a47bc93511ed21e649a8878929325744a448f592ba23d249cc95d127120de4bf8836928b25fc4a248d391a625624a1c8d3128524ae469892a9203234c48049299252255a4a0c929128122fe49488be924b2554492491592aa245245ec955117922064aa8880906b25bc41a48d792de235a444c96f111120364be880c92ef25ec406497392e620324b8c9711019259e4bc880c92cb25dc40647bd92ce1ef24afc9650f7920de4af87bc802b20dc00a4835906a00528ebc0df00a2475a928c3c5040a0c0c1f8521b80aa486a8c3c10500a6461a8e7c05d239d475640191d4a24f022c89351238116448a892c08b2249432e02f90caa1af03dc86b50e581f64392261c08d098502b604380ac8153021c05450b780ba42da137c05d04dd131604684c489930234264427780ba09da139c05d04e509c602e827084eb017413a42d381160b4a165c08b05950b3604582cc859f022c16750bf811642fa168c08b05a111c602f847082e3016c0b8417780b605da0bcc05b02f101ee02c807a814f021c05340a5810e0292055c087015505d602d817482e7016c0b950b1811242c20e7c089039d073604481cc88e7017c239447580be11d2237c05f08dd43e621090f8a49f011c87550ab80ba42aa926c8270cc5492e02180eb00e9492618f91c6a3af475c032517580b606648ba52098ce6126c90452478d4a00ca464c96d11920fe2450c95d1141491634c8742a487016c0cf8170a4830bf491fc0e5064546761bd88909137467444d523d804200bc23851dda3ba0fea91dc6870a9148e6340822a88ef017c23b51678506459a91bd195119547ae330866323b3157431451b781f61512467c929119d459e07091ea91230c1c02a8890912b476444a48ef86fe45ca448c205078a459c1fd889112d2232a432c8d311dd21364b688648433039404291b70ce6086442652358112489a03bc05900ed48ce28f920aa46305a408e517da2fa0ada860c08b2181184602390ce8c17184430590c290a703cc03a40c390a6030a8dbc4f9236d48be07e922d8a1e035a915c54f2185489e07e885d8a22035a428c05101860144426885112da25a441f885d00ca489c0af52298f3e14c2913c27906f209ba912c0832375488e8c1883e9077)) (q (ReplayFast.packedGroup 6 0x2472541ca9f27e62a0c0928b5aa7e704840938adc953f2a7c58d81231945260e4c1898d024e26124cdd3f3133604944d153f3824604844e553f180b605cc01380d6a7df1d6426e53e78aaa4c163f987caa60305b43f992c78aba188c9bb85c08ad31edc2b48460a53312e4279528b8d320af439f50f392ce23d427150598fe616da828c4b309e1413e27a86850af941361aa813506e9412e31b91e312b141263ae86950d69411e05182f0a08b012c0565041811a022c94c500b810e022c1795005a58e01a27f9c6431f313f8e046808709e13f763ee869521853f6604680890c4d3e660ae902103223de27bec52b23c9282e9d2867692bf257c485856c940f15bc485895e940705041bb49f7889a160a4fac7c706e122ce49c88b293df047c0fb49e98bde4d4a4e1d00703b23ed24d2c80d10f607924d0c4a50c2526762a8856e9303023404485570c5100de01b83ef9452209451140db8a024c0203ec6970f9500f601e807c806f009c0b88037033a0ddc4e14037804e05e42928037140d00f69f3900b03b63f8a01bc02702f200dc9a993ef13ee0334202803d13020314116899c807b00f44d293f0807b2684013817102f6022c04481bb13de412482590f306060fbc01e407d9fb2410201ec0cd011a021c03e8029011240148278fdd1efa0ea41bd803d00a2036c0329047107e09dc982893520a2140436f904c933b26744f481bb13df021c0449005208a077c7ee4037819a101401b49e38a9213c201bc037141626964148a28930320a44fa4037804e05c40cd9175023e05e49f789f7138605044f18525006e281a292c08d0112476201bc66702f60234043807d011218b44d283ed07de26840dd93f11406260451490451efa413c7ee8551104e0ea410a803700ca15bc50d883f120a24d49e4892f0a4a19d24d2c08713de06f40dd89a50bb641647f98f9907524a2a4f7c66701124fc482549e993d2176c4f753f19406176c50549c393c60e944e153ef810e02249f6917503ed4fb6043808903e94fae043808903ed3f6e0ef81d71fb54fa699a8964a0034dc42b64fd9a002077c7ec53e783ae07647de53e5862a08e413853e3809602a29f0c16d0aaa15f42dd85bd0a3643629efc97111820f229eec23f04821f2a9edc35d27b31f2c12083daa7af42a42e78643123224bc33b53d581060be442a52138a02104c232921309594f4e3408662a7a3141420986d108c94f3e3688462a79b041488653cba6fe132a9e4c0850a0624d29e3c307041a46b2847c13d06ed061e0c38164a0bf19ac326505da0ba19ac339905ea0bb423c337905ca78b03bc17580a8a7870f440e653c181f2035a9dfc51d08e94ef638487031c5d4eee37b86fd0de238a29d7c05b275d4ee62ae9338a76f1a4c23053b5a742035c04483da89a7134c2678fbea767241c4a352f1a5e211729d8cfc7030e3eba9d7c05f0b714eb607d80ed1f894bf627d848525fa118a9d5c72725ad4ea62428462a74f1b7c13b53a5926625da9d1c7270ed14e86045831701ad4e7e39f91188207040c0828fb0a21b014c886539d8d421fc43e5539b819603244108792a733026c178539785f20c8c44d91d0a72b0be411a82d705694e4e28486c501254e4606a80cb04e24e3e00e8076a71b1e7c195538b822605e29c4c59f0a3611d29bbc51526ed465e0fe919702c94e1e1e88317080921de1e89124868b21dc0f2433f868a032419f5385814607e29c1c54f0b8a15ba9c0c13906e54dfe2ae862482ab04340e6414f82aa006c0a7487390e624ba9bec7c50d6d4dee18b8408a6f3155c2be5377884211c29bac937128d114605182f48893112400f8450a6e71f1c35e5371921625da9b7c62d0ced4db62ab857ea6d70d441ed53698aae160a9b3c0a3039207da9b2c971128a1cba9b1c16d26c31fcc2e0535f8fe60e629aec5550b014d6e483856ca6b3259c9abc9490e594d563e286b8a6a715542bf535183924d3e25c8628a69b110435e534b8fe605b41cc534985860f6a9a3c6990e794d1625c8622a68721e44bb53418d3a1ada99fc92f0ce94cf6216857ca6771fcc0b685f30b754ce60e48624a66f1a740195335920e15ba999c317080d4cc646b88faa65f14ac3a884dea65b05142c1532b8d3a1a6c01953298bb615bc2b6811f085a07e427a820f0a4619ea993c5570c4546461989190a61718bc985477d8efa035a992c14706e94c8e09381e4a6430f3498fc8c110e14c76161873ea6371a6435c531992e20d2c46083cca62f0b0c1ea531591ea2472989c34b07994c460a38376a61f144429f80d6a61b1a4c396530b8aa2186243bc8f510ed4c263f58822a60f015447191ab22de46b40058256a60b02142828934a607012c05353018826122c97fc09325fb488c03452fb81f6217297cc0530b2625bc8818166a5ef0bf41f852f58076038414e849700d14bce34f873ca3bb0bf48ee52f1a446019a977c043014d4bb60899242a5d71954974c55d0c454b9e08981cca5cb1a7c3c952e386fa057a970c11906a2073296fc1ff23ad4b760b881790b4606da96dc4990ff61c7296cc1cd03a2046c31152d785ae08d48d952d58a3a10aa969c5870c99491e35392468db71b5436d87caa5a30e0c92852cf86220d02966c42508461f2a965c8e508b945fe041830322fd45f60418303078a45f2964d1af056d) (q (ReplayFast.packedGroup 6 0x3497854b98216006c0179353089d52de49a800d08b952d61bf94a0945f28bc12c54b38f8e1ba2a58c0e1106552be12d916900c927961bf89e4a95b1f241cd54ab881e117aa54c177252206daa53c2d72481529628c83190e721e42419ca2f1065528e0c2806aa94308cc13e8254a93f147c4108660a80308dca00549d8fd6157432b85b6a937195c9bf54999a5e0f8c59b4f6d886a4eda5f9c3e707d22fca7b3c18d1eee05f47b6418f831a06240c78f66a92f03f407c868ca9231c14a4851ff8e0a1be43878f12a22747fc71946fb8df61bdc3888bc48df72f2437d8e30a0f741ec889549598c60ec4556507b891641eaa49d4911c561c445e154918e261c3c5f0548f8dde1c143818e30a77738ac9dd8e24a2b316a48ac461d82361872a46c0c1017e0954a45c85f02c9522624386cb04b2224c44b910111ca059405f8462a90f08cc1838254a5df03ac9775485808a042c0cd814ca9070b0417954818aae18928a7c633229d51fe3e591f328fb1a8c019547b8832432aa3cc411099e129aa3bc3db0815448e11c9122a8eb0c1c1bd90a6a8e74f743e5873b05a551c6079807a886f010424786b1086d51be28b861f0cc151b635284b70e794a9607c92a5045d509e00f841b280e0d3ca13478f8f1e36742e48dca8f1f17142e78da68f1b1e3406a878ea8d70b0c177546985d6519e02580a4a8870a3401f94430645293e0238074948b293c52385cf1489293e2ed85c9149d50a63689428a8cb18bc2a8856ca79b08cc9e653a5a74a19eaa31c67d0c121972a30c61f039d517e0fe80e5221951768818464a8b7083c33d54598416164c0b0545789ca4334a2ad36d08954ebe24b849d210d29469d78a50a8a71adca28c7c50b053e1e30386050aaa160a7c2cf831f0e11e47c24f7588f23dd281dc4832075513e1c18962a89b017c02d87c50f7e1702a25c48709263e6aa23c497093e4222a22c2372169457e180915ea57b09fc95e53e18fe64f82a21c889114d50c60088464a79b09eca1b52ff839250c2972c7ed28892676317899ca0f7127424f9090a0ef23848d59101235a00240b0503b88fa3e7281ac6970d713eb63e287bf0b793e9634b86bc8dd723a444746e78dd61efc3734f7b9f663dae0fe8fae9ed300342324f638c46073a7b0c85902bd294e3f79442947712e439e4a2d814613d24f5c6d10ed5265e10193cc9327264c7b58f5f03b23da24c9c9931ec6076c7bd499383be075c7b0498d818e05ec11789ea921b24344c68a2d018e05ec117849d132606044cb4a2f8026001497f499780be016c02c84831ee5264e02f805909063e124c6c90d145a265c4c680d3104a20ac33185f7132528b64128a3a93d7016c02c8a52932f017c02c8483093a3e924c9c9930a5a265a4c6c98d121a017c02e805b00b241dc7d6903b20f6425c1bf8485288e27924c7c54f0ad92636486898d00be016c02c9077036a06cc2dc8a33288e439c4c7813b25ca126c516498f93d628bc2409034931b26343f2898ea88f1f9c068805d00b6511c1ca54498fca512a519ca330b8a17645174a339466171c527498d931a263ca259448931b264c4c7898b289617644c6498f931e513452785e7145d51362e885d51465263e4c9898b0b9a263aa25c05f00b615542de5449a89217842ee8a32a893291c2f38a2ca5cb017c02d80591f5a3de42c68fa4921b2434068805f00ba016c02c90770b724b947d68f791f2e3e941bf858d13d60e543f3944787360d5c4128406a5cb243483b882b00b6017c2dc80d3018e152484f9039212612242c68a2ea0ef034c02f805b104a198c33087e50aba16f27b7c1891edd294e0c68a5303163fee0c08f6694a7016c0c6805913e33dbc0be8f6a831b06440c681851ff527b612e885f02cd266e4158548921b24340bd80d3018e20ac117854913d92436a2385f70bf620942e1899b20ee294c48689f094a7209483b80d30bee198c81a8a6f1476115c529507781a6034402f805d0fc61ba4375882b25c940d602f805d00b640d41bf9076a88f20944cc499b81a2017402d83950fce0e6c1ab84069307266c4c1544580ba016c1ff8357073d40769b9837093db016c02c89ed1eea06047c349ed8322061480e490d93ca27b44f5890d13cd510e02f805d20e31a5c374502d8fb61a443a790c292271f6c489914c921b18d42a7914d0cea2434496502980ba40a41be837f20e140a602e805b20520dec816425184662374471888922de25041288259074a1c6aa20c2a100e60074137543f908a2384242845d000e019aa1ec7390e761b8a97bc1ff25ed50ee140832aa8731b5c3e5543785f642d2477c18511dd20ce4198256a86b1f143e48242a8670b4ca18c35707ad50be2d381a302e550b6207847b08b950ae11994298612095aa13c57d02a150962979261a4c223f2a11c01f004a00ac01890ad0b01508687e8470a83f1a7c3a2541d81960684117541b8f021a7c371520d86364832a0cc0cb019220843cb541789d2505620d84c2a2f307fc8bc461d8c3a456aa09d15704dd504614d832aa81f183c0e1540d841a0c2c1fd540b840604140b3540980a6082c42a54078abe501621487caa80706640b95401860209729ffc04d08994ff608b85ad02f14fee1048166a7f312c497553f7888e1af29fac5190e6a10a426253f392ce252435a4a9f9292) (ReplayFast.packedGroup 6 0x53cc4dec5ff036e26f45419013150926be15788250ffa380a36ac2bf07a20f4c0e584f50c4212c425a808d0f961a3c36a8a49088a00cc02c805b00ba272c1cf89e707420aa44d74a49855e0234250844f002e417417a83391492292e63383e7166d292652387d31b462004a739358948f328c6538a338f9e404a4d1c9cb1496268c52487d307ce404a36ac3d30c421f2c15f81cb09ea12c425a808d0daa1114594803300b2016c063944d146608b44c181ad0c01260e02d8059035e260c4de46d587a618843e582bf07a210b404684a1089e1aa400b905d05ea0ce436a873107ce2d145998705167d1cc66318c750e0a31ba36ac7d10d1e0abc991883110461d6c36a947329e653c44008731128e252448389670aea049c52354f38b86527456b54f19b0637843828dd0a8e71f44627922b18e54d6e7a493a4a6471f44157882526433794740d0131bad380e3e88de5202635fc59f85d91bff049c4de4cc9a102313c4b389490e5a332466c87051911354e6a989be93a7274c80989d49aa70f9c4cf4a0d941a404c50a4b7d9aa620045be8e810b9a37fa6a9ce030b9a3a0a672d3191aa6339298ccdd51d230e9467a4d538e924042672cf411a7a0e946724b7984720c541694b73803607325b8c0c905a600b40e64b29821a054a56bc5d90bb61714708418f831e2b8c2e78ad694cb06b43014a638e9e3d02530c7471ba5291e3a3874916fd269e9ad89468d6718840dc84b1096a0abc04684a1011e13a427380a1013653a435989a720ba291c35e87c70f7e51cc18c8823198a2de474d83e7264621c446093131ab1291e52387d316521f4c5b98a6116e22cac3a4905a94c320041f39323134a21c43a488c12626354a523cc5b197a2c649b29319197d269e53089cf134e291c40089a50e8e298c4138a6496532ca46a48e911d2a1d247a04b7396e635541f39320a0bb0aec06b4a5f94be29844e789a7148e1d2440089a48d671acc82e86bf055e128458a87d3165253be6d194eb90022df46cf4b2987be0f9c59454e9862e4f0c01080d6a9cf1d1c3a48e9e98b31d3c82d4b1599462c5462c8ca726ca4c663e787490d260f8c9ac505d811a072c15f901b940200ca809c80116fb1d2482e46b38d7e1aca4ded00f202e19bc80d46b38fa2023c0dc82af094226f480981cb021a08b4a76856b26321acc5be87470e922dfc4138b8296fb2df43a78b87104e2e2a359d4ed024e4c8c43a88b1120e15bc2ba87bb06de1acca74505b87be3d02809d01320b6073298ccf3f1e822cbc596880120bb1a4c9ac4f41900a4c6279fc127134a3d0479f866f1e79416e0dc808d0576035c534905d1429404e3e881b9055e0234250882720b653aca7694e71002404aa76c3df07ce2c9aa75c80929ce1d24a74cd3526422cfa98fd31f03c9539e5a18d392643049c1a5932103c9416e0dc82bb01ae283482d8a7720bb20044d2899ea0b71d2450a501392e2269446089450e5a1ee434983cd165926963e883e7024e2692808cde314e30e9467c4a6b9e521d3c78b4a6994d21d1c3a48a6a94d329a43a78a7098af0c643c949bd8c4226f4016802103964e8416983192052313c8098c788ad7170c62b866b0ce641742b5901098af315c846866d20b5404e98488230fd21fb48095029904e31e24e2c72d0f721a4c1e68c5c937b02349e189bd138a40a463c544398e61d246375029904e4c2441187e90fda313c4df9028a6cb20144008c5e938b08b418c808d26ca1e4c3cb882b137e00cc9ee87ef138a17fc82e5365811a203c9ee89bf006548ae4009364962717642ed8c8c937b2c4c9e1808d137a31e2842cc5f07c62c72840c80119b926f6413930910461fa43f68c4f137a40a601982bf20271f446398b1118aa31a46388c4d10020f8c1a6854f1fb926f681489bc98af15ac80c866d2019313e6278cc90e8e332a627c74f0e923362589c08d2026271618c87d1138a00cc9ee82bf0faa203c3cb87ef0fe2333c2198c4f1626315c6448c7f069a20141f186930e9248aa4e2c9d308662712809c2eb05aa41ac840822d278642140a9901320b6510c809805900b606b44c1544381ca0bf40198231288550960719424a2ff08148bf517d840a45f28c5c0e323154b7e0c892dea87f038ca1f543b85fa50ea477c28711dd504617e9410a71b03a49c653c780aa4f1a82fc4fd20bd4bf607192fca7c317cc9f052f984164be2888c2852221459e17d91669077038c41d4f6d8e923db28a7c3e3229d51061879440a077122c81d54478916511aa07c207281d4f3e28493cea77b1bc49de54e586224f02971c20925c50ace18182b292ff039c4bf497d81ca25f24bcc50112f125d6106897492e70c144b9496f80ae25baa3cc4f928f1538e0d59470a8d303bca3453b78e924eda824c74720914e9e18e93a6a70718d49c154498be2512290fc043243d449e39b9126a17f0c5485f54cba996536405454e1898e13142ab94df8836160aa6ec4c7098a00c4213933905a1536e226857c8453068411454d9803a007ca6bc2cd01aa1312a6ac6d11065534e3db8618a9a3072431354cf8392533631287c907b5532e06480cb059a00c426254c98a3e531e18c80d6a4e7146c93954c58a5619d2a61c7d3100a0f7c4b354c184920b9aa5fc1c9290152f61ab8396a2eb41648ba54bb861e09d246fc8df0002)))) (q (q (ReplayFast.packedGroup 6 0x37fe3d684f4956b06b4302896d1ece2abc53f8dff15694d5e48b892c965b292c523491da88624746334a05904e379248ecc6b18de4c2c349935712391ace25a84b10d662814a9080a3165a0bd26add0132a46357c3ae8d5a965b12c40518a052a3e18840e38a19165a0c34a54921105a603e407a801d270a54740a84b2b8fa6404c5955523a02648ac3a38d5eaa3b20c4a8e93dcaa43286405182f5061a4844169853b003a090427a86b9089d547e0fa82f5143203e490854a994320c3490882d301f203d400e93dd270a05443fe87e70fca52a40da551d8fda1fac9c585ff0369542e1ef9312963335b41ef8b18a6cf1f4c6b583df135d286601180d105a528562a48a2c940b2cb405184b1011a12840e49367277207d4312811f0222500c3e087c50f920f5ca85801700ba017c0a88221073647b43768a05140128461a48fdc940b28545048a0514224ecc9c14a1194324124508550ba9ca0bd2596c0a3096202343dc8b2ca93304dc1174b2d94e62916011919105e91ee605182bb03924d9c9dc81f50c4a0444a0187c10f921ee41eb88272a164e82359c6b3165a291280bceb30e8e48ac6b0c75d1d51291631287c5148a0abc2509499202e35846d15017855e128435c8b149ac31ae4a754b2d8d66291431287c5202e2cb46b08c78aa3753b45374f15a0263c7478a950d8e8e1d749154d618d7253b43e882af09423a024c4c98919c12cb652286250f8a1f042a682af0942546c4138829104a1ae4a7687d12026200453094fd245620343ad88c710460fac93c8d612a1a2cb2a8dca4513e6128431287c5055e1ae43e89519a02631ba80bc6b326fe189480b8de4aa2f11bc37655159ada3cac402874f12ed544e169950381a200ca80bcc730aca1f144149016a7bf0d2c9ef5017904e20949908a8502a61af427285ff202d4c866f08dd10e06378a80bcdc7168637844b68d83024e14b480b51519a7237846e8880506961d3c9ef47bd9a7236c46e88dd9100a0d2c3ed86910f793a763e88977274a242c29191510ad9291631285650f921f143e0854d26fe0abc15f83d71d3a291441484b5011a12846f28a2500662a1453ecc5514df1f4c7404a4da0263c7a522c2bf057612c41579321148a315c62a9321148a1f4c25a808d094229bc75794f9150a29340194a6fa64229143e984b5011a12846f29503150a00cc02e805f0dda29f43a393590d2a29baa81c7d32026540ca889513024e2e0aa89c80127063c74485874712ed54468098ec8948b20941ff8a4507ce2d1ca87c3a51649406e3498960948b12d404684a1148a368ca758a85203553ae3e994ea948b0ffc41284b5011a1284808950f150a00cc50f8a45133e20043e981270ade242c4bb87471431543e3e990131baa53f459f950d8bb620043e981270ade242c5308976a643209c62a84b1011a12d43dc92a70fa61284a858033150a4c82a85c05d2a0b0e6c2044e9d8c4a0afc2b287c5055e40a425a8e9d18f154065068cdc9d3b02344128e9d1aa600cc54294fb98de31dc7a0c70318e93a7636a808d094231cc80989bf006631bc542c4450d791ace15781b90d6620bc4148a8518f21f4ca768de51bd21d1c7a08d3e9ab30e941ca8cf8950b20a462d8c5518b612c441484b5055e02342508a2520ba026c54287d32641316e4148c7894c71f4c5314b2b8fa63c74a7d8d6294c73a745318d4a96331f4c78c8d6d14c63caa3dcc09b2a091b563e687d119551ace0dc84b1011a1acc36a950125ce2dc45bc94e90f722c646e583a5072a33ca58ccb2b104a20ac6ac47b989420abc62d8b1926ca328465f83e30fa2542c6608747101a4d6446387b90799542e4138cc4aa0312c425a808d2a022824542c2bf03962a140199509888a13d2a83d4ff2a05541619c82f4aa07404c77f5501855e12846368dc729fb53f4a7fc3e7167935663e982af1e0e3564a7d8f0aa9fb37143e9901296570f7c1f38b2aa32f014c8cb46d58d661b52a7dc7471e814d664009358965f170c3ff49898e8e259c4a4904919ad1b564c484b116e21b542a487ad05e928368098cce938b0f7c1f38b2e934720344b388c7129227124c4c6d509ca12c404689a3150a005c59480c700b601642a4882b045a1adca2685ff035e26344c4498580b601644c681ad1309268e36a84b1055e02342508a0d13462a12a7cd0131d4553de4128eae941b1b542588a0d14921522a7ac7471e3553ce2ec85db1c55539e5a39473875e2c22991cde3075e2ee2701c5d90bb638da62ac3e716912df61f38b4294a3170c2ed85c514a128363e884b1055e0234250853d20ba354c5064a85a0ba292607e82f48dab1b5427a8621096a29245428add8f7e1ae2542d3dd14e70b4c18682f494932dcc22749fd84262ada4f9cc5507c62c424dec3190f5d26be6b58a6b1e811b5627a84b1096a02340e582bf0daa26bc4de8445203526f6157808d0942292422787b1002e0134023905d05ea03e419c8a4b148e27cc41887eb16fa26f24f9c8250ffa1f943f38eaf036e52a45be90131ece2b724d7c6d5057e072c27a84b5011a26bc2228b290066031c11689fd00b601642ec8983035a1ff430349e794e60e944f949af8daa13d425884b5011a1284883844f002e0134023905d05ea03e419c83350e6226bc1f38b09167e1c3459949af8fa20abc4d788310fd6) (q (ReplayFast.packedGroup 6 0x28c28c880f294a132c34b842708361f2c51683d30a9203ec0fa4a0d855e128452387d114c6283425082af0fa2298c80989a30aa2200c0518825199a209c627894f12ca24bc4839329105232f2531ccdd09420abc3e889a30aa2200c051882519b6209c627894f12ca24bc4839329105232fa4d1ccb7202632d20eec1dd134627cea7689f2938b271484249a38d66077415784a1134631745318c5f170a2c745bf4d378fde16da5bfc7d3202620045bf93b30e8e1ec40dd8d62970b317c3e987b316f2446415784a1170a34dc6aa8b450e8e48ac3ae8b409a6f20043e98d5f0e8e1ec4915935903761d743478b251a6d357e69d81bb2626231448f930b1b492e163e9901310022dfc3a387b124564d643ae868f164a356c5bdc1bb16f52dfe74f8b7f170a357a62fc7d3055e128462f8b1d1abb404c7744c5f8fa61ecc5bc9119055e12845c58d9b167620043e981272a6e36fa5c5d0131dca1d1c91593590eba1a3c5928ee294c71acc0ee89a318ba317c5318b8b18ba298c15784a11ada06ec98988c5123e4c2c7574d4b8fca16da531ca63168534e63f6882294c720943d98b7922320abc2508d3903764c4c462891f26163aac58e8a629a73200c3e98d691a9635ac2a881271a7215bc48589770dee1d3c6b28d5d1aab1fa434b86ec9a73176c4148d5498bf1acc6de4c5d8fa60abc2508b1d104e31748098ea3163a209c62e84a1055e1f4c8098dbb1706128415787d320262e1469a4c5d904e3abc6de82af1686128469c8b8583764c2c89993128f67146418c891c8f632e143d887b30e5a2a7c30c4b8592e24d6448b94d293471acc0ee8b1d13452c963f486ec963b2ad416980d509962c6e2148b1588361ada4c4c7d113112ad612086b893470abc2508b150fa2268c62788272a01268e3e8936512e2245c55a90131346317465a81bb16352ad662f8cb7163a06ec985491d85a600c426541dd8d662ad45c2891d03ba2c946d9cc5518f12c9655a86b3170a24740ee8da91b661f4c55a86b3170a24740ee82af094253cc6f48de510021d1c4b29359120e1a3c3db8b250bbe3622a87c5db0bbe388aa79c7d3055e12847978f2d10021d1c4b29359171e241c34787b7024e54d26d9cab5170a1acc48e81dd18af338c670870f191d2c96a99856c8e5f044c0e741dd894220a4a79880103ba1f4c6d983e729fe292c5a38b3b0aa21cbc62b882326121f543f687e916722c945a090a906921a548974c5787fe543a397c5db10120abc250875b18ae1cba6d9c1dd0fa653cc88c82af094236cc6d2874724564d643ad875d0d1e53f46d04db383ba1f4ca799119055e12846d98b450e8e48ac9ac875b0eba1a3ca7e8b409b6707743e994f310020abc25081272a6e0774a968829057e0aec09384a11b9236fc2ed85510ade240c48b90a9261636cc0dc953b26120ffca9c553b902e50cca9cc3a519f554b625082af223253cc0ee87d32a5954de3a3896526b2241c34787b72a6b15cca99c42d0d7954b66f3874724564d643ad875d0d1e53f46ee41dda9e6446415784a10daa31dc0ee8ca914961d1c91593590eb61d7434794fd194907764149119055e1284a968c75162220246368c6b0bb60774824872f0e5a31c43ad868f29f907762a889471296241c48f81dcaa5b128415791192a4331d43a3922b26b21d6c3ae868f2a3331c4a7ec7e90dc553ce6d18b43105231cc2508de3024e371c6de85db0aa215bc4818917261606e4a7983ff14e153ce15f82bb286629c248ecb85156a1acc15784a1123a5482a54c3e7168d4ece8098b8297bb4d645ee8964a66b14643c94c57928e0dae483836b0add2f763db933483bb4c2c0ee856e923b20a415784a1123a2f74a7e8c57149653aa62bcc57168a2d1c3818b3ea02f1f4c8098b3e98af1f4c1f39013024e20046e9874712ca4d6448387b729e615ba5eecda316fa2d0c6e381270fa637846f18dbd1ba2176c40185510e9e4fa248ec4a118da313c5968c7316221b54a8c8c7718de31ac48e85db0d2615440ee872d276615ba5c2cab50d664464157882518ae14644168bdd268654b42508c790fa63154a5490171bd21f4c5c253438d2e54aa5eec825055e1284a904a7d94fa31e20f3d34303cd2e163a3953326b2154434a8bdd1709541e3e99506a22714b49d24bdd8e8e1f4c40083e7024e48ac4bb911312162f72a99c7d316de3bb41f395318d2a4d625eec5d90add2bde5ee83ad15ed315e3598ab518ad54be07e834298af132c20d8429104a315c88c82af09421af4a95950d2a5b20946f2550daa1a31e2a95c7e30dc554363e98c551e2952a63e98f0b1e063154a864a8b824e04945454ab58d662ad4a544dfb8b9e17946fd552580660d7ca73c5610f952ad628c84af0a6e032c0698827105e1ebc19b882b0576446415784a1045a549400d8c792a56539c03b86b90f8a1efc00d8ab50812549c2ff907b1b1154ae19b882b2645549617584f5066e20ac15f82af011a128401984452a4954a64b68dcd1b6e370c6ef8d8908ae190c84b4ab586be0f5c59481130b822ad2a93c56102de4d82a92cc791bca539ea7395238fa60f9c740552198f229f46f254a98d665484265841b2951548635984cb004a0bd404682bb0136035aa8fc7d32a3e404c1f38b3b168e4f5c59c551f9b7637549eb8daeaa3b03a48fc54a985d6) (ReplayFast.packedGroup 6 0x404c5248dea94cf35647964a49872a3a4250ac5570c4a274c50c81b9096212d4157808d0942292405181c71052209c50a824105724f74533934d05ea035c3f4910701f203d407e9385145a15ec83d8a6914de2c761ef8d2c94df1f4c6ad901320b61d1c7144a698fa6350471a8c591c4d285616995130192110c50a4a678146286415c93dd05ea035c88380f901ea03f49c28a2d0af641ec6314a498aae18944e98b79037212c425a82af011a12845b88b7329d220944138a67005a043416985830632110441191070fda1fa45244a67904a2de4157808d0942544c12093dd220e4d343f687e9101e2926a7d87d329da29a45338a4894d31f4c699936694cf404c7484a499b061bf46ec49d3896212d404684a1039224b44e98a2493bf287c1d289de93a70abc413882525ca274c4f3c4410d7d274e5248d5300be017453489d313ce4d6491590130d1e1a543ad8b2514cd29263e687d313b524b60e582bf20ba00cc04d8443149213d2482ce3d1e4a1bcc78e46b3a2660f320eec6b322320abc25081dd014624145378d5f22b607dc0fa820f1c0608840d381990b7224b462b8c5b193a2c743e98cd0993b1f4c3d98b7922320abc2508825193a366c65b8d5519b21d1c69783df24561d746d04d2f9a924f5c6a34cd99d0a4f5c74b4cb7a9d60f7c6974c9d8fa635347468eb11a660f7c6aa8cd898b712846568ca1193e327441293d71955315e2508e951d163a0c9eb94f71d5924b60518d5f22b607dc0fa8e030442316c4968de518ae1fdc4184c578146357c8ad81f7023e1ecc88c82af0942315c3e88d350aa237a43a38cb71a7f20043e8896526b2241c34795349a6b3be477b93430e8e34d269dc3df1a75315e6f48c570e8e2524a618d3e9c07054417a801d061a0b4a6afc02d005e0b4c06a84ca9a6b3bb46a8869507be4d6265ecd6d1e323c8476a834b2059291e48c933e925b1ecc5bc9119055e1284414892d1c062c743e88d31148e0f7c69a87031a75291e3e890130aa220040518a471ba6176c3a38d5f197934c65c583df1a61380e4128b1d2641357e1078e9c925b1ecc41488250fa22de488c82af094224b46e08d331aaa357c66c8d6787be34f266cc747100248ac4b8875d122e23046b38f01215249e466c8ecc9abf20946f34d339bce34f43a383df24564d64809875d0d1e2c94789492d8f6620a441282af09423bc46b58f051e5234cc4968e371c0614b4a2d8cbc9a670f7c48b88c1215249e47698cd987d64c2262dcc5b19b21fdc4188d3319b21ecc5bc91191aaa34e663a86f718e134ce6278cd90fee0abc2508c731a7231aa66ccb1d189e31e415784a1104a336c66c8cb899a334bc1ef94f894df1acc4828827140a40a458e8a6e997f0ebc5df4a6f855e12845374a479b8a291c6994a6f94de32de1ef8d3e948f0f7c80949d5905631da4c4c82b1bc524160ee86b31312291c6d48a4713aa24146688a63196b0e946764a4793aa32dc48282bf057600941578cbf1abe32d45238ea387622b026afc4a11abe370a65fc9d5196e241415d82af094233445318829196a36fc65f89cb1d2136fe1d28cf093ab27546d489d5104a369a4eacdbf196a275474fc8291bd536fe65b82bb055e12846df8dc3197e315e6f4874718ad36fe15d82af094220946e08cbf1bce1d1c3968dbb8d26375265ec55101464e140fa811f037215bc898930a996f241465e82bf05760094a788cb507622aec523c08d04424e14523813702561a14019841b1459291e0468a470d1932d615f80a3196d275615f80a3004a20b44ea4025804a32d265eccbd1bc936ae2af80329ad315d42b6836d0ad132f64128de293131acc0ee8905057e0aec1578cbd104e28144c48da90942357e65f8a6f1012315e39686931bad2ace4158dea93971d249864989857e32f44c48d9b223220bc15784a1139620246dc8dbb0bb61a4c396894706d615342a783a5076236ac67893631565272e3e982af0942404c6dd498990563702482c2bf05760abc4c488091abe32f448289cb18ad291e286853b01ad272e65e9335223212849a18cad19ba32ec65f872d0d2a335a482c2bf1abe262440482bb01460abc4128a47105224144e589d593aa317a6b2c4290d792416250890518d6446465f872d0d1e1a54a8c4d5f9312202415d82af0942357c66e8cad197632fc3968693199d32fe2a880a3011a12844a3894b120e247c98581b903ee047c2b9842d145a14342658025197d357e4c48809055e12844128c7318d620a46338d39814633642a88c6f0d261cb44a3894b120e24cc9948c6c99b315440518ccd0d261cb44a3894b120e247c98581b903ee047c2b984331919334615d80a3011a1464a5284cb0fd200942138429083628b465f83d30f9532fe0fa80fb01ad2dfe13386e6941b087c0a84989857e0aec88c84a1141a2dfc65e933519ba26244168c56931342046568989268620c265ec0a3105e32de62f843d13aa32d606984ca98bf28b42868c5d8d6e2e1621484ca96ff283415f9119055e128441286d5148e2414413952094c70ffc69c49d5811a10f422284cb0066032c0e281f703ea04ac1174905904e20a40519119011a32dc6538cdb197e33642a885db120a28b428684cb085253f437b8cd0920b2754216843d088a15b46448033120a14b40e2892f28b607d2523c8271052))) (q (ReplayFast.packedGroup 6 0x209c3d98b7922321b9c6c18f2d0e121bf478747bd8fde1bb215cc9d30ffa357c5bc8c4f004a0abc04684a114d21ef453e87c10f9242b415c8829105a101c1cb8179149129f63de8a7d14d2274c3fe8b79189e0abc250857d0afe2df420d9117099620a441680d5080e0e545b78c57aa3631e25b7c9c519ba2dbc4d7c7d31de626bc6b581bb17111ef653e8a6913a61ff43d98b7922320abc25087bd18ae15343e087c50dda54345ebc9c519ba1f4c779880317ad315e3de8a7d14d2274c3fe8d5f189e0234250857d0836544c41882af27ba1f8ca8689c519ba1f4c77988031b62154c5ebccbd1e551ef653e8a6913a61ff43d98b79189e446415784a1104a2f5c2a687c10f8a208c37683eb0f7a2004a7d87d329da28cc6ad8a6127bd1ef64e28c730fa61ef25ebc8251abe1ecc5bc9119055e0234250857d0afe106c265951301aa4f743f69291080a53ec3e994ed15f232dc6994a7d94d2274c3fe87b316f244644138a7d0f821f14376882f105654a25b7d2911ab129f64e987fd189e4464250857d09ca106c27484cb01960abc17a833700ee41ec5378d83146635fa534c9d30ffa357c6279119094215549a985b70b7241642be814b0fca066c27282af20f629bc5958d8314664c623fec9d3189e009415f89a301462d145348a2d0a1a132c21486bd13a6268c0128c4f057e028c5a28a69145a14342658429011a42b42c1813b209e29f45b786050ffa15243e580fb07a607d25b7c82b0c0929f64e989a3004a313c15f80a3168a29a4516850d09960234856904f0be229f42a480fb03ea0f4ca0387eb10612d1604690ad0afa15fc20d8b39826600ca53ec0a3057e02340128c4f215a0aec88c8b4514d228b4286853d01ad29a6046841b0af600cc0e281f69347279c4d14a678f9a4d6434786b6942b1efc35e49a3855e12844d18a15134629a415f808d13a6009462790ad055e12845338a7d106253ec5b28b6f29fe0f9c59f8b391676272c54f90a896df1f4c5198a6124561d6c5318e9096cb36ec62d4af787ce2e0c4e5894b123e2dbc3818b7521522d9253ec9a3055e12844128a7c9347315c5029321193a281453489a3057e02344e98025189e42b415d9119094220942fd87fd266a2c745b9835f07ae1f2c89484090dce33741338dc715ee1f4c77988031bc21d3c4bb891f0e0e42a45eb4c9d940a268c15f808d13a6009462790ad0afa106c019932106be0f5c15d8825081229fe3f387fe94d3268c15f808d13a6009462790ad0576446415784a1168a17cc2f885ef16e6299c1af952714d21fac3e5868f2642316c64e8cb707ce0ec453f4cb794663a4264ecc5b191331d43878c6298b731dc3e98de70e8e52a49ac4c53954a0eac6294c4f803e110c0508b8b8996143427a4b73811a00cc0a594de968b02342be85b90886106ca5c803294cf274c15d82bf1346209c5a282af105628145338a69004a2dcc1af83d708121814097923096e70afc15d808d0066181420d84af0b06069c0d48b7294cf009488c808d094215f42bf842d09ca106c2658033019614640978a6700ea2e2c4e58947126e4edc3d7907b066e318c1238baa971731bc77f951f13fb27f459f4b7381ae464404d853d01fd29a601291190be6299c5344b45803e110c05084cb0a6e13d2534c14b14d1299e88c8a6694d302342c1841b0066299e1af952708120f5a4d1c2bf13a600940468a45215a274c52282bf004a023453382af09422dcc4d18a15905229f24d1c9d316e60afc53483d107a606e415d9119055e128450a8831189e268ca7d83e716662d143878b469347268c3e98b8a989f1464407940509952e2e519880114c6208c3f48277171629843d849a39002313c62c87b1134528564128db314292dce58e8a1514d2274c5b98c57905237925bec57d09ca1a325b9ca4507a20f4c15f82bb004a02344188b73021a00cc21487cb0fda40446394b73948a009404685830836132c01985190226298c41187e904ee31cc57ccd591bc529a64e98a45004a0abc5348af8963b2df46394b01845a073c065802f09952be64138a05094229f2534c2bf011a299e2208583021a35940194a458036073a50ac3d107a6274c15784a1104a20ac4168a150996032c11681cf003604340898c5b0afe17ec2f887fd00ea0e643e5868f0882315c3e98a452026541ca888d5d26b2190c3a38af91f323482522ce391e32371c3828eef16023b447f98d22942b007c20d8c5a93a70abc04684a10aae12d425886250372274c50c8a1514ce028c0e38b192a26090415c93dd148a0bd406b910701f203d407e9385145a15eca4b88310fc641ec537934d14d129be58e8c6294d32cac5378a68965732245198c849633110c9964a678aae18944e984b5011a2dcc53384410b060434a8982410d79299e64e85570c4a274ca768b190fa612c450a8a6725ce02345b894e916f206e415784a11d0235649b34b19993a155c31289d316e6299c50a8c5b088253b42ab862503720abc2508b2b1631327650a8c7898b715f42c185fb021a052a62cc7cd0f9e333262bccc90f9e333a533c5570c4a274c973808d09622dc4a748a1516f206e41578a67021a160c220882b18f253b43e9839519c9299e2ab862513a64b9c04684b116e253a45b98a1516f212d415784a12a2609049a6882b149331e453394ed0fa6) (q (ReplayFast.packedGroup 6 0x328c415894b19552ca63f894bc94a329443ab87551849294661d87591cd529163a6874b1845269e52881e110562df43dc94d92996448c1578a5f0942269c6f287d1148a2ca41f28c0b18222eb45854b29a0264d649158b3f0d1e1a543ad81c91652373a4d3cb1103924ee40fb81f5134e08840a84bad886a272c0e481f7128e189408f89070a9a15ca594c6ed0f821892528c1e110562df43dc82af094229446ca8de318ee375460b874b0d2610d44e5824926ea1182528c1e116fa1ee415784a10fa22eb46f2812707ce1f442508801202629146088d9101222ca45b28a50975b2fb46398c6f07d2404a528c7d109424dfc4178a5096fb00b401794d6949b02444bb88f709c11ee6a6c8b1b098a43f4120844b0d79078641381e10f7253340e4882f149a2cde59b8d9c949b18d431e8b7c8f73293425881e10f722eb45dc8b378c722cda5ebc05b0b812ee65d6882f1d352eb60f0863d0c6a293425887b916f92d3e5a78bad169a18dc5ac4bad8c7218fc7214b4f8c7618d431e8b4e949b29340f0893d16692dbe5b0863f1c992cd66c5863f166d24f631d863d16690786415882703c124ee6d38cb518cd07860f08da8916722cc1b748b7927624f445b890b16de0dba0f0c82703c12df64178b3c83c320bc0f04a458e961d246c841e1948a07846368dcb16e62c061d78bb2948b07845228b73264631ca522c1e1148a29345b98b01168e51cc5884b01900207845b987d1148a297c5808d9518ee2ef43a5812707ce25dc48593831b6a15745be85c320b20e8467e4b7d8aea2dee2178d86960320045b987d10bb631e409383e716021d2c4bb83af07620e944858ba3151a4e0c2b78bb10a9a4d8a5b9c33705dd2dbe3dd857296cb06e44d24b418e961d247374b2b874a33fa0f0c82703c12c761d28cea949731341d48b9883c329140f0882b163a0abc52690351b46292c2508b410fa612847278b2b1b412d0636a8c911656329258ecb1d1bc6291458e8c7316820cdc9914b41949a0ebc5dc8b2d855a4bbc17a4b1d83c2291463c82af149a128481a8d970e962c745a38b410dfa2cca58ec7d107ce049c9ac87b71a7d2c061d78bac94cb15940e5862492971c2463e4247811e0bd20f0c827055e291452684a103c21f4c59681e1055e291452684a114ca202458e83e7167e2cd44e58435128e252c49b88f71eda1384123808f05ea0cdc5844a65855e12845808a650aba07841578a4514be29342508b650b8616dc3f287ef105e2dbc5b98f170bb63bea5b9c7d31656373a5b7ce6f0bb63972594c80116512d966c88dd10fa620043a5935912ee1edc485856f024e405a532c1e10fa60abc5228a4d09422994596ca4b29dd29960f08a45149a31545324b2b8e9654c2594c74b17b9299615784a114ca2c065198de495f34dc42ba4a6583c2291452684a1105e37443e982af1002405c0938daf1b8a36449c1874b26e10786415882f0942291452682af18ee2cb43e88c6518de31b45888c73288610d44e585db2026251c4a5890711ee15d40f084e094c30d5c9ce49a798ca31bc6348c73086a272c2a7878f134d297e21085150989294e3e483d694a3176c2e48ec120263afa526c1c90c4a53342b28427057e131441780cb21fa02740fb949903e929160ee94cf002d280659f84331665005e00b81dd05e613a435f4983839e4a7a00bc82f002d15ae4bb891f09cf370c8548db6802f077400b83d907b60d5c413840906620bba00bc017037229140e78b011652209c6d48dcd0942077401784cb0a6e31e46f28c5510021f44179808f1bae1d244bb8f3f123e4c2c59d401783ba023425884e7105e274c5048a0114ca023425894cd13a6005c594882f21ce0344413882b14a22be44c183d50bfe181c2048a532601139e0ee84b109ce280404689d289cf0774a668827105e18840dc882b149a005c02d805f01a2439c59482f3011e13a42738a5f0ad62be41ea840926c229445304af9a99a005c594805f00b6188441587c30b822984532c4e70f5a0bc2530d0e700b601645328982949b02340ee84b113a7464417749c590021a4c3a493f2935f46449cc80d68f671394286857d0ab2155c26542b983ba274c62787fd1abe2dbc9a681dd13a61ff448e8d5f22b6313c15c80a303ee07d409d822f10521ecc2bd91b514591ece6af915b014607dc0fa813b123a08bc41787b316f2009488c82af09422d1401884cb0a1a4414373907b14de2cac3e98f151b051ef68ba85b8857307744e987fd05722df452487bd0bde17e46af817316f20abc25088292666315c4e28cdd1ab226ba3deca490572274c3fe8c4f1abe2dbc3d98b7922320abc25087bd149a2c9457c880116ca53ec3e694ed1a62356c5198a6126b21ec434a8b7a95f327146398b7307d6208c3f6817915f12dce3e991508f7b357c5b787b316f2009488c82af094215542f987bd16e608fc57b950d1bc92bde3f587ca949b2f5c3738c790fa6293457b8f14949b1f4c52683e707be2cc25ebc9c519ba1f4c7838ef31e322f5c8548ed497af247ca8a4b7d83ba0ae44e987fd189e357c5b787b316f2446415784a1104a20ac5eb950d16f92f5e3f186ec96fb209477985f117ae154c76a491d8192032c48e4a498ffa209c15784a118ae29225b7c08d048210a4a894a7d83460a8a534c7150dfa2f6a524c9d30ffa) (ReplayFast.packedGroup 6 0x139e31686371b190ae641382b9002e24b42638b4909ce15ac05187fd05e515ae41784e70e9220042508dcd0f9a0ec460c8ac107ca44ec2b544e7905e2d7215cc82f104e005c263892d16ba0ae427387fd16fa411c19b8c9c89cf12842734b3d8276514a273c7cd100230646e683e50e9a25c41d88917158244ec27342b996ba005c59f8b6505722dcca394b3b967618b459e4b7d8882317a5aecdcd0c5a370a533c35727cd268e13586ec930700b41ae947f07aa1fc420444c7898e209c5ee44c7925a268c26384c9104e075406a802f13060abc5be841b0942548c1578b7d07ce12845ae8a6696fb18cc31f8639105e395a4d1c1d5002e30ec4178cbd1346279c66883b11d222adc5be855b025e160a66bc4990926121c8434cd189d20bca664c7c707a932f631986391b7130ee413801703aa375c5b2c44118762c6c27a84cb01aa032c62780a50036260a4cfc965126f22c449b836f133e1182504c557141124b64968b6493a7274c6e54c9b8d3a1ae2496cc9b125932de81a8b7e993740d44138b7f9bbe1bf46c4492d925a2d964138dea925b005ca5f892d104e2d22496c82f125a18e44138dcc94930ec455b4a1f8fde1f2a496c92d002e40a450f8a25297e2d343e685571002259449b8827149215f421693b70e1209246044a498f9a20044b289370de2306412493b70e161c242168bab1b02160c1d2949519d206a413382a8944b209c6eb4a1f8e922d92504c57d26da106c9ff49af875631324cfc42d023e160a496c017297e24b44cf89af13a718e45a349af905e372a4cfc92d16fe12c400b94bf011a292450f89d2925b2dfc25884b5002e155c31294bf011a26bc5048639133e24b2504c82f141224b649689d2935f2dfc2588017297e292464d8827011a289459589af194b0d5c1fe83d4993b0ebc5da4c9b896202344df89d296ff209c5bf8dea98ab31545aa863716ed315631f86391cc92dfe814801716fe209c5954b7f894252fc4138a5f0fa6365c62a8b491bae18fc4e2875b0de21c2c6ef8b7f177d31763f8947e98b7170c2bf4c5786ae1f9c3e54c4fa6820b3200bc827002d2d66627862d0c662d62627ce890c722d5a61dc50d219a317200bc0171b512eb61ab83dc96d30cdc17a4017904e005a588c54f1d75136e26d8b10969b0f9c5a6407d8c7a01f2479c62f0c76324a3ebc5272119005e00b8de486cf1764219856c802f20ac00b407d8c5e18d45b44017905e01f45f68017206a31e46f58bad2a1e20043e88dc30aa223cc60c8ddf07ca1a543eb89772186242c1b3856e91e71d3460c401797da30ec00b8dea83bb15444c4401780fa2eb46e6801711e6313a00bc1dd002d23ce2a885db100212846cb874b18ae3624217852706d70dac47984dc98af26242178d88989f01f46e14c3b99c640d466b86fd191d07760ee8c0b81460bca5ffc3a517fd2ff61d28bfc9653099c5944bf586ce430a5f6cdd71bd62f763848d88977318bc31d86351cad2eb631786351dc12df61ab81cf07b52d963a68c1096bb1d2c6cb4b5b82462a924c1c1cf13060f62599c0f528812c364a088e280fb209c03e4837874a2fda3ddc3490fba20da25dc6bf0d72111499b407d80fa36a20f0c5e518f901f60f084bb0f7628cc03e8b489467299425881c9299e18943e287c907ae1af418b844516b60b3203ec82f00f928061ab89a78fe20e6a03ecab303c21eec31e8c7907ce049c3fb87d11bca30646e688010e9a25dc1d2890b19fe4e0c1ab8db7134e157482c87f300fa4dda310c6210f95269e30385ff0aba4c043f9807c8f7720bc3dd49898fa240023ddcb330f7607844c48b0d0fa212844d394cf10560abc6e58c1718ee18d41f29012934f2c343a488010fa2269c51983e504922cf431a8967127228049db4b338f7612ec53284b103c22ccc0e494cf0c4a1f241eb8317059a00745adc023141a4e82599cb331bad2d361f28b0a966b18d459e4b338e122cca51cc0ef0f5d283604c81f5141a07da3ddc7bb1bc926962ae894b8fe605b42dd47bb83c212ec63c87bb134a2c3440083e70fa218f43a48965126e22c4093882b129609249db836f08660d2468249a587ce18f43e884b1011a12845869013055e20041f387d10c7a1d244b2893706ae20aca66894b07aa06e412483fd134a4edc047842d086613d429e8a3901ad2c364158dd48f77078463c8801024e0f9c31e87d11bae1d244b288b1120e1c243dd8c08927b0cec19980d69017448ca5e44bb904e202c25d893d299e2cd249ed4cf1279202e4058da8948b0e9468a480b8976533c4058b48946720ac58749a790562c82405c80b1bc9251e2139404901712ec0f0880b100230643a689471b2d25361d28bfa929720ac60b4947a99a02445b247bb84920dbc3dd87fb0add228e3a48a44901707843dc88010fa22fd41f4897711ee128464d809109c210bc64747b98e9a1d2c5f744db87d22fb225dc1e109420abc5be87b9134e20ac5198bad129612ec26d8b5c89772df4a6c94cb2246023425d44db900e202c5868b4d16b609244e58947129a24dc45193b709b60b9a5d6c63f1c8a39343848dec946707844d394cb29b22df4891808d127a12eea6e81c9277207d406a84bb21fa18940fb912b047e1f04a019504934f07845be87b9134e252c6d182af0942367c51983e51819252e0f08b7d0f72))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c38a8c8a9927320c3878cc0967b18142be492d967a18146ae456b8eb23252273c91918e6319485c8c6a898f18dc3168c92874724b426383a30aae52fc0e48659185618a21d1c92d104a131c223843f125a139c1d185550fd629dc2b58e271bb115ae97289de874715ac27384c7088224b44138ae7074525b61eb83d9011634321d1c96d074515ae2638441085a24b4413856a9a47022404583d889cf24b441384c70882309421687d32276362c4b6856b09ce33446e08de31bce36f46ca44e7904e3524273456b984a1f4c691856b1b16371c6dc8d8f1b92303c6be8977094a14a447b93ee9c8b17a42e785e5158d38d62aa8af69c4f031411793ec9bb334340198b7d838a2d72573cd53038a2df22ebcae70bae17ac7054ae79592174c5734b7d82e62df252eca5d1dbd36f6252904a9b7730cc8ea8c2e9a1b0d741af803298830c1c95e44c7925a131c2ab81c90b0604ec4128d531485202e89583d90192532c11781f489cf0e9427344c7898e24b44058825103231042c18cf98276290a4dcc69b1672021c5c544c7925a209449689b90b0604ec4058a428747131c1d184e69487131c1d18cfc937324b4412892d1486368c2aa854d101626e43e98cf919a20e8c6864cf9925a202c52184c699e307cc0fb80ed045d139e2738cf119d633bc67d8cf91a4314ac6904a438ab2368c264892d104e30942aa87c90a9a202c4dc87d3140a15046de81b91486334468a8d2512e2245c6dd4a43874a29c46748cf119d633bc67d852d094a290a6dec13b03ee2d7489f801d015136ee6f18dc1217247547294d25900620047784d0d9a36345c6868d250c8643226c5c803100236f26a0c52d1a43129470143a387462afa5c5cb8b09e5202e1ab83ff0fda0f5469082cd10164f72690c3ff06ae0f545be80d50632298c620865d0b4615f2624c30d059926e649689b9104a372a620c555188130d60e484b5102220649ed9503225526e64968c35189215f42c181330276476c4dc8b7d86ae0ffc3f68b7d073d3126496880b1b1531063e483d5189e035432e480b8f921f041ff880a986b24b461a8583027626e41ab8a6307fe1fb41ea91270f9530d64968d8b0f92298c1ff83d506321f2462783d4925b24b42ab94bf039218a428b8663185615f42d0c5a114ee4dcc5ae4c318c6e3df2615c4411553106c26249b9874a2aa2496c9b913ce29044968a790fa630ac6dd86bf18963be4796842d07ca200c8f18dd8985726e453c865f22762bd41d88f0c94f3197c6c88447087e197c2aa90f50be215fc0998a7721fa198253bc35d0d3a1f2a52ec7d31a2a3c247328c391c4212941f2852923c64fba521c643213926e64dc89e7148329043a5874d1855290662287591ced26ee620874d0e8e31224dccdcd0fa636ec35f842d088210fc223892d137229747798c351cb63be452d8e191a4220041f2882b0a4e3af42a090f30b9a023c9d2820f03f204cc09d85790af600cc57781730d3a40dc62b815d1a3926e63e98a4314ee29041f289b9189626ec60f8d210b9a30c2520c803088210b44b388f51bb220ac52086430aa617348648df894ef29e453b8f2d1c7234842e68ed4948711043e98a4307ca26e46228c4b185626ec60f84a51a42149c7224a4390061104216896712ee23d44998d411c4e37644158a419c6a11045218a411a4239526ecce7d189638fc252852727dd35062208a7914ee3cb473b882b1a4235046ec4e459c0630c2713c80312e2245c85484a51b2d376676a86430ce936ee6dd8dd9085a11044968e269c6b129482584dd0a4e38f2713cdd11b2e370c40087d312ce23d425284dd0a4e3622701c643148e42a26eccfa516fd37461f28c189b7738e437e90351e413096612874b0e9a1d1c6134d418a5635026d8cdb10e961d346144db198861d6473a4da38f8a4d326d0c7f123952ce63e2869d0d362ce42c14d21888e10fc2aa8d210be24d4c0998da10fca00cc1ae87ca9b431a7434b94209b3f1f9c2fd87fe9b37144c2a447b183720abc3d84d918aaa17c42be4d8d9b96362e1d28cf29acb1ba43728d5f8a3a11ba6aed37d0af92d962208b650d792aa61d88aa896cb1f145b24d5b8bf643b26acc357101528162fd8a0493df200c77942e78fa625944b388b111420dbc173808f13dd35562fb90ec9aa70d5c1ff83d69a970d5c1ff83d483bb200c0ee4d4986ae351e1ff87ed1015137e295809109bd35062938e34988335047954c25984a39cc3ac8c409a831d4c6224d3f88361322612c7510ea63092690c5551a4134d62cb8d339222246a5b2c4410b0600943e3869d08522d74265810d0a1a2d940e74d3182e21702502c13b0b090ae615c8a049a5f0ccc15142b990560ae2691c3e5181d267e1f28249133d34862f88d4a9a2b3454318862d1cc9345676f86371cb133961f28b0e8573209c15c4cd982761812405c80b07a933461f28c16993b1fc435187ca98bf10248954c3b809203bc05242b9857237aa5b6cb6d1dbe18cc5bb4b6d8c5a18e45b642b9904e0ae25bed12307a9268e3e287c113452d960468b190066106c27a81ed0b052d761ed83d7062e0b3215cc2b918f124b65ae862d0c6e396a15cc8270571131e1d283b1154d0ae649682b90992106c21384c7002e2d242c1813b1d452d7673386311dc11ff629386748ad7139c6c786311b71) (q (ReplayFast.packedGroup 6 0x2e7e2a8895695bb298c18c8adc930f39944c38edf21723c1259cc17d0f6234546d887d306ae33445cf8b3916ba007401882c50896313a5ebc1f303ee03b40544b399a4a25dc48f8b38973f36c43e98d2512ee247c1ab83db167306e477c930b1cfa129479647b19a4a34546d88e8d1d5a30b472683e5094a3ad46a987b11a952c4e2a890b895bb313c1668ad7803a00c42254a4186ae351c5204ad19006200476e4a97808e0a9a533ca670c6e18b47204a679c8618c47444a41802e1afc2168a971ba22ee45208a671b86176c0ee4ab59bda18dc6fe49ef900227ba533cbb91c463b8453385df03b92a96552874b0e9a3082552ce610eb230da54bc17d1b51299e733842f1c45291634e869b1bb1063e32b93b8802f005c4c640d3887a1af200bc0d3104e13ac00b81c9139a1afc21e818f0d7128ce65a8da693c7334463b45e18bc207a24ecc5db0bbe178c564418f8fd61f143e3869d0d2e063c4ec881907a9204e4098c7693bf51942b686351a31276e9a086791bb1274604f9508939b007c04f8445171517862ee85e11c41271e74d85e51c1126665228eb493070e942ed898281a7034c4c6c6b913171f1c34e8b5c930b26146ce40d38d7e10f40e481c51316022433080d30975262e00b86bf087a11149aa903515ba063a4c3cedf0aa23a620f0c1e1191a330c2ec8caa83c3261c58981e0930f320c2ef8ca0930b17946bb49839a22177c680490da92a361a409c7f519fa0e845de47f5875e0e945d141ef875e2a320f4caf3159e1764571418f838a022453b942117ae376200bc17d002e07240c781e910320f5c1ec87c90f8e0d7c0458629150a30d20f4c17d002e063c0e48663096207a422286290aca034c067843d00661f2455a83da83d3144425884ec831f28cca6840258a2e198a00bc6bf002e209c27581e902fa17fc222843d13be063c010805900b6031c069802502a206d42a481ef09e113ae043808d018a033c4f141e9a7d6005c413817d0d7e17fc222843d13be063c02c805b00be031c069898d036615244c5418f9a1a37641ea881313b5005e0be86bf0bfe005c0f4817d031e1afc4df899913a107a6222843d06ae26e44ef83db038a07a40a8898700b2016c0da4017831e05f42ff801709d6016402d80c7130a06cc11744eb82fa1afc222843d0fe9005e35f843d088a4fac4ef865f02fa20c400b818f074617fc1ab83db09d627344e3898689d705f421e844527d6277c1ab83db038a159c1ea83fd130a07e44c38dd9130613ac925817308e641ec7b38a968747243456b8dfb0745277e55a89d8931741ec4c549db805a159c53b49d79a1a0f524e4c02304860b1406b490d93ae272448649d9973e37624ebce7f1d32174c6fe49c98b92177c705418f831e272452149d19c4e1afc222843d1bb200b425d49cf88de1b9a4e4c18f02fa1afc4ef8999888a10f43fa89c9133237624e4c089019a10244b64999825610f401484ba8feb4fac6868dd9005a1a742b387cb206a1fd20c7c17d0d7e11144e4818f004205444c68998831f27241ab89b90cbe05f441880170d7e111421e8dd9005a0544418835719e227340fc924b005a05cc21e84450ace3174239818e939b07ac117853d09e1063e2ff81f909d641ec6be818f1ece2b424e4c35702fa1afc2ff89870046016402d8b5d138e07a40da49c780b601640d94987930e0d5c4dc843d025612ea4dcc08900522d724c3c445087a4fac64d8dd8925b03ec8a9490d9c42171c76242e3818e0b8a33cc69b0d790e8e74385cd1c0d063e56b818e85c7034c012854909d905f649682e3088227444158541087e30ac2648447074605f42aa913b0be251243f28a771bb2273c4ec89d71392261c4e389cd18f6179c252909a82fb274441282e30882274441585411856111c21f83a30cbe33146708b6518f6243433c89b9213e15dc2bd93eb20323764016869d18ae05d481c817d154919e6263813b0bf631fc2bf81b90a9a139c4978679041e07e49f180eb036d274649682e3088e10fc1d18c53104e299c2aa87eb227629dc7138dd925ca2ce44ed49cf93a2273c6ec4a6785c611046158c53104e0e8c6408bef14cd32066498cc29857155ca5f81c90c52145c6154c7b8a5614b463d4c7f827644fc9f181f698a70e8c63c4bef97de17942e68cb097df32342e78c7e85c70b8c4128bee953712942938a9a97df24b45f74b3996721c3ca4a4c518d2a1d743954a67898e299c66d8cb9191a337c64c8d411961299e63a8c730e1e299a5f7c3a318ee0b8c41383a319112a6e316867526ae185a2d0c57d19b2160a171c2e30aae52fc0e4857d0c52145c2d0866294f31ba437182650f250b8e171892d86a24c92171c92d140a36441d18cc505c626e64dc8a970ba231fa4dcc5e70b9a2a6a171c92d0746364441589b9198a2d942639081184a281453c854126fa160c0a28ce119ba299c296908d0cea3d6c23e8497125e424c7d4894f0b7e492c03a80f5213a3fe484184d505c62fba5b2ccbb0c8632ca533c4c718f631fc6908c80937320ac5b29453224213cc0a280990a92034c4dc86b6925b0e8c49685552276160c0a38ce314ce314a59ccc511541299e2aa83570fe6299c53b8b3901122d7259cc5550b060514099869d0d362ce487e8661289931461d58c50973f03441664b9b973e1c3c3888b9a973f) (ReplayFast.packedGroup 6 0xb9e29282e7074a1c246748d491b1126be4d78a948a4b0b9c292891b98f2209c64442e785ce2c7448d87f31ab20ffc6f5491b93720b9c89d8b1d0a4a19565218c7685cf2c7432a82e70a4a246c0dc8b1d18ee334431688030f1e1f3c4b8891723aa352476d491b9aa637aa173c65513722c7429289df123606e4173491b99a218b440186090f1e1f3c48d8a67049230bc2a98a0c92371e3c3db869312363b4a533c62d100633443c787cf12ca33f45ff8db485cf149432a83db055e277c3168803163a33443c78c1705ce0d2467e49df963a31da32ac9b913be195489d8a668cab2c7432a81c91a923be24efc52515ce26e458e8a432276277c6e04ae793722c746718ae7197119564dc8b1d1aa6195477c4ae78392526c32a4a6793722c7453385550fe62a946ac81c907fe3be2533c9b9163a2b9c77c89df839219561eb8557297e2a7c40f8aa48a4b4c9429246158aa61852292c24117ba26e20cccb2b18f103460e482410f921f0c1ab835f153e4ce431485250caa317c06880c913be299c2628a5f003e2f5c05481f5034e06624e4c7f322a926e61208b1d1bd51e3e3ab8749188509063c78017048226e463783a51a9233d24dcc0171a920d4467a83ab27022ada3c7c241002e1cc658e8dd48483308412087310fd626e46ac88270f1d26e687f870313711cc661083ff139243fc00b89b90f321cc2615cdbf18d5308658e8b2f16fb209c6f34b2f8e0a361a52dc0e90f3e0bfc8d8491b9a4a1f3c48d869318863bc41f28b2e923728341f28dbb1236300a506c96512ee2ff448f91d51a35246e5fe891a8483090458e8dcb0e06209c6e449b9904e31d2120c24121fe209c4dc49c9874a1c2467449b99a923d043c7c7032a7109064dc863521fe1f3c58e8db51bc6305c63b878f0a9e20043a4869307ca26244bb8965086a247c5fe8d9519fa0d5c6a98241037247546e049b9963a3082120c1c914b626e45be83db16ba448c00e8241141a2722610cda70e06209c6d246158fbe0574321861494a310d42198df48c2b294430a4a9ba62a137252ec1c90aae29743148b1915352df60168b7c980318043ff4a67839212d45338d0c93bf08bc4ef4bff86921f3c5fe854d126d2ff61a487df12a92fee2f8935297f30d7c5ae4bf18866393a5dcc52b27492c7658e882b104a2ee46f44bef8bee1ffa5dcc82516f71c146c44b399ba231e2597d0c523a92c7641280171bad0b9e12482e6962704ec56ec5fb0afd2b464128dd68e571a4c3954199833216f2552d3d916b92a7e0e49339004b00943144a9b896a3432533c137013e07da52eca5b13722d741ed83d7003a008c016831727ba035c2ab8a0c94b71964258862694a334cc2cc4a478a32251c26546b5953e1ad2522c05f24b1290625284dc9147228c5284a11a59a11da4efc1f303ea01240a849db8196198a4e6c5e71c0d05f62ec85db1839005e0be90ff002d26661d48aa6931b157c57b498b894245724c3c62d148e184a484c55f0f9505f687f817d18f123ce48b86148f63050c1ba417d86c605f2263d14328c9005e412801682fb005c412817c86d7012c0fb417d898e374481a817c85c7250438d417d8f6237944f787d302fa0b8c612836b12e2251447989991b8630942a88ddf0fa625c44a28987069224224c3c971128a3f74484cd291316343a479c17d11e606e41b5898685c71ec46f28909139a05f44c689bb011227bc171842d1b861f4c3168da90aa207742ec8d07142238ca4e6c7b11212005c4dd835713720b8c21689cd13de05f44ed8e8f14b618d452289de93b718b46d48a4103b90b8e4e682e313b529063f38b2e93bf1f9c35b8c57085a153459789889333393c7478ea91d66262e2529048930f20046128977123e36a46cb8b131b8525361ed937b07ad242600b88251b9923ce4c5835716ba2b5c35d47b98c76398a3d8c82b002d15ae4008f2c89cf145c2624017802e131e0e4898c86d72ee4533401786d6005c0be8c6d03c2139c63584c70ad6319463185511212129463944e786d605f4633436b89ce005c0be836b0f722ee43d888f310120f944a68c33188630a460e89838aa212942ec8909885e149c484856c929b0f945fe85db07ca20245dc894d074a15445fc8c01085e149c25289df1213137447a890891e705f41b587b90f622ee44798dc11b6236544c185d91b0d260e5bd81dc91e72ee46df8b1d130e176c0ee83a5085e33a23d8c8f315a22a943d88e651c423c14217882714b91ec65688aa50f611ee60be8a3286d705f44cc8bb90f72260c1f28c4b07ca2ff42ed83e5101215445208c1f188a10bc29384a506d529061f2894c930727bc3e989831b6225dc4858a411c2e39642ec842f0a4e15d49d290f3023e083c04781f8948339f471f85d9085e07724c1c983130f0e944c387590e9630024c3cd0b0e9a2fea4c1c3a51a3a176c1d281dd1a1e10bc68347b982fa266455287b911e70f945ff8c388f733c344f787b193062ee43e9897712160e946848d011a3210bca3244e7802e1ec40be81e10f72354c6a581b9104e2b74320898718da31ac479855109ce24bc33a8c7b18e9261e6488c7d193e329c54d8ca08f731ec463c456b8f7215ac5f847b1802e29040be87b11a4a34546d887d31672354c6a581b919a225dc48f8933130e2b743208b9f1cb2385c29385d90ce9))) (q (ReplayFast.packedGroup 6 0x1f45ac44db969a136a62cc7d318b13c3e21394269e0f20047ee460b9006182a782c58d2911094614a82509df7014c8c64ef383fe4772778c2fb22f53bbe02990769dcb0bf442a88ad28213b8e248803b00cd3b86449884500ca001412b4edf82fe50fc242910112d2004400192f0932f02044cb4edd866e0ab2768c04d08953b0e07d91c68efb17e42bf477b8ef61df2760c4b10c453afe18993c09d73032406587929d6b1cfc85f86ec9d5b021c04684f29d47022404686289a53511c6948f9e9d3b05bc2de8d330b753a6e4e68cf89d2b022404691eb1fb12bbe35c869715dd3a460b4839a929705b44a587c926bd3a3e3e087c302393a2e98d80169d131fc41338d6481d703ac0544e858d363a0e21f86b69d0343ac0fc45d38ba6369a521cd8d18d926be35f86b90d36112a32ac655148626ba0eec62f03b939fe22386be9ce71f1c3df83989cd7219c4204e618dba1f2a72ec1a90555396e97580d6956b2ad431a863b1bdd395e3f886e89a3b343468e4e5584e20e52727d3eb0276389a68ed0ad1a3a00ca722c7ad09e1390e0268150992b0d6c8ad4ba3806607144b649998abe10aa484c3571391177e3f9890887670bcc17a833105a507be0f78c9487570ecc5d183ab15190ece1d989988ba7361c2e38db485cb0ac417245c98ba617242ef8d789adb20144008d6c9c0718b47014d51900620146a84e41887e15642c14e0b8ede1cfa6fed0bf188537ee044808b07b537b62418e309bcb379474c86371c99379631a863b1cc9334e6698e9b0c76399a6bec08d1af937666ec907d1fe20b748344dd99bb20b5c16f8fee9bb33fac16d90669ba347643138dc98a22198a6e3c69b01a5310e3738c4321f1204e0e388129b7f0c341674dbd8aba4c124e7cc43139d36ee18683130e7d36e618682ca9b1f33a41d58aac9b17044c0b849b99d7626e47694d7d883600ca468c8d311a135760b080091269354e18b82d29a93109c2614d47828e160c3e48372973305cc1cd46d58fa61b5254ac31b04e107be0f78a9507662e626a0c31f0f2d34ce28d84709a5311f47d14d2182d606ba588c4e70c510b9e1738b111d1934766538133038a04740f981a119e134663f889cd0f95344666e93809a1f1064a104d0b883233722ebce450bad34261cd8d07822e1f2a680c0c9080d33e63f994e693eb27d435c41318d721f1c34d869d06ea04c40194cdd86a60d5401949cd86b2273266dc04b24112b1606480cb0f2d27361ad80328bd314442a145e3863a09c22f0c5e1158a17a46fe45e18bc6176c56441e98bc207a44e68e9899b341341ba835300652c065808c6c99a718d431b8e4e93071d2c4c141eb83d6044c0d64c45988a31e2668c7f30ac20d6c3e54ca7a15a00cc099857e938f329ca8789c69983028c2784cbf82da0e5265dc13906ed32d63e4839699672b046f583b118f132c63e9905a930b26146c38da70bb2372a4c2c9850bbe176c6be4ca79c7e3ad42ec8f0c95df2dfc6f54aeb95de190c5754ca19d2e3b0c2e38e1e91bf015c46f4c99809a112c0a8834f23e5325663b8bbd075a2afa1d3ccfd177a0e9c55f4c938a4e39ea648c29f05360a247c94c89821e04443e54c83843e035a640c7131b0d31ee1d68ac0834f07d40d381f683df0ec40f74c6b822a16f262fc3af17752c065808dca98a708dc8be4c4f8a4e313a622ccbf1bd5204e2b286248feb1fd44094b158d320b0c39f8b15039253341ec831f10424a8258acc451629313e21785d9211531161618c0a962b1a64161873f0e86146458a84c2949720743e547f58fea292a2e9cd770ba63662621c7ef0dc930de8188f71090a40ba61ac1710b7930b66bc8ce902ba2ab2595c3e51811034600b882f16560342610c6f10e06334a5eac25f28692cae38487031b092c760e4862894e303242044a5d883211ca4efc6f31e4526fe384870b0e062f1a4dcc4a51ca524de2a8854f1d71246e2a78bd491e729c46394535886a14d241bcc470492337a068c0d1106e37aa459c8f312e120de41680168a77032c3324535886637da173c5510aa63a1a120c53b0a6a035a068c829002f005c0688dd70482005c06882e706ae0d44398ce9118dd09066a4824105ce005c0688e908483034400b8c6f264a0902173c0170e62034641b80d105ce0d5c58e8d8c906f0b9c1a88c6d01a30b9c068883711660d5c53848b381a22c746f1483781a20b9c1a88c72901709241f288b3276d0346068893705ce0d5c58e880b2276290c1ab8351189a44ec1a883ab1529034640580d1126e1a4c3a4880105ce0d5c1a883470f92246c615862d106e267e3e7899e923724dc17383511235202e120893705ce0d5c1a8819881a30b9c1ab83510f922c740e480d1153e4ce43148659165604ec52182e70f922a7c173835101a21f240e493390cb218a4595813b13021f0c4df8a5d1032202a49bc9b9126e44ec1738357163a290c4ef4bff8f4646c249bcb1d182e2c744ef8cd113721a4c3a4880105ce0d1c3e487cf049224dc4b2862d1b820b9c3e489b9163a0d5ca5f81c9153e18a432c8cf91657160c0fb84e929c1277e173835113bd2b9e78487051c4122163e285591ac90b9e1738dcd110a0b9c58e8d491b19299e3f787cb12071a84a3e456f920615ba442c88505ce4c946364a0d8876160a442c2e704823732292c9011109) (q (ReplayFast.packedGroup 6 0x4e4c0038068a88724a43b5544185fe03a413c848523c63edc3cf84fb1f6a00e4034883f108e239c456832705aa0b5c7dc91230e421da2867d44102ee05c42d1801b1f8e12042448fc5219e3d7aa20c48b1ebe3dbe0d184871f8d229e13e8fb4856b08dc15a8fc1050250a215ac23706123ed413d82d704ae486c360837926ee3f0c39382b5235e229c7b78fc521a200bc921923f1f653dbe3cf8f6ea3670c2c27f846f08e2161c2d885a70d823f247e3820d204b1dac82f892512a5407e7da93d90926439a7e8c3ef0f361e747e28fbb062225aa56dc82919652766368840f0a1211922f5c4ff01c60a643cf92b300d9179604b81f88bc317847cf84852115178623c847f1f4d07a60f485e113b217ac2f28ada9f9b16942cd87ca9f1316a42d791569edf03a48d94275855a09d2607cc0f1f12061480f4c0f832e3dba16ecc0f05ba0b5c7e84c0f9f9a0b6c8124c0d9b4e2d1c0938c7682fb30340be8c0e95cb2a2c57250158b6a1f2a26bc9cd26bd135636f93be899f133c80a84d51f89133e26b84cf1f8550fe17e902ca4c3038c9309080a84f05fc0b2542183fa16340b2541f89f619cc2408532a80b007c2385403899e420439388fb11d212a20a9c04d02a542062679080a7e70c24145920ea747011c03b4f8da7ca0bca5adc30527452c8e14a829f1f192a2e5458b5b16452ece5d98a8c996f1f1c39b947697672ecc1098b0893e3198474a80d6831b04640e6418b831a062c4f84a0f891e42424ffc5fd0bee197a1f7c9ff104e283c65b83eea7df155450f4fed828e4faa507ca0f07dd286e09c93ea93ff0fbc50d870f13fd2ee631b8bb89faf14ac33d49f985620234043808b011202447f68fd7094a06ec4fc53ed88823ab2507ca0f0e1227fa35ac4a50e961ad43094e95819e3a524e2c7cf13894ebe046808b283d40f63e187c70dc529b63a7874714da4dcc53a50078122138a7fec48b275d270e4e18ffc9fbf3f7c81e81db200d3f860ed8fe0a7bf021c04582eca7b71f0ca5953d99f6a1ac47df52b1818a4ac29ebc08d01161d0a9dcd1ab01254ece15682f306814dae045808926d548864b79221281d4b663f4869f25b14e66018802f06c14e5e34b86e2a71b1104a28934c94330bcc17a8a1924214df60178563039a18a265ecb610c6a2dda59dccbd16754dee9ba82bf13ad4dd601981cb12d94dce045808d24894dc6161946b26df0bcc9b3c0ef014d4d9637690f90e794d8e15081aca6c319bc100821ca6b314649344ccb8a3a4a9a610cc21198e1bdc66553578c3e19729a1d22300d54cfe07c82f4a6770ae431153378e0a381a99acb61024a2c82996c171005a09da994c0ef03f12bae5758af4a64711b42dc515d81d245721cfc7f1073d0f361a582b107994c5634f873ea6271a7c3bf873ea61b0cd417a530b8b3e43e2982c31b28254bc6213861b09952ca61ff8b28a5d7055431442e587c20b92974d3dd05994b9615f83daa5b31dfc3715271803a49c2962c04901594a86220857c9d373a6c0194ebf8a3e3afa94fc4b929a14a463f4877f0dc949e64e68c5c9a9315746a4505781c6037c82b526b8aaa03ae3f9816d0b79010e02180eaa457155499d45ef93d217bc914c04d0af944b64c7854f225926862a989a095331f443e98a98a4130cec1388e0b8d3e382a29cc53909d947de3b792f29fab022c18c8ec29d4f077c0eb8fd48b973b3457f85cb1d4d47ce183825aa353096c8d494aa996b1f0465a51e78d9643228d3c6cb060e469a8f1c50929a9477618c82d2a013143c23a4fff8fa218f44a74bdb9f6e3ffc0ec90088df71bec8ee91e317be1bdc5ed51e38de21c0c5f151dd8dfe1c2c3888f108df71bec5e48be10e0a2f9a37dc6fb1c7647663868f1a8df71c4c37d5151807245428eac29d00d9472e01c8066a37b22044554f77830206440ca8f76a3330a0c770518d820a05828bdd3dd059545d61e892d8a2cf145ca0a5165883e11328b1d1e7064545461478064955314345544ffb803645420c5c18b041e06347fd515d85fe458c78a5153846a0b5c9cb5151805e11328a1c031005e0d848f94adf83fa2b7c0af513f81060be416b9164a2670be419551318466095a895d24300364722894c239062a09ba88bc0f5061e0d0a88ac11302e544160229114a1eb03cc11750eb8a2a108423b50e78d8e50ac44b89430e3109463658251012543269838093218b003400990b4a173373456082131691427620d84e6a137142c3b65093a4960a8a846c10b02e9421618e827498cb33ac1d28c64a107190c9b7508189f214c283ec7c70d7141de13280d6a0d33374019812d06e5419e350846b0dd141763e487c30b75416e85582a4a09f195c974504b85f652c25e7c751179d39d678b87551ce940e616382bb002d40de04480fb233140be0749228a05b01448fb499b905a266a814c4cf086d40661bf92c4a02f141ca16501389f61634a16485d81ee016442e501181160c5406b50018a02104c22e4ff9822651827f9c20b24d517a607b867d0bd13fc634c873e9fdf1dc439f4fdd81c201a27d4c69f26393e663a8904a9f2718dca624f7d86960f7c1e54f718e421e427b6c0df042e46f40334f678c7a15d27adc7c70f7e0e6a7a0c5931dbd3cfe18c93dd28653c86a548c769e2b0bfc9c64b5986fe459a5a6c0a309e51cae3a4872a80fb) (ReplayFast.packedGroup 6 0x38347e5851f0a323f247e180852002161c2c985891f5e3f1c0d0932d222a0e347d88fbd040a50fa706cfbb051e03a417f944d0f3e4f9419382d71f710b6627b80e923f63f0c28c8fcb0f3e0b642994b9d8072036a5cac1791f5d2e4e7da8915271d2cce7dc8fb51f760bb416b8b92922b0074018823d0476245411c80cb01e603dc07a8fbb05da2cca5c9c29117292cce11c8fb905ae3f1c7e28fb30ce600c42378f890d1a0a445c949159f9a11bc0658076851b0a3448a4a8f8a0e51cc7e44915922a3edc0c48b9d16660bdc05880bd01820be417e82ff02ca3ee47de8fcb220208e442291511ebe2a3c7e284812002118c7e186c10e72146413b8d4107fe2de25cec05d11c223948808849281650840b181651f623ecc00180af0412082c04480651f7a3f247af831b01e6217487885cb1f892cce48a8fb703122ccc7af80e10912454441f885902c6059400880bf08b92cce0c48b3309f61204074845d001a465c2dc8fb296673f1454785090a0e3f2c7e4831d28e52a3e2e1942d1f7e011c243900108ba3f0c2069456922b062417d837f122a08cca508fcb291a224c44b91852202239441f940b2842058c0b28fb11f66004400180af0412082c044845d00ca3ef47e494df1ebe0c7c42e8fc4922b0bfc28494970da20dfc12d8893112e4404472943102c5235e20794df09f60fbc2e580410d623eec07487a304a21b2c7db831d11ae14647e19081266240a246bc0f300b2035a2f6c0e300d10b8e17e8fbc84a3535c04940418b9616e47e3924f1f7e103c0d580f329be13ec7da93d900820a541288fb705422ccc039914b003a178c3608fa501262e7454788e307620b8a2e5c5b91f8e493c7df840f1f961e6c2f68fb48b7303cc02c85cb1f7e103c8098fbb1f6a16e47e5879b0bdb0a54a6c45b9a7b23ed47df840f08a6170c1f794df09f60c4c75f8fc90b12117446e88d7205210dc7e184cd0a324fd495386bb0b7238322e5c3ef01e601640238915001a004c2098fc30b9617b428c93f10d963edca74c31d01ad4fc607994df00b213ec23185870b1a16247d78fc9033e472488a93f11d7e43c413c8fb1063a3eec7de82051f6e03a4a1b45cb808e170ca6f84fb08a63f2ca2d86c51f761feca7484630b0e16347d7819f02ee47240b98a7f0542045c2bf86e70b9553a63cd86c529d12456a6f89151f961b149c9879b29d3238c4a092db29c30a547da491581e6537c27d85ed0126117436585870b1a16247db8faf1f920c740cf851f27e117b61f780f300b2238c8b785ed122a53847dd491581e6016418980d68bdb46ac47e88e322de2384492891501e6537c27d851f1f92162433594e71f761fec2f6817b00e63ed413c82a11f6e1b2c1198257017a417aa73c0e90f4614ca809d45b1f961e8ca6f80e92026147c28c8fc91f86162484090df2001404ea2d8fcb07de03cc02c901311c645bca70c0d705ee0c6418e8fb91f6e08dc365828504ad404e20780f329be13ec809942d01263ebc2c386cb033e4fc418e8fb6a9bf121424084791ebe53767e3924f1f7d1cb616b827b064d0b66242850912ba47ec23182d91f86191c3968fc8a9b31b147df93d908fa4e4ca6bcb0d0e31535614f806aa9a71b14209872712f2484c47585930b1246ac7d78fc7272611f42458fbf1ebe068c30854cd8906532a978c2c30572145c97854cba1f23f02a62c181230d52e620893a31f7d52ce02a8857216a219400984aca88b020ca2254b1a70e3ec2a4cc083010a3ee47e1850d2741525e13d8fb4a92b03a41848283090a478a554c4e515514b26072820125911cce13d82d70e65522602c80f728fb0fbc87854738a0213ec7e18fc5011a2172a20c4e51f7d4fce9f98fb922be225c46987670e421c9c7e194118c3e44629f9c51b00b20c5c9d083d101e618747d981fd1f5e16c4973938b072217948bd52c98f3a1b1c14282fb224a020c040800b1f723ec4888825707a20c5c16a8897059e234c3908766a24b0bec02a90b510aa46c4118823712520b547dc876710ee449439083cf16b94a4e363900527e5481628a805f27423ee411b911105ae3ed28b3cfc50d820bec80283ef00c20c8490784fb09fe13f47e08fcb1f92017c7fc8fb301fe43c47de944f1f5e16c487c50058002002c8024ff98d82146c02f86df1f6e0bec14283ef1ff24bec06b8fc501e63d7c24e91f922ce3f0a8fcc08509f2483a8b3c51b00be0fbc7fc80d701e63d7c36f8fb721f216c45accb591f5d3fe636f8fb7050a1b0418f83190ef23ef47dc915f237e22a48728fc50f46504247dcfaf27624812111c4cd11f63ef410282091f623ebc7fc8223102a51ba47dc517015e02f4410927b1a82101c3cc87210e720ef42988fb9259223ea396c4fb22ce254447391ab11f2024c817840d0026103c266872d1f7d459e17f879f09f61daa396c517011a0bfc3cf84fb22ce139c30f87211f6208140fd82031f6a3ef47d98faf0e5a3edc368827b0ece4a4c12b472d80b61e7c074831b071a035c0798f5f0532510496b91291f710b6600682ff0f3e03a427d805710ae47e448088d30a660b643b44329851e3ed216cc6370826103c20b800d01d213ec02b8f311e661d2c27088f111ea25144b3872d05b20ca2a2dd45b05363c52a2dc6c505fe1e7c27d9451914a239c3b5544da8823eeaa24c8e3108e)))) (q (q (ReplayFast.packedGroup 6 0x1c6494393d8aa2b08d4180827f04ad544e07e8fc509f213ec27e84ff1f863f047e48fcb084216c46af520781ea3d7c01c80f91f6603f47e280d9019207f40bf95131f6e481c27c84fb2a2a3f0c7e0827104ee43ac13c83790b0e01948b89426a40f036407a8f5f01f23ecca898fb702fe07f401c8083019603249038fc12a3209c413b827906f201946d6883f060621647de8165070e0e3c2c38a10a40f03e47d980f51ebe05fc0fe808300a203f47e280d90196121476f85932396161c7e4883f1092210c49a8901214a0c147de8fcb24f620843cc92070cc5546601880cb08e1545627c84fb09fa3f0c7e08fc91f1243aaa89c1fd060223baa88c17b02fe48760b88faea3a30be416b921d23a1543e28c950d8d8a3f2a5cac5870b262e52a0cc20b040e08047d78fb11f664bb416c8f5ea4130c6c016811924121f2c67c87ef04ed4826080802f005a055c0448587063601743df86d704e209dc13c83792a1a3ee4a87816310c222b495d952721e249eca0c80d90f3248248998fbaaa1f3ebc0c48181030a3f1c7d98f5f284203cc92c85c0aa1b0e1c18d823907a20b4c39b8dbd19f2456aa84d18310b254141bc838d1f5e541e0c28164aa0b42dc8558fc10d82122c231550386f20e34a058fae95233f1c3ff81970ff62a42a80c5b11f91437627e90dca9ff13fc7e2513590421ce431486648b5f0f4430e8317080a0e1c1c792cd0f961b64699421987a2187402f851b2742036410c8fbb01ea3d7c2d7891d91de3eda2d7d0bf066a44a49f287f1070e1b643e5421987a2187428d93a104323f0c87c861f123a16bc8ad873b22690866a7f83d10c3a146c9d080d9062e014c04284f910ae219410c8fc724e6167c7df84d308de1044254803116e31c84169421980a60f440458183043207549e18b71270e006c017869f1a3153fe02993771a664e247e1802f1f8e4f0c0c181d5043152d62c3830929fa52d47da54fd912644041bf8164a9f70c241bf825aa9f30044009816110be095aa7bc8e111c644048b7816129e7003c12b4d5d91fa23e48ca8d5ca9e31214517c6cb145d53be02c80f501ad53161bc838d298a3ebaa76c379077a0ffc1fa8fbca9d312142448fc50cfa3f1a7b6c081016e00047d883f11eda0ef4a6bc1d5039952be1498fb4a8470364a11547980c203e40d6826d02da05ec07e8fc501b2032c91192871f8247ec24288e51092508e8e58fb4a44703f47e280f91f6603640658fbf09a63b8c248883f1092235448094790a5e1824333866f0cba3f228b4c1ff05fa24d27eacfbb02f60364a1f4a4789160a7c049922300d918861c68fbd063a0e2c1c9826d02d2016c0bd8379011a146406b80d91faa3f1c0d08fb322f23ee411c873922d2291ca1986d70c4145e60ff80830606030c8bc88cd03aa49441f88fb1077a07328b4c739294a209c56250a581060c0c8d64fd581b201840bd85c3036e03e47dd8299287e2114778c8bd234909b602d817b06f213dc2e98f5f295e3f1ca11826d1f82140428491691f863f2c7db808d29d109b60b684f708ea016c0b685d3295e06dca658fc51f8e3d7c059817b06f23bc47e585050a163f0c7e4808d214a4bec1368fb69de31b047ea86df1f723edca008287093e3bc2a65c0b3017e13ec27c84fd09fe3f047e18fc91f9602348758ebf1ff23eeaa57c5d31ebe02cc06084f702da05ec1bc94af1f8a13ec27c84ff1f823f0c7e5928721d63efc36086df1dc63edc41f8287230a096aa57c5d31ebe02cc06084f702da05eca2b8fc10a0e14247e48fcb0cfa2054331545786f24a1c804846f1f7e1b043f892cd00760e2c7db8287295d174e0d185d2a14b05b4a768fc9299602fc060852302d205ec1bc94d71f7a515c7d983f91196210c8df90a4a8af016ca2b93ad22d23f1aa76c5072995485e17d83011f76485c7dc54d782da016c27b85010a0e14247e18fc91f96023441090f10cc619f4a1145d382da067ca6b8fc50ba63ef41c4839129d63f042848a8f063e3f2aa75d2cd2195535e0b694d6a84705b4a1181b701ee3f14a6bc4fb09f23f04a46d0f91f85508e05980bf275a03e427d84f909fa13fc7dd8fc11f863f247e58ff921d5174e2e980f7036d45a605980c109ee122428085091f863f2c04680d706320c4c7dc8fbb046e0a0c12a8ef1a2d201b22e9cfb302da05a402d817b06f202fc27b8fc70b923f0428085070a123f0c7e48fcb011a035c18e831906263edc7dc8fbb046e0a04778889103aa51847d845c9a19651ec80494230b9243b42e954738842432aa2bc1a123b550fe8a88fb4a86305ec0cb91db1f8d50b604993930d821b2c7e58fb70542178c00e8072a84306ac34090f4a7e307f40fd8faf1f62068c2d19114a6633f1c0d191daa0270e347db427b84f608cc17d84fb00ae03a4065851f0a323f247e1808520263ecc100866f126a46b443e88f923564cc423c8fbf149e05ec10e533189f614bc80084d30b26162452791979f5e452e0d18fc6a027021427d805729be404c47191ab22de46b412a820b040e0de47d792ed1f61404e2098e0d8d96024a16cd4df00ae3eec074828f007201a441f9183230a0b647db82fb0466525412a8fcb06f2147c28c8fc91f864f24800820b040e161c7d7938b1f610b66a6f8fbb01d20a3c01c80691092240442388ad107e460c27b82d90d82) (q (ReplayFast.packedGroup 6 0x1041f780f313363ebc95383130549266e21c81871f7e124c079899b00ea4f6400f92bb1f4a0624565499b9f6e10e4a918fb90a3a0fbc5868fbb10a70c4ca7741878b8610e47db8717033e3ebc1bf87fb030e3f142dc84991f82548c20c8fb92576357c58690ed1f763414a968cbe830f1c5c3fd8fb7033e3ebc1bf843901e6144c4cd81871f821b2c243858d1c62341470893db1391061e21c8717033e3ebc020817b008e170c13c8fb707de548c86d947b1f721b042c38b0d22be53f47dd818712d510e602082791f6e0fbc02c8fcb0d8e10e492780471f8e1c5c0bd819f1f5e0dfc42994fb0932121c4498fc51f82440486d947b0a1e10643f789cf0b0e1f143e38163020251fa429c439249e3f1c38b87fb1f6e067c7d7837f008205ec0238fcb0d8e09e47da82332856225c4a18f050e3a1c6c7e087990f361aac20c8fc5089e432c4f490d68e2f011c42944399f6e3f2c02082791f7e3bc421c901f1f8d10e67e58ef11f7e3edc363804104f206ac7da93d9087250ac24788971f8a250c34387170fee3e1a778cfbf1f6e1b1c020827901e61e643cd879d1f8a3eec7da93d92856225c47289431de23f1c0d594210d0e3f2486b850b1f8211f4207942c9de3124c3fd871a80833edc07980411f9601ec36383090356067c7e38faf05121fec1bf825b112e250c77890d52a523f12778c6c71f7e124c9ec871a88733ed49ec90e680833edc07980411f76538c7e384391f82548c7dc807b161b08dc17d828502f6067c7d7837f04aa3bc44494439850a538c7e382fb0b721b2c2438fc521aa3efc21c819f1f5e16341bf91a888730a14a718fc70b723f1486a8fbf081e121c36582fb01e601cc01a8fb527b208cc21c404187de0c4c07983430f563f140208fc10a3a53ba4dcc01f00ed172ea508fb4867b03cc4dc807713720c6c079805904f20a847da8fbb07de0cf406b8fc10b96144c7e288d791ae16e4a6e45cb87de01647e585cb0d8a1e747e292fb21d214347e48fc71f861fec243858920022c3438e49b98636016400c80471f6a3efc4dc827905423eec19e8fc1081e235c7e28e1f9d863f2c3ce94d893730c6c00e8271008e3efc7da833d27b20a547d28fc108fa2f0a19ec05901e60fbc18d80d70a1e3f1428e8fcb0f3614547e1851b1f9213dc19e8fbb0f5e0a6c07489b91f8e493c7df84ef09a6123c6fa49b98ff61264335853311fa24fc38f92db0d561b049ec8419008e113c23989e91c3d0cf602c80f307de0c6c06b85151f86146c7e4851d0a1e0a8488b92a5067a06ac0cf882f104e20ac7c68fc71f5e13c4116840726464bcc3fd858b03ee0f44a6789b8aa5b0c4407a80592a5a4a940bd819f1f5e0fbc144925b29ca146c28e8fc91f96082c2c5830924ff49fc0b2552d862203d402c82791f6a08cc1f7925b04b253944b588970a3a3f144a18fcb2a531e6c96d50f583561a2487a52ada6ee3f0a814c497111711c420c8fbe801f082417e800f1ebe03840c28299255a467a007c20901e606ac92780751f7e3ed400f800f119654a2007d19511b2003c2c390f921963f0c7e284112051003e02f820900a605949fd817b030206140048003001e3ecc7af924f01e601ec7da82792a5a232c467888b237e521c7db82a11f764f6417e824f05ae3ee480884f70a1e21540748fc4aa5b06147af81811f6603cc0bd807b041254a47dd82a11f6e0c1c1fc552985fa0fe2a93c58d03120592a91c51d01e6016404594c6a4b70fbc36586c71f82496c7e5528d9f5e490c0cf928ca8870f140e151b39f961e7c27f80e90d820bdc06a858723663ebc02982092a423edc18a8fb928864f52a90c20900a60e0c4f691ad237646fc007825c93db002400589ecaa3b1e7c07482f706360c5c7db8fb9292e3ed48af910f0e5946ce23591b2aa2b020ca08d3cd1f694c5617b830f06223edc7de82370706472e12e885f281544c63cf951c8ca33f2c06484ff0a12142c2828fc51f823f247e1859f1f8e4c542cf911926a6194432b90e31056271a0c3c6c10b0e3edc11b8fc71f5e061c7de831f0fde082c7e487330f8a16a437647339f5e082c7e482031f621b042c382371f8e061c7de83111f760c7c7e587ef0b7a44c4a088fc30e4e1ccc7da418785ee0324104838304ba224c8808165030e05ec03a8f5ea2630abc3c1931497231b047e382f7008e3d7c7da93b101c6126c8e5883f230a2e447dc83151f6e09fc8984b919f6a1b0415795151f6e0c3c1328fbb05da0b5c1478b90aa3f07f40ff951b9f5e0e347de551981061b7c7e0805701b2032c06480c52a323d7c07b80f329de3f147d98fbb09f61e8c17c82d7052246c41938201115e3f2448093f1283e3f1aa8cc2350dbe3f0436080d9019600e4245829700d2036c41f8841108e3f0c44c9519111222b47dd82f905ae4e5412783270e424f643d1841b1f8a1394262551981fa3f14a8c84fb09fe3f0436f8fcaaa3303e47d980fd1f8a036442c918300721b0404195191f824bf44ae85870022546c05e8303060a3ef47e586d70dba341c7d7817f0b26057c7e4837924a5341e1c68179022a341aa8dc0511b5a24d47d781fb03fe3ec47de838d2715546607c8fb301fa3f1406c80cb0072014404186df1f960c1424e8dad126a17b47d782012a021b0441f8847230a2504a8a8fb70dbe3f2c14b849d0f36) (ReplayFast.packedGroup 6 0x115617c830508733eec7e580fd0a26482a20bc417035a03e47da8f5f052e0c3c1f7805d077e035a20bc2a101ea4e3c20ac0f505420c3c1388077008e3e940238fbf27b23ed4150830f07de0a545e1848f08fa3f144b58fc0878703e495343bf89f600e424e85ed109224044238941107e239c8c180e3077e3f2c3cd86c5272614cc298871923f6103c31b875509c223c44a287630ed60c144e543bf89f600e424e85ed1092240441f88d5109a460c071830f0a32147c7e18fc9082647ec80085890b26163c36086c90d86161c7e38faf078614c44bf84d11f6606841df43c38d8200e424e85ed108a220441f88d5109a0c3c3d083bf03420fd47d943bf9e623ccc0b9932d222a04041c68fb1281e3ef4102860f077e0f0c0e09219094d0fd6071819126c10cf67df840f29b10c9615082e1a8b63eea0c4c48329cd061e14a80411f7a003c7d9818103fa016407b81871f6e062444988972202234c0b285931f92522433e851121c63f2c90b879913d5062611986cb04b1061e0078fb3030207f47988f330636061c1508fbb01ca0fbc42e8fc90b2605944308863232a22b445f88e510fe0ee41da821d0ff20d941b4866903121b0c37e86f708ba0cb420a9200831311942318417082a1c3c86182e10659061e18d80f7001e3ecc0fe92b121aa01dc42e8fbf003a3f2420782710b261b04a2e8164808301047e28295020f015c0078fb303fa060427d80e7030e3edc1be83eb08a6041c470818910c2465446788bf10fe42941da821d042e3ee41b4867104720c5412881b90102030c17e830b1f763f2c15091cf0bc61b74a1986c1287a3f0c2418413012509460f288711182542c1fa4189801e3ecc0fe805702ca057c2c9800902063f24061808905fa0c2c7dd8fcb01ea48ca083c00f1f66039c27d818103fa3cc47999101110222f40b2815f230e087410b83b50b2a164400881070ce20f9c0f2887510f6255440686c30d5e1e842418250830f0df4119827d060e095444991bf220246b4074c00902bd01061be800f1f6607f40208fb7046609f418392c104a901061be800f1f660fac0ab80411f7e435413c82a11f76061c07487c7047a39cc1ba8bf7189a0b5c1248fb919ea0c5498d82cc830f039417e837d030207f416a82ed24820abc45488a51156465445d91091102461c1da83f1043a085c1b4950b0c724c7a074c27906fa060435c80e919ea33a4382870912fa0ee445e88aa81d3039413c837d07d606040fe815704ce03a47dc90bf077a0d5c97b8399119623343f388bb11560ee44be86f723fe3602074c05705ae44fc6048455182501061be83eb02ae0104739842d0d7611f43588d7e808311f4674400f80820cf47de800f1f8253847da88d71f8a06240c38fbf27b211f40748fc721d2006c35f92431a06067e1be8fae81d301047da81871f7e003c7e0818929c2235c7e2833d1f7a0fbc0798059251a0df407441878082061c1508fbb1f6a003c7e0833d1f7a493c38b8fc7033e3ebc1be828d8b1a0a320c4c00f1f82538402081871f6a235c7e2833d07de016413192fb1f92062492787171f8e29fc4a584870ff6162470841898082061c131800f1f8253847da88d71f8a0a847dd83ef00b23efc2078e1e830f003c7e094e129c63f1c2438041067a3ef40c3912b1f5e0df45d24187a9c2538c7e387fb001e3f042dc8fc521aa3efc020833d1f7a0fbc02c83791f6a4f640748faf23920e4c00e87ff17c23e942f1950d17c903a6104858d2a4e0a344318fbb11ca0c3c80b92fb1f91003ea708041001e067c0748fbb05420c3c95240e981e60fbc020800f030e3f2c0cf8717067a3ef43ce8325031203a2192cfcb0f3a0bf41908fbf09ee146c28785151f923f143d78fc309de133c106848f010a28f4898418980823ed419e8fbd05fa0fbc079805901ae40441318fb925da0b5c11a8fb1064a226c1594187863a332a074c00f033e51c2007c041067a3ef47d7800f1f92508428d8fc701d20df40c440e98082016407983ef01ae0bdc19e8fbd11724424104837d07f1003e020833d1f7a3ebc10480e91f960c2c0c3800f11720df446441879f5e03a40c386c100820cf47de820901e6538c7e3858b0872249c82f8fc511a326e4868443980824f947dc80e91f96142c49484390a1e14547e28fc30f362d6a21cc929119e01049f28fb9010603a47e5850b067a3ef4185820900a60fbc0798b93241609cc7dd83790f3a50343b48b5b05623f0c52d842121a23f12007c041067a3ef41508fbb06fa003c7e38189831246920c3c041067a3ef47d782091f960c2c285818705423eec1be879d07f223443b541879f96142c020833d1f7a0c2c7d7820929c63f1c2c581870a1e3f143cd9024830f142c020833d1f7a0c2c1f780f300b2482c8088fbb0f3a1dac4a9892520be3f1486a93d90d7e2cca074c04107de03cc02c831d24b1010602090f51f8d010621c804104f23edc1f780f300b2061c7df849301d23f14289899b1f82103c4f48fb927420c647de92fb254e3f247d785070706469a4f4cfb713363f04365843901d23f140c38fbf0926010413c83ef01e6016476183131f762c348af889711ca52ac2c492b71f9103a621c83ef01e601642dc8fc10a3a548c7dc80d70872010413c8fb7063e0c4c7de8fbb01d21e8c1bd943b221e486a4cdc4390a3a))) (q (ReplayFast.packedGroup 6 0x20fc8f44f878612014c27f80e3046246b48df837f04b93dbe0148023041607f41048fc91f663ef428d94e493470d644d18c9c9e0b0c242c986d123953bc6029805520263eba70fc4ff0a1214147e28fc11f8602344b544d19f6603647dd817f03fa0de414c919f119e53b411e815f06d34404422943e847b05fc0fe81010006040ca6b91d680230c7401c827901c601841f7849d06d201a4905883f108a03e419d83352212460c42c892111023ecc0c8823d1f5e07f41da80111c3e481c3ca8fb9217e53b4855423d9f6606440718061047a3ef40ff83f5231608747e48fc70cce168c331881b09a20de4a7683f9217e3bbe1818fb889a30c7496e802d022a045ca1c8276847b0c741c6925314e23f2440e84fd040219bc32685871a0e08f436b8276876b3ecc0ab81fd25c6057c0d68fbd06f210145389145104a1952082c2091086014c07190a51f72022c41f9183001200440018105126a0c1c17e8fb71f7613447af8e1f27ca42ac13c8fb506d20de4905825101f23eca1b4c51d077e3f02128c845117a220441f9109041205fc96f83b5043a18e41b482509c3f1b0436f895d1f8137d69f28fb89bdf12740334d5d89fe0c2c8d64d0585063f72681c00f1f663f1c339852317823eec32082010d1a13f40718d0326ee1b0436f8fb7093228d49e64d038a4614747e18d031f6e1b7c23884191f7e13bc269848d1bdd340e04284fd01c6015417d93cd27921b0447c847108323efc269848d0a5d2f0628e831307de53ba074cfb704663f04a148893112e45bc88088e5178203a47e485890b26465a074cfb71f8208cca148893220246fc284830902f601540078fb303623f140718bf71f8e068c9f88faf235a0dfc0744bf781c63edc7e082332852225c480800f1f661e6ca0f4bc18a120c24368817b00aa003c7d9846508c600340088bc11f9206c47e280e3090221549f88fc6978305eca2c8f6f1f5d2cce18991c69457037c0c9806691b3003c7af8fb7050e3edc360800f1ebe122428481970bd21deea158fb48bd3225c8c288e5107e024c003806a8b9306848da448785421b9a21bc3bf1f690cce7da8039295e01a210cc08305ae46c20d8c51101ee06c47e3867d0a9200ac7e0805907de035c21b8fcb0d8a08647dd920b06663edc3738289176d08660158fc1086e3f2c362850900b2144407b83ef01ae0bdc0d88fc70cfa15242f4800f1f664fc419080e5043211f44138fbf0cc613942c385a31f863ebc2098eef08c910de02c851101ee0fbc06b81b11f8e19f42a4800f1f664fc40158fc1063a0c643bd8fb71f72198c45386cb22be161c2d194fd1f5d06c607b851100563f040078fb300b20fbc24380d703623eec072821929120c7418c8fbd1f6e3ee40ff88a70d96457c44991bf110222a410e91330cce27a210ccfbb1f823f2c3ce821921aa3ed4148833c84333f047e586c51f76016407b83ef01ae0a9480882651f720bb47da82d7183506c602c851101ee0fbc06b8fc124160c4c7db86cb0dce3602015c21908423f0c04284191f7e103400f802b0a36003c7d9805903623f1427784cf01c613e42478ac3086e4e249f886c10b9203d490594ef242201dc7db82f71f7209e4a2245c994563f1407180591f761e8c14d8ee51bea2f047de87af00e243c221bcfc5091e038c0078fb31f8e19cc29788fd11b210dc7da41b18432108420c8b331f8e06c47d785b10b9106c610c841908422ccc07b801f00ea003c0ab81b0966713cc2f442198a36003c7d980591a6611bc2c3859f0b623f1c7d782191f6e1b7c7e583ef19ea2fdc7e280f720ee2cca5fbc4ff17ed33d617b82ff1a052cce1f7805901ee4354808920b1f4a4f645994bf783fa014c07186730f3612646ae8532843333d45fb8fc50a36003c7d983ef114e086417b82fb1a0753bc7dd42199a661b0428d846f0b0e16c47d781fd19963ef40719445132e3ee410c8fb099eb003c7d9851b08de16c47d781fd0b0e34cc36080c1114e0dfc93f4ccb8706522c8f94bf7801e3ecc28d846f0b623ebc0fe85871a661b0402c80f717ee3f2ca448fbd07de0e0c06b8165063221847dc8c09a2de50025fbc00f1f663ebc0fe94b481cf161c23740e381c6039c4f54ba5801e3eca5adc28710652c363658fb69597521c7da47ab8f561522553d3dd05a5296e16984cb077a4a8a51ec0e501c227ae7d9800f1ebd27a63cc854893970be416b923e8f430bfc3d049b99f7e436c7e0499b830a3d7a4aac1811f65252e43a91f080833ef40208fb4924f0a6c7dd48f1924a238246bc1851f5d2326284850b0a0a3f0445fcfc926163f0a45cc59308c5226e41f885925c521d601c8fb490e3142c1508fbb05fe1e740729409115a0caa3fcc37d1f791e863ce832a8ec733e42374717841e055c7de81ad06fa2a9a364d2871f7d1b0e02f83ef01ae4e8417b831b06223ee47db8fbb046e496c12b80e1112e234c9408727240a3f0a357c30909ee1daa338c6c509164d0c231466980ee3d7a2dcc2391f723ed42c380310052008c1828fcb0b2243c47e485931f821b7c2cac51d08ed16461828fcb05f23eeca8c92068b1743c47e4443987de10e47de84551f72030405882f701fa482c4b585130a1a3f047e58fc30d8a104c2688f5f09c244a413c8b9d1f6913861c68faf030a291a268c239082910e617e830b0871) (q (ReplayFast.packedGroup 6 0x3f0c7df86650c36187c9a7903508990a367e293ad01fa03dc7d98fbb1ebe05fc24591d4830f1d8c7e582e31f8202dc00a80c10202009c1bc835b030e1b0436b877f0f0202ec67c81170aca3ebc3328fc91fe64be44318fc311ca1ce445c8fb9090611547e2418786b60de43b18fcb05c63f0405b8721002a030405882f7005e006c0108027005a09c413c8a471f760be417e8fb91f7a1cdc39c838d071e1f2c7e18faf215a046c2098fb1174a3d7c0078fb31f6a4c6ca62828d10b63f1c4748187089e12a42698fc4974b06144a54a4785423ed47af801108723f123b1c2e31f8202dc00a80c101620bdc016875b06160bfc7de8fbb0ec63f0c2098b9d071a3ebc979827105423d7c0c286c5148d2e767e0827704de1b0413c84871f6a2e747af476386163ef417180b7002a0bdc016876304ee4b642044763816e0c147dc873b05fe3eec1858fbd0eb60b8c00a80b105ee00b41bc835b071a0e3c3e58faf02363ec4371827104f20a847da8f5f007206148f842e3816e00541718fc310d23f2c18587631f7921a6017802d274e1b7c39a835b10d11d8e01382f700420b8c7e1851501ae02dc00a802f003600b418282ff19ea3ee47dd873b29ca1d8c13b826f0dc20cd41658a712a4a45144128d07035a19523b1c2e31f86145405b83051f721cec017835b0ec50b8e05b8015017a02c417b8101005a1284171837906b62e947de838d1f5e2eb47e582ff1f763ed49798271082a09e47af8185007247d40af4bad9f5e00bc36f85950ac2482408e4ba586b602dc00a802f06160c0c7e58fb90dbe1cdc434ccf90b2921361e88fb08ec3008401380f724590b8e25080b7002a0bdc0168277274e4bca05bc01505ee04040108027005a02dc7e5830b060a0bfc7de8fb91f762de489183d1077a3ec47da82e304de09e419a82a101ae3d7c21c80391f8a12741df85ed1f8220fc28d8515109a3f24a078fc285c7005405b8fcb060a3ee45bc830b1f7a0f447d8802f004e008400d8d0d077a04041bc838d07fe3ebc08e856505c63f048ac91191f923f0ca078869232a461ca62818513d50b8e01780270042006c00a80b71f960c147dc8b791a1a0c2c7de83d1071a04742b085651f5e0bfc7dd912306ea0bdc1718fc309964bc412680cb0a1a0d0c7e48fc504ce1e6ca8785931d950b8e01780270042006c00a80b71f960c147dc8b791a1a0c2c7de83d1071a04742b08565005a42b47d783ff06f23ec417f8fbb017a0bdc08084a105c63f2432f922709e23f143b0886f0b1a19fc7e3486f974a059a3b0c479223a3efa171c60f0b264be43b08eb6816f005417b8101005a02dc289851d0a3e14647e28fc11f923f0c171827706f2120c4378faf0b263fcc5d2d103200121be016801505ee0b8c13b8113022e0e4c1c68fbd1e7e3bba324c35b02260e341eb42e3816e14747e085191f86104c28f8fc90a263f1400a80c1020200bc00d8021004e1b04241809311ba219c17183bd1a1a503c05d811b1f610b8e05b87890d8214647e1851f1f9214747e0801505ee040401682d31f720c0c7de840b241a0de497c8fae816f005417b8021004e00b406b80b705a63ee417c8fbb04fe54647da427f8f220cec13840b7804e0bdc01080d7002a00bc00d802d1a1a02dc05d82770f2209c43cb833b07fe0b8c7dd40bb8dae398205bc02f004e008400d8d0d077a005417b8101005a045c2b2811b0ac23ebc2658fb11f8602dc36086df1f820f5c91092631f9102de13b879707fe50cc5d6401581620bdc080802f00360084013802d1f6e0c2418382fb06023f2c7de8fbb1f723e347e2801529ca035ca778fb31ebe02dc1de8d0d07a23ec405d82cd23223ed49cd87930f2200e413f8fc9103a19bc32481170aca3ebc265817f1f8647a4735940e8c931b0406080b10f961b6c7e0848501b650947e184cd27e902ee7db83011f720c1c7de80b707a200bc01380210036343400a83091f9600b439b80bb1f9219242b095250b660472324c821226a159433240bb9f6e0c047dc83091f961ce47e18721060e3ef405b83d11f620ef417d8fbb004e005401094e51f663e347e280c1017a0404017866f0c1e503c4378865125612b432484130b0e357c7e040b79f6e0bec7dd802705ee0054a778f5f060e3ef401094e51f663e347e283011f720c247e580c1016200bc01682d30e6e1014999835b19f220847c3877f1f92045c2ca8faf1e823f0200acfb7060e3ef417b8015080e0c247e585191f8614747e084130a3e3f240108f8d1f8a0c047dc83071f7a030408083bd07a23ec4a0788692356120c706401586123f2c28c8fc30a3a3f04209851f1f9200847c68fc506023ee41838fbd018202f405d80b705ee0404016878505a60ef41e88fb51f6208cc307940f10d221bc00a892b0072192c7af866f17493e361848fcb0a26485a22ac45506023eda7c3c81d0e6e1f2a7b7c5190e6a4f2a4e7c1971f8d1abe36383090516095c44b88d30d5d008e351875b006200b40118faf02f24ff423687ef22ae273a011c4ff01c61a8c360875b0062014c7b780231f6e0c3c11c82610dc2504c7dc8083060a1e6c42a8935125223e43b387210e4e3f0c28a939f098a157426694cd0a61008e7b780e3046200a401183091f0e020c0428fb91f860c3428a8fb529de035c7af80f904fe3ecc12b817f230a) (ReplayFast.packedGroup 6 0x121a10ac0b71f6e01540898fb10102045400a8101005a0fac1028215048a0e4c43582b309ee147428f851910ae3f047e48fc310ca183ca078413078a08a425642b3872621ac10a824502263ec410283eb016e3edc0408117022a0054013802d05661b0436d8fc1070a182c7dc845b07021c8439c8fc91f86141c30794b28c17081400a8101005e08dc1e2944522be070c280888f0c123f0c8d784cb0e420ada1c2c28505163eeca778f5e8703116c39b87390f9618a447642b3804e008406b839310d6085412281131f6208141f580b71f6e045c08a8101005e00b429f88ab05663f0c3c8845b049a3ee43049442856700bc10a88ab07ba3f0412281131f62020400a8205016e3edc02a8115022e009c01080d70a7e215c4328855113e0e4c466886b07d604040168f3108261b6422d87971f72206c11b83c522fe494415987cb22fa070c1f4838507021a3c3a6860a8db3015439084ad0c1223b43e587370db123b640d85b30cc922ae10a824502263ec40408015040a02dc7db8055005e045408b80270042035c29f885710ca0e4c43583eb020200b47e488ab1f86183ca0783c51f72116c39b87210f9612b42098fc10b6a1652455cfb10f22227631284ca8f23015439087390db3314c7dc453f8a7e3f2428385031f823f0c325c5951ede405229fc3dd1f8213ec7e2853f0a023f0a29fc64b0a7a14fc27393f50ee21f2c2d9866287bb16c42ca4393842a09140898fb1040a02dc7db80550102045c08a8015005e030c1ee8fc9072613ec27c8fc11f8616c436d90ea872700bc08a8117042a044c7d882050102005405b8fb700aa09140618027004213dc06b83dd1f9222ac44983eb005a3f1491380f71f763d7c141832b0f320e4c7e085011f86192c360915f1f721ce422d464b8f221e5439a85cb90361f2a1eec5071f820e4e36d92ba848b008401380d901c6035c2898fc4842b044c7d8820507d602dc7db8115002a04040108027005a3f2c12280d901c6035c7e2850f0a2214347e08fc91f861b4430783930b123f1c10a895311da426c4bc82298e42116c7dc421581c63f142888fc90a1a3f0c30780b310d624940e0864b03aa199c10a82291f650e4e9e888f112e909167e58245016e3edc02a81131f62020400a8205072621548b7837b0b950e4e08a81130a1614242828fc91f823f0c88d90ea848b3f2c05b8fb700aa044c01786c1048a1fbc1c983dd09fe14247e290cb1f810f7639086c11f963ec41028081002a2154494876c8727044c7d883eb016e3edc08a802d08b63ee41bd8392848b1b047e581131f6208141f580b71f6e01540408117022a0054080802f005a1f2c34f869708b63ee41ee8237078a1b6415982b70e4e3f0c3b180c3288a21ac0e186091f6a093412288231ac51d8e08a8113005e142c27f85091f923f147e0911b21951b660408015020222748d7886b109e070c28485050c123f0488c8fc288b70f5c1694393a802463c44940b782263ec40408117022a005405b8379072605a41c687cb1f7a081436c8fc100ae116c13380bb0d3e3f2c3248b790a123ee41e2876310aa233c92848dda54a3eca3b1cb791f72006c010802701b2038c06b80731f8a14347af8fc3053e1c9c5d4445b8db23f0405b838d02de0e4c0898fb1022e0084013845b01b2038c06b8fc50a1a144c2888fc30c563f24411860f242a3af222dc6d91f82015c0898fb1016e0e347de8205022a045c1c987cb06f2020400a87631f96116c7e284fb10aa233c1028015005a49441f88fb9077a1cdc8ee445b82263ec405b8379071a3ef436c8fc1005a09c43b18fcb04f2015c102816902de020400a8021004e3b0c2898fb301ae03dc7af819115722ac422d845722c11d8e02b8205010200542848855119e081400a83f8864b142413c83251ebe121436288388db3044c7d880b7071a3ef41028115022e0e4c3e5816f06f2020400a802f0db2165487584771f8613dc287851b1f8a3f24315882301c6183c52c91de816f045c08a802d04ee02dc7e081778db21b843e540b7822e0454016827701763f2c360826f02263ec400a845302ee03947af8763016e081c7e485170a223f0c7e28b9d28991d8e2848101005a038c7e2850d0a223f0c7e484130c1e122c04994d311ba3ee443388e9281e121e2568455877a2dc205bc0bb01ca3d7c7e5850900ae09e404080b7030d03967e5850900ae114c13c8081001e121c7d98fbb03f6039442a82e3915a1e820bbc117022a00b413b80bb1f9609bc010802701ae05dc7af832501ee3f120bbc0270042035c06c8117022a00b413b80bb1f96142402b826f04f2044c7d88081002a02dc0bb818790ea46220bbc0270042035c0fd8fb3275a4f04a2640b781763f2c28486c1010205ec0bb848b1072081c7e485a3139d005601682f7002a1d8c7e5818704ee02dc7d78115022e02ea05bc02705ee008405b87631f9600b400a818704ee1e0406b876f0efe09bc1718fc1017a040422a8a471ebe06145d2d45902c23f242c3858d0cc63f1c34083b4948f003c15080f700e23ecc7dd8fc503021e8c2418acc8c373fcc0af81671f92161c2c686631f8e1a044aa4455804e0bdc01080b70ec63f2c0168015030e09dc3c080d70efe1b041718fc1018202c4017801b10c644044728845051a120c04988b908c6104c2078fc90b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404017888f237e46bc43391ad056e070c280872104e50ad605b82051f960c747db83191f7208dc1898fbb147a0c7c7de80d502263ec408b8115002a1b0436d8fc1050a182c44a8256840b02dc1028fbb06220c341878fbd1f723edc15a888f07021b041bd940087030ad444780b7040a3eec1878fb706223ef41868fb907023f041bd8972870302dc06a923c856b044c7d880b7040a3eec1888fbd061a3ee41e2830f1f6e08dc0e080d5002a040401791af10ce0adc0e187210e4e09ce30484cb1f85081605b80d5022e0454017802d040a3edc15a8fc1070205dc23b816f04e50e0615a8fc1040a3edc05b80d5005e099423842b582263ec405b82051f6e0c6c7de83151f720f140e08a3d0102005415a8f5f00a214241fb80c2856b044c7d880b7040a3edc18d8fbd062a3ee41e280c900364aac51e91531f69081605b80c90036081413c82830cd108160e080b701aa044c7d88081002a00bc1028fc90a160acc7e0928f147a51147dc831728ea3ef2159ca3d0da25042114c49f1f8d0856907902d0d82081e01d888a840b00bc10284ff0a123f141e38fc0840b015451e81c1016e044c7d88081002a21548b782051f7a07040898fb1010202dc06a802f24ee3f043689474840b035406483171f7208dc15a94291ebe1b0c7e041c1816e035406481131f6200540108027015e02fc10381fb040a3f247d98fbd21e2003ca72831b1f963d7c7dd8fb705061b0c7e0848b23c502de0898fb1005e07041c98fc1016e081c93b8fc8816f009c01081c101ae0acc7d993ad04523f2c1e18fbb0f3e13fc1c080d9042a3ef405b8fb702263ec404083c122490ace1148fcb0ec60aca1e3c5b121950ace0898fb103f60f041598fc304523f2c1c080270042070406b80d9016e3edc02a8081002a0404017802d018621544358929288a1db47dc872114b50f061c98fc1038200bc947439385663f0c1148fcb0702009c01081c101ae036405b8fb700aa044c7d88081022e005401786d10a120e4c7d981fb10aa0f1c494889d0e421db2159c2291f960e0401380210382035c06c80b71f6e01540898fb101020054080802d0a0a0acc7e086d107263ecc0fd80c310aa0f1ca22886b12523f247dc940f08aa1db21c9c0d9001e4eb41c8d4df23c63d7a159c1c1005e11bc1148fcb0a0a009c01081c101ae036405b8fb700aa044c7d88081022a00542c3911b1f92081c30780c3124a193a114c381004e00840e080d701b208547de80b71f6e01540898fb10102045c08a8015005e0acc205872104523f0c1e083910a7e1f2c39b8cb71f720de40b782372436223c8df91af11d246b415b81bd07250e4615982151f7a0e4420443c18226045408b82151f7a102c1148fc305661b0436d83c11f8108a639a873904521f2a205c2b30702009c01081c101ae036410a8fbd016e3edc08b8115022600540178d410f261b0436d87991f820f047e1889d098a133429e92531f8a0de427d84830a62495412d43c18702009c01081c101ae036410a8fbd016e3edc0898fb1002a040428083c11f920f1c0fd8fb3001e4eb4a6f88331ebd0f1e04090a721920de486743c180aa020410390a701860de4435840b077a503a159c381004e00840e080d701b208547de80b71f6e01540898fb10102045c08a8015020200bc016881d10421f2c7e4820705663f0c281860f0186215442b886b124a45bc432940f0c9e0ef42c3839305a63ee4933921a87271c8434f84ad0b2a104c7e04381804e070405b83851f6d0ace39a889c845320741c89476838302dc7db88a7038108461438f5e838302dc7db821104523ee411b84f702263ec4040801503823f0428d851d1f923f2c10386c7216907061598fc5016e3edc10882291f7208dc27b805502263ec4040801502023cc479983811f96147c28c8fc91f86081c30784830826030c8d68857216a21ac8d588650d9e1b4ca0781c1200212b425383c1078e163c3919218870308dc27b81131f62005400d94290da2225ca2288e5040e0e047e484130a2e3f0a159c21104523ee427b80cb042a3ef405b8fb702263ec400a80270a1e49242888fc11f963f2436882072889084605b8fb702263ec408b80e3048a3f147e5850f0a2214347e08fc90c563f0c368860f114e08447af80df1f6617247e3848911b23852108cfb101c63f142868fc30a223f24307850f1f96003c0f886e7001e3ecc7db80e31f8a143c7e086d116d6084457680e91f6908a627b80b71f6e044c7d880150452081c0fd8fc91f66147c28d8511001e3f2c7e08fc51ebe1b44a6f8b5a845313dc06580b71f6e01540898fb10102045400a801b018621548d6885710d645bc49491ab10ca08a47e582b30a2a145c2868fc11f8a1b441c08013285209e4a4b8fbb07261c848f08766872700b4169837505720d0a1c0c4f70196024c4ae84811ebe452c03a42b382263ec4040801509ee02dc7db8055018621ac42b886504523f2c8d691ab0196040400d802d1f860acc16983bd281e3f2428d85111f823f14368841323f6024c7af90cf02d201d2159cfc31f9613dc040801500aa215c43291ad235621544948721268e0acc3078fc90a3614447e08fc50da2104c3b380930a5212a2159c4f7005e006c25684ab082213342268fbe845313dc080802d0a3a147c28c8fc11f923f0c307940f0826) (q (ReplayFast.packedGroup 6 0xc3c9058b33244e09dc2868fcb1f920de47e186c525f105860dc80e502c202dc7d781c1062a0c6c1878fb91f7a3eec1be81be838307047e58081016e3ebc101801500a606e40728161018644040738fc1020200b413b827106f20d6c19291bb1fe604747e285870b1a3f242b28fc70a2219f432e41c1810202dc7d78203002a014c0dc80e502c2030c8808e8f01ce3f04080802d063a09dc1bc835b1fe63f2428f861b10420e620b0c0e71f8202dc7d78021004e00b427b85090a0e13ec7e58fc91f8a0c74761922704ee035c1ad80f7023a3d7c2b2856109a214ea072c1b901ce3f0405b8021004e00b40e0831b045205847dd80e504de0de41ad811d0aca158414684f70a12141c06b8fcb1f92208429d428d816e3ebc1018081002a040477d91a1030227aa072c1611f7606e40e0831b045202dc7d782030102039c7e08053002a0a347e580e50a123d7c49a8fb5107e06148a8428d88163f140dc81c1063608a405b8faf040602040738fc100a600540808021004e144c76180d71f660a3407b883f1ebe216449a817f0a0e2e944108fc88817099c0dc81c1063608a436080b71f5e080c04080e71f82014c00a84fb064a215c7e588e5090622e49298fc882c306e40e0831b045202dc7d782030102039c7e08015005a05847e2840b239e0c941508fb51f9600447af440b810202dc7d78203002a06e40e0831b0452014c0738fc102c23f1427d80c3220204041bc9503298a3bec7f9858d1f6605ec7e48fc701f20a06340822e82c306e407380b70042009c07e8b3302c108a607380b7048a05820dfc0e71f8202dc7d780810406040400a91bb0b1a3f1c2c98fc91df605ec029884f10ce06fc1e281d51de648e47d941c19f7a06e40738fc1016e3ebc010802702c20c7412281c109ee13ec06b8fc5275a0a3407b8fb3107e3d7c42c91c102fe0de438b41c1816e039c0dc8161063a09143608faf040602047e08053002a0404010802710aa215c49a80c3119e239441f9101033e3fcc7e4851f01ae0a34241809308263f0c92883fb1f720ef439c8b7882c33a3c81e86e30f8a0472073c1c101ce067c7de40e7816e3ebc02980e70502102c7db82291f62080c00a808102c2215449486df1f961b047e8876a82c30584140840b1f6e0994010802701b2038c06b84558a1e3f12114c119023605da102c0b706fe3eba0b0c1c1016e3ebc10281611ebe039c14081c106f202dc7d78053005a1b7c8e7912904de3f2c7dd8fb906361e7451e829d1f7a08249ea88ad226505860e080b71f5e1fe405b8faf001e3ecc0fe80e7050207041bc8053002a058413c82290ec23f14071840b1f6e1b7c1508fcb1f6a3eec3cd821922ba3ee404094b0881702dc7d7837f038108a6360831104ca0c5c7dd8fb71f7228f4a8a416183820de405b8faf003600b403b80c904de0812073c1c1016e3ebc0b087f901ce3d7c27b8281005e0084013822901ae4e8418f86511f96432ca7f422981ee00ac7e284fd1f9105860738f5f001e3ecc05b81811f5d039e05b8faf02c20614073416189ee07041bc8027005a0584064829d05163eec9058fb682c309e4137828b1f6d039e07380b3017e13dc14086c1016e3ebc00a8101005e01b4237858702c244047708fb70dbe3f2c464822881cf00bc27b8101017e02dc7d7883f10b2039c0b043f79f7a4e847dc43c1816e3ebc010802707810a06017828108e10f0694e80fd1f7a482c1c18fb687271e643cf927b1f950a060e08379016e3ebc01680d504ee08161bf8fb68383070428d8fc9016e3ebc27b820b0a1e3f140718101002a14547e180851df605ec065801b00ea266a0e0c0b71f5e0054017801b08de11c42c386c103823f141028f5f001e1d8407b8fb300ee01d40fe827904ca05ec93f8fb6840b08147dd802f08de15842c38471016e3ebc08082810b3e3f2410581672202061451e86c1016e3ebc00a91991f6e05dc36f81191f963ec42858996850308147dd8a3d005e11bc2b09107016e3f1c2dd93b105024404422849f23a908160e08fc5005e11c42378021004e081407e896b1666484432841c1805e11c4360846f016e3ebc00a80e307263f242cf8fc7078e3d7c1e082812762126c7dd8861220207048b788451f6e019c002825c878f003c01581831f650f06017846f07263f242cf8fc7016e0a0488093b1093621141c0439381c600bc23886c108de15842c380b71f5e0054080820b09fa46ec04089ed1f623edc08c8176870328f48ea41c1804e00b4102830f241625ac70f81c11f890ad61418d05000a0952140c0b71f5e04042c3859f2762058a13fc28b200a429a102c0b71f5e04040178205061e0c441868fb71f7a3ee423784710b0e1b049fd827390be5002102c0b71f5e00540808021004e035c4b594ef01b203e47e28f5f1f6605fc0fe815f1df6440400088451bdd070627c8fcb1f861b7c434827e833f02dc0cf411782ee11c208ac27708ee0de42c3940a822721b446792d0816f0054080802f0226045408b8fb1010202dc0e082051f960c4c18f8319063a3eec7de8fb91f6e28f41e28055056a09cc7e083dd1f92192c7e1940f0a064602139c0b7040a3f2c1898fbb063a3edc140831f1f7a0c647dc92a9016e08147e5831d1f6e01540898fb1063e3ef418c8fb9078a08dc1898fbb147a070406a8081002a) (ReplayFast.packedGroup 6 0x3947d880e71f82182430f89791f8502ee03383151f72020c00a830f1f7628f405b8faf00a60c6c7de820910ae219418e8fcb01aa05847e480e51f62039c7e080bb0b0e16347e38681048a19747e1860912f102ee0078f5f00ce0c3c7dd8a3d016e3ebc18d8fbd04120c547dc8083019205847e48015020244340bd82812761019e0b08fc901ca3ec408d8119016e3ebc00a81010042009c016819f00ce030c7e580bb04ba147c13b80d706f246ec1048fbd1042482420b853a8187019c0df81611f92067c0738fc1016e3ebc080802d044e3d7c76f84851f66030c360846311c223948808849051a09bc1bc818502c50a360738fc1090a02dc7d7827902b7061403640c3844e3d7c0738fc10042009c016827104f2513421b93c080cf06fc0b08fc9033e03947d880e71f8202dc7d78015005a161c2c68fc700ce056c0618fcb044e3d7c0bf8fb30d0209147e1808510760c943608270818702dc7d7806702b605740b08fc9033e03947d8811b0232039c7e08053002a040401680bb04ba147c13b80c32202186c41087ed0731019e0df81611f92067c0728fb10236046405b8faf002a040401680671ebe003c7d981fd044e3f2c05d825d04ee0de477d422781ce3f04016841505c1019e0738fc1016e3ebc2c68fc70b0e06fc0b08fc9033e03947d88015020200b4033822703fa08247d98fbd0d0209147e18273051a032c15944178396101a159cfcb02c23f2434081bf01ce3f0405b802d056609c4a268417045d0ace7e580e71f82104c0df81611f92067c01686c109c2516c5ce8fba851b161c0738fc1016e3ebc2c68fc704e63f2c010802727820b82139c51f10424f4a122c51726ad019e0738fc1090a05847e480e51f6200bc04280011f86019c28b861f0986212432e84cd1202199c297422780a63bec42b885106f2239400382770d8225720dfc1611f92067c0728fb101ce3f0405b8faf002a04040108027005a3f1497d85111f66035c0fe80f71ebe05fc0df85870b1a3f1c33e865d0c3e3f0c042887510a106fe0b08fc901ca3ec40738fc1016e3ebc00a8101221a237c042847f1f863efc30f90cc833f008401380d901c6035c2888fc482c303947d8811b0232039c7e080b71f5e00b42c981bf1f6e067c18d816106f209dc13780bb04f23f2c1138a3d1f760a847da8f5f00720614338422781ca3ec40cf816106f200b40df8fb7063609dc08d811901764e1c7dc80831f961b0413780b71f5e082c0738fc10b26014c00a81010042443442b832511ca3f144b78fc3030240dc7d94161837e3edc0cf831b016e3ebc10580e71f82164c0728fb10236046400a8101005a3fcc43188e502c246ec0418085001a3ee47e1846507a21b045bc82770e760e3c3e5416181ce3f041228160833f06fc7db80e71f8200840138fbd033e089c06c80e3147a3f147dd8b33061e05867e586c502c1089e7de80e71f82040405b8faf033e3fcc43188e5232a06fc7db820b0b2603947d8811900a6005401691bb214a00347dc8465062a1b0413b839926be1fb452a42058d823da20dfc205037e3eec0738fc1044e3f2c3688273016e3ebc1058593002a04040b089ed237509ce0738fc1016e3ebc080830d06223ee47de838304e63fca113c1bf1f7602dc7d7820b01ce3f042c980e51f6200540808313048a097488691bb051a05ec1bc83831f663ef407c8405038a089a12ec0e51f6200bc0168083010a3ee412e8fc2851b06fc7dd8313048a02dc7d7820b01ce3f042c980150202102a0dfc0b71f5e082c0738fc10b2600540808a3d037e3d7c0078fb305663f2c146840b83024432146c02d010602147dc8fc3051a1ce48ee42b3947a02dc7d7820b01ce3f042c980150da2525c089428d81ca3ec40738fc1016e3ebc08083bd07a23ef41c18ff3246e4bda0dfca3d037d097628c873905a6072c26541bf816e3ebc00a820b11dd044e98390c508c90396089825d1f9603947db80b71f5e080c00a8027062609140df94ef11de3d7a0dfc25d1f9602dc7d782030102039c7e08053002a13dc28c851f0a26215c7e18fc91f8a2394209859309061172089c0b71f5e03947db837f1f76044c0728fb701ce3f0405b8faf0042009c0df84f709f62a3c06b93ad1ebe258c7d941bf9f7606fc7de8a3d04ba3f2c05b8faf040602040738fc1002a04048dd85870b2616347e48fc70a3e208433f8662837f044c51e80e51f6e02dc7d782030102014c00a91df01ce3f0405b8faf0042009c27b84fb01ae3f1407b93ad1ebe513c7d94113947a09747e580e51f6e02dc0dc8e8f1f5e080c0738fc1020200bc06a831f06323ef47dc8383078a044c0df81c30a0e140427d86091f923f0c7e284cb0f0e19948e28561238509760728fb7016e3ebc101808101ce3f04284825d05663eea12ec28d01aa039c7e080e51f6e1b4405b8faf0406040418683111f723ef411b9315078a0e0c78285870b1a25cc12e8fc91f8e223c07188671f8a518c0e1428d81ce3f040728fb70da202dc7d7828d06fe0582146c0b71f5e03947db837f04bb039c7e08509016e3ebc10180150102014c42a916f01ca3edc368822984ba07061198fb482c3039c7e080b71f5e0404010802701b2038c06b8fc50a2214347e492f91f8503960738fc1016e3ebc0808021004e00b4072816101b2038c51e8fc51f76))) (q (ReplayFast.packedGroup 6 0x5ec0d08fc706f61fec24f83b70e3601ac1258fb481cf00540b981710b0e16c41bc8fc9281a25d444883bd0c1201ca072cfaf147a3eec1878fb705160c4c7e586c7061a3ee48af9185107e224c88083111f7a038c7e280af030a332c9718587000601ac24b947b1f7d02ee05d82a8818703640718fc507de28f47dd8b331f9625ac06b8fc10a1a019c2098fc281770fbc51e8fbb01c63f1406c827900ba0c3c150920b166625ac7da8f5f0a1a3f2c7e0803901be3f0c2458fb30826019c472884900d6528c0cb8faf0b923f1a05bc05121563ee47da8083060600e48c4407985ea21da039d15b1f61019e245939280c703f459940539ebe02cc05f80c100c60fbc0298313244d018e02e891c80a73ecc7af8fbb004205fc05980bf09ee035c0298fb700c63ef4039837909a2019c333867d261e2b7c10e8fc70f2a000c43f86df10863f042458a2a80cf0de47d98f5f0042055c05f84f70cc6198403385870fe618242ae81031f62509c42d886110ce233c45681c324a20ef47dc917b05aa0a6492040739ebe05fc38b406789ee198c330946f1f8614047e086df0b3e01cc3ca40639f663d7c0298fb709ee00840ab882100c6198ca4f806728de3f0c2808fc10dbe167c93480739f8e06bc9b6882b03d1019e27b88210cc6161c0bf80b302060da44b440639f663d7c0bf815709ee19f4120930f1f8e06bc93d86df0dba3f0424585010b1a2b1c7e18d490b79014e05980bf018223ba010c31d063e3edca278fbc802b009c010802f016e3ebc0738fc101ca3ec408c811b002a13dc28485070a0213ec7e58fc91f863f1430f84cb09861cd43e5881b21a651bc7d9867d04823f1c18e8313063e060c7db8fbb1f7a06c4a278f5e802b03947d880b71f5e00540808021004e05847e4806300f201cc7e5825d0a3e035c0298fc5275a48d407b8fb31f763d7c0bf945e80a701e40b08fc900e63f2c12e819f00c602dc7d780150202014c7d981fd0815014e05d807900e63f2c12e81611f92067c03180671f6e039c7e080b71f5e014c00a8021004e003c75f94df1ebe3eec93680c311c623948b78849056a056403640c381ce3f040338fb729be009c01080731f9605847e48ebf1f7602ec0078f5f20961b0405b8faf002a014c0318079033e0974936851f01ae03947d8802f200211747e180130c3e088c26140bb80e63f2c0338fb702c23f24010802704f202ec7d9800f1d7e3d7c1418fba817701e40398fcb04ba05847e4819f00c6039c7e080b71f5e0054080801b03fa3b7c05d910c80e705847e48079033e018c0728fb101ce3f0405b8faf002a040400d8021004e030c7dd92351f8a059c13c81bf1f6607f476f8f5f29de03d428b80731f8605ec042910c837f059c0338fb7001e08420b3c07902c23f2401080e51f62030c7dd92351f8a039c7e080671f6e1b440cf8063016e3ebc00a811303fa3ecc00783908187039c7e080671f6e1b440b08fc900f2067c03180b71f5e00540108027292e044c0fe8fb3001e4bec7af94951f8901e603180671f6e039c7e080b71f5e005403c816701863f2c36895211f7a0c4418b8fbb1f72525ca8e915f1f8a225c47293d113b23f0c8668fbe82cf035403180671f6e05847e480e71f8202dc7d78101015e038c51e8fc51f760f04189830d02ce3f2c7dc88610da23022061c06300ce3edc05b8faf002a040418f83191f7a3ee41048383244901e603180671f6e05847e480e51f6202dc7d780150202187c7e1808500f2030c7e5831f1f7a082490140c380f203947d881611f92187c7e1860900c6019c7db80e71f8202dc7d780150da254849098fbd0e4e0c5c7dc407981aa018c0b08fc9016e3ebc08080af01c628f47e28fbb07820c4c18681671f963ee442d88e90185018e0338fb702c23f240738fc1016e3ebc2c3858d1f8e018c0718a3d033e3f147dd80d50cfa0f04189830d0cba3f2c7dc86d128021bac061406381ce3f0405b8faf0b1a3f1c2c380671f6e05847e480e51f620054010802700c607f41048fb31f7a003c1398f5f1f9601e497d8fc529be0a1c8f140798d02032406a865d038e08b2031c0b71f5e019c7db837f00c63ef40738fc1016e3ebc2c68fc70b0e05847e48015020206fc1138fcb04ba09cc4aa8efa80c7039c7e080b71f5e161c0338fb700a600540808383037e089c7e5825d235a213c77d91bf04521164565817b00ce3edc05b8faf00a6040400d827904a620d40318078845302dc7d7801500a646b48df806704523eda113c1bf00ce3edc0738fc1016e3ebc02980150da2089c8d691bf0451089e0738fc100ce3edc368875b02c23f240728fb1005e00840138083010a284c7dc8fc30a2e187c26580d70a761cec59241bf80ce3edc0b08fc901ca3ec40738fc1005e03540df8083010a3ee47e183190c3e132c7e586650e761b445928a12837f06fc7dd80c900ce3edc05b8faf00a60054080801b235a3bec8df817b044e3f2c18c8fb9243609e414180731ebd089e0738fc1002a1b44a4b825a837f019c7db80e71f8202dc7d78053002a0c4c1868fcb1f721b44041916b280102ee0bd807980f23d7a033c1611f92019c18a8fb9063a3f2c0418015061e3eec51e80b71f5e014c18d8fbd0412215c43280c3126a21f442a88cf01aa040405d8fb3081608242c3865d0cce08740ae83f88187) (q (ReplayFast.packedGroup 6 0x27a419540b981ee0fbc02c86cb0d8a3edc7e5831d238d01067e080411f5e00ac7e280f704f20fbc02c81070172020c0428a131f723f0c28680d720220c6437341078a0e06c47e440b9801e3ecc05c8fbd05fa015c07b8a3d22d2229416c87a10f32366c7e540b981ee0fbc9248fcb0d8a1e7417f850928a20b62020c04100563f1419082a500b203dca4c827907de003c7d9831b10ba035c7e4851310e23f2a015ca3d04f20fbc0078fb300b202e47db8fb503123ebc0fe818100563f04a2d810705020b847e58fbd0cde01c42c5402b8f4628f40078fb30056087443f8883232a22b4899897d065a1e847dc8fbd05aa3f2c11c90b710ee53147d8402b801e3ecc337802b1f910b860078fb303123ebc0c0848315590a0624184fb043a1494a734189801e3ecc05c8fb70f4609e400a827b05c205c4a8f838d1f7a0bf44be8281115e3f0448084fb03110b8613d800f1f663ed43d18a3d04f205ec0d18fc709321fec1708fc1283e23f447f88bb127e22b41dd871f04920cb2170cfc70932148c0078fb300563f2434684fd0402340c51a8a3122ba3f2a05cc7a304f2003c7d9801505f602e47d7827b05663f0416c88af120250bc7e3849929ce25fc7e485b102f2174c0b942d9947a0caa159c2fb09f6120c36594e711fa46ac8df928881730bec51e8279001e3ecc0fe80b91f8213ec24191e68173003c7d981fd05f601543d18a3d04f202e41598fc723de13e427e88be856702e40078fb303fa0bec02a87a3147a126486e83c71f9102e60428fc301023ec40418fb90172003c7d981fd05f628f487c93770b0e1b044f6952106f24e1c7de4297947a0872146c00f1f6608047e493f1032b06c40ca8fc68517146442942819f66038c291801502e6169c2d88fc71f921a340ca84fd132a26448bb427b801e3ecc00a866f0ce64cc47e4425d89f611e492f4253801e3ecc27d851f1f92120c33794e684a33f047db8fb5046609447e59429237e22a478a425185f60c8428c8fc30a3e3f24241808501c613dc06a827b1ebe00e416c902d049708047d9421986423f2c28f8fc900ae038c27b82391f6a3ee417c824b0f460862125c0d504825062122cfbb0f46148c51e851d0a2a3f2c3d78fc3048a08e47da8fb905224eaa122c5151f86021428d8fc90a3a3f2c3d184f704ee09c413c8241142e457211ec49d04790906105820d2a3508f6028808505fe13dc898902d09a600d420c90fc833f04547e484fd01c63ed401c819f0a3a14547e58fc3093a0a5c3cd806924c220fc4248fbf10b2240420c85330cd63f1c23985870b4e166c2d28faf22ae082c13b83792a0d045628d8115033f0fbc10b4115a7123f1c24d851b00ba01447dd819f08ee16c47c48faf27620e0441f884310b208f408a8fb1011208a406b423d81c60c6c18a831d1f7a3ee47e58209010635720cfd3891f8e126c0718031081a10642108fbf1f8613e40cf827927ca178c7dc8fcb0f3e500a0cfc4191f7e00ec2108fc327123f1c24d851b01c601a4930879f1f960c740cf42178022482a030cfb91f7608f47de824b1f7608f47de81912a3e083c1bc8a3d00a2018400a917904822aac1e28fb1039a075410b8883115a091211ec2f901060644a8f8379147a0e347d791a1287e13dc1bc883f108a2164440815f02ca087411e85870cce19141ff86631f91092e0c88379147a0ef497b88cb108650fa122c9cb1f69090613681ac802303e47d981911f6a00e407c8fb301fa3f1403080d9002a0904a5d90ab04f200447dc80651f96481c424849d0f363ebc480897f25ba3f22120c0fd1f8a03e47d9951f06f23ed402880d9002a0a5c24e806d107e21144219109110222f41208faf071a3ef48d283f51eda3f1c7e48d5d23b63f2c1368011214a37d2120c0d901fa3f1424e8fb5052e01b441f885901f23ecc1bc8039240e461c7dc8fb104a24f9411c8fbd066a21da118c23123a23ee2114cfbb053a089c42288bd00c203240cb827506f24692113cfb50072036451580691f660a3c07c8fba844700542c3858d1f5e0e340bc421185060bec51e8015108646fc03682b502f64ec41bc81708387148c14182fb147a1b048fc91671f8506fe7df803b09360a0c1c99261255906be7d7820911f5067e4248901107e235427c90d91f7e134c01d9261082240bc25487991ee23f2a0c1c489092a26e20b3d0db1f7d058695e8fb482372d647af40b380b6037c7d98061147a3eec0718fc5016603641f780e5166625ac9138fcb1f823f2408d829f10ea19c208dc0150b0e16240b981a11f8d04061f78a3d1f76038c7e2806101ca25ac7e0848b016602c47d788d70202164c7e4922700ba0a7c7db86cb06fe17a412d410191ae3ebc1f78a3d1f76038c7e2806101ca25ac7e0848b016602bc05881011f92489c288805d1f6e0e1436594f929ee024a080c8d71f5e0fbc51e8fbb01c63f1403080e512d63f0424580b30202030c45c805d1619040624588e111ca4404424945900065352072cf5f01be3ecc51e8fbb01c63f1405980d9002a0354189830f061a3f2c7db8fb90d8e0a2c8af889711ca03947e0848b00ce4f3c2f48413081e161c0bd8fc31f7e05cc27293b10d0e150a072cf5f147a3eec1878fb705160c4c7e586c7061a3ee48af9185107e225c4a18893124a233445e83111f7a037c7d980e501ce) (ReplayFast.packedGroup 6 0xe1c6de8662832b07f424184fb00ae06548c18935001a024a0cac7a3237102e602a8fc101ee3f1424184fb01ea3eec06c80cb019201dc36083ef001e3ecc1c282fb032a0aca03bc0551f820fbc0078fb300ee3edc36580b90192032c06c80f501ee0e147dd8fc505660bec27d8483032b09ec7b590c8817301547e080771f6e1b2c0208fcb07de003c7d98059017206247dd806306260a2c7e280d71f8613ec241851f08263f2404990df12fd06267db805500823f2c1f78059050a062406b851304a23f120c4c28500aa3f0436580411f96003c7d98319063e3ee47de915f221e25f205cc0551f8201dc7db86cb00561e6403d8fbb050a2eda03dc0411f9600ac189834280ef01047e5802b001e3ecc84293e50bc6547c7dc801d1f6a01dc04180551f82015c06c80f501ee3eec7e282f905ae0a4427d8bfe80ab01047e5802b00aa01ec7da80b91f6e24542f140b980823f2c5e08fbb00aa03dc7e287a31f6a0a440078fb3017223fc456897d1f7a23f48df807b019228f428e82fb04661cb419382551f720b541bc912714e2101423a8471079e263205cc07b00823f2c5e08fbb00aa03dc7e287a3147a147405c8470820f54047d7407b80823f2c5e08fbb0d821b7c7db82fb050a01ec45491bf0382095a05cc41908423efc7e1848f210101ee0208fcb17823eec36f8fb7050a0bec02a80f71f8a1e8c16c405580823f2c5e08fbb0a3a0fbc0078fb300b2035c17b831d06320c7c7db8fb91f7a0a1411b80550d82095c8df88a9294e3ed202ac00f1f6601047e5831f1f7a07fc18c8fb901062f047dd831d1f6e0a1402a82f7147a00ac03d8fc50f4625f445488a5237e24d490d84f909fa0e0c7e18fc91f5e10841ee40419f6a01043628fc10d8e3edc360802b0172032448a8270817300ac02086c10d8a3f0436380b91f6d03a616b8326817301dc9c8940480f703dc468404180f63f140208fc1005602be86a8fbf08fa00ac86a8fb527b20a545e18fa5178901ee0208fc128b63eec07a879b00564e8c7da82950679010601580410196143c28a8fc51f8601ec9d18fbf09de134c7d293d9091e37c203dc0410a1e3f143cd807b0056229c9c88fb680f7003c7d9851b1f92143c7e2866f005601ec5f1882f17b101ee28a8fc30a1e3f14065802b27464f6427784d31f4a2f32020c041124e01041f780f52416229c7db404187de01047db807b1f7603d4905407b805601047db8b93001e3ecc0578fc901723ef40ff807b1f8a13fc074407b805603dc03d817b036103a63ce83210eb600ac7e287af136626c48ae40b98f3a0c843ad802b07de003c7d9831b10ba09bc7e287af2a3e3bc427f80b8815f1e7419083ef19ea1d6c015800f1f6601642858201015e3ef418d80d704de03dc7788fc50f5e02e64d9915c815f142ca28897c8083003c7d980411f9202e47de80e91f761e74057897c81d301047e4800f1f66080428583ef19ea016407a92111f72457ca228893112e038c49288d31f8a1dac84d87990e4e15247e1866725a651ca05cc50b07de003c7d992c91f760c44a77404187de33d40078fb3008202fc0ff81fb1f7a3ec47e893f280830fbc67a80411f761e7416c80af915246fc3bd404187de33d402c80f5242253bc7dc83111f7a0dec8af8893119a223c47480f50056005444883fb1f620ef48ad86090c3e3f0c28294b912f500ae1f7805904f200ac7dd82a11f6a3edc02080b1015e038c7e280631f961b1ca158893119a02e44b583111f7a0dec1fc40b984f200ac7dd8fb505423edc1f780590082038c7e280631f961b1ca158893119a02bc05880f5001e005405c921129de3ee41888fbd06f622441f88fb1077a07e40e640b99f8209e40158fbb1f6a0a847db83ef00b201040718fc500c63f2c363942b112e239400a850d0a223f0c7e493d112de161c7d780e902e501060158fbb1f6a0a847db823301ea09e41f7800f1f66016400a804129de13dc05c80bd1f1a0c241838fc51f963ef45e0828b0a3e496c7e08fc31f92120c209866f01262384471892522de09641bc8b950c9902e61f7802b1f760104a7784f705423edc13c800f1f66016405c8fcb00c62f0428f8fc51f823f2424186cb0402432205cc3ef00563eec02094ef09ee0a847db80551f6a09e40078fb30d8e50ac8df80b9235a08047e4851127e2146c7e28bf71f8d02e67db86c70eb602145098fc30a2a1b9a020c02b1f760a847db8279001e3ecc17b831306220c347e58fbd1f721b1c0ff944509fe142c4648fc5032a3f22015c0b91f961e741f7805900563f1407b80410a1e035c17b8a3d064209e47da81071f6e40441328fb905da0a3404182d725ae26d48d8875f1825041e3ce82f7147a003c7d986c70466095c88891bf05ae22a47dc897d062e3ef205cc3ef00b200ac7e280f70082143c06b8321063a0a92020c02b1f8a03dc51e827907de003c7d98059002a3f0405c8041020e3f2c28980d7063a0c6418f8fb71f723ef4041823722be07fca1b88930a02141c4408fc31f92086c0ea9461233a3ec2083c0411f8200ac7e28279001e3ecc3ce82ff067a18440bd81b11f92080416c91bd052d01060158fc51f8202e451e82790cce01040bd86111f7e11f420781071f961e8446d9392820f199c05c80f7147a0fbc02c851301ae0bdc18e83191f6e3ee48af91bf1152)))) (q (q (ReplayFast.packedGroup 6 0x13e47e58fc3011a43c2071c0571f82017c06f8fcb0a0a3f0c8cd84f7004601a47db82fb147a003c7af828300b600840d78fbd2742194487c40df81663f2401180691f6e0bec51e800f1ebe0a0c02d8021035e3ef402b8fc100be51f2059c02300d23edc17d8a3d001e3d7c141805b004206bc7de80571f82017c27e850b0a063f147e58fc3063e466a010c05b1f5e13dc02b8fc100be008c0078f5f11923f2c0598fc909fa140c7e28fc323364ddc010877924763eca059c8c91f96016c7d780bf00ae3f040118a3d001e49cc2cf8fbf01663f140298ff9277d02ce0078f5f017e015c7e0802300d23edc27c84911f86070c875405b80ae3f0402f800f1ebe008c0348fb70506005402d817102e60de42d685a70b623f1c7e484fd0a16140c7e28fcb1f860fbc210919b093e0c647dc921b230a20fc68292f5006a3efc4e68c5d21b5016e02b8fc100be003c7af802300d23edc1418a3d002a05ec13681790b4e16c47e38fc909fa142c2818fc51f963f0c1f7919b093e47549248319107e3ef495a8fb880af005402b80bf0166016c2c3817304da05e206dc379002a05ec0ac921c80af003c7af8023147a01a47db82fb05061b2c02b40af834205ca02dc0b300b6036c28085071f8602bc7e440db804601a47db82fb001e3d7c1418a3d01871b2c08940af815e3f14288800f1ebe466c061847f29d251042a140c3804601a47db82fb001e3d7c1418a3d23c63f2c18c86cb1f72457c44b918511ca20fc22f80071a0902ce01180691f6e003c08d40af804601a47db82fb001e3d7c1418a3d090a13ec365883280ef46ac12e406980ee008c0578fc5062a3ee417b8a3d001e3d7c24e8fb500720a3c16b916300d102be03b83151f720c747e58023147a003c7af829d0f3a3ed496b807b0e421c9c4548fc310862aa497a8fbe80cf019c7058aa880ef008c0078f5f00ee3f0414c80ae80ef01dc7e2805d0a1e0fbc06b40af801e3d7c24580771f8a01740118a3d001e3d7c1f780d70a263f2c171944880ef01740118a3d0642003c7af805107de0a743d1849d01ae13dc03b82451f82516c7e582190a3e146413b8fc91f860de41208085015e3ebc1c68ee51f7902be2c9886f2002000c472884900c501de0078f5f093a008c3d1829d0a4628f41908015015e3f0436f851b0a2a11b47e587af1f923f0c5e3826704c205e403b823c815f1b0427b800f1ebe127401187a3147a516c7e5851f0a323f247e191fb2356239447e884929ce25fc8ea86671f6605ec117407b85f203a2011c0231f7501de1058fae80d71a2c7d9406789ca1512031c4850bd901562918491099e498420885ed0eba20fc46a84a8808354447d9402b893619ac95985ec8047003c7af83ef00461b04a70802b1f6e017410b8fb500823f043628fcb00c601ea020c30f001e3d7c0cf84548057008c1f786c70d963f2c7e083131489008e011800f1ebe017c7e0848b146e008c02f805d00b64f6c4d3802300be01740078f5f1f82122c7db805b13ca3eba011c00f1ebe0a7c0208fcb07de003c7af807700463edc373830900aa484406b8fb901ca0c44041915f1f7a224c8df9185119a249441f802b00da05ec0738faf276208241c188c904fd00ae0078f5f092e127c7df8fc724e623249e38fc8804701dc0208fcb07de003c7af8015241613dc0118fc1091602cc7e2850d0a2210e47e18fc90826019c472884900563ed401c80af00d6040405dc17b02e100ae0078f5f0826019c4728849010a122c1878267048200ac41c806b01be05ec46e40b381c602bc7da402389ee0c3c1f7801512d6146c28a846908da3f147e48fc3016600d487e826b004502ce042800f1ebe0c3c1f7896b1f8a12743cd80e300a217b493088471092210c7df894112021c7438c897f0a6614c43fb86ab1f66199c33584cd08923f1c2bb860502ee06847d7820b205a35741828fbd1f720e1c1e7840480ef0fbc0078f5f00ee3edc10b830f1f6a02cc0578fc112d6067c7e240b3801e3d7c00a8101016605ec9968173032e1fcc7e3859d017602e68ab8270815f003c7af803901b63f0c286807b877e3f1203bc0411f960fbc0078f5f0612015490880d71f7203948af9185107e01dc7e0850900ad01de0078f5f2052003c7af820700d1015618483ef001e3d7c06a84f700aa015c7e0896b1f8a1e6c0e086ae80af122c4194055801e3d7c00a8101018602cc471817b22de4a140b8404187de003c7af806306263f1406b85191f8614747e091fb11ca212424e80e3066500ae00788751ebd003e02c83ef00823f2c03b800f00563eec189807b0eee035a015c0770d8201547e0802b00ae02bc7e24057801e01dc36080551f8201047e583ef00b213ec24187a303120c7406b851904a63f0c47e84132771003e07a8fbb053601dc0208fcb01723edc36e86d701ea3eec07b8fc50f4601547e0848309f61b040078fb300ae3ebc13d94e711fa23fc8d588ad08c625f42c380939a0e3ef202bc0b91f6e03d47dd80f71f8a1e8c02a8fc1090613ec06c80770d82015c0078fb300b200540fe819529ce23f447f88f9235622b4049825d08c625f400684131f7e3ef449a8fc3008e16e46be419580ee01047e580b91f6e1b5c07b8fc501ea3eec06c80cb0d8201547e0802b001e3ecc333866f1f92065417c82fd1f723ef48948821293e) (q (ReplayFast.packedGroup 6 0x3f1c8ab94131f9209dc9d3827908d63f2c019850b006a1e74015802280ab05ec7dd800501b2003c7af8055107e50fa02ad183004205b40bd8fbb0b0e003c7af80551f92141c02b82ff05f23f2ca828fb880af003c7af8fbb0532226400280c900ae3ef400686c1215609dc1188fb4801b141c8c1800501b2003c7af805108c61194242800d275a092c49a40578a0e460c00280d9001e3d7c028820d126a081405b40558042161c00280c9001e00542d585b325ba455c9d694df04ee13ec36084628043001406c800f1ebe00540bc817302f601547dd80211f6e0e347de82fd053250fc41f8847221222b41918fb505aa0bf41bc800501920b5c7dc823905960ef41f9402180423f0436580551f760bec0078f5f050600540bc817306f2001412d9185107e3f5202ac0211f8200540bc817304da05ec1bc800501b2003c7af80fd1f8a121402a8fbd071a3edc143806d107e46145174055800a00540bc817302f60de406c800f1ebe01547db830702c1015600280f91f6607fc0108fc1001e3d7c07e8fc5090a00540bc817302f60de406c805100221b04a3c8fc32846188441f88431f9644247b68d5c804300540bc817304da05ec00280cb001e3d7c01080af250e015407f92232919015600a817302f605e400280d90196031c0078f5f01fa515c7dd90cb2012485c17e86a10fe2024c7db4021802a05cc002800f0042008e9d681b6804300540b98005001e008c0108fba8047003c7af8fc70936148c00a817902e609b40bd8379000a036419080ff044a0a640368845109222f448094e70cd63f24885936d0772173c2ed8d98804303e40db4005801e3d7c00a802300ae3f0402d8fc500e6001428d851d1f923f2c100820b1f663ebc0108055015e3f1c24d866b0bd5015603980571f82001428d8fc9041602cc7d7402180e6015c7e080050a363f241058faf001e3d7c00a817b032e05cc2d38fc6800b015c7e0800f1ebe01a47db8073000a3ebc1048fbd00be4e847dc80bb107e461480c4005810a016c7e2802100ae3f0402f802300d23edc17d800f1ebe0a0c00a817906f202ec41f91852436095412d8fb9000a1b0404590eb24ca035c7e18fbf063201547e540bb810a016c7e280571f82003c7af802300d23edc141806b0d91021602d8fc500ae3f0402f800f1ebe008c0348fb7050628f40428fbd27423ee405d86c122be461441f80db0b4e3f1c0cb926e81b7003c7af802300d23edc141805b1f8a015c7e0805f010a3ef49d08fb901761b048af9185107e01ac7df80731f5e080c1058fb11f9202242d4859f01ae2e4439940bb810a3ef4039805b1f8a015c7e0800f1ebe008c0348fb701663ebc1058fc90b3e3f1c86c81be8167016c7e2802100ae3f040348fb70046003c7af85a70b623f1c7e4849b0cd6084447e94e6810b01cc02b8fc104120834083407380b63f1401080571f82017c01180691f6e0bec0078f5f050628f40398fb901663efc01d849100d640b441f8085001646147e182550a2a4e841bd8fbc8167015c7e0841900e63ee4045805b1f8a015c7e0805f004602cc23893a101ae11bc7de8319236502ce02d8fc50042015c7e0800f1ebe008c0348fb7050628f428e85151f963f0c3cf8085016611cc36080bb224a3ef2059c587004601a47db82fb147a003c7af80510042015c7e085151f86021442b88d312560a0c02d8fc50a3a3f2c3cf91b105aa146c7e480d500e63ee482f87691f8e1c842cd85a525d101ce02d8fc50042015c7e0802300d23edc17d800f1ebe0a0c51e8051010651149ea91ad0d8224a4421806b1f7e10649bb92bb1f863f2c393927c80d700ec24885ec80b7008402b8fc100be008c0348fb705f6003c7af8283147a0144287805b07de035c18c8fb9010601ac8d6944510861b0497a816680d7016c02b8fc100be143c1f780d7063e02ca02dc0571f82143c02f800f1ebe008c0348fb7050628f406f80b327423ee403986c121b63efc01d805b11d6210c8df806501b6486a02dc0571f82143c03986c108e21034804805b1f863f2c02f80df01664e847dc8727004212a4266927501ca3f24100806a81cb16c43418f7a81c707f47d9407380b63f0c7e580571f82143c02f80df01664e847dc872700d23edc11b802100460bec0078f5f050600548af888f112e46bc47488d3056e1d9c1de87990a8a13342558609037a01ca06fc05b1f86021402b8fc10a1e008402f802300d23edc17d800f1ebe0a0c51e80df288a02ec1fb40df804601a47db82fb147a016c7e18085001e3d7c028802100ae3f042878283042a1b0486d900903063efc7e3803b0b4e46247d7817b02fe46d47d940bb8042008c0348fb705f6003c7af8283147a014400a90b5214e00141bc8383231202ec7d740b39f7a143c104820d03fe3ebc7e48fb30b624394341924c80b7015c7e093770d8201a402b8fc100463f2c02d8fbd00423edc17d800f1ebe0a0c51e90f90b0e54847d785a70b623f1c7e4820d093e4a4a033c00f032e3d7a02dc0571f821084287802100be003c7af802300d23edc1418a3d27423ee486593770d82019c8af95151f7e461401d883f1a0a12547e385a726163ebc1058fc88043015c7e080211f8a037c0718fcb0a0a4ab2010c0b31f92008c0348fb705f628f40078f5f0506016c01081af1f7a015c7e0805f09fe) (ReplayFast.packedGroup 6 0x3edc0038faf001e3d7c0bf8021000a03fc7dd800b000200347e080d900ca00440018fbf21b651ec3608587233244044b4402b9f6a001c7d7800f1ebe05fc0108fbb0016001406c80c922a220fc4238899115a00ec7dc94a700563ef201dc847115a20fc47380211f76002c000800d1f82001406c90ab216e1b047e5879d064e0b5489187210ec9008e4938021800202fc0038faf000a03640078f5f01fa3f14009c0131239002e00080bf000e3ebc00280d901960324062800f1ebe0de40058fb7004203e47d9817f070a45ca010c00106f2002c7db802109fa3f24291800d1f8202fc0038faf000a0364063800f1ebe3eec07f8283299645cc2cf93b08043001c7d78005001e3d7c7e293ad01fa3ecc4b18fba80170de40068fc1017e001c7d7800501b2003c7af8fb500263f149d680fd1f663eec0bf828f22a2002c8cf8061107e040c456885902ca161c01084d51f95008600280131f8a03f47dd93ad1f6600347e0879d0a1625f47e485af1f79004e0068fc1001e3d7c27e84ff1f923f2c36f8114801b001c7d78005001e13ec28485071f8a4eb4004cfcb00a63f22000c00f1ebe52bc0038faf001e3d7c0c280071f5e002407180090042211c456883f1132001c7d7820b1f92080c7d8800d00463edc00080131f7600149d68fb500763ee411c80788077001406c939500f61c843cc879f27363f2a015c23523a100260068001000a03640078f5f00a2061a000c0071f5e001406c80c9001e3d7c0418081016a00040048fb91f6201941e8883f10b2499c0af4023800e3ebc4538fb50466008c41f918506fe0952011cfb5001e3d7c01c88a7000e3ebc00280d9030a0192010c005000e3ebc0fe8fb3275a082c7e480d9001e3d7c771806d1f7e537c24d8fc124e63f1a009c0071f5e001407c8fb303fa03f47e280d90196003c7af8051126a462441f8003007601b48868fbf090a161c9438fc0801b001c7d7800f1ebe00140068fbb01f23ecc0bf8fbd01b23ed401c94e11b5a0194004889a801b003c7af8329001e3d7c43a80071f5e3ef4104800f1ebe014400280d9001a468a008c00f1ebe00ec008400d801a3ed2008c00501b2003c7af801500d601949d68040801b3ef40078f5f000e3ebc0c2800f1ebe00240038faf0412001406c837d0017057c8b89150800f00140078f5f000e03e47d9819100aa00348c28005000e03f47e2802101b2003c7af801306f21fcc0088fb7005609e419a921b00463ee41ab800b06123f2c89387cb29e216b47e0400b80223edc006918500260de4015827924363ee40028007004600843f9805501f23ecc06c800f1ebe014412a800b126a52f40fd884c805700447db800f1ebe0a1c0154055800a544c003402b80223edc0098379001a46148848005000e03e47d9921b1f72008c1de802b1f7a07fc18383fa805700840b68005000e03e47d983d1228a07c40f7882d1765008e0088fb7001a461400983791242001400380f91f6603f47e280210b0e03640078f5f1f6a4af4a439513017a0c247de8fcb1a0220847e4866f0c9900460078f5f000a001c009801104ce00840b68fb505262a32009c007004200140078f5f00263edc00887ef0045004e00a8171000a001c07c8021001e004c0069183000a001c07e8fc50042161c0078f5f090a13ec3658462804700540b8800d2306001400380fd1f8a00842c380c9001e3d7c00886c11f6a00e401194130b5a3f04a8993a8804700140078f5f000e004436080fd1f8a03e4010858704f24bf4009c1b70b4e3f02006c005000e03e47d980fd1f8a008406c800f1ebe005441f800d1f6e00443f780131f8e169c2ce8fc122ae121401191cf2a2209e40364023800a001c07e8fc501f23ecc01080131f8e168c7e4866f001a3edc43e80d9001e3d7c0c8951f0439004e002800f1ebe001c41f80fd1f8a126c113400d907e003c7af8287000a001c07c8fb301fa3f1401080d9001e3d7c0068fc70b4e3f04242819100d9003624d819300d9001e01080071f82169c7e38fbb00463edc17d800f1ebe0a0c00280d90026126c7e293ad001a3ecc0c1888103261b0477040138042001c7e085b11f92169c7e3800f1ebe3eec0118fb7042221fc47e800d1f8a13f433594e6801b00840038fc10b623f242d38fc71f76003c7af800501f63ecc0c982010cda0a5a003cfbb00463edc17d800f1ebe0a0c0108587000e20fc8c19185001a1b2c12b801308bd0036003883f1f76008c7db82fb0042161c0078f5f09123f1c36585a3001a3f22003c00f1ebe3eec00280d9002a001c0b8817b287d001e0078f5f1f76008c7db82830042161c00280d906f2001c7e485a31f8e1224033806c800f0bec0078f5f05060014283802b04023ecc9d694df00c60ad400392cb112d00ae00280d90185008e7dd80210b0e001406c800f1ebe014400a802302e20e347de82fd053200ac7e08055107e50fca1881911f923ecc2838241275a537c936800100c501560158fc1001e3d7c7dd8015004605c414c838d1f7a0bf40108587000a03640289183091601541148fc723b63f242838241296d015600a817100421fcc2c3800f1ebe1b04133800d1522476c7e4402b802a008c0b8838b00421fcc00280cb0b5a4b3408b40239f76008400280d90192031c062800f1ebe00540b680551f82169c2d685b50b62))) (q (ReplayFast.packedGroup 6 0x41fa08dc5c308a6373414e811b1b6e1f64321828d1b2d046e2298ed50fb2154c3218597122224c471c811b1ced0a7676d8f2d1cfa38fc29384a51c050a362a98d3505190a5e02f85f308de033c14d851b019603542398d5f0f861f244138823053a160c023804b052d018e321852700c50a5e3e387c30f921b941c39305080a0f3c9d941a78be611bc87c851b264e11cc6af85fb0f86069c4118e191df21c2481a8ee8834f017c2f9846f019e0a6c02f85f321f2432c6af846f019e035428d82970be643e4237851b264e032c06a87c900be160c14e8447034d0a7606a80cf1a1a2734202429b825e04fc01941a78bf617e42bd844d008e012c14d806d0712069c11681ac853710141a88234852f4c9c2fd87c30f92448414b80931a1a273414d840510450a6e70c8ee90e123be214cc16924f10a5e2bd84ec83c70f9c0f142958c6a0d9a148c4b526f90a3e3a682e4851b18c44d041c381fa070a042c7ef01090a2e15091168513066c88242858d3e4a42070c0e120ad0a0e2f9926a85031fbc833427f80ba404213dc5550bdd09ce3ab899e84db447464c425d8fe63c3a12dc7d112bd095e1ad8d0884a718e426f41eb821a07aa128c7d317f9092e31b932e848b18bc4c1424186b2327211ec70914d108e620c84230b0508de39e87430a3a531a076c0ed260508d66158dc08463155489d8f628453052c0a7804d26f1080e101918c844f187c12642258f8252b2034c0690bc21224240847b1f3901a60348225092a12347d04225a10e126c7cd406980d24222111c7bf0f8e039210ecabb04262d0a10dc14100a1086633a898b0c25085e32b949d14be4c9a10ac6371fad08463f287fe841b1f449f4420b8bf244e2104c633037622ca103c40107b1081628f879283ff43e427641fd87d21d4c4b2406980d242420c4c18921560f520fdc1271ecd078e093863d03c507c663a81e799f60e946f34199833237aa0eacf271e5e1d7479641c38a261eaa0e0c7430e821f1440a8622837f396c25f80d6837b1dfc97941b189724bac2b2814d009a012494c41af8e861cf418c8794820b041416e8fce833f1a5c50f419781f208ba0cac5bd021630d20c9c7e517dd0646164824282a301342bd911d02a102e61cc839b063602e20c4c31b04ed061e8a788732105060e32b89a482ff195c98041738aba4d120b3c0210f8a4d3a0b2c433020d058600586e482bf0ac4a85415b851241e20acd2470e8504965288e050862392a08dc6370ff9045e31685cd0c86479208acb0b07c22c9a089c05f1a15041e3e88af8820b023c16e902305be40aa081d2cd08dd0406016803115ae12ec22740ff83ea01240f9403b856200ea078c1111b5503a608681ce81cf012405340e5a59a11ca071cf0d0bf62bd206fc7ef04ce455465f816d12121f243e385bb0b7a340428d846b01ae3464188806f0545036e3a182f30a32505a06cccfb19e6256467540c785122c8a004c00923fe031c38486fd1e21031e8ff8f1b0d5647fc4ef40c380620b2c168831928d903063538020817f4cac35d40bd85860bca05dc143228902de2aa85591d1102d63ba9294816733741ba40af8d761f1c1ba40938886160a042c6a108d61b8a041c02f003e052a040c0810246049458f408196be0484654407b80f22d5c0908c9e80f3048c0928b1680e7190c76c406d86ae3252035c06b204206147c5406b832206047bc40698bc212447d140679e6a3cdc0f340638c621d2c2528a9b134101869a391650e79016e7bb8c0e80af0d2c3a483e704920f3415894c103b60dba02ac82715dd014e2aa92a080a317cc9a9404187d21d64526403b8e8e314201cc2c30e8500ae01986a705920082011c1492289008625c8742802b05241ba4013997a18f431c8e98802300cc8568a0c801f13b4279800d81e20292005c7c70f7e0e5a004d3bb277a523c71d4007809635f2002c78d0f2a14643a1400389664bca000c0071f5e000c3fc800b1f6e53840038faf001e3d7c0048fb302fe000400280d9019200547da80390b2201947dc883f0472216400681030769000e0058fb7000e3ebc0078f5f00123ecc0bf8001000a036400a80111f760be417e80031f723ef47e0823909164754006883f245e3ec2008c00b1f6e00040038faf000a00447dc85911f6900460088fbd00163edca7080071f5e003c7af80091f6605fc00280d9002a08e4006894b1f61004600280fd1f8a53840038faf001e3d7c0048fb302fe000406080bd01b20c2c43a8fcb00ca20fc0828f60801b4f0c2f28876801700240008015060e0c047de8fb900163ec40fc93c28017001c7d7837f000a53840078f5f00123ecc0bf80d912950026002800f1ebe03e47dd83290002001407c8fbb05fa3ef417c8fb905fe3f2c17d8fb7018202f40038faf001e3d7c0018fc1001220fca8485870446164c7e382731f91002600293ad001e3d7c07c8fbb00063f0424280071f5e03640ad400380020bf47de82f91f720bfc7e582fb1f6e030405e80071f5e001406c80cb001e3d7c36f90b7070e0e3c50881850b0e50fca84883e8003001c7d7800501b2003c7af8001017e008c00180132759000e000800f0042001407f80091f863ecc0068fc1000e3ebc7af802b1f6e000c41f8859230a43e49bb85870d8253cc4b44009800e3ebc00785050a060022001cfb30056) (q (ReplayFast.packedGroup 6 0xdf61618cc900710c2e05690450092160a114d045255d07060e083d1269d087628f91ea838312e401087410d3e49ea0c7d345253e1f140c740239b122094011418f897200848ba8626804720046c1931b004501de70385351c55008e414802306fa01dc2e181e9074615743f586572936060ca4e862308421454238877f26264e1c411407786fa063c32b8827004620a42ff837d10020024360869f0efe28ec7ae84490a823d547ac84ff08fa3d4418592f30eda43e44a880771ead063e41380090fd21dfc23e8822804720940c7847900460704486418f890e01640e0837d0aae063c9b6898108f2087434c8e411a1a2bdc3e587e11052181210ec47906fa155c4c0818f0b0607049b6802b08364c9c3298657104a18120e0c37d0aae063c2c1898108f2121c0e0821d045200ae02c844d269e072c015422988f20df42ab8981031e160c243821d045207049b685fb0876106c004877100c108a602c87e90d3e1dfc3e5835d06be34346be838307a618a210ec1c1090e0df40c7936d0bf6155c2c184790046110c02580bd043a37dc6468e2b183a092479c80911696072463f421d88f2008c0e08c631afe0ebc1d286f1175633a45948d808383016423c837d031e155c4c08583088e390423e8c9b26e9063e412882900b208a40c781c106fa26042ab84790c0a15f4026841b1a1a08740e494bf090a2d1210ec05906fa26042ab81c1031e18142be804d08f208a420d8d0d06d220041158f4b043a12e450486990f961fb48468c2d1e8508a60c781c106fa26042ab847910024c9c58e86290ca608ac0e5860506d23d2c1148351004608741c488110f950e2602c9246843b087470e418f83820df42ab84790fd6195ca4d9327031e01241c48487017a4c4c34f82c708710e2632b87eb258e49745318827294a352a0c7c0590cae299499387eb031e26042ab814b06a2299ca0392c7006649749ee8d4a83830df42ab8487091618a402c837d1302121c1c484790aae122c24687cb07a60702246c37d09162044993448b80b20df44c0813f08f2130414d8d0d059211f41ea44879002360a242c05912da0f6c40f93dc890317cc9b644778efe3ea205dc0bb08ed11f623c83ff19d220946c383a521fe318a23dc4351aed0df64018d7a86d30df41b44479900a34b205fc059017d11de02c94cf26720afc1e344759006431a236c43b0af9103e02c80a305e61144198833903ee103c29b8cc10966145c25884650766451415c4465805a0afc8ad40f981f20c341a1446381fa482a22fc54f0419105e0a3841726491176149828720c9116e2a7825a818f1824261405d83023e0a02cc05d00b20aa406389aa88b31a7c3bf8b2488ab28ec3e2934488a70b241ed436b809a0daa21cc7cb07a645ea21bc6592901108e21184371e261c3471844378e021bd4715442397922f843798be4882f1f242bf44158e7a1d0c18c917a881b14dc29e89f083b729dca9241d9881a270a0ebc1d703b6076480641d78002075c7f24413904e3112208cd6f0e0a350a207c08901ad10367ef81df03ae3f4a205cb651989101620289bf292638a438a8bde880b101471d91d917cd1016a4894930e0e2f221fdd035089d0fe623e8a0e87ef318c5d583af1b0d0fd63e787d11d410fce856858287e3177c74d43e199de36d41d48bb087bb0a6c2c043c5878a19721e6c7cb078f15942b18032878b20a433243c1970e1d2c5a943bf904a2d221ddc0390a324c721dcc3e307be2c821d8cabd076231d21dac8051ae50eb635382c10e7d0b8e1718b530c72398a1c9c56502390e4604594c8871f37cc72384331cd10e2e3218e1287131a94353829a870f0ae499342f985f243ba1c2cb6f0c7a18ec5aa43838d4a13043a2438181022a1c0938aa086ff03f42a4437d8b0e175c71085d1159d0dee1618ff086d3175c5748e110bce3b121b3c61d02aa15fa19ec7c30f8e1b92199c4f128ce13b2196c32d1cde1d6461f432d8eae1d54614432b8f1e30fc3a68f1686531a5412d410382061bb2193cda325410c962e685530c86244a191c35b24610c763a7874717024abc5c443178d2210cc12d41e3918623144838879123e26740f1866d173d0c5620c857c8613273401986a727cd0c1e755874b1c950c1628c84c286074bbc176430184e24f9418782ec85ff1d1c3a58c9685fb2a2c5728b63024232b217dc16f02390be66998fac85cb03344e682e485ef44740a942e58fe645b426b407b80f62b640938a9c82470b9499a8123024232aa172cae31512049c55142e38c6e18fc5ba42e19ffe24bc3e8842f0a4e1764083867b03be43ca16fc7d10fa6319a16ecb370c7a2cd216cce490e8e392a16bc0c91a02395215bc55d0cae526c3f592e70b750ad66328d9485674bbc151429fa15609dc18e8ff0853b0a34963429798de2adc1d68bb4851b168c973937e847737545248c6e834f38b477f85e715f9046e3e187c9154d017e2f987c700be1f0c239823b1ac9017e2f990f91abe1f1c39e805e81c7406c487405f834e17e42f985fb00be11bc067829b052e05ec87c846f0a3603540678d5f21960d1c3e4845300be046c89080931a1a273466e82d318b20a746f18edb0b860a7c14680e2853f1f7c695429d91e60a746d787091af10a7662c85c30fb2290c146c5531006190c2cb890f1232258485487250e52) (ReplayFast.packedGroup 6 0x7408046b58c621ad2284cd230a111da63e987ba8e2f1c5c6ee42538eb2094a3b3d00b017d1476691851c8a03348c2804765809a4a6a3b1c32f05451d8604d930c8ebf0bd417983f3865e0b4a0aac653098a05541f9474d865e0a9239ac01f25351cce04f804e8abf00bc235855e8e5b11ac383472b86a60c4c04984de8e530c4c1bb44ab880212aa393c4af14f11c7e130871e8e4b34ec63a4205840a34c2391c6a1133115c62ba85710c76153c728472189be0dc238fc2bf04851c4638884a68e3b1d1c5e74711857e1c4238dc09d16d10aae09e914484eb09d4155471997b63a9c7f0903e8e2f33dc1d28c708e2b072c5fc455b8b0a4f8c2ad471184c250d2385cdcd0c6a36a22afc55f18691c1e3e4835518691c0e1b883770286137a344c7b708c1162e2c5848793ea121a098c1310d721f1c3d8411d838a13ec0fb83db03e6047404b8689283a12b237fc16b0cf51bf622882f50def02744d74671866e416c5b9458b8b161bf43388c710ce21bf414083a519ed1bd60dc81e487cb30541f28c748de310fc1a983128dbb3ff481d8f9b091e3e82363c5f30aaa11b4361c29b00a118f677486431d91083631e820c8b170a042c5468185ea492c156462f8a5e1b92181c30305590a0614086c70d010c1e19a807105590a063408307090e1fb413382810c5e1b0a365c78509851b169f286c487f732240a643078d960fea17fc2ff18e50b6616c8751060d1abe27c81f88c5f1a5c83884191ac90fee36e870f0d5d0a06365848705020fec2aa83ef0d2e18ba140c6cb05020fee1fd92b91a710a06243828107f61a0441392b917351bae32b92c68dbf158434346cb904e1a021fdc68107f61b1e41386ca87f7121c1f7869707f61554317c2410d6e10fc31743fb890e1b1c140c26705023e941fd804705511b76357871517751b1e3408827075e1b1a105c20b0b411b6634795328daf0f1c311466b8cd6397c31d8e928da71b4c74b86371c951b4e31a87b88da3200479546cb8d961bdc3878d808d97361437e8dda8d93129c18641118222390a363c6af0e1e2eea362c271061e0bba1f8c43d07e11b0e7d284868d5f2eac3888d848c5f1a5c223862e89a70c4c269430d85361df2166c2cd061a26f22f1c2710bc64a2a345c40707291a1e3f98e9c89cf139c15c467f8f8e19fa341c3ef0d7e1ae422385068cff1efc33f44bb8d7e10f425d46818ce22dfa33fc39b0732326c54a467d8ce613d2029c5f300a519ee34d82f88ce714f429b80d68ce340d4243466d819608b2335c6350c6e391a106c3e7024e0832334c33728d519964ed83328b4f0f1c3154115822a0f8c1f48c048a2f15542e043f3a902145c329423d847a0fcc11e85a71785197611c805e8ca7155c9754651894e1f2a326c04b03f1192e2ab87ca8c5f129c285462183420e6a30ec40301ad0ff61fe80d686270524189461b8c3615fc2be843b0535186e2ac84a70536110c2c246158d461f14350829b0afd184e2f094da8c2313c43118095078d12561ab849507ad1786914857e8b1304ec2c44487890e209c5ee8dd6890f17843848486862704d401941618fe20c4418981608c170d6c74845ef87fe4bfa1c9c1c7072517b63c5878901ad17ae3a88bb88bd3200478c45e19ba61c3c243425784ae2e621f8c4d107e1177e26887ca8bb733a41d48baa8ba72cac63145d1814607d22e7d129188516362c680a30ab5172623e8d888b7311f471645b18f021e0c06b45af88fa38fa2d5c7812836145497945a9a7ba0b42033c09100cd169e37f8e2485630ac439545a583761852292c5550a49168e6c78d868b3f04742cec09300650a7632b829c8b370cbc19a80d68b2f032411645958fd21dfc41145938cb6035a2add36d0afe156c2c8d15b03ed16369b6857f0b0a156c2ac915b0b19163e32191408b1b0dac226458b99d20e946314589963200422c0cc1b0492321a2a5d0c121ee208a2a2c2a9252e0a9229fca4f054514ee17782f301de0d0a29cc2a9054a011c94b4535a22a33c205bc7c5016d14ce15294ef0551040e3e287c902050fce38586f1178902ae07780aa80b301641f9439180b20e421e6c05907990f1e02c83c687e301641f843dd80b20f720edc05903b50c2602c83088537016414d42e580b20b9214cc059053108de02c8236837f01640df453180b224f20acc05902b102ce02c80b28203016408040f180b203c2297c0591205149602c8a6681bf016406f40b580b202d2003c059000d004602c801089af016426b451d80b24dea285c0591a31142602c93748a0f0164995450580b227c2281c0592a49140602c89d689ff016468844fd80b241a227dc059174513e602c8c828263016409844f780b23472277c0591af9138602c8ca689bf016466e44d380b23362268c0591399133e02c8d0c8977016425d44cb80b24842256c059274112ae02c93b4895301648c840d780b2035a019c0590065129e02c90ac89371a944c64495a22a0e62246c35707fe4d2a23ec82708f90a763f5829d056d11f6412847c891701640519385145a2d3481b81f6890f36143818d7e88fb11f46bf44858d3e3ad223ecd850e06361a142c267050911e696c85bf037900ae221802a881b01649a284b90a72152c29e840d016a0b1c3a0443980b24d3c0e5934509720f440ac874121e214f41c1c09509e1))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c1a987290b5202b4560815d030a492c07a857d083230d46c48c191bb217546db415da4ba016a057c7c90de215f2056c371000a0d4c826872906ee05242bd838b030a05c405780ac820b315411587b8815b1f243e185a91d720d4c08280c90159041692580f5010a2b0460c82e3020a3b640ae8cfa87170ddc2bd837106a61ca43e386bd0716362213bc0c904ed0e2e1bb8371055a1f2492e857b06a61f1c0a492e108de0e2c24e446f8a8211bc257837e871715ec115805d084211a4235865323d62b04035c06b00e61c146eb4005800a12f476e838b0a2f1ec4269cd891bae1c146f444bd830a492c07a82f4871700141b8835306ee052426985450d020d4c1978335106609da165c82b0c0d0a2e6ef86f31bad017602e8ac0821f382c34f91f70ede37f206cc02f02ea0da4302805b0b9211b441f400584560ddc1b890ff021e1f243e18353000a4a6c02280d91056181c145908d03610a2e415929b008a1e4442782ad1b72382a06cc00506ee4a6c022822b01b2423430081b180b62b0206cc0050eca0ddc94d804521fe0dc41a987c70f861f2408780d90192032c1658171071606c42a0822b15820aa439f93a705150e2e330873f0b824e9c154428b80ba362206cc28b01aa0362145c0d71b760ab206cc341055900161b88377000a1bc4957400586e20ddc87f83530626219c0a487c70f861f240028415097a12dc2df86e10a6202b406487750ff61cfc85f82a2815b09dc2a2400586e20ddc08790ff06a60c4c43381490f8e1f2431e80c901960b2c0b8866110c6145c5608149015a43fc165831310ce08ac06c805b29de0a2c8768004851717241b48dd90b4a1c2460840d9a1fe0b2c0a4831310ce19842bd80d90303377c6eb86f31b110366056854121fe08ac2a28177094243e41c5828b01b2060417180728303409c0c0905481b30364171cb7b1bad03666a882e310b6045476c8dd718321f3c08289670d62057447a80d8871701ac02e838a8a2f1f1c3e18517084211ac3ca87448c7b2b041bb837106a60c4c38387fb06e20ddc87f83530626219c115908d0cbe01ac039863d106716c4419833c8e0f0dc43e387c30f9243fc383842108291c1e1b887c30e0e17c4418449d893a1512434cafb15fe1bbc58148678982194a432c803100a353a431c7c710be137a430c2911d2a00ca40ec6a5103a43f43ca485f896e1d0a012c0250c491ee66258b8f0f7239f41f4806690bb20146b1485b90b61d4c3a8874f1845216e42d8c3d0eb239b242dc7550eae309a31ec85b10ba1bbc31e485d9dda190c767485b9e061bbc77f48598ea61d5c78d44af895e10aa42bcf0d1df2190c76d4855a87a10aa0c2c075008a0dda02ec18500b9214e61f8705188d214625b92448927124c149828720c5213e303929b003e2136699925d0b7506760ce85c0893f264c143871889273e3c13e8f94833b06742db448f891e127c24984991f39212669494472895211e9bb92bb268d2116a0a81ae8ff31a7c9f743739fda1fe46a341479fda051c1b9449d8ef20ab224bc54121f2143c27980990a91123e24e848f092e3e9a421ce3b1bee14ac71045cf8ede47dc2e78e0a8dc31dbc24240bf959a2b0c2958ac8815f02bc0a480be89ab14a42968e6682ef1a7c21581770dc213541a8917b0e8920fe32f85e715d6427a2f3c5e715e214a456945d7a1f24efc9a345a596da2a4c6198c03180e30e461785a5161d01767c2805d03023dd47b943698bae0da22f3c5270a5a2b522ebc5d70bcd20ee15093da9073023425b8720906b1f0421548338b62099497984bd01ad20868518e791d62313c784481f84fa3e5a002c0050e7d0c6618c82ca903b1cfc3a0808d07111276845849d1f3d0fee02683fa9023088c52e86b6892310f480e446f8a1e0dfa034c46f00d10f1606a83c488ff0ddc09e90ff01660bd417780a701922a9a1c5ce190716388a0c2c18508fe30da02ec05d186d11fe248847f20651ff602683768a37146c94347fb80ea05241bb47f98af60dce21d83728bcf1fe42f385cd15d11fe657985d51d891f66220854080e701cc78547bb8f8e10aa3dccb071e1a084c5c747b78a4e39e2039c0731ded151e07d8546802b40742bd80148f6340743b2c76506ed1eae28384d127cd1e4e2ab8793083618a23d1c357052213421d9d39d0a5e142a020c42d0081046e08d80a707651e869f6938d269a04bc09f85068ecf18d467940d39052375a059d00b016604f40968767087a1c82059c37501661f1c06940b3a0160dd405987c715091e7e10f85e48f3717cc95f447b886211ea3cbc5530ed103a609d8dfb01d20a6a00ad00b002a0dd4720844709bd03a61ae82bf01d20f6a33dc41b0c450dce33d83728f27155c58894808f23181c61a40f988a203e4605478f94e60bca3c5c43f09bd093612682b8870305140998506867328b42778cc08237032419c811b05dd02061c0808115c11e26a4e9377209d1df619b876c8263402c098477b88fa38223bcc30f04ed1dde25382bf28691db617782f52156424a00ad04d0ece1af43e380148e5727f46e2467b8f921caa211c6970cf50586187816081773f6405d423d847a108a080c029020104462bc811087eb1f341fa476b8ab2283210cc62d04310826402820881b7036c39f41179006045a12ec02f04b9010631f80408203) (q (ReplayFast.packedGroup 6 0x19a24bc805100235aa242cde7090710ac6ea447f8f7e203c39e406780ce305a237ced1255d019e5a38d9500d6019a215c6ef1bb910a63ac87531cf110969b8804901790ace14587430e7e007c36540bf85660bd2052c5e7017d00365c58049001a029427680cb170903d60b28e3481e3013434c937315ae447407880f4882f098c20343e987d24f5a0acc033098205621fcc7ed080647321f9c51f035d0fa63e28ea287171fa43bf869f0dca42fc98943738fd61baa1a3c7e90efe4bcc87c8484865f0cbc3a987571ba50cbe60a874f18210c664018ef8815b02b460b406b957e01ac5a341c7838e0e22189c6a30e3d09de20483d4840b2164623874f187d06162bf93530f8222120c0c8210362422a0b2c4470f1504e66e4866481fb03f427a40c3905a37aa00ac353025a151413b8184800b005487f800502ca04e4061404380863a020bbc70502bb1bcc79240d98dde3602061c15d1b8e0604061808502ba00142c58deb0d4254ac06c8419092e13b20aec15d02ee109420c86bb030105760bb80050b1605746f5417793ea001418c817706e21f243dd4177818610a40b8952b13ea0602061c005018605963818a1b1c4d057620c8d4708d643b465d86008187001465d80c300624e9c0a3c01f0a89036604684210e05030e09c80c2819b259c0838989127215a2061c0d9019a001441889f501861e343f190ed06e6051c3fe844f000a033406c883101861e343f1814721da0dcc017841d083e29e406a8cbb040a18020a3c78d1d5a13b438185130d4229e2061c9f501861ff40a3844f006200bc20f83130672070c22840c39d5a2d3438186a50186217a06cc0cd01b204e6415817081b300140468703096e12d43c688310fc605da066c15d105605744fa80d9000a0334847938102721f243e38b13089210ac9f584fe819b05744fa80d9000a0c647138703006200bc00f816521da1ffc066883482cb351c0b287230c010c66988844885970324065879482cb1e340b28370819b1e341c48737019a20720b2c7c90f8e05920aec005197605720cec043035607e20b2c42b27ae1c0a0aec00502ca105c57785a3089221240ae80ae82cb0014988860681b3001465d8371000a023438180d9083614646c480af0a8603dc42440d9a7ea0364002808d0e06106c6a382cb033a05943c6419d8f860234381851914f2059626091c481b3001404687030836351c30087c3000a02343818427005e34c2059ceb31ac23aba057ccd7015d001687f8004815f0fe48458483211100161b887c70d720012013d08f01660a2c1b883530f861f241f9847e800b0dc43e18bed0ffe0dc4013832f0009009e0578005211e0c641bb837106a62fb441680271aa2280c06c882b023e43b42e18dd71b52362438290af02ca3782057c005211e02bc18c900b0e420ddc1b8835317da20b40138a030ec21f0c41587c7068e1f2441c885f28da0af4419838b035e47f428f819d1bae36a46c48ddf07d217643778ca087d335446eb8da91b12377c3e786910dde01cc76c893712250c6600280af06e20d4c1bb908f06320a2c16980c901aa039c50c4319800a423c057828b06ee0dc43e487c30f8e280c5f6900b0e420c640c0438b8f8e1f2439c92d50f290cbe1a98377035204b218cd0ed1aaa06a422482a910aa43e485b873c85c71d3c3aa8e7885174dbc17741b183620b8c75040af815e20bc4fa8dd703020a2c8768170861f4edc990428b800a02bc2fe85c90b16044e3828de6815f05c44158171015e0dc43e187fe81b301f41488e950e4102be0b880d9000a02bc089837706e206a41a9812c82271f8c275811282ef1a8488c872682270ddc1b8813d03521f1c15682a918760c3c1a080cb01fa29e408984f4815f05c41b887c3015e1ffa096c2ad0ef20aa2057c377000a05c42fb85c31056036408f89f5015e2d3c4518d6d022a36246eb87cf12ca241c3828eb3024a15c206cc005025a0ddc1b8813d0f921f0c3e380d8825b05c44fa8d89025a43b4145412d800a05dc1bb8371025a04f43e3835327ae00ca0bbc6a502e200142fb89f51b1202bc224837706e206a43e4882b0516150436e82ad055243e46dd8176804f2184148802709f90c4e3a183190e790b8e21784331cdd06c621884331c9905963a48164820b428c42140f5a55e13bc20a40d990721052057ca03000902b61f48b4680d7084c6e5405d8e9e1d5473d4005800a00564168170800b28a40568005097a3b7428b4005815a0dc43e48351097a3b741a98377000a08ac0a48313002a02bc236806b00ba43b43b6832f26ce0b4c179405d8f9211b42a08353093a017406c406b9412194a02ec7c30e590056056837706e20d4c18984bd1dba15ec07a8ac106ee00542bd88310be20dc41a8822b06aa05d46c4805d0842194c32f806a81eb0dc43e484bd1dba1f1c23782ac815b02b407a810506ed05c62c58dea820b0414115925d03610416022929a81eb02b44fa82cb09a502b61bb80ad01ea20ac2c5822b026a0414446817100b62afa082c0ad01ea00140a4811f0b160dc43e484df015e20ac236810482bb03dc0c240f5815a00142c58377023e15ec35f882b01ea061492580f702b903d641583770af61afc08f80f505c630ec15642e38b16057627a81059146041207ac7ad055902b687f800504560ddc1b8904d0f92) (ReplayFast.packedGroup 6 0xa440498a6104820a6a049c5570522024c1ab83b2816f04ec3b587f104ce02dc744860b0d461622350c5a9106119ee09d8267055206740c2426385520ab4131834121c24ca21c7c47b071d0bee2b082fa84d711b43f8826a85cb0b94203466184be0a92135c6151aca09ac30d465d84ce01b4154434f84c61d8a11cc2630e99089632c87a307f2035a0e0c06f0d41017e13385b10fe20d3c09d860b165217b42c6805f003a02743c7405f82761fc42978b250472113402f86610c424f140fc406d84ce393c3f8860b00de197403683570e220eca036ce4f027616340d181ab134e0e54112913d09a245240e0867b00d919763f882670c1601bc29785b102762ca42c685ed03462c9432e89a68b6304ec3cf434fa08216c41a7459d81aa0c7ca8b41b584ce269c0da806f09a10a462ab829104820a6c2ce46a1814204fc221804e8b3f0ffca5e4415805a0d6412f8b98847b167c11e41c7843a0fa425c8557082a071c012465381464e1432981f48d0f0b0460543f387e61cf2340c4b7006519fe0ba8830826b04d410e4665835206ac9c2421da6a21f1410e4135839204d232cc5570cb23b02330c5a1286a129a329c10d1c851936a36873f059200ca10ec4b914764a7c0e4821c8c9720141ef894e8bfb17f427d42b38f9e1d5c12490bc817b0b0c05e80a1013615c404384cf0a0212ac15984b30e8118f634887688c230b0c13b402b805610322fec2c90a0117be05082f48bcf12e401c837d0f8a063a2eec2c31f521e0c13b45d5805e073a2e7c25f1391172e140873081cf039c3c745ad886a15ca2d4c7ed0efe099c1a745a588fa37e2285c69f0a15168e63483a519dd167e34f85ce8b2309240488fe68413154c1044575805e1b7a0e0d13b038115c6352885e88db15642364569904a05d2261c751186110e63b5859e87c74fac35740c5818a1842192c803064908261f1820884171a5c37f41c19626082a0c7c4390382063a0f1c12703c5120e2f78a9e884b4dc41e284250036007c9b483bb0f8e073c9a443bb80720eec26143c189060f021d8c70f0761152e3df860b0a0d151627786d68a87352c15f811c8807100c1318cbe84d309a43624137826e193229dcbb7075e31c2073c04901cd12163a884848a2f072c3c9439f8be60e7a1eec5550be60f720c8c25f032101ee62f8c7480f315d4a32807900f62a02005c6bd0d8a002a27fc555087e1a1c223843f0f5513f652e8d3f0a410e7e2aa922b050634cc168c43f0af90b3e2ab818d0c9508fe00d81450b2100f60ec803d1326310438c41038fe243dc89182d1059e43042d4823f01aa268c1cf85ad0205020e2aa93530bc2020c343814a833b06a40ce44df855a26bc02386be81d705b40d980eb008e343a25ec67f0d71047626784e1094e00cc2bd811c89230b2427b43818702514a242c74b1e55120e3a3875116a111fe690803288df17cc2be44299c4614a4733418d831a009206dc2c301b50f3625c8a3b00420b0401983c70c524d1408c85ca875715841d543c5a6e2012c05e43ab8fd631ac57b4269a7ca09a429d40e78516039c06482d2874f0b0406d43858a0e0f321b8c3710f950dd616783c50a950dc612184a680d301a423e4355a6ee4aec3a043538be64d721a7c69f26c90d3625c847e85c30eac1d342b38f0e1e1406b428f968239d20bac82702ea06c62c58de682eb162c0028c81177905962c58ddd1baa05563798d868293128492241438aa2246a09ac4b9269e189c3e288151475016e4138008802b10a46148751188d0016002882500b5001695c858b000a005441390351baa379c38285c8825b1e74147401580b6209400a411b94d61d24a7a40f58c6a372a00ac171104e00542c584850b160dc42488a2301e904562ec810681eb1f1c54284de81e30c7c20340278dba11f200ac02706e20ddc65d81430029009e87f802680ef06c403b40bf8f9e43ea013c02700b74ae4002402780b60a744138825017e03c407a8009004e1ec207ac37701ea0dc205fc0f106e21f1c1bb92b90566402c85582bd01ea03c41b8835306ee4ae402d80bf025a0cd425e94850352164c82e40f5940613f2078c827104a162c08a882901e2309424b80f518aa2d1c6ca8dcb1b4e0b846c340f580b60a7407880090b160d342aa811b026a052428380f50d79046e1ba81650b0503c602d811b01e204f6412800881e31fac95780f106ed046e02d858b0236209423e8dd50de6377208dc699255e4dcc07a405b904a05d402d8377028204f42c5834f06e2009c1a9811b105205521a7c8271052162c0ba811500b60ddc0a08385023e0e8c0aa901d1b62125c2168181820e369a0bac827104a20a402d83770282162c98d8155889211f41d185ff0a820602033c7c50d4a27da02dd2b9104a0ddc02d858b105205540ba877d1b62019a0bac58b1bce1ec42414067823e4b14033415586ee05d4414805b0aae055409a81490ca600c42778b3c82eb4ae40ba434d94ea26a44fd89b7147e27e452b4175905213fc412858b0f620d320a6c5070d71016e1bb837106aa13fc0a680450e6a11bc1a781750b16209c414822b104a180c02d886889ff0ddc1b884fd829200561a78014895f01ac830434d90ca37946ea8abf19fa37746ca8da71a7a37046e584350d221f741a685510bba096a24ec6f31e01019e1158c55015a))) (q (ReplayFast.packedGroup 6 0x1f3c01189671272033423086911c01018e23d8bf080c31aac1c74011802220bc03140118022209c0aa8011802204f46cf883080bf041478487b71c75015e9ee828a802301b402b82670276004402f83371cba09aa02fc06d025e004402b813f0a5e04ec1338117020611b40d482a3066a166c234805e8023015c036813f025e14bc0c2813b04ce1fc40088337104e018474486e91cba0c52008c01100ae01b409f812f0a5e0614002813b04ce03f40498161055206a403881a50512017c0da839508d218720c2c7f106ae0c4c32841619ab60a0417187cf0a821fc4167865f10ae058471f84310fae2b9a07ecd5b02761a82036c0fd104e01b20b0ce531cca2d546a28e590c860822081c1c10fda099c305852f1ac903f603688250d56002403687ed04ce182c154806f00e217b431740d186ae0ffc98b406d82aa01b205bc2811bd501b602b806d106217ec2c2857f0c36110c12f8777048501b602b80110d56150408b806d016e1e3407585fb26da2b7432f85590b0a113427e806f009606cc0db82f50b2e0f0a05bc6ab106217ec9b68add0f8a15642c28845089a19b403781b6812700443f882670c16015c3559271055201bc977844d0a5e129c5308419273a1bb441d91dd05d9015e05b88270d5602dc4128057002203f400486ab012604bc09f87ed04ce2ca409d852f068e0dd408180d10f920dc2068c0d10af9040e09f843b0af213440b04093825e04fc23e87ed02fe19643d18225012628441fc80710a660ab412f8463053610ec36e40fd816e2094355800900ae02dc0c2876b0fda099c59481030c1603f4268852f06e103f602b8051088603f20c2c0510b5204f6355813c82c30a641a0415585022aca031cd9f00c603aa08bcd5b1061015e0088281016e209408b8057104e099c002824082770a44141846b0535015e4128057022f209c075c6ab0011015e41388251652099c3f6860b039a03ac43286ab08fa3154054800509b61f3c4b3896512e2228445888c110a61c142088285171a337c02b932081d712049b48793086e4a1c22c40b79b3e0a0403181551e4d01b614885550be60d4c2ba80ea80c71fc4133860b05520a94037807102c214bc3178a451cad01862ac858880b3155c012401180220164355806300c2209c09d80a303ee1dac2d8845118160e6c11c84cb09a2122c32c854303a60d040044063827617ec589861b0b1a0afc5ea40618276028c3b58831066e1c6c823866109ee1384332834f07c60b4c339905080bf1fb413385ed0dd9016600885b1027644ec35580590bf6281458990ed105620949b6858d24e229743e28559094e150432f83bb099202743c682f505e6148426540598d56004402c8827001244ec133806d00be0a8a02cc011027644ec002828100c2345405b8831066e1c6c17782af0cc20ab402c84a7085a44e40d581f3033a018c08b87551b29018e3348062822f06e46718cb11a7902de89d86ab0cb9018e6da8d871b2a378c0318dc080c300442d8813b22761aac9b693690aae3fec93884830472101c2828831066e1c6c177854509de2de41c8806080230a043558011016e20944138204816f1aac140801101521d5c0e340a990b620ac1964011850200440548d9f0d5602dc02d40a98d5602a40028d9f13c644ec3e786ab08fa1bcc0c281170339061609d826701a2061208bceeb1ce23b34293811681a3099c413804e8153367c09d936d104e0024133804f854a0aa42828071259d004609d804f0ed6367c140800513c644ec1cd859d09a2004432f8857063202a405b819d03221f1406884a6832304ec3b5913b08e644e42c185c3085a06420cec49d1c4106463e7862d12ce479449c8ce30492118483786911bd902de89d80b68153367c89d8e170de602dc775401182761dac1cd84d11b3e1aac2ab821d07260ecc0088008809f367c1408c4b1b3e0a0413980a90f921f142a6813b227600143e789e31a2a215c18c804f002e0644253806f055a098c19087a90e7a1cfc25082af08ea0acc65c404f800a278c0548243094e01bc154826700de0ab419083191a2a1f3c4b388a10276001435580090676083c027808f1e4e0ba4379819c841f04ec2bb855a833b092464640a9827644ec00291390b062c4c4f18d1510ae0c640548e210de60d62054c5c30f9e282c107819d03f204dc05480ef05590d6633d8f0084e704ec9b685fb2276155c2418005050209cc671834b1ae509ce09d936d0bf644ec2ab8483076a0014671835904e61a4433d8f268a0b141415443cb9aae330c1a583ca8b3b0a040e3c1c7189516263e487c50f82099c6d0859d080d0e6e09d806f08861cca121c25f286a4ccc65a41c78bf62c4c30d87c50f92034612f9435196a4ccc0c880d0802304ec9b484430ed613441c9801104be44ec05b855726da071c3df839b0b12452412183951b7e29f21c9c1690725162609d876b26d2110c268936d10264c9c00884b104be14c412182a321ee14160d18394873728ec9a287730eea276c28241c782764da4221855726da1dac89d81c70f961aa412f83970736101c0d18d2e86b33c3431b8e7c8683099c4d3417f8fe605fca4d82671652182c0e6429186b2173a10ec21d01a1090615282a9051201c4967839481fb099c3f8876b0b0616143e290bb196a068c2ce82a3068203bc07e40938aae) (q (ReplayFast.packedGroup 6 0x10c3f38c0080871f9c3ff80a90702111c22081510086098a012c0111bad003601290351b9a040c0128059004a00343f3835701061ae434c87c5154a356453f85f105ba053c2e184db045642e434c869b0f8a02cc07281cb0a0e1afc25d8539008e15041c6818b014a4d6a072c1cf13de1cbc00d93a51416148c32085c108e2446406580750666045a041c02514fe020c30080a90d32279c612408394fe18040068357004a29fc2e184db0fce02a43e28699154a020c0e58e7f0a0d020e4f78082801b00940068059a63626ea006d0b9004a29fc00685f105ba053c2e184db04561f9c02c828d258e190433b8933016625dc17e8f3c81674c6c0594059804a29fc00685f10b86136c115931b00b202ce3c687d101663d3a02ccd5105ba25dc48582dd0d7e10b403c8da8801b009453f84db01ca180474280a90d3201646128441001a4e32072ca7f0c0229fc2e180a90d3235b402c8083967642e432f822b01061f4c2058f4c8107282c041807280b3016473984171eb502a653f81250d6d020e2f5911313ce35d2012c4db0fce0044395832f052e371409e808321da099c2e1802506ae280405485e901ca0d5c20a911516b9009600890ed0b86371409e872b10ba0094072c5f102420552012c01110ba0a5c87685c31b8a04f4395822b004a197c07e8f4d1415020e008813d065e1cac26d822b028e03940418121029e2a0c79e80f481cb0d5c008813d0e5608ac3f380e502ba058400880f482c33d1c0118ddf08ae3b220aec7d31e8a331c6578457190905566bf91131ba5020e2f88082828f0cbc008885d0e56136c66787d3027a03d60d380f4827b18e459f40f59e3a444c2dc40f181e2124c07a866f085201ca078c0f104fa0a4c7c040f581ea117440f413b8f920632097c43d088a1342092c7e7088e15dc21f85de82431f443e98ca281fb102c5758b83024203f208bc18b014903f65c18d631dfe3ba457e8ec90426061a05bc1751bd5004607e801102ea02da008c11701fa004435588270809045e07e80111889044e5f98ce4821320940814105904a3622081cbbf18f631e207ec825002203f43868d8881fb20945df40f588ba3e42078d053050e3dfa06fc3df18ed02a613390ed01521a7c7e68e5681b305141b5858280ef1784236807709a2097c9ee83971816005c68091d30a7d009613380d9222a00943f387c50f92095a02cd11500b103661338a01134e0e54078833c80230044412801110562dec6f440cd8be215542ba857d17f61784184838904ba10641f990588153099c34f81471d1101de23684e1088605142c2401180ee209c00880051965024e07a8da680ef0014008890d0502044a008c3ef0021018e66f86ef19a901862e381168023004441482810186004202ec3b918c20f9c598403f8a8211242ff80608023004441381550023018c01f805d002202a4066843301b101b62a78bf508bd00fe01f87f104ce182c0318d5501f9018e02e801105021aac6d384330b5d0176031809300ba018c01f806d00ee1bbc3828d8080ef1f9c133810280bb018c01f86ab020a01dc01f806301be041405481090e9e1f3c31a805d0dde25dc48581250a9e1c1470741258c6a0a542b685c51c1d02a6031803f020a02a208bc54f0fb6096a084c6ef0e0a386a082c7e704ce3554081c60b01fb0a94154806f0a5e18bc6b286e9038610640ff40eb8d4a0be206fc01100c603364128da880c70a045978de680bb1c14011404f900a20047978d6f01a23ca201fc011007e013c355882500c6017421a85a480bb1aac3bd404f807e1aac02e804f0b921c14036c06d015320940ae8d84812717dc53f406d800a099c87680930e0a01b4537409384ce0014392806d9402068c154405d904a0172027c03f104a00fc3558011009e334c03680778bee037a036c5410d5611240368077004613547a94077800a1f3c355896712ca1bbc49c890701be1c142e18e011ad2321a036c5410d56112403680231ea6324c785406d800a1f3c355896712ca24e4483806d01be1bcc2e1809280db38bc765911f1d49013e3f390ed04ce182c28282a900de068c3178a0124ad00fe2a086ab00221124002828100ee017c0048267009e00fc48487250e0a29ba01fc6ab002211242a0828100ee017c0048267009e32fc1f5816d2062161c83986c11ea60b8c6f2817b000a09e43e7837912ca25c448388c1007e11f4594906b046609644499101117a058c10183b702123df41e582951a99013e2ff83a3211500fe3558011050201dc224854100be3d4c6f282e30f9e2594483896712720024002806d007e170c0669337015100fe14082e30d56004403b84490a82017c7a98de50f9e25c4460804f05aa05ec13c83790d82099c03690730b8617fc119858702da32fc484825920620fac44788931112440445e803f04060edc0838f7d1a9902a666f8d691d61013e35582810152004400287cf0892150402780fd104a01dc6f289e300be03ac7a9908b12ce05f40f083a3127209240c18479061d03f6355806d0d56037e53f800880db150422480df21da018603b83a300be422a027c011009e099c03085f701d5018603088250bfd018613386ab050202a4002806d024a1bbc030406d8b861f3c59c817700462ad4036896712ca24e448385810dde024e7028d69191501c63f6859e80db) (ReplayFast.packedGroup 6 0x2c17b8025000e06b416b93a2800f000403780250026008c005911d03464b9c01e80352606012c00389db0b4d00d6973911d0fce003400980010602004409d838480230bdc0bd82d500220de401a83bf093e264c38c81d90466093c4438889230a210412a80b100c900f6973806f0346000401289f30b860034009802300160bdc5a7854113fe00f403683bf00ee4c0c064827101e101de180849e80db35442168076807b01b420e80130d36007c973800d000201bc011800b05ee178c42280cb014e150401e406d9aa24b9c4f9800d0002004c03780230016447417b842d169e15043f3806d0ace012c18080f1007a01de5f4871d17a6050c4c4403d82f60de434c8845250603540658343077e264c070803c804b165c0d082710d15002e0068001002601bc3f38075001619e4012400b8142002c17a84f5062254ba012c4d1004901d621e812f088a0092011c02300ea39fc742803309a205a405c87ed106101d62fd8add0afa10fc14d406f800204240f7400ba682002a036c4d108964d04012c03302d2182c54a839880471f149fb84a68027000400880f515a23752000c001105601540088a25000300040118013004a17d40b6806188461ae2012c1210001004e0698001850200340118025206a00040c98291073e004c030806d1062123437b875e80db0a440c98831091a100c3af82d30516012c35f4061a6360092009c2910326018400980a300da1d7a009c0130d7d01b624688308027064c790829100c240d41cf842d087a111401985750b8620c4246817f092e0744061811f0026378c3a38de68027004c0c040618d324abc54283f080030034011802500c240d403687f30d7e4c6c41286b90ffe10b434d85c30be2054422584df00960cd4000822f03f100066e6822b0a8236cc03a82d905fe0f04093800100de42e4806406f89b201bc6c9407585be08ac5a7854100ea01dc85c8f4880ef42e49d24075969e01bc04086d1020e3692037c52b0a5a35d2030c025206a0184036406b8fa631da030c00d004600943b087f30d7e4c6c03088250ffe12ec6e3842d088a170c0b780a509ae01d41fe822f27f2194c0a7818b00fa27bc5828db300d61d1c55d406b953225944838079155d009600880251ba901863f988250aaa17c46c88bfb21da15d42f093e1019a01dc0a5402380c2008c00686b90d3a1afc19b82f500961a6c019931b054a2dcc5bc86491ce620ac1ff8aee80c3004451280238b16008c4168e9e809f037c6b38c6080470a04011806f1b69008e037806b0bfe0e8c09190350046162c2a0805f009e39e47588f091e4638ec627845714ba4242027c58b0165008e14080e500de01ac2ff83a30daa003409190351d62337c7848f231c76013c797854f0c6a1f6c22b80231e521a5403086bd044602a4836406188ae10b452e806106ca41b2011d0351e4638ec75886350d324abc542843d079a008c77a40e5850201bc09180b3a06a01ce0398ddc81530db41b28a0680e71be46c3406b80de162c6f381230b1601bc81a8ddd00de01ac00681230b164c6c03987ed0f42326c35c8e850d7e0a6c3e284470a0e05a430583231ce60ffc6a980a90ebe0bbc15081ea81530c1c1169363060501ce37c8e3e80df0034091903500d61f9c35f931b104a326c35c8d9f0ffe0c1c3c687c50b8601cc4d7854100de012c05982a90ebe0bcc13f8125090636cc0a38e7b19c23acc0548ed91e4a121407240738b861a3c21684bb028e3c2c67086d11d663b6471e8f250c6a115c03087db225a0d2c320807314ca35c20a3cddf0df2362209ec8030b1d034e00880d28247004401282811ba901ae0358121905a2b6a08ec6430d6901ae090858b00d640d4036c90d00da379a035c00d024201ac3f386bf0246105441286b90ffe08e434d81510c0214d42238e73023a101a012c825004901ae0358121001a162c1158541027a18141b4805f095d04f62a090350fce1afc98d8415104a1ae43ff878d165a1a6c3008335088e4c0c019875f092a145c1fe81258cbe13f2035c121024618144868327076201aa091c7e70d7e1ffc22086008243004401288250475045e2fc86c9094e0b42006c2810019040e4168c4481fb05b425e40c386b60bea006c00d1052030c00640ab911a02ac15640599006190c261400d850201640068d8681eb2ed41d78c6e80b30a0402c406b83d2181c035405981ea209c02c406b8456048c0a7806b201d016600680591bcd008e32185510fb6453422b890f1222008c89640f5801a37aa041c3270f42181202cc281001a016481a800d00db1be46ee405980223752006c8250019008e216891912620862006c82b004a40d40068e231e161be4781400d801a00946cf90351056008c31a806d00b23822036c6351d65016631a86f91d51008e41580591c7a00340128d9f00b2020c01185d30fce1ffc2e19035032638cc7048c1f191e384c2a787530fb6262436c806c81071f443e98c7c80b300340128193206a1f9c3ff8d9f1056020c02c80a907ca170c7598ed919c23c9498d80e58fb61b44795869500d902a63e887d31951020e01290350df2377a021c515046d00364128103105600343f380250086020c98d8017014a02a435c40b38cd62ad437c86d28153141c35f84bb04da011c13140a5803600bc0b782e509ad020e415800d004a)))) (q (q (ReplayFast.packedGroup 6 0x30600093188177039466f40038f02000a05cc001046902d6045849080cf1a6403340b38eb2401a056c74b1481028611e8404804b0154012409b8002290a04ad399093501ee9ee82f2801b00341264049a2864ffa022c5411e7500ae71b84571da5003e00082b4801b026c87f8095001e01ec00e835716ba003430f82b8801b0254007809b00f60d5c41788271d2a00ac02490ff008a034427684f30a6e1eb4339888d07fa329489182a71922003405c839d027100363e0855d01a600345e540958056026c41780d1104e3a5425c80b5081a157409c407ba1fe209c41581988093032404a867c801f43fc015809b105e003a022c02b10564da403d802b26d220ac0508049008a13d43d682ad00e10286413882f1d2a00ac2ab840d0136003e06880c1001d01ee0a0806a805743fc0154035843601aa015c03d013620bc4138e95006a10ec2ab8441005603e422184cf01a200141c380c100f6149409c407b806a155c41788271d2a10ec220802b08860014060809b01f200cc41580c50ce60b14652858b0162162c03d4035813620bc06888271d2a02ec01a84b923ee02cc05a82c901fa0b1c4468cdb009651a419983c713b6063c9a7850907a6107c6de8274806b20ac05d80050daa026c41780d109b6209c74a80f90976040c01a80ad003a012c2788e450a4619cc54b8ca504ca162c0c4832b0f92028432080b8815b040c05d809b105e034405684f1066603bc07840ad905e209c74a80bb013603e425d882b000a1b5406884db0a46113c018858b0a8a0cac32080a0806b040c41788271d2a02ec04d80f9097603448918105021200d4227810107a6107c0568544821313c4199888d01de0a9a082d123003a011c62482a6820702ec002809b105e209c74a84b1096a2aa406082b9003a011c1138b5d06ae040c16683d882071024298831b054d03f641788271d2a12e405984f1058e19ca062c09b105e03444138333158a0312056c09b105e0344413882b015a0ccc16680c913b636f413b40ad8c820fd4291858b015a0cac05040f9805a1c52060c82f104e026c15c8e950962030433140c58a7a28e427840c18aba12e425a8227099e2a943f9894c816b20bc4138e95097202cc22a82c90f4e031405a40bba1fe00f205cd345267501ee63b93190de601ea059c4b907d2059c060874101661dd405a8673070502862b580931e1a271c8f2409ba1fe026c19b803c81370bbc0508827105e3a5405c80bb01360aec17583910ce61eba050c4b1011a12a407c84b5011a0bd417780a1057e00ca07cc0bb096a12c430f808d005a006c1af850907b612b4254809b05e902ee7ec85e701fa0ae405d80f881fb3f64a6886270c461f242b188270172028428e917501fa0cc4000827681fb189c31185631fb202e405080fc817313c472280b90ce503e625884b501f212a42f780fd8a3a0f4417740f98bce0ae41a884b514ca0f6c3129481057e1f043e28033055602841bb82f507f637fa07ac00119fd03ce2f8821081e32234156406f905a01ae037806a81cb1fdc070c00103e1037e024810d03da052a06dc8290125018e610806281a71a142a4882b0bfd033620d94550b7d030e3de868c81271c2c41380d3019a030c1d288250125034e412867e819b000406640d1826a005a066c76719d9030e633863518d9015602a93850ba2043404484ba80ab4c6c02a821f0186274406680a303ee13c46058451081e132c07c84b108ca1d7c0e28338819b01540618fe3025612ea061c0550442033464d80c3097503369ef87ad09d5030e02a80a3025607dc0e2878e80ab0154061800501f1030e090819708a100e658a8038812f025c99f85e481630004058871681730aec17840b383960562058c1751e4d02be15781490c3102a63e9864a80df001403740a7800224ea052c0010b4636d2031c063199902062a9811c80fb044c5f98b2080f301e4631810500f7000467483a51b0d01e600080050bb604146c340398d322a142f382c3263a00e44288501099e4d649a485dd2162142a010c699162a0b0c95780db00420f1203bc5550be21f946c8857f087e21340ca402581a2009203ac001104e0662038c0010fe901be00082e080db0cfc26582f280ab20ac02a406b80021952032d3490f8e00e2012c5e70d320dec1618a850ae21404267831f269218448588a4a80270af4179400d891e53ac424400b832e07e2003ca6d14f500061f792b9000e20a40008103000f004c81a801300021afc003800b00aa0fdc37c8024800f01bc009800110564d54412800700ca01ac00683110686087c68081370a96315a006c00d002601bc3f387ff0bf61bf4003406b80ca004c3f3907d072d01960068001105609a201ec82b0825001e00388270002001c4158c44800f001c64d8012806b13946e840238c82130a003c013206a001a008c7cd00d5002e29d8ddc800f01bc009800101fa0004009806f0046001c58083f7074617fc408801104e20094296883100e21fb430581cd006a1afc90f93a321aa054c079815b00162c2201ad07b109201d42a0402580f6379a008c0c901aa152405793a320f5002e0eb800b2085001e41280068017075c7ed9002800f004c35f87e70ffe0034000801300de008c005911d0fce001c1ab92c304d2012c02394bd0c420bcc9e18010800f0004009806f0046) (q (ReplayFast.packedGroup 6 0xdac00c410982e601ea082c62300f5040ea40807a81930d8c06441018b8e01e2009c0131e3d03f6122807881f7526c03d40138ad2004a068cdb7104a034405240b7890e02da05cc43100f1021e294807880f701ec04380b881a710d434480d281eb122403c40e581ca20da077c0fb095903b6219807881bf026449681f481830d74229406d8ada027a032cc8917ad00ae414802a807315a401c402b8b16030404987e10fd2037c032802b069a03b4077806d01ea03f43f087eb1b6a1f843f480b10d2a20041a487d50f7e116c21686bd1ba903f605886f91c6d03d607787e10fd210aa036c0ef0fc21fa403680b081df1f845be402b805603b63f087ed19f903ae093856e8057209c3f087eb007e1f843f480b100563ac4036c6f91c0d00ae03680eb142a00ac06080930a9e037c1a487e10fd202c43f687eb0faa03b412d8a5d0bfe150402f8ad721220a7c367907881db03043f587e10bfe150402f8f5880572854060806d01d6153c06f83490fc21fa43f587d50162024c2ff854100be29748488f59065200aa075c7bf2a6501ce217807880db1fac3f087e901621efc4138ed70dde1ae4763406580ca01e43f087eb01be1fa405885690daa1fb437c88271e523c246938ed71dea1a541a4832480cb1f843f480b101821fac03980eb0bfe175c4138ed71dea361478484570f7e190c03284a100da425a075c0730fc21fac06f87e9016215a436a87ed01d63c246938ed71e363bd41a48691064a3612075c0eb0fc21fac17380df0fd202c406080930fda1f543df87711fde17fc23e873d2156128487580f508ae03bc7ab90752132347c0768efc81eb345c75d8ec70692200c18b40ef88ae019489b8f5720ea3b9c68d80ed8d9a10cc1a4825a81d7037c3f087e9016215a436a87ed0fd636747438d131d1a3a841a48691064a11f2039c7e10fd201ca074c70500f1037e3f0856918ed03362b4809a81831fac3f083a2815f144c8db40a39052026a01ec001007a40d4338409f9b52023c5d78005104a029a04ec569014d012e0259192812b18cc4608917037602bca85408f813a02541d4808f1902379a04ec825011e01e43898de8811f02541d4808f13aa025441583a9016d025604a856901e9025604780011899023e0478825074203d2047c27900ce0e8400083af1a55021e2b48dc280f720946e140778692202a038c7b3098901b640d873c80cf15a44128070801b2c6c006404b8096000403389e113820ea400289ac80cf012c00083a513c1019632190a90aa61f6c22b85cd1a69012e0258a2080a31be403c404b904a289a024c2c306fa47b43a04039904e038200cc4ed09ea027c04b400980120064035814101910066028806a8027172c0608ccc801744ec0358d9122762fec00085550fca17c40ca84190266451c00580d9105a389c07e80e727ba302c024903500ed002e89d80010aaa02246c5800b028a04cc0f680310be21f946c885bd083201ec019400b97f600c2004c0011052002401c806d009644ec03280871b16023c005801301460bac033931306e60062047c087009644ec4148009000200e40368569028a04cc06f948301f9021e025913b10520024000803900da15a42aa80d92936021c09980fd0d0e0402043d13b105233c2032c04b227620a40048e27000200e4036855500ca021c06c949b020600cc0998cf0810f012c89d8569010e037c17a408780ca012c0048001007215a400980671c6a04641b082c105dd0196228804b904a01ac2aa87eb0012021c01c808f053a0254025800100da17cc02880ef00c9025635383a680cb01b42b4836100ca03ac57b408f810e012c0008009007201b441287eb0efe4ebc979869f075a00cc644806b0be61b1c06683aa810f209402b404b904a012c035406d8ad2025201cc009017a00e4412803080a717cc0354039884a0026412858b001200c689d806a8013288c2b4806b001200e42f980310c36085c029806d066a01c2036c0310be6155403685e1010d01b62f987eb0aaa16ec32d84a90b3601b2043c7eb02d600cc043859301ae119c2db408788020aec08240578aaa11bc035405380720bd2025c5f30aaa178201cc08700d617cc004803100961fac01c8053005e082c2814053810e00c402580330a0e3a0a025c087003e012c1ee4039810e01ac2f980090062186c14785691e42085c692882918aa023c2b48c5910521554413857d00be10b4879800e806317cc2aa801d005a00c41ae857f01d214943c4400980d617cc41487eb0ad200042aa849700ba0adc5b6810905e6021c01c801d005a455c02b82ef00a6209c6e5832108fa316408d8de7129e14b44ad87a500121d6c3174039800217cc08482f3010e1fac2aa861b007202741a94039810e17cc30d80390fd615a48a1804b01da0a6c23f41098be61fac2b4855501164f742be91430d85041628085d507b1040e018810080cb05ac397803309de019401b41018d4e0b0400c40e78066133c972409d81ce007402b4097811a1a0200cc73f060a1d0a009c019013a08fc04b8013037d03f60198e27029503e63f7855e81e3200c3cb40ef82160be464440d1800a034201cc0870c364bba012c025007101de6c884ff00ed003600684e681d71a7c07540d38c7616b2059c63f016502b631880ac81a300041f040c980020662062c0011b19) (ReplayFast.packedGroup 6 0x5c014835d14ee039c71a85b30b6a411408181d10082052c09b84a501223fdc7b280f51fe90106079811c802f20043cd843f01e6155436184ef011606040be81cd094a005c1458150802f005c3e9804080d300043d0925c80af03cc035403780ae111c00080370216053202bc0f300ad0196027800b0311018e0398f98808703843a8800e804f01cc03d40198492046a00bd36b02fd00562aa8612800705c400588271052005c03a80030382030407d8007002a071c0e28019011a02bc1b580ff107a151c27c92af0c0601a200cd039040d00560e0806f039a20645294007837e070c0e64003801620a400b88270006001c0ca8015004e205c40c8ff1268e0b2443b8018804f20a400b8699004e0f5416480430d79009e1ae8027008710f422284fa804f20a495780168007002c000856900ea1b5441480930006006c02180172636009a021c00b0ad2062201fc16f21520342013c80312e202c42b4801300c618f40ad401980ea00ac001800b1052005c16490390116209c2b494a50e76208c1e787cb128e00fc06381e50086006441e836b255e009a01fc4b301ae037c04c81f503ee13e4088401980ca43f2001c82900ea024c2b486d50056002c00b8827262606f40c484a10102065401f801b08ea19040018595079e251a001c00b00ea00fc00d85691052005c0c488270102065436a8093037a12848209313005602d4001880312ee247c30c81b905921dfc34f8019099e06b42fe87cb09563224678821f2165006e2a8809c8033006c001880312ee247c23a86190c8206e42ca80ff01de006205ac5ab018d00fe0058829002e209c04081bd00ea07040e380fb007d02be2fe80331032044a040c00b10523a2a03ac00b1052005c413856900ea020498987e90d3e06f43bf80af272e010c21090f9016a031c2aa8b18815f002c0c48c5902ba002c0ca84a1002e01d406288030c5a25dc48f90a900620342040c00b02a620a401e80010102004c0058e8a810302c4005801700ea15a40c488270eae00c4040862d0189020634887d310061bbc4b8813b01e205d203ace4f038204340e680c101b2070c27b403d8ad20572005c171104e002c00980e90361002e0b88b1521fe00f4090882900ea015404d80e1001e40d405886950eba03f404080a70016034203dc1d303b901d658a8055038201d440c83d70f921f1c0e6909d0d7901d60e0806f022601ec04687c5084e039c1b586bc80df07040e7404d905604c2021c0cb019e010a023c4a5024100b6080845e803f03b4009401d80ea04c406a802d003a007c2218047009a09eca3d806f07de0c342fc86150f8206dc05786e2805b03541f780f7087e038c364802d0d0503de00980e90262101400280e081c701bc06ac0d502620dfc2a480f70fb20ab420240d582621f6403a850f0a261b9c06a82670809035603580750a1e144c373851102621f640ce80e301aa05640d1811681c701d428785130dce04c43ec857b02b1035603a850f0a22067428986e70a1a035409887d900261f3c0d9815702f24e2c016810304de200c00281d90b8603a40c9813b02ea02ec97983490fbe190c2a9812101c616620ecc0750a1e144c37381310fb205620d9c0750a1e14440ce8117036505661f784050a82098430d411780ea143c289903d0dce144428681310fb2004c3e783ef0aee03a420281930a82041409d8175000a0984979843910061f7c3218553017604840dc895706921a4c897407583d602c403a8117104e07640ac411780ea07ac08b87d90df501d60f58075022e1f640b24075800a01d40f5c82b03d6045c3ec8825120907ae3cc81170a82110407480511b9d07a6086857e822f20b40b2806f088e0fbc64d811683cb143406340b98172004a0f0c10d0c823e4c2e183670afa42740e64079893201e20ecc70100f1075e386807883ab173403c41d38bb201e20e8c609099101ee312807a839f189c03d41cd8c5201ea0e5c62b00f50726258807a838f12e403d41c5897e01ea0e1c4c100f507060e4807a837f158c03d41b58aca01ea09ec55d00f5034e3aa80d280e31434038408f8c5a04f2025c08f009506b69eb864c804b4dcc0124063904e018a0d5c52d00f106a60938363014d069e1f3824703c90456957842d022a01e20cbc197034b20a40b8414586960d240a241a18cae01ea09ac08f026904c605b8074807b04c401e419d8aaa17cc69b40138b16004a058c58b0161001e2c58006809f162c027403f8b1600fa03ec58b00f901762c5805c80bf162c02f41998b16125a00ac58b0029065e2c589d2832b162c10241938b162b9a0c8c58b0639063e2c581d4831b162c606418b8b1629b20c4c58b13c5061e2c594a8830b162c79041838b162fca0c0c58b147d05fe2c589dc82fb162c4d4417b8b1628720bbc58b144505d62c58ed682e7162c69e416f8b16372a0b6c58b1c9905a62c58d9482cf162c73c41638b162dda0b0c58b171905762c58c7682b7162c67e41598b162faa0aac58b188d054e2c58c1682a3162c4db414f8b163cba0a5c58b1cf905262c58d2a828b162c67341438b16353209dc58b1a4d04e62c58b46826f162c5c741358b162f42099c58b172d04be2c58ba08257162c5d341258b162d9a091c58b16c104862c58de2823b162c625411b8b16338a089c81300f504362ab807a8033))) (q (ReplayFast.packedGroup 6 0x20240e988470246050c0de93130376128415786b30c2d00c60028031004500d621e92ae8063199c4e340078d322a140e38007268e1d0c6e38033036a046408287cb072200ac4ed87ef0595009e01180050ea2074c0b640238ea2008c018814a8047005c00286670e9e004c3a381210d32062c3cc8a850022008c0e39347000e371c01981b5023204143e5851f102a198c3f781ae80471e643a780130e8e048400b802502e6062c3a780130e8e0484010815d000a008c4618027120e1d3c009801700aa048c01a9464804f06ec0f1809e8047027c3a780130e8e048434c8017150a062c0028011006e025c25b8023004e380c010815d00aa201c2a889870c8200f4157803f012a03aa01fc125026e1584015806b262605ac42385c0807b0d2c40483c92a160fac0dd8125026e1584015806b0b2a4c240b5873906aa170201bc18b0e9e004c3a38121002e00840ae80550d321d0c157950b037604e2013c02303161d3c00987470242005c010815d00aa001434c880709421d0c1578027118a542c0dd860f0246131c01ac42d0321009e3a381210e9e004c0118005100e242c49986750c1a4abc216806c804706ac00240178ea6054a002c74f00261d1c090818b0ea2005c0ae8005026a008634c8a851b8e1c8200bc03f0191004634c93410582005a003c007039a06d4019400f8fa6065c2b4805d0056002c41381a1027a003c07d81050242066497385c126ee05cc00888c7101a1d1c0d840118342002c09e8105094203ec0dc800f02423df41f588230eb61b6c4e2907d0025003e0d08108801715a40ae8029007200d42958637001e00242b4800b077a00c43e980a9125e256c01087a500a203a43ad80b100261fa434b86e321f24d1c0908011001243e4333810d020a146c2d081e0804300c42b4800b077a013c0148805006a18dc3e989711182530c47a800f001200e400080a503aa01642f584c3021a1904323864502f6056c0828103094206e41258f7d19620b6c1f6804a801f15a40ae800b0ad21b5401883bd009e00a433380930072209c02f80210242003c053880512e223044b2890712ce23d401381d300e617ac261810703f63e64271898f1312080406e864102521284251864f0a9a248c0e5884b0372057c03f4021a63600e400dc0e90025004634b83bd009e20144b388f50d7a10b404380ac801715a4414809b0072006c011882902e600c42b4800b000601f40cb801112ee242c47b8879006a00544138153014a04e40488253094200dc08680210dea073201bc0a7031a4e0a010c19712ee24cc08f80208047008c09c800302e5008e00085690016060c0b98015003600c40148011007a00e401b81530c6625dc47b896502d203440ad80b30046154c12886ad002500de2958168802315a400840298ad2028a011d31b008e094a00dc1730ad2057441485690136000c09c800b02a6002c01a80030046004c048880310521ed441381b1003614ac086830b0089008e01a80911052000c00588010242209c11481b10a560112010c0230051002e0108173024200dc00485690072002c052403f90520312005c56902ba002c0c387d30062065c4008967129205a401f8829021a026c02084a1020a19040ea84c2808320047cc9049085a02c47d280b8807f002c2b4815d030e1f4c0cb880112ee247c00484a5105200fa011c19712ee23dc08f810d03d2160c2e1842d00be43cc26e81df0942058c0118104805314ac10a808f005100de000800b0ad205740c380310242200401b8829006a033402084a114661f4c413806303610106400800b105203342b4815d030e1f4c0cb8977121601040d48138808315a40ae8a332706034409e81a1020900de4148031006a002c066856902ba061c01380a6806b15a4007402182e611dc010805a8063209c2b480428053043462d40158006005200dc36300fa065c0a9818d013e092421a836f116e22d448580d2802b003400a8827019100560d8800102e2056c0a9800d069204e4004809d0ea620a41b1807d002a200c00d801d930a083200ac3630ea6026c004809d024e1f4c0cb813d034203ec08281b9094200540078109024220044b88965128a22c4824836f0162092400cd03500250056048834504a5003605b815c801303cc0298555267a03cc006801301d20004004813b104e0522004c009001a03cc0b2801301d20fbc2aa801902421fe400a846d0bc2133c1c5810f029d005601a8005001a0024079801301d2005405580290176059c072815502c21644048801d1fd201e47f54029801a03cc014816480330064079800902a5006601a800501e6003400980e926a6047c03b80bb104e00c40798197001a004c34987491002002401a80050312006405f4015801a03cc0b28001227603e400a403581e6000400680a10242004c0eb812b001204cc2aa93530afa047c2168077006a04ba004c0f3001100a63b780850029005e17984e90e85005600a800d81e6014c9a9800d00ae17cc030400d81e600dc001931b000200dc92e813f00d2042c0798121001a1a742838089002d0036000803724ba1e6c21f813f033605042f98069021603cc2aa80290112133c0ed8e35033e16cc2da8231001a13140388519031e030c02f90951f5603d4850402981e60484000803724ba1e6c21f813f033617cc034810b0aaa) (q (ReplayFast.packedGroup 4 0x6940b740018cce03dc00080090006020c0b44003899a002c0b84001826206c40018197000a003c0068187013e04e41b1818d000e05c40a987d30002056c1a4801103fa22c41b782490026045401440118016200c0e381bd002d001e0078001000e200c402817102e6002c0e38048800f00341b18003031a027c0c387d3001e065c0028977121605c400580bd000e15cc21692af003d003e0b88121001e15a436a80051002000c0cb8185101a21ec0ae818d0272027c0bb800b0022034400a80190a9a154407d81a100ce06e408281a70392166a00cc5690006057441480050272007404f401182422004016400f8ad21b5400288010006065c0c28977121605740c6809f02e60d2c000815b000e15cc783842d01623e9400f40078ad2057404f80030a9e154400780d0800700040018171001a04c40f3800b0022001c0a94011800a00340b980db0022048416a838b002f014405840118fa60d8c032880512ce22844b889450022054c01d80b10032092409682b08023002c003c055003500160b88039000a199c01183a303161d3c00987470242005c01380110d322a1400380350065001e2b080230b8600c4015879903161d3c00987470242005c013802102ba01ac0b585bb0c82009434c8cd1028a0eac0178055000a199c0088007100e) (ReplayFast.packedGroup 0 0x220940268de9028e0134001903509a5000e41280018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41741 : (runProg 6 (evenMask 217) (s41741,get4 s41741 0) p41741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h52 h63 h64 h79 h82 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s41741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 (R u57 Z3129 57) 62),Z7059,(R u1 Z4 1)⟩,⟨(R u7 Z714 7),(R (R Z4430 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1594,Z5218,Z1594,Z1594⟩,⟨(R Z2290 u100 100),(R Z5667 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3472,Z7707,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),Z4743,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1823,(R Z5355 u100 100),Z1823,Z1823⟩,⟨Z2487,Z5755,Z2487,Z2487⟩⟩,⟨⟨Z387,Z3696,Z387,Z387⟩,⟨(R u7 Z1141 7),Z4898,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5447 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 Z2676 52),Z5845,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z3922 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1352,Z5045,Z1352,Z1352⟩,⟨(R Z2186 u122 122),(R (R (R Z5593 u32 32) u96 96) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2863,Z6780,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3257,Z7199,(R u65 Z25 65)⟩,⟨Z797,(R (R Z4463 u32 32) u96 96),Z797,Z797⟩,⟨(R u65 Z1698 65),Z5261,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2339,(R Z5691 u100 100),Z2339,Z2339⟩⟩,⟨⟨Z292,Z3531,Z7845,Z292⟩,⟨Z1002,Z4796,Z1002,Z1002⟩,⟨Z1871,Z5375,Z1871,Z1871⟩,⟨(R u121 Z2547 121),Z5777,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z452,Z3750,Z452,Z452⟩,⟨Z1182,Z4950,Z1182,Z1182⟩,⟨Z2024,Z5496,Z2024,Z2024⟩,⟨Z2719,(R Z5865 u63 63),Z2719,Z2719⟩⟩,⟨⟨Z579,(R (R Z4072 u32 32) u96 96),Z579,Z579⟩,⟨(R u28 Z1396 28),Z5086,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2221,(R (R Z5612 u32 32) u96 96),Z2221,Z2221⟩,⟨(R u52 Z2890 52),Z6864,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z7298,(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4550 u63 63),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z5307,Z1755,Z1755⟩,⟨Z2401,Z5709,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z316 7),Z3589,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,(R (R (R Z4837 u32 32) u63 63) u96 96),Z1056,Z1056⟩,⟨Z1914,Z5400,Z1914,Z1914⟩,⟨Z2613,Z5798,Z2613,Z2613⟩⟩,⟨⟨Z482,Z3799,Z482,Z482⟩,⟨(R Z1232 u96 96),(R (R Z4986 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2077 u100 100),(R Z5528 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6159,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z621,(R (R Z4263 u32 32) u96 96),Z621,Z621⟩,⟨Z1455,(R Z5127 u100 100),Z1455,Z1455⟩,⟨Z2241,(R (R Z5630 u32 32) u96 96),Z2241,Z2241⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨Z141,Z3428,Z7479,Z141⟩,⟨Z947,Z4658,Z947,Z947⟩,⟨Z1789,Z5338,Z1789,Z1789⟩,⟨(R Z2451 u79 79),Z5734,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u7 Z340 7),Z3647,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1089,Z4865,Z1089,Z1089⟩,⟨Z1949,(R Z5416 u63 63),Z1949,Z1949⟩,⟨Z2659,(R Z5822 u63 63),Z2659,Z2659⟩⟩,⟨⟨Z515,Z3835,Z515,Z515⟩,⟨Z1282,Z5019,Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z5575,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2838,Z6715,Z2838,Z2838⟩⟩,⟨⟨Z669,(R (R Z4319 u32 32) u96 96),Z669,Z669⟩,⟨(R u62 Z1509 62),Z5181,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2257,(R (R Z5647 u32 32) u96 96),Z2257,Z2257⟩,⟨(R u121 Z3045 121),Z6933,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u62 Z3192 62),Z7069,(R u1 Z12 1)⟩,⟨(R u7 Z722 7),(R (R Z4442 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5235 u32 32) u96 96) u100 100),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2295,(R (R Z5671 u63 63) u100 100),Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3489,Z7799,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 (R u28 Z979 28) 52),Z4749,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1827,(R Z5359 u100 100),Z1827,Z1827⟩,⟨(R u128 Z2499 128),Z5761,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u1 Z402 1),Z3712,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),(R (R Z4908 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5457,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u52 Z2680 52),Z5850,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z3998 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1379,Z5052,Z1379,Z1379⟩,⟨Z2194,(R (R (R (R Z5597 u32 32) u63 63) u96 96) u100 100),Z2194,Z2194⟩,⟨Z2868,Z6789,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u126 Z3293 126) 128),Z7222,(R u65 Z29 65)⟩,⟨(R Z806 u79 79),(R (R (R Z4468 u32 32) u63 63) u96 96),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5695 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z296,Z3547,Z296,Z296⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z4806,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z1894,Z5379,Z1894,Z1894⟩,⟨Z2556,(R Z5782 u63 63),Z2556,Z2556⟩⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,⟨(R Z1206 u32 32),Z4969,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2042,(R Z5507 u63 63),Z2042,Z2042⟩,⟨Z2738,Z5869,Z2738,Z2738⟩⟩,⟨⟨Z587,Z4116,Z587,Z587⟩,⟨(R u28 Z1403 28),Z5111,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2226,(R (R (R Z5616 u32 32) u63 63) u96 96),Z2226,Z2226⟩,⟨(R u128 Z2913 128),Z6875,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7339,(R u65 Z66 65)⟩,⟨Z882,Z4566,Z882,Z882⟩,⟨(R Z1759 u100 100),(R Z5311 u63 63),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2423,Z5713,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z321 71),Z3606,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R Z4842 u100 100),Z1067,Z1067⟩,⟨Z1922,Z5404,Z1922,Z1922⟩,⟨(R u52 Z2621 52),(R Z5806 u63 63),(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨Z486,Z3806,Z486,Z486⟩,⟨(R u57 Z1239 57),(R (R (R Z4990 u32 32) u63 63) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u100 100),Z5544,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 Z2777 62),Z6331,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z635,Z4272,Z635,Z635⟩,⟨Z1469,(R Z5136 u100 100),Z1469,Z1469⟩,⟨Z2245,(R (R Z5635 u32 32) u96 96),Z2245,Z2245⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨Z164,Z3445,(R Z7518 u82 82),Z164⟩,⟨Z954,Z4678,Z954,Z954⟩,⟨Z1803,(R (R Z5343 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2458,Z5738,Z2458,Z2458⟩⟩,⟨⟨(R u7 Z344 7),Z3663,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1102,Z4874,Z1102,Z1102⟩,⟨Z1957,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1957,Z1957⟩,⟨(R Z2663 u116 116),(R Z5827 u63 63),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨(R u28 Z1299 28),Z5029,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2145,Z5581,Z2145,Z2145⟩,⟨(R Z2849 u63 63),Z6732,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z679,Z4332,Z679,Z679⟩,⟨(R u62 Z1520 62),(R Z5191 u63 63),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2261,(R (R (R Z5651 u32 32) u63 63) u96 96),Z2261,Z2261⟩,⟨(R u121 Z3055 121),(R Z6954 u82 82),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3243 128),Z7079,(R u1 Z16 1)⟩,⟨Z769,(R (R Z4450 u32 32) u96 96),Z769,Z769⟩,⟨(R u1 Z1666 1),(R (R Z5241 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2313,(R Z5678 u100 100),Z2313,Z2313⟩⟩,⟨⟨Z267,Z3501,Z7823,Z267⟩,⟨(R u52 Z983 52),Z4766,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1831,Z5363,Z1831,Z1831⟩,⟨(R u57 Z2509 57),Z5768,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3719,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z4939 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5466,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u52 Z2684 52),Z5854,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u28 Z563 28),Z4021,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1386,(R Z5061 u100 100),Z1386,Z1386⟩,⟨Z2204,(R (R Z5602 u32 32) u96 96),Z2204,Z2204⟩,⟨Z2874,(R Z6803 u82 82),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R Z3315 u96 96) 128),Z7267,(R u65 Z33 65)⟩,⟨Z811,(R Z4485 u100 100),Z811,Z811⟩,⟨Z1724,(R Z5284 u63 63),Z1724,Z1724⟩,⟨(R u62 Z2356 62),(R Z5700 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3566,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R (R Z4829 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1899,Z5388,Z1899,Z1899⟩,⟨(R u52 Z2576 52),Z5786,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,⟨Z1212,Z4977,Z1212,Z1212⟩,⟨Z2053,(R (R Z5513 u32 32) u96 96),Z2053,Z2053⟩,⟨Z2744,Z6029,Z2744,Z2744⟩⟩,⟨⟨(R Z595 u92 92),Z4177,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1410 28),(R (R Z5118 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2233,(R (R Z5621 u32 32) u96 96),Z2233,Z2233⟩,⟨(R u57 Z2935 57),Z6885,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,Z7394,(R u7 (R u1 Z89 1) 7)⟩,⟨Z888,Z4614,Z888,Z888⟩,⟨(R Z1764 u100 100),Z5324,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2428,Z5722,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z328 71),Z3612,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,(R (R Z4848 u63 63) u100 100),Z1074,Z1074⟩,⟨Z1927,Z5408,Z1927,Z1927⟩,⟨Z2632,Z5811,Z2632,Z2632⟩⟩,⟨⟨Z490,Z3821,Z490,Z490⟩,⟨(R u121 Z1268 121),Z5008,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),(R Z5565 u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2786 62),Z6587,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z649 u79 79),Z4288,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1487,Z5146,Z1487,Z1487⟩,⟨Z2249,(R (R Z5639 u32 32) u96 96),Z2249,Z2249⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6906,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨Z184,Z3451,Z7600,Z184⟩,⟨Z966,Z4710,Z966,Z966⟩,⟨(R Z1814 u100 100),(R (R Z5347 u32 32) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2469,Z5745,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z364 71),Z3671,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4886,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5435 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u52 Z2668 52),Z5833,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z540 u79 79),Z3873,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5036,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2160,(R Z5585 u63 63),Z2160,Z2160⟩,⟨Z2853,Z6756,Z2853,Z2853⟩⟩,⟨⟨(R Z699 u94 94),Z4350,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1574 u32 32),Z5204,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2271,(R Z5657 u100 100),Z2271,Z2271⟩,⟨(R u121 Z3059 121),Z6988,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3247 128),Z7164,(R u65 Z20 65)⟩,⟨Z780,(R (R Z4458 u32 32) u96 96),Z780,Z780⟩,⟨(R u65 Z1689 65),(R (R (R Z5246 u32 32) u63 63) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2320,(R (R Z5686 u63 63) u100 100),Z2320,Z2320⟩⟩,⟨⟨Z288,Z3517,Z7829,Z288⟩,⟨(R u28 Z987 28),Z4789,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 Z1835 52),Z5371,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z2538 121),Z5772,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3735,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z4945,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5481,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2689 52),(R Z5859 u63 63),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z573,(R Z4046 u63 63),Z573,Z573⟩,⟨(R Z1390 u92 92),(R (R Z5075 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2212,(R (R Z5608 u32 32) u96 96),Z2212,Z2212⟩,⟨Z2878,Z6852,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,Z7284,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4506 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z5296,Z1736,Z1736⟩,⟨(R u62 Z2364 62),(R (R Z5704 u63 63) u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z310 7),Z3581,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1050,(R (R Z4833 u32 32) u96 96),Z1050,Z1050⟩,⟨Z1905,Z5395,Z1905,Z1905⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z5793,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z478,Z3780,Z478,Z478⟩,⟨Z1224,(R (R Z4982 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2070,(R (R Z5517 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2761,(R Z6047 u82 82),Z2761,Z2761⟩⟩,⟨⟨Z599,(R Z4250 u63 63),Z599,Z599⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5123 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2237,(R (R Z5625 u32 32) u96 96),Z2237,Z2237⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3422,Z7457,(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R Z4645 u63 63),Z941,Z941⟩,⟨Z1779,Z5330,Z1779,Z1779⟩,⟨Z2441,Z5730,Z2441,Z2441⟩⟩,⟨⟨Z334,Z3635,Z334,Z334⟩,⟨Z1078,Z4860,Z1078,Z1078⟩,⟨Z1940,Z5412,Z1940,Z1940⟩,⟨Z2655,(R Z5815 u63 63),Z2655,Z2655⟩⟩,⟨⟨Z499,Z3825,Z499,Z499⟩,⟨(R u121 Z1276 121),Z5014,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z5571 u63 63),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2792 62),Z6675,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z654,Z4304,Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z5173,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2253,(R (R Z5643 u32 32) u96 96),Z2253,Z2253⟩,⟨(R u57 Z3021 57),Z6923,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3456,Z7623,(R Z191 u100 100)⟩,⟨Z970,(R Z4720 u63 63),Z970,Z970⟩,⟨Z1819,(R (R (R Z5351 u32 32) u63 63) u96 96),Z1819,Z1819⟩,⟨(R Z2478 u64 64),Z5750,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z3689,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z4891,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2672 52),(R Z5837 u63 63),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z545 u79 79),Z3877,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1341,(R Z5041 u63 63),Z1341,Z1341⟩,⟨Z2171,(R (R (R Z5589 u32 32) u96 96) u100 100),Z2171,Z2171⟩,⟨Z2858,Z6761,Z2858,Z2858⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4408,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5210 u100 100),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2281,(R (R Z5662 u63 63) u100 100),Z2281,Z2281⟩,⟨(R u52 (R u28 Z3080 28) 52),Z7028,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R u57 Z3130 57) 62),Z7063,(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R (R Z4432 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1597,Z5220,Z1597,Z1597⟩,⟨Z2291,(R Z5668 u100 100),Z2291,Z2291⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3473,Z7724,(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z4745,Z976,Z976⟩,⟨(R u52 Z1824 52),(R Z5356 u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2489,Z5757,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z389 1),Z3707,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z4901,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5448 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2677 52),(R Z5846 u63 63),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z553,Z3974,Z553,Z553⟩,⟨Z1358,(R Z5046 u63 63),Z1358,Z1358⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z2864,Z6785,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3263 u125 125),(R Z7203 u82 82),(R u65 Z26 65)⟩,⟨Z799,(R (R Z4464 u32 32) u96 96),Z799,Z799⟩,⟨(R u65 Z1700 65),Z5262,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5692 u63 63) u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z293,Z3534,Z293,Z293⟩,⟨(R (R Z1017 u82 82) u92 92),Z4797,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1874,Z5376,Z1874,Z1874⟩,⟨(R u121 Z2548 121),(R Z5778 u63 63),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z453,Z3752,Z453,Z453⟩,⟨(R Z1203 u32 32),(R Z4951 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,Z5503,Z2030,Z2030⟩,⟨Z2729,Z5866,Z2729,Z2729⟩⟩,⟨⟨Z581,Z4082,Z581,Z581⟩,⟨(R u28 Z1397 28),(R (R Z5089 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2222,(R (R Z5613 u32 32) u96 96),Z2222,Z2222⟩,⟨(R u52 Z2897 52),Z6865,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,Z7302,(R u65 Z62 65)⟩,⟨(R Z859 u82 82),(R Z4552 u63 63),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1756,Z5308,Z1756,Z1756⟩,⟨Z2402,Z5710,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z317 7),Z3593,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,(R Z4838 u100 100),Z1058,Z1058⟩,⟨Z1919,Z5401,Z1919,Z1919⟩,⟨(R u52 Z2616 52),Z5799,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨Z483,Z3800,Z483,Z483⟩,⟨(R Z1233 u96 96),(R (R Z4987 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2078 u100 100),(R Z5530 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6219,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z625,(R (R Z4264 u32 32) u96 96),Z625,Z625⟩,⟨Z1459,(R Z5132 u100 100),Z1459,Z1459⟩,⟨Z2242,(R (R (R Z5631 u32 32) u63 63) u96 96),Z2242,Z2242⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨Z155,Z3430,(R Z7496 u82 82),Z155⟩,⟨Z948,Z4662,Z948,Z948⟩,⟨Z1790,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1790,Z1790⟩,⟨(R Z2452 u79 79),Z5735,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u7 Z341 7),Z3649,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1090,Z4866,Z1090,Z1090⟩,⟨Z1950,(R Z5417 u63 63),Z1950,Z1950⟩,⟨(R Z2660 u116 116),Z5823,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z517,Z3837,Z517,Z517⟩,⟨Z1288,(R Z5020 u63 63),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5576 u63 63),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2846 u63 63),Z6716,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z675,(R (R Z4320 u32 32) u96 96),Z675,Z675⟩,⟨(R u62 Z1510 62),Z5184,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2258,(R (R Z5648 u32 32) u96 96),Z2258,Z2258⟩,⟨(R u121 Z3046 121),Z6937,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u62 Z3193 62),Z7073,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),(R (R Z4444 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u79 79),(R (R Z5236 u32 32) u96 96),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2304,(R Z5673 u100 100),Z2304,Z2304⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3491,Z7808,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z980 52),(R Z4750 u63 63),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 Z1828 52),(R Z5360 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u128 Z2500 128),Z5764,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3713,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R (R Z4924 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5460,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 Z2681 52),(R Z5851 u63 63),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4002 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1381,(R Z5053 u63 63),Z1381,Z1381⟩,⟨Z2196,(R (R Z5598 u32 32) u96 96),Z2196,Z2196⟩,⟨Z2869,Z6790,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u126 Z3301 126) 128),Z7227,(R u65 Z30 65)⟩,⟨(R (R Z807 u79 79) u96 96),(R Z4469 u100 100),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1706,(R Z5267 u63 63),Z1706,Z1706⟩,⟨(R Z2347 u125 125),(R Z5696 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z297,Z3548,Z297,Z297⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z4813 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1895,Z5380,Z1895,Z1895⟩,⟨Z2560,Z5783,Z2560,Z2560⟩⟩,⟨⟨Z467,Z3757,Z467,Z467⟩,⟨(R Z1207 u32 32),Z4972,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,(R Z5508 u63 63),Z2044,Z2044⟩,⟨Z2740,(R Z5870 u63 63),Z2740,Z2740⟩⟩,⟨⟨Z590,(R (R Z4138 u32 32) u96 96),Z590,Z590⟩,⟨(R u28 Z1404 28),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2228,(R (R Z5617 u32 32) u96 96),Z2228,Z2228⟩,⟨Z2914,Z6877,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7366,(R u65 Z68 65)⟩,⟨Z884,Z4574,Z884,Z884⟩,⟨(R Z1760 u100 100),(R Z5312 u63 63),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2425 u63 63),Z5714,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z3609,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,(R Z4843 u100 100),Z1070,Z1070⟩,⟨Z1923,Z5405,Z1923,Z1923⟩,⟨(R u52 Z2623 52),Z5808,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z487,Z3808,Z487,Z487⟩,⟨(R u57 Z1242 57),(R Z5000 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u100 100),Z5547,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 Z2780 62),Z6335,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z644,Z4274,Z644,Z644⟩,⟨Z1470,(R (R Z5137 u63 63) u100 100),Z1470,Z1470⟩,⟨Z2246,(R (R Z5636 u32 32) u96 96),Z2246,Z2246⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6900,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨Z165,Z3446,(R Z7541 u82 82),Z165⟩,⟨Z958,Z4682,Z958,Z958⟩,⟨Z1805,(R (R Z5344 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2459,Z5739,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z361 71),Z3665,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R Z4875 u63 63),Z1105,Z1105⟩,⟨Z1963,(R (R Z5432 u32 32) u96 96),Z1963,Z1963⟩,⟨(R Z2664 u116 116),Z5830,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z523,Z3861,Z523,Z523⟩,⟨(R u28 Z1300 28),Z5031,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2151,Z5582,Z2151,Z2151⟩,⟨(R Z2850 u63 63),Z6733,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z680,Z4334,Z680,Z680⟩,⟨Z1553,(R Z5192 u63 63),Z1553,Z1553⟩,⟨Z2262,(R (R (R Z5652 u32 32) u63 63) u96 96),Z2262,Z2262⟩,⟨(R u121 Z3056 121),(R Z6955 u82 82),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3244 128),Z7147,(R u1 Z17 1)⟩,⟨Z771,(R (R Z4451 u32 32) u96 96),Z771,Z771⟩,⟨(R u1 Z1672 1),(R (R Z5242 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2316,(R (R Z5679 u63 63) u100 100),Z2316,Z2316⟩⟩,⟨⟨Z268,Z3503,Z7824,Z268⟩,⟨(R u28 Z984 28),Z4782,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u52 Z1832 52),Z5365,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2512 57),Z5769,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3722,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z4940 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z5471,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u52 Z2685 52),Z5855,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨Z564,Z4022,Z564,Z564⟩,⟨Z1387,Z5066,Z1387,Z1387⟩,⟨Z2207,(R (R Z5605 u32 32) u96 96),Z2207,Z2207⟩,⟨Z2875,Z6807,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,Z7273,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4486 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5290,Z1726,Z1726⟩,⟨(R u62 Z2358 62),(R (R Z5701 u63 63) u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3568,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R (R Z4830 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1900,(R Z5389 u63 63),Z1900,Z1900⟩,⟨Z2579,(R Z5787 u63 63),Z2579,Z2579⟩⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,⟨Z1215,(R (R (R Z4979 u32 32) u96 96) u100 100),Z1215,Z1215⟩,⟨Z2055,(R (R Z5514 u32 32) u96 96),Z2055,Z2055⟩,⟨Z2745,Z6031,Z2745,Z2745⟩⟩,⟨⟨(R Z596 u92 92),Z4179,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1414 28),(R (R Z5120 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2234,(R (R Z5622 u32 32) u96 96),Z2234,Z2234⟩,⟨(R u57 Z2936 57),Z6886,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R Z7398 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,(R Z4618 u63 63),Z921,Z921⟩,⟨Z1765,(R Z5326 u63 63),Z1765,Z1765⟩,⟨Z2430,Z5723,Z2430,Z2430⟩⟩,⟨⟨(R u71 Z329 71),Z3613,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,Z4852,Z1075,Z1075⟩,⟨Z1928,Z5409,Z1928,Z1928⟩,⟨Z2633,Z5812,Z2633,Z2633⟩⟩,⟨⟨Z491,Z3822,Z491,Z491⟩,⟨(R u121 Z1270 121),Z5009,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z5566,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2787 62),Z6611,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z651 u79 79),Z4290,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1490,(R Z5156 u63 63),Z1490,Z1490⟩,⟨Z2250,(R (R Z5640 u32 32) u96 96),Z2250,Z2250⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6918 u82 82),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨Z188,Z3452,Z7607,Z188⟩,⟨Z967,Z4714,Z967,Z967⟩,⟨(R Z1815 u100 100),(R (R Z5348 u32 32) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2472,Z5747,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z365 71),Z3674,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z4887,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5436 u32 32) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u52 Z2669 52),(R Z5834 u63 63),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z541 u79 79),Z3874,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5038,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2161,(R Z5586 u63 63),Z2161,Z2161⟩,⟨Z2854,Z6757,Z2854,Z2854⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4354,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1575 u32 32) u63 63),Z5206,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2272,(R Z5658 u100 100),Z2272,Z2272⟩,⟨(R u121 Z3060 121),Z7005,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3254,Z7167,(R u65 Z21 65)⟩,⟨(R Z782 u32 32),(R (R Z4460 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1692 65),(R Z5253 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2332,(R Z5688 u100 100),Z2332,Z2332⟩⟩,⟨⟨Z289,Z3519,Z7833,Z289⟩,⟨(R u52 (R u28 Z988 28) 52),Z4790,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1836,(R Z5372 u63 63),Z1836,Z1836⟩,⟨(R u121 Z2541 121),(R Z5773 u63 63),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3737,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z4946,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5486,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u52 Z2690 52),Z5860,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z574,Z4058,Z574,Z574⟩,⟨(R Z1391 u92 92),(R Z5076 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2217,(R (R Z5609 u32 32) u96 96),Z2217,Z2217⟩,⟨(R u52 Z2884 52),Z6856,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,Z7287,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z4510 u63 63) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5299,Z1743,Z1743⟩,⟨(R u62 Z2365 62),(R Z5705 u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z312 7),Z3583,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,(R (R Z4834 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1908,(R Z5396 u63 63),Z1908,Z1908⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z5794,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩⟩,⟨⟨Z479,Z3782,Z479,Z479⟩,⟨Z1227,(R (R Z4983 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2071,(R (R Z5518 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2764,Z6083,Z2764,Z2764⟩⟩,⟨⟨Z609,(R Z4252 u63 63),Z609,Z609⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5124 u32 32) u96 96),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2238,(R (R Z5626 u32 32) u96 96),Z2238,Z2238⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,Z7463,(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R Z4646 u63 63),Z942,Z942⟩,⟨Z1782,Z5333,Z1782,Z1782⟩,⟨Z2444,(R Z5731 u63 63),Z2444,Z2444⟩⟩,⟨⟨(R u7 Z335 7),Z3642,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z4861,Z1079,Z1079⟩,⟨Z1942,Z5413,Z1942,Z1942⟩,⟨Z2656,(R Z5816 u63 63),Z2656,Z2656⟩⟩,⟨⟨Z500,Z3827,Z500,Z500⟩,⟨(R u121 Z1277 121),Z5015,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z5572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2825,Z6677,Z2825,Z2825⟩⟩,⟨⟨Z657,Z4306,Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z5178,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2254,(R (R Z5644 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u57 Z3032 57),Z6927,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3458,Z7627,(R Z192 u100 100)⟩,⟨Z971,Z4724,Z971,Z971⟩,⟨Z1820,(R Z5352 u100 100),Z1820,Z1820⟩,⟨(R Z2480 u64 64),(R Z5751 u63 63),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3690,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z4892,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2673 52),Z5839,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z546,Z3878,Z546,Z546⟩,⟨(R u28 Z1346 28),Z5042,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2177,(R (R (R Z5590 u32 32) u96 96) u100 100),Z2177,Z2177⟩,⟨Z2859,Z6764,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z707 7),Z4416,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),Z5211,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2284,(R Z5663 u100 100),Z2284,Z2284⟩,⟨(R u52 (R u28 Z3091 28) 52),Z7038,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u62 (R u57 Z3131 57) 62),Z7064,(R u1 Z6 1)⟩,⟨(R u7 Z719 7),(R (R Z4434 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5222 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2293 u100 100),(R Z5669 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3475,Z7771,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z977 52),Z4747,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1825,(R Z5357 u100 100),Z1825,Z1825⟩,⟨(R u128 Z2497 128),Z5758,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3708,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R Z4902 u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5452 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2678 52),Z5848,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u28 Z554 28),Z3986,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1359,(R Z5050 u63 63),Z1359,Z1359⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z2865,Z6786,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 (R u126 Z3291 126) 128),(R Z7204 u82 82),(R u65 Z27 65)⟩,⟨Z802,(R (R (R Z4466 u32 32) u63 63) u96 96),Z802,Z802⟩,⟨(R u65 Z1701 65),Z5264,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5693 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z294,Z3545,Z294,Z294⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z4798 u63 63),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨Z1879,Z5377,Z1879,Z1879⟩,⟨(R u121 Z2550 121),Z5780,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z456,Z3754,Z456,Z456⟩,⟨(R Z1204 u32 32),(R (R Z4953 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2038,Z5504,Z2038,Z2038⟩,⟨Z2731,(R Z5867 u63 63),Z2731,Z2731⟩⟩,⟨⟨Z583,Z4084,Z583,Z583⟩,⟨(R u28 Z1398 28),(R Z5090 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2223,(R (R Z5614 u32 32) u96 96),Z2223,Z2223⟩,⟨(R Z2902 u64 64),Z6866,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,Z7303,(R u65 Z63 65)⟩,⟨Z877,Z4554,Z877,Z877⟩,⟨Z1757,(R Z5309 u63 63),Z1757,Z1757⟩,⟨Z2406,Z5711,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z318 71),Z3595,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1060,(R Z4839 u100 100),Z1060,Z1060⟩,⟨Z1920,(R Z5402 u63 63),Z1920,Z1920⟩,⟨(R u52 Z2619 52),Z5800,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z484,Z3801,Z484,Z484⟩,⟨(R Z1234 u96 96),(R (R Z4988 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2079 u100 100),Z5540,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2771 u125 125),Z6321,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z631,(R Z4266 u100 100),Z631,Z631⟩,⟨Z1461,(R Z5133 u100 100),Z1461,Z1461⟩,⟨Z2243,(R (R Z5632 u32 32) u96 96),Z2243,Z2243⟩,⟨(R u121 Z2961 121),Z6896,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z162,Z3441,(R Z7498 u82 82),Z162⟩,⟨Z950,(R Z4670 u63 63),Z950,Z950⟩,⟨Z1791,(R (R Z5341 u32 32) u96 96),Z1791,Z1791⟩,⟨(R Z2453 u79 79),Z5736,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u7 Z342 7),Z3651,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1098,(R Z4867 u63 63),Z1098,Z1098⟩,⟨Z1951,(R (R Z5418 u32 32) u96 96),Z1951,Z1951⟩,⟨(R Z2661 u116 116),Z5825,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z518,Z3840,Z518,Z518⟩,⟨(R u28 Z1290 28),Z5026,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u121 Z2128 121),Z5577,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2847 u63 63),Z6725,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z677,(R Z4322 u100 100),Z677,Z677⟩,⟨(R u62 Z1518 62),Z5185,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2259,(R (R (R Z5649 u32 32) u63 63) u96 96),Z2259,Z2259⟩,⟨(R u121 Z3047 121),Z6941,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u62 Z3194 62) u64 64),Z7077,(R u1 Z14 1)⟩,⟨(R u7 Z725 7),(R (R Z4446 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5237 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2306,(R Z5674 u100 100),Z2306,Z2306⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3498,Z7809,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z4755 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1829,(R Z5361 u100 100),Z1829,Z1829⟩,⟨(R Z2502 u110 110),Z5766,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z418 65),Z3716,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z4927,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z5462,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u52 Z2682 52),(R Z5852 u63 63),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u28 Z560 28),Z4010,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1384,Z5054,Z1384,Z1384⟩,⟨Z2198,(R (R Z5600 u32 32) u96 96),Z2198,Z2198⟩,⟨Z2872,(R Z6793 u82 82),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u126 Z3302 126) 128),Z7260,(R u65 Z31 65)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z4474 u100 100),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1712,Z5275,Z1712,Z1712⟩,⟨(R u62 Z2351 62),(R (R Z5697 u63 63) u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨Z298,Z3550,Z298,Z298⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z4826 u32 32) u96 96) u100 100),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨Z1897,(R Z5381 u63 63),Z1897,Z1897⟩,⟨(R u52 Z2563 52),Z5784,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,⟨(R Z1208 u32 32),Z4973,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2047,(R (R (R Z5509 u32 32) u96 96) u100 100),Z2047,Z2047⟩,⟨Z2741,(R Z5871 u63 63),Z2741,Z2741⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4139 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1408 28),(R (R Z5116 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2230,(R (R Z5618 u32 32) u96 96),Z2230,Z2230⟩,⟨(R u128 Z2924 128),Z6878,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,Z7379,(R u65 Z70 65)⟩,⟨Z885,(R Z4586 u63 63),Z885,Z885⟩,⟨(R Z1761 u100 100),(R (R Z5314 u32 32) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2426 u63 63),Z5715,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z3610,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,(R Z4846 u100 100),Z1072,Z1072⟩,⟨Z1924,Z5406,Z1924,Z1924⟩,⟨Z2626,Z5809,Z2626,Z2626⟩⟩,⟨⟨Z488,Z3809,Z488,Z488⟩,⟨(R u57 Z1248 57),Z5002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5549,Z2083,Z2083⟩,⟨(R u62 Z2781 62),Z6337,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z646 u79 79),Z4284,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1472,Z5142,Z1472,Z1472⟩,⟨Z2247,(R (R (R Z5637 u32 32) u63 63) u96 96),Z2247,Z2247⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6903 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨Z166,Z3447,(R Z7548 u82 82),Z166⟩,⟨Z961,Z4688,Z961,Z961⟩,⟨Z1808,(R (R Z5345 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2461,Z5740,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z362 71),Z3666,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4878,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5433 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2665,(R Z5831 u63 63),Z2665,Z2665⟩⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨(R u28 Z1302 28),Z5034,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2157,(R Z5583 u63 63),Z2157,Z2157⟩,⟨(R Z2851 u63 63),Z6744,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z683,Z4342,Z683,Z683⟩,⟨Z1564,(R (R Z5195 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2267,(R Z5653 u100 100),Z2267,Z2267⟩,⟨(R u121 Z3057 121),Z6976,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3245 128),Z7158,(R u1 Z18 1)⟩,⟨Z773,(R (R Z4454 u32 32) u96 96),Z773,Z773⟩,⟨(R u1 Z1674 1),(R (R Z5244 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2318,(R Z5682 u100 100),Z2318,Z2318⟩⟩,⟨⟨Z286,Z3505,Z7826,Z286⟩,⟨(R u52 (R u28 Z985 28) 52),(R (R Z4786 u32 32) u96 96),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1833,Z5369,Z1833,Z1833⟩,⟨(R u57 Z2518 57),Z5770,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3729,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z4942,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5472 u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u52 Z2686 52),(R Z5856 u63 63),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u28 Z565 28),Z4023,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1388 u92 92),Z5067,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2209,(R (R Z5606 u32 32) u96 96),Z2209,Z2209⟩,⟨Z2876,Z6813,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z7275,Z35⟩,⟨(R u1 Z817 1),(R Z4487 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5291 u63 63),Z1729,Z1729⟩,⟨(R u62 Z2360 62),(R Z5702 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3569,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R (R Z4831 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1902,Z5391,Z1902,Z1902⟩,⟨Z2585,(R Z5788 u63 63),Z2585,Z2585⟩⟩,⟨⟨Z476,Z3763,Z476,Z476⟩,⟨Z1220,(R (R Z4980 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2058,(R (R Z5515 u32 32) u96 96),Z2058,Z2058⟩,⟨Z2757,Z6041,Z2757,Z2757⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4201 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5121 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2235,(R (R Z5623 u32 32) u96 96),Z2235,Z2235⟩,⟨(R u57 Z2944 57),(R Z6887 u82 82),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R Z7408 u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z4619 u63 63),Z938,Z938⟩,⟨Z1771,(R (R Z5327 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2438,(R Z5724 u63 63),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z332 71),Z3620,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z4856,Z1076,Z1076⟩,⟨Z1931,Z5410,Z1931,Z1931⟩,⟨Z2651,(R Z5813 u63 63),Z2651,Z2651⟩⟩,⟨⟨Z492,Z3823,Z492,Z492⟩,⟨(R u121 Z1271 121),Z5010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),Z5568,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2789 62),Z6615,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z652,Z4298,Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z5157,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2251,(R (R Z5641 u32 32) u96 96),Z2251,Z2251⟩,⟨Z3018,Z6919,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3454,Z7614,(R Z189 u100 100)⟩,⟨Z968,Z4716,Z968,Z968⟩,⟨(R Z1816 u100 100),(R (R Z5349 u32 32) u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2475 u64 64),Z5748,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z3675,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z4888 u63 63),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5437 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u52 Z2670 52),Z5835,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z543,Z3875,Z543,Z543⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5039,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2162,(R (R (R Z5587 u32 32) u96 96) u100 100),Z2162,Z2162⟩,⟨Z2855,Z6759,Z2855,Z2855⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4368 u63 63),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z5207 u63 63),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2275,(R Z5660 u100 100),Z2275,Z2275⟩,⟨Z3069,Z7016,Z3069,Z3069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3255,Z7197,(R u65 Z22 65)⟩,⟨(R Z783 u32 32),(R (R Z4461 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1694 65),(R Z5256 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2334,(R Z5689 u100 100),Z2334,Z2334⟩⟩,⟨⟨Z290,Z3522,Z7834,Z290⟩,⟨(R u52 Z989 52),Z4791,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 Z1837 52),Z5373,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2542 121),Z5775,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z436,Z3738,Z436,Z436⟩,⟨(R u71 Z1174 71),Z4948,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5487 u63 63),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u52 Z2691 52),(R Z5861 u63 63),(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z576,Z4064,Z576,Z576⟩,⟨(R Z1392 u92 92),Z5082,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2219,(R (R Z5610 u32 32) u96 96),Z2219,Z2219⟩,⟨(R u52 Z2885 52),Z6858,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R Z7293 u82 82),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z4541,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z5300,Z1744,Z1744⟩,⟨(R u62 Z2367 62),(R (R Z5706 u63 63) u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3585,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,(R (R Z4835 u32 32) u96 96),Z1053,Z1053⟩,⟨Z1909,Z5397,Z1909,Z1909⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z5795 u63 63),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z480,Z3783,Z480,Z480⟩,⟨(R Z1229 u96 96),(R (R Z4984 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2072,(R (R Z5519 u32 32) u96 96),Z2072,Z2072⟩,⟨(R (R Z2766 u118 118) u125 125),Z6111,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z615,Z4254,Z615,Z615⟩,⟨Z1447,(R (R Z5125 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2239,(R (R Z5628 u32 32) u96 96),Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,Z7464,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4648 u63 63),Z943,Z943⟩,⟨Z1787,Z5334,Z1787,Z1787⟩,⟨(R Z2449 u79 79),Z5732,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 Z336 7),Z3644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z4862,Z1082,Z1082⟩,⟨Z1945,(R Z5414 u63 63),Z1945,Z1945⟩,⟨Z2657,Z5819,Z2657,Z2657⟩⟩,⟨⟨Z503,Z3830,Z503,Z503⟩,⟨(R u121 Z1279 121),Z5017,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z5573,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2826,Z6699,Z2826,Z2826⟩⟩,⟨⟨Z658,Z4308,Z658,Z658⟩,⟨(R Z1499 u125 125),Z5179,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2255,(R (R Z5645 u32 32) u96 96),Z2255,Z2255⟩,⟨(R u57 Z3033 57),Z6928,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z194,Z3469,Z7639,Z194⟩,⟨(R u28 Z972 28),(R Z4726 u63 63),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u52 Z1821 52),(R Z5353 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2485,(R Z5752 u63 63),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z370 71),Z3691,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z4893 u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R (R Z5441 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2674 52),Z5841,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u28 Z549 28),Z3879,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1347 28),Z5043,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2860,Z6775,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z5214,Z1590,Z1590⟩,⟨Z2287,(R Z5665 u100 100),Z2287,Z2287⟩,⟨(R u128 Z3103 128),(R Z7054 u82 82),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u62 Z3191 62),(R Z7068 u82 82),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R (R Z4440 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5233,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2294 u100 100),(R Z5670 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3488,Z7798,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z978 28),Z4748,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u52 Z1826 52),(R Z5358 u100 100),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2498,Z5759,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z401 1),Z3710,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1146 7),(R Z4903 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R (R Z5453 u63 63) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 Z2679 52),(R Z5849 u63 63),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z555,Z3988,Z555,Z555⟩,⟨Z1378,Z5051,Z1378,Z1378⟩,⟨Z2189,(R (R (R Z5596 u32 32) u96 96) u100 100),Z2189,Z2189⟩,⟨Z2866,Z6788,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 (R u126 Z3292 126) 128),(R Z7212 u82 82),(R u65 Z28 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R (R Z4467 u32 32) u63 63) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1703 65),Z5265,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5694 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z295,Z3546,Z295,Z295⟩,⟨(R (R Z1019 u82 82) u116 116),(R (R Z4800 u32 32) u96 96),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨Z1893,Z5378,Z1893,Z1893⟩,⟨(R u121 Z2551 121),Z5781,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z459,Z3755,Z459,Z459⟩,⟨Z1205,(R (R Z4966 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2041,Z5506,Z2041,Z2041⟩,⟨Z2735,(R Z5868 u63 63),Z2735,Z2735⟩⟩,⟨⟨Z585,Z4094,Z585,Z585⟩,⟨(R u28 Z1402 28),Z5100,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2224,(R (R Z5615 u32 32) u96 96),Z2224,Z2224⟩,⟨(R u128 Z2912 128),Z6874,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7328,(R u65 Z65 65)⟩,⟨Z879,Z4562,Z879,Z879⟩,⟨Z1758,Z5310,Z1758,Z1758⟩,⟨Z2408,Z5712,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z319 71),Z3596,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,(R Z4840 u100 100),Z1064,Z1064⟩,⟨Z1921,Z5403,Z1921,Z1921⟩,⟨(R u52 Z2620 52),Z5805,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z485,Z3805,Z485,Z485⟩,⟨Z1235,(R (R Z4989 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2080,Z5542,Z2080,Z2080⟩,⟨(R u62 Z2774 62),Z6323,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z632,(R Z4268 u100 100),Z632,Z632⟩,⟨Z1464,(R Z5135 u100 100),Z1464,Z1464⟩,⟨Z2244,(R (R Z5634 u32 32) u96 96),Z2244,Z2244⟩,⟨(R u121 Z2962 121),Z6897,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z163,Z3443,(R Z7508 u82 82),Z163⟩,⟨Z952,Z4674,Z952,Z952⟩,⟨Z1802,(R (R Z5342 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2454,(R Z5737 u63 63),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z343 7),Z3661,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1101,Z4869,Z1101,Z1101⟩,⟨Z1954,Z5429,Z1954,Z1954⟩,⟨(R Z2662 u116 116),Z5826,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,⟨(R u28 Z1291 28),Z5027,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2131,Z5579,Z2131,Z2131⟩,⟨Z2848,Z6731,Z2848,Z2848⟩⟩,⟨⟨Z678,Z4330,Z678,Z678⟩,⟨(R u62 Z1519 62),Z5190,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2260,(R (R Z5650 u32 32) u96 96),Z2260,Z2260⟩,⟨(R u121 Z3048 121),(R Z6951 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3242 128),Z7078,(R u1 Z15 1)⟩,⟨Z758,(R (R Z4448 u32 32) u96 96),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5240 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2310,(R Z5675 u100 100),Z2310,Z2310⟩⟩,⟨⟨Z247,Z3500,Z7812,Z247⟩,⟨Z982,Z4762,Z982,Z982⟩,⟨(R u52 Z1830 52),(R (R Z5362 u63 63) u100 100),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2507,(R Z5767 u63 63),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z421 65),Z3718,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z4935,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z5463 u63 63),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u52 Z2683 52),Z5853,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u28 Z562 28),Z4014,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1385,(R Z5056 u63 63),Z1385,Z1385⟩,⟨Z2200,(R (R Z5601 u32 32) u96 96),Z2200,Z2200⟩,⟨Z2873,(R Z6801 u82 82),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u126 Z3304 126) 128),Z7265,(R u65 Z32 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z4478 u100 100),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨(R u62 Z2354 62),(R Z5699 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3551,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R (R Z4828 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1898,Z5384,Z1898,Z1898⟩,⟨(R u52 Z2564 52),(R Z5785 u63 63),(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z470,Z3759,Z470,Z470⟩,⟨Z1209,Z4975,Z1209,Z1209⟩,⟨Z2052,(R (R Z5511 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2743,(R Z5872 u63 63),Z2743,Z2743⟩⟩,⟨⟨Z594,Z4150,Z594,Z594⟩,⟨(R u28 Z1409 28),(R (R Z5117 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2232,(R (R Z5619 u32 32) u96 96),Z2232,Z2232⟩,⟨(R (R Z2927 u116 116) u118 118),Z6884,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3384,Z7384,(R Z87 u82 82)⟩,⟨Z887,Z4594,Z887,Z887⟩,⟨(R Z1762 u100 100),(R Z5315 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2427 u63 63),(R Z5716 u63 63),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z3611,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,(R Z4847 u100 100),Z1073,Z1073⟩,⟨Z1925,(R Z5407 u63 63),Z1925,Z1925⟩,⟨Z2629,(R Z5810 u63 63),Z2629,Z2629⟩⟩,⟨⟨Z489,Z3818,Z489,Z489⟩,⟨(R u121 Z1265 121),Z5005,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z5564,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2783 62),Z6345,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z647 u79 79),Z4286,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1484,Z5144,Z1484,Z1484⟩,⟨Z2248,(R (R Z5638 u32 32) u96 96),Z2248,Z2248⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6905,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨Z181,Z3449,(R Z7549 u82 82),Z181⟩,⟨Z964,(R Z4706 u63 63),Z964,Z964⟩,⟨(R Z1813 u100 100),(R (R Z5346 u32 32) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2463,Z5741,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z363 71),Z3670,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z4882 u63 63),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R Z1973 u118 118),(R (R Z5434 u32 32) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u52 Z2667 52),Z5832,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z535,Z3868,Z535,Z535⟩,⟨Z1313,(R Z5035 u63 63),Z1313,Z1313⟩,⟨Z2159,Z5584,Z2159,Z2159⟩,⟨Z2852,Z6749,Z2852,Z2852⟩⟩,⟨⟨Z689,Z4344,Z689,Z689⟩,⟨Z1565,Z5197,Z1565,Z1565⟩,⟨Z2269,(R Z5656 u100 100),Z2269,Z2269⟩,⟨(R u121 Z3058 121),Z6978,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3246 128),Z7163,(R u65 Z19 65)⟩,⟨(R Z779 u32 32),(R (R Z4457 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1675 1),(R (R Z5245 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2319,(R Z5685 u100 100),Z2319,Z2319⟩⟩,⟨⟨Z287,Z3506,Z7827,Z287⟩,⟨(R u52 Z986 52),(R Z4787 u100 100),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u52 Z1834 52),Z5370,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2535 121),Z5771,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3733,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z4944,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5479,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z2688 52),Z5858,(R u52 Z2688 52),(R u52 Z2688 52)⟩⟩,⟨⟨(R u28 Z566 28),Z4038,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1389 u92 92),Z5071,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2210,(R (R (R Z5607 u32 32) u63 63) u96 96),Z2210,Z2210⟩,⟨Z2877,Z6815,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,Z7283,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4494 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5294,Z1735,Z1735⟩,⟨(R u62 Z2362 62),(R Z5703 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3570,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R (R Z4832 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1903,Z5393,Z1903,Z1903⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5792,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z477,Z3778,Z477,Z477⟩,⟨Z1221,(R (R Z4981 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2059,(R (R Z5516 u32 32) u96 96),Z2059,Z2059⟩,⟨Z2758,Z6043,Z2758,Z2758⟩⟩,⟨⟨(R Z598 u92 92),Z4248,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1418 28),(R (R Z5122 u32 32) u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2236,(R (R (R Z5624 u32 32) u63 63) u96 96),Z2236,Z2236⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,Z7439,(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z4644,Z940,Z940⟩,⟨Z1773,(R Z5328 u100 100),Z1773,Z1773⟩,⟨Z2439,Z5725,Z2439,Z2439⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3633,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1077,Z4859,Z1077,Z1077⟩,⟨Z1937,(R Z5411 u63 63),Z1937,Z1937⟩,⟨Z2652,Z5814,Z2652,Z2652⟩⟩,⟨⟨Z493,Z3824,Z493,Z493⟩,⟨(R u121 Z1274 121),Z5013,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),Z5570,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2790 62),Z6639,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z653,Z4300,Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z5161,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2252,(R (R (R Z5642 u32 32) u63 63) u96 96),Z2252,Z2252⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3455,Z7615,(R Z190 u100 100)⟩,⟨Z969,(R Z4718 u63 63),Z969,Z969⟩,⟨Z1817,(R (R Z5350 u32 32) u96 96),Z1817,Z1817⟩,⟨(R Z2477 u64 64),(R Z5749 u63 63),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z3677,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z4890,Z1129,Z1129⟩,⟨Z1977,(R (R Z5438 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u52 Z2671 52),(R Z5836 u63 63),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z544 u79 79),Z3876,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z5040,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2164,(R (R (R Z5588 u32 32) u96 96) u100 100),Z2164,Z2164⟩,⟨Z2857,Z6760,Z2857,Z2857⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4372 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5209 u32 32) u96 96),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2278,(R Z5661 u100 100),Z2278,Z2278⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3256,Z7198,(R u65 Z23 65)⟩,⟨Z795,(R (R Z4462 u32 32) u96 96),Z795,Z795⟩,⟨(R u65 Z1695 65),(R (R Z5257 u63 63) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2336,(R Z5690 u100 100),Z2336,Z2336⟩⟩,⟨⟨Z291,Z3524,Z7843,Z291⟩,⟨(R u52 (R u28 Z990 28) 52),Z4793,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u52 Z1838 52),Z5374,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2544 121),Z5776,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,⟨(R u71 Z1175 71),Z4949,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5492,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 Z2692 52),(R Z5862 u63 63),(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨Z577,(R (R Z4070 u32 32) u96 96),Z577,Z577⟩,⟨Z1393,Z5085,Z1393,Z1393⟩,⟨Z2220,(R (R Z5611 u32 32) u96 96),Z2220,Z2220⟩,⟨Z2888,Z6859,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,Z7294,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z4548,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5301,Z1746,Z1746⟩,⟨(R u62 Z2368 62),(R (R Z5707 u63 63) u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3586,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,(R (R Z4836 u32 32) u96 96),Z1054,Z1054⟩,⟨Z1911,Z5399,Z1911,Z1911⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z5796,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z481,Z3795,Z481,Z481⟩,⟨(R Z1230 u96 96),(R (R Z4985 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2076,(R (R (R Z5520 u32 32) u63 63) u96 96),Z2076,Z2076⟩,⟨(R (R Z2767 u118 118) u125 125),Z6151,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z620,(R (R Z4262 u32 32) u96 96),Z620,Z620⟩,⟨Z1450,(R (R (R Z5126 u32 32) u63 63) u96 96),Z1450,Z1450⟩,⟨Z2240,(R (R Z5629 u32 32) u96 96),Z2240,Z2240⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,Z7465,(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4650,Z945,Z945⟩,⟨Z1788,Z5336,Z1788,Z1788⟩,⟨(R Z2450 u79 79),Z5733,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u7 Z339 7),Z3645,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z4864,Z1088,Z1088⟩,⟨Z1948,Z5415,Z1948,Z1948⟩,⟨Z2658,Z5821,Z2658,Z2658⟩⟩,⟨⟨Z514,Z3833,Z514,Z514⟩,⟨(R u121 Z1280 121),Z5018,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z5574,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2837,Z6713,Z2837,Z2837⟩⟩,⟨⟨Z663,(R (R Z4318 u32 32) u96 96),Z663,Z663⟩,⟨(R u62 Z1507 62),Z5180,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2256,(R (R (R Z5646 u32 32) u63 63) u96 96),Z2256,Z2256⟩,⟨(R u57 Z3034 57),(R Z6932 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3471,Z7686,(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R (R Z4738 u32 32) u96 96),Z973,Z973⟩,⟨Z1822,(R Z5354 u100 100),Z1822,Z1822⟩,⟨(R u128 Z2486 128),Z5754,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z386,Z3694,Z386,Z386⟩,⟨(R u7 Z1139 7),Z4896,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5442 u32 32) u63 63) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2675 52),(R Z5842 u63 63),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,⟨(R u28 Z1349 28),Z5044,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2862,(R Z6779 u82 82),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1592,Z5215,Z1592,Z1592⟩,⟨(R Z2289 u100 100),(R Z5666 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z7055,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41741 ok41741)
