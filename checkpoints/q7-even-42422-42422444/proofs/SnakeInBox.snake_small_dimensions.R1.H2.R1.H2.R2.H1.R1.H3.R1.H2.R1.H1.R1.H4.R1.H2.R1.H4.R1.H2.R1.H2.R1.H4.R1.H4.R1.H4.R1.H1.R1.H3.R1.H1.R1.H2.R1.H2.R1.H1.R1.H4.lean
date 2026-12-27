import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 112157300359244) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 972865487422292000) (lf 125908377182403) (lf 125908377182403)) (lf 1099008066820260036)) (node (node (lf 109960827576452) (lf 131950455947360) (lf 109960827576452) (lf 109960827576452)) (node (lf 837765199679471754) (lf 1103472078591655956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118760746287240) (lf 108858631127110) (lf 118760746287240) (lf 118760746287240)) (lf 69826572574767)) (node (node (lf 1204243) (lf 1116991671687872552) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 7305658325498614562824) (lf 1466419) (lf 1466419)) (lf 14430134467) (lf 136905708437688)) (node (node (lf 102815008792731) (lf 9150503893848021368884) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221098) (lf 7305739392490930634764) (lf 855787295844221098) (lf 855787295844221098)) (lf 8120901705) (lf 3211559))) (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 9150611997831264501844) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 6789194543922755797030) (lf 1630279) (lf 1630279)) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 136347898544139) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 1103483074781839396) (lf 130303739125901) (lf 130303739125901)) (lf 121509793849541) (lf 62129856913489)) (node (node (lf 5704491029) (lf 1117009263874179112) (lf 5704491029) (lf 5704491029)) (node (lf 1387139475112755220) (lf 855758701360300040) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 119311307415701) (lf 1040481)) (node (node (lf 88521223397517) (lf 98964503085108) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179320012783646) (lf 7231862348601457147924) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 14966939803) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3178881) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 1117019159478976608) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 7969822195638356869162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500754985)) (node (node (lf 1187979) (lf 810733703289798684) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 5460866824533992112136) (lf 3154468903) (lf 3154468903)) (lf 7449747535) (lf 2023669)) (node (node (lf 1237015) (lf 136347898544168) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 1071931485487693832) (lf 16577405079) (lf 16577405079)) (lf 122610110881943) (lf 3178765)) (node (node (lf 6375612447) (lf 1035930177333149754) (lf 6375612447) (lf 6375612447)) (node (lf 12416589985) (lf 891794095449096212) (lf 12416589985) (lf 12416589985)) (lf 12913153249393488019486) (lf 3162439))) (node (node (node (lf 319495) (lf 963872584167505978) (lf 319495) (lf 319495)) (node (lf 31338833158153) (lf 1117019159881777254) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 909828285167910968) (lf 44535120437257) (lf 44535120437257)) (lf 61030076604459)) (node (node (lf 2214731789) (lf 1026906485403975708) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 7969669054559328321544) (lf 1450033) (lf 1450033)) (lf 62127843418185) (lf 8121147495)) (node (node (lf 5973155863) (lf 1035922479141093420) (lf 5973155863) (lf 5973155863)) (node (lf 8120639541) (lf 666609717644263436) (lf 8120639541) (lf 8120639541)) (lf 48934106603593) (lf 3293463)) (node (node (lf 14966841503) (lf 8855464086054305038408) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 891795194960723990) (lf 15235342531) (lf 15235342531)) (lf 7181475939) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1026932873683042380) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 8781397866791225835556) (lf 117111478853765) (lf 117111478853765)) (lf 1099008066820014244)) (node (node (lf 614411) (lf 136347495694347) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1103490770289606676) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328513094792527882) (lf 999917871512141912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 110620845065368920025317422)) (node (node (lf 10134659219) (lf 954873077803057192) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8781397851398063046664) (lf 12148170915) (lf 12148170915)) (lf 1744981) (lf 2007277)) (node (node (lf 12550660251) (lf 9150539922645040398388) (lf 12550660251) (lf 12550660251)) (node (lf 855786745484361882) (lf 76972793921548) (lf 855786745484361882) (lf 855786745484361882)) (lf 136903762026697) (lf 3326247))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 1080980467258097748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 7305739406784581795878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1071983720075411622)) (node (node (lf 7526974222789667537028) (lf 900805692213231644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1103500666968145956) (lf 130303739076749) (lf 130303739076749)) (lf 121509793800333) (lf 62129454063665)) (node (node (lf 117108525670547) (lf 126450683084840) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 882780300735184904) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9002984002601856041108) (lf 1729451534196801632)) (node (node (lf 121506840682645) (lf 7822320309438543102010) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 6789167512429386874900) (lf 1564859) (lf 1564859)) (lf 122060556288154) (lf 3440955))) (node (node (node (lf 9463472261) (lf 6442778631) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 1117024657037197408) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 828759095439196208) (lf 44535120453701) (lf 44535120453701)) (lf 62129454227497)) (node (node (lf 1695889) (lf 8486403079600620503068) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 5903624711100845686792) (lf 7449468967) (lf 7449468967)) (lf 6375989319) (lf 2023651)) (node (node (lf 14429642899) (lf 8412526040109193527340) (lf 14429642899) (lf 14429642899)) (node (lf 12819161239) (lf 6051198665889813790732) (lf 12819161239) (lf 12819161239)) (lf 122609976631495) (lf 3293453)) (node (node (lf 4228112407) (lf 8412634141893413404744) (lf 4228112407) (lf 4228112407)) (node (lf 104465954111648) (lf 972858890352525332) (lf 104465954111648) (lf 104465954111648)) (lf 14967038159) (lf 3293511))) (node (node (node (lf 1368199) (lf 963880280480464968) (lf 1368199) (lf 1368199)) (node (lf 57728186064937) (lf 1117024657439916144) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333810761) (lf 972878681561825336) (lf 57730333810761) (lf 57730333810761)) (lf 13355938164155175485482)) (node (node (lf 3288473609) (lf 810742494416699432) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 6789122469836043321352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 101553310987325458780586000) (lf 16712130791)) (node (node (lf 3825377289) (lf 9150611975841031946284) (lf 3825377289) (lf 3825377289)) (node (lf 2039993) (lf 6051252709085342334988) (lf 2039993) (lf 2039993)) (lf 66526426882121) (lf 3244315)) (node (node (lf 10625756950164884652048) (lf 8855473093253559795784) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 972859989864153110) (lf 1613893) (lf 1613893)) (lf 15369789603) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1117004866230616140) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 7969786163542802956324) (lf 125907840311429) (lf 125907840311429)) (lf 57731273252903)) (node (node (lf 1663115) (lf 9329164384) (lf 1663115) (lf 1663115)) (node (lf 1351106279510409228) (lf 1103469879702585366) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 927853687049044106) (lf 132507192058031)) (node (node (lf 10403111059) (lf 1080973869248479272) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 7305703361494888349704) (lf 1466515) (lf 1466515)) (lf 12544182333624451366932) (lf 1941693)) (node (node (lf 18143888236565) (lf 1116991671688233012) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 675621314945531924) (lf 12685107357) (lf 12685107357)) (lf 1117012018962530504) (lf 3522861))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1026938371241181270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 8191183122324250886182) (lf 127007083520195) (lf 127007083520195)) (lf 62129454243941)) (node (node (lf 253969) (lf 7822194192156302082076) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 1103500668310323256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1062962225558880396) (lf 132507124990128)) (node (node (lf 117110136348821) (lf 1035953265466703912) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 8191246156226359771144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 52232775721031) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 8855355991966666555450) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564831) (lf 7231916391796985692180) (lf 1564831) (lf 1564831)) (lf 1810637) (lf 3277119))) (node (node (node (lf 10000375941) (lf 131948911853579) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 9150621013826612281444) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 7305793459875714990136) (lf 48933703852103) (lf 48933703852103)) (lf 66528037642313)) (node (node (lf 1302663) (lf 8855392004271011168284) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 7969660047360073564168) (lf 12819243183) (lf 12819243183)) (lf 14966972619) (lf 1859763)) (node (node (lf 1543675913) (lf 918828888426643500) (lf 1543675913) (lf 1543675913)) (node (lf 1107989974287270054) (lf 6789068428839538032652) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 135804653068439) (lf 3244303)) (node (node (lf 10805829783) (lf 9150539933640156676168) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 720658410730946582) (lf 5033730115) (lf 5033730115)) (lf 53332690018337) (lf 3342667))) (node (node (node (lf 4899282953) (lf 1117002668079775816) (lf 4899282953) (lf 4899282953)) (node (lf 58827831877675) (lf 1103472077786349576) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125765) (lf 972881980096708670) (lf 119310502125765) (lf 119310502125765)) (lf 15906676941)) (node (node (lf 5436219409) (lf 1026915279751708712) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 720650714149552136) (lf 11879702701) (lf 11879702701)) (lf 101553901350691461164236816) (lf 2023655)) (node (node (lf 5972959241) (lf 94566456573996) (lf 5972959241) (lf 5972959241)) (node (lf 1414164371814629418) (lf 7305649320498383061004) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66526963769429) (lf 3440925)) (node (node (lf 1335331) (lf 109959619362888) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 7305793443383040573466) (lf 55531042086981) (lf 55531042086981)) (lf 1876069) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1026937269984690260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 90166933454884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143526567)) (node (node (lf 81000833945388945089052676) (lf 136348770959466) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 1103472079396962336) (lf 130304007577771) (lf 130304007577771)) (lf 42336231399437) (lf 131957436039342)) (node (node (lf 14161240211) (lf 1026932871938015272) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869924) (lf 7969822176946659196936) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 121510330785989) (lf 8523604031)) (node (node (lf 1279039888305635348) (lf 9150611980239078457396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 720657309608706068) (lf 12685058221) (lf 12685058221)) (lf 14967087259) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1117018059967332448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 91266445082662) (lf 127007486173379) (lf 127007486173379)) (lf 66528037642343)) (node (node (lf 385055) (lf 8412526031313100505116) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 134703462809670) (lf 3288719403) (lf 3288719403)) (lf 1695823) (lf 974899)) (node (node (lf 954862087519248530) (lf 1117019159478976552) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819308711) (lf 972852292208951304) (lf 12819308711) (lf 12819308711)) (lf 119311441748167) (lf 3227913)) (node (node (lf 1302559) (lf 8855401027962940342330) (lf 1302559) (lf 1302559)) (node (lf 12819308705) (lf 828743700665794580) (lf 12819308705) (lf 12819308705)) (lf 14832738461) (lf 3178821))) (node (node (node (lf 13221666949) (lf 1035926879402246196) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1117018060370149476) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 891813886658396216) (lf 48933166964745) (lf 48933166964745)) (lf 108807456308923179341512744)) (node (node (lf 1695919) (lf 85769021292572) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 6124994647185017716744) (lf 16040452267) (lf 16040452267)) (lf 16040845519) (lf 2007269)) (node (node (lf 3825475607) (lf 8855392013067104190508) (lf 3825475607) (lf 3825475607)) (node (lf 1107989973884518550) (lf 7453151215494289850380) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 9076770979996205891734) (lf 3162391)) (node (node (lf 12819095707) (lf 1080973869248675912) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 7305739397988488773654) (lf 14161584323) (lf 14161584323)) (lf 53332287299617) (lf 3490125))) (node (node (node (lf 900799099506311300) (lf 1035944471588290644) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 134699302060040) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118760746303684) (lf 972885277557784644) (lf 118760746303684) (lf 118760746303684)) (lf 62129856929895)) (node (node (lf 10805715081) (lf 94566456066088) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 738665112659066888) (lf 16174686381) (lf 16174686381)) (lf 1745107) (lf 66527500640313)) (node (node (lf 85231410240267290920763402) (lf 8855274923874838855732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 765688907835981836) (lf 105015911276715) (lf 105015911276715)) (lf 8120901717) (lf 3277089)) (node (node (lf 11208532131) (lf 954875277631717452) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 828750299346173984) (lf 117111478853827) (lf 117111478853827)) (lf 1603336999258325028) (lf 3277151))))) (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 1117004865827766348) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 6494001601647080685604) (lf 117111747322053) (lf 117111747322053)) (lf 1099008066820260004)) (node (node (lf 106507) (lf 131950724382816) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1103473178103300116) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 972886378143219782) (lf 1663051) (lf 1663051)) (lf 69826438324327)) (node (node (lf 1543675923) (lf 98964502642728) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 747672310303211528) (lf 3959857203) (lf 3959857203)) (lf 14430134419) (lf 1121531563521802424)) (node (node (lf 10671595675) (lf 918833288486420532) (lf 10671595675) (lf 10671595675)) (node (lf 855787295844221082) (lf 7453313345080875483148) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311441764553) (lf 3227943))) (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1026937271729553492) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 792724800862027814) (lf 56630687899719) (lf 56630687899719)) (lf 135805189808295)) (node (node (lf 112711552835717) (lf 136348771008632) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1103486373316771876) (lf 97318390243469) (lf 97318390243469)) (lf 130305886871749) (lf 62129856913457)) (node (node (lf 5704687637) (lf 1117010363385823272) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740197) (lf 7305793433487435923464) (lf 101716973740197) (lf 101716973740197)) (lf 121510330671253) (lf 991345)) (node (node (lf 121506840682651) (lf 9150666023434607001652) (lf 121506840682651) (lf 121506840682651)) (node (lf 11732696719070832476190) (lf 7969732111551181389844) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 14161633435) (lf 3506485))) (node (node (node (lf 4630618117) (lf 837755301926486044) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 126452293746784) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 828755796904312874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 57731273269289)) (node (node (lf 1187975) (lf 7379535384781250838556) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 7305541231908302716936) (lf 4228243499) (lf 4228243499)) (lf 5302214727) (lf 2007267)) (node (node (lf 5838725143) (lf 7527082324569524437036) (lf 5838725143) (lf 5838725143)) (node (lf 12819259559) (lf 5534689831825006821388) (lf 12819259559) (lf 12819259559)) (lf 135804250415303) (lf 3195149)) (node (node (lf 2080595991) (lf 9150666026733141884986) (lf 2080595991) (lf 2080595991)) (node (lf 104466222612656) (lf 891794097059708948) (lf 104466222612656) (lf 104466222612656)) (lf 12913288357932668928030) (lf 3211591))) (node (node (node (lf 581639) (lf 1080966174479351866) (lf 581639) (lf 581639)) (node (lf 57728185999397) (lf 1117024657037197418) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 909828286778523704) (lf 57730333745221) (lf 57730333745221)) (lf 1630363545429098570)) (node (node (lf 3288473613) (lf 85770363551772) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 675614717875765256) (lf 26941189365801) (lf 26941189365801)) (lf 62128917192781) (lf 8121147479)) (node (node (lf 2214764553) (lf 94565114314796) (lf 2214764553) (lf 2214764553)) (node (lf 8120639529) (lf 8781316788803793485836) (lf 8120639529) (lf 8120639529)) (lf 66526426882133) (lf 3326231)) (node (node (lf 1318945) (lf 9150611991234194735176) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 7969885235038023893014) (lf 14161633475) (lf 14161633475)) (lf 7181492323) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 1117004865827848268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571875973) (lf 765702101975515172) (lf 125907571875973) (lf 125907571875973)) (lf 1892455)) (node (node (lf 1155211) (lf 136348770959456) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 1103500665894404116) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1071975465952804952) (lf 13893214411) (lf 13893214411)) (lf 110621361578709332567638062)) (node (node (lf 10403094675) (lf 109957605818408) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 6789167505832317108232) (lf 12148170899) (lf 12148170899)) (lf 48933972254741) (lf 2007261)) (node (node (lf 12550627475) (lf 954862085505450036) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 5903633724897170210836) (lf 1548475) (lf 1548475)) (lf 1117012018962530504) (lf 3195179))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 1117009264277127252) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768226848774) (lf 7453313359374526644262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1108012517094375590)) (node (node (lf 7527046280383705464964) (lf 1026906483658653724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1103503965503078436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 130305886822541) (lf 132507192107185)) (node (node (lf 117110136283283) (lf 131948912312360) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 7453376393276635529224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9003002017000365523092) (lf 3187075)) (node (node (lf 103914654638221) (lf 7896107285733515526202) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 7231889370199221420052) (lf 12819325103) (lf 12819325103)) (lf 120960373571738) (lf 3162431))) (node (node (node (lf 10000343173) (lf 9328918568) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 131949851967584) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 96764003221552) (lf 48933166964805) (lf 48933166964805)) (lf 66527500738633)) (node (node (lf 1302667) (lf 918820092333621276) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 6789068426640514777096) (lf 7449600047) (lf 7449600047)) (lf 7449731143) (lf 2023635)) (node (node (lf 14429708439) (lf 9150395803058917769260) (lf 14429708439) (lf 14429708439)) (node (lf 16577454231) (lf 6124985642184786214924) (lf 16577454231) (lf 16577454231)) (lf 122609976631447) (lf 3326221)) (node (node (lf 6375596055) (lf 8855355999663247949896) (lf 6375596055) (lf 6375596055)) (node (lf 103366442483872) (lf 6051252714582900473878) (lf 103366442483872) (lf 103366442483872)) (lf 14967038111) (lf 3342663))) (node (node (node (lf 1630343) (lf 109957605818375) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 1103463281693196296) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852041) (lf 999900279326097464) (lf 48933703852041) (lf 48933703852041)) (lf 16175177957)) (node (node (lf 5435957257) (lf 837764092583575592) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 7305631303900850290696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 101553901283135817486237712) (lf 16712130775)) (node (node (lf 5972860937) (lf 1026915281496997932) (lf 5972860937) (lf 5972860937)) (node (lf 16711622837) (lf 720652911562194956) (lf 16711622837) (lf 16711622837)) (lf 5973401673) (lf 3277083)) (node (node (lf 10805829789) (lf 9150620998433449492552) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 720660608143589402) (lf 46734412161093) (lf 46734412161093)) (lf 15504007363) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3228009) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 963886874932985940) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 792723701350400036) (lf 125908377182341) (lf 125908377182341)) (lf 61029808136231)) (node (node (lf 1155085) (lf 1080990363466727526) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1103472078725873686) (lf 97318390292645) (lf 97318390292645)) (lf 1679437) (lf 131957436235982)) (node (node (lf 12013723795) (lf 1117002666804314152) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 792708308187611144) (lf 12550824099) (lf 12550824099)) (lf 1531270608053633044) (lf 1810621)) (node (node (lf 18143888236557) (lf 98964503003188) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548469) (lf 693635711844433940) (lf 1548469) (lf 1548469)) (lf 136354006221000) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682631049348) (lf 1117010363788755030) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393167559) (lf 828753597881057318) (lf 118211393167559) (lf 118211393167559)) (lf 66527500755045)) (node (node (lf 647185) (lf 8412490002516081475612) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 134702523285560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1062970472097464460) (lf 16175186096)) (node (node (lf 117110136283269) (lf 1080989262411497512) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819308723) (lf 891787499989942280) (lf 12819308723) (lf 12819308723)) (lf 52232775720983) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 9150503897146556252218) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819341497) (lf 7969786154746709934100) (lf 12819341497) (lf 12819341497)) (lf 1810589) (lf 3309887))) (node (node (node (lf 11074117765) (lf 136348770959400) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 125352782151780) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 7453367412465659838520) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642281)) (node (node (lf 1695879) (lf 9150539909450900865052) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 666607518621007880) (lf 16040468655) (lf 16040468655)) (lf 16040714443) (lf 1728691)) (node (node (lf 3825393685) (lf 9150503889449974857772) (lf 3825393685) (lf 3825393685)) (node (lf 1107989974287270038) (lf 7010429357724455305228) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 135804116066455) (lf 3260687)) (node (node (lf 12819112095) (lf 954873080621727816) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 738672809240461334) (lf 5033746499) (lf 5033746499)) (lf 6510338129) (lf 3375437))) (node (node (node (lf 79791760605864921497911300) (lf 109960223506504) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1103483072902791176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 891820483728162884) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909)) (node (node (lf 9731940489) (lf 1035922479140667432) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 6125057697579801018376) (lf 132503030849709) (lf 132503030849709)) (lf 1728595) (lf 2023639)) (node (node (lf 5973155873) (lf 9150666019036560490540) (lf 5973155873) (lf 5973155873)) (node (lf 1414162721943142426) (lf 7969732107153134878732) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6510288981) (lf 3490077)) (node (node (lf 2617548835) (lf 9150666034429723279432) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 738678306798600224) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731139018789) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 116555346870356) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 972867686445547556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 127008828350631)) (node (node (lf 81000834017446539126980612) (lf 1117024658043895920) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 1103483074513403936) (lf 103915460059301) (lf 103915460059301)) (lf 44535388872717) (lf 1080995317645164718)) (node (node (lf 7748434236364146507923) (lf 1117004865827602472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869908) (lf 828737105206640648) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 117112149942421) (lf 69826438225983)) (node (node (lf 1279038238836817932) (lf 1026919679543509044) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 7969714097152671875092) (lf 12685058205) (lf 12685058205)) (lf 14832722075) (lf 3326257))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 125352782102624) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 972868785957175334) (lf 127008023044291) (lf 127008023044291)) (lf 62129454243913)) (node (node (lf 647199) (lf 8486313007608072929308) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 16442523728) (lf 3288719399) (lf 3288719399)) (lf 5436465227) (lf 811091)) (node (node (lf 954862087049461892) (lf 126452293746728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819308695) (lf 74773770665992) (lf 12819308695) (lf 12819308695)) (lf 119311441748119) (lf 3260681)) (node (node (lf 2214846491) (lf 1116994970223116346) (lf 2214846491) (lf 2214846491)) (node (lf 12819243169) (lf 7969822183543728963604) (lf 12819243169) (lf 12819243169)) (lf 69825498701911) (lf 3195205))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 1117019159479009382) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259986953) (lf 7969885253729721565240) (lf 57729259986953) (lf 57729259986953)) (lf 108807751456828358694338600)) (node (node (lf 7600842271574581133446) (lf 1080949679992864796) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 6789077433839769534472) (lf 12819226791) (lf 12819226791)) (lf 53331750412361) (lf 2007253)) (node (node (lf 5972959255) (lf 954857687458938924) (lf 5972959255) (lf 5972959255)) (node (lf 1515577) (lf 666609716033650700) (lf 1515577) (lf 1515577)) (lf 9076798001593970114710) (lf 3211543)) (node (node (lf 14966579355) (lf 1117002666804510792) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 828744800177422358) (lf 15235326147) (lf 15235326147)) (lf 6510223393) (lf 3539277))) (node (node (node (lf 900799099506311300) (lf 117654187327495) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 1103463281961631756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 110514207752328) (lf 107759119499332) (lf 110514207752328) (lf 110514207752328)) (lf 69826572574827)) (node (node (lf 11879456905) (lf 98962489376808) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 8781388844198808289288) (lf 132503030833297) (lf 132503030833297)) (lf 14295916739) (lf 13872496543862660726840)) (node (node (lf 10404098780955983101962) (lf 9150422829054728552500) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911276699) (lf 7969759128750899150860) (lf 105015911276699) (lf 105015911276699)) (lf 66526963769417) (lf 3326241)) (node (node (lf 11476967587) (lf 9150539935839179931724) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 7305793446681575456800) (lf 125907571876035) (lf 125907571876035)) (lf 130307497681061) (lf 3293535))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 112158642536524) (lf 15235080355) (lf 15235080355)) (node (lf 125907840344261) (lf 6789149506826970382372) (lf 125907840344261) (lf 125907840344261)) (lf 1099004218327990436)) (node (node (lf 221195) (lf 136347495694343) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1103483073708097556) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 118754235842640) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 69826438291503)) (node (node (lf 1812111379) (lf 1116994970222805032) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 7969741112153366380552) (lf 1482931) (lf 1482931)) (lf 1728707) (lf 1121531563521802424)) (node (node (lf 10537361555) (lf 954862083492184116) (lf 10537361555) (lf 10537361555)) (node (lf 855787295844155546) (lf 828739302619283468) (lf 855787295844155546) (lf 855787295844155546)) (lf 136903762043093) (lf 3260711))) (node (node (node (lf 1597575) (lf 3260783) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 116556689129556) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 7010591501604692099110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720846534)) (node (node (lf 112711552966797) (lf 774704900767809564) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 1103489671851704356) (lf 130304007577765) (lf 130304007577765)) (lf 112713566560397) (lf 62129856716849)) (node (node (lf 46732801187861) (lf 117656200593448) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 882780299124572168) (lf 99517816152213) (lf 99517816152213)) (lf 9003002018649834406084) (lf 991329)) (node (node (lf 86322065875085) (lf 1080962875072053300) (lf 86322065875085) (lf 86322065875085)) (node (lf 1432213954964602910) (lf 738671709728833556) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 122060556353738) (lf 3522869))) (node (node (node (lf 4630683653) (lf 963856091493089308) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 136347495776352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 8781478934883053535274) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528037642341)) (node (node (lf 1302673) (lf 7527109337371195686940) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 630578721601978376) (lf 7449468971) (lf 7449468971)) (lf 6375989323) (lf 2007251)) (node (node (lf 10256777031044682629126) (lf 7822230229749414133804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259543) (lf 5682263784414951669772) (lf 12819259543) (lf 12819259543)) (lf 119311441649815) (lf 3244301)) (node (node (lf 4228112411) (lf 1080966173606936634) (lf 4228112411) (lf 4228112411)) (node (lf 104466222612640) (lf 909808493958610964) (lf 104466222612640) (lf 104466222612640)) (lf 105785658228184424395685918) (lf 3227975))) (node (node (node (lf 1122439) (lf 1116994971498381370) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 131949851967594) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 972878680488017976) (lf 48933166948361) (lf 48933166948361)) (lf 1630363545428901930)) (node (node (lf 5435957261) (lf 9150666010240467468316) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 7305604282303086018568) (lf 62125695672361) (lf 62125695672361)) (lf 62128917192777) (lf 8523800679)) (node (node (lf 3825475605) (lf 1116987273641721900) (lf 3825475605) (lf 3825475605)) (node (lf 1515701) (lf 693631313797922828) (lf 1515701) (lf 1515701)) (lf 5973401685) (lf 3162395)) (node (node (lf 2214830097) (lf 1026930674659786824) (lf 2214830097) (lf 2214830097)) (node (lf 15235375299) (lf 891795196571336726) (lf 15235375299) (lf 15235375299)) (lf 15504023779) (lf 3293521)))) (node (node (node (node (lf 286731) (lf 3539301) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 112158642618444) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7969759141945038684196) (lf 125908377247941) (lf 125908377247941)) (lf 61029942616135)) (node (node (lf 1269899) (lf 9060728928) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 1103503964429336596) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 13758980291) (lf 110621361578709332299202606)) (node (node (lf 12013707411) (lf 1026930672914726952) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 765686708812726280) (lf 1532083) (lf 1532083)) (lf 1531272257522516036) (lf 2007229)) (node (node (lf 6862900449933387776138) (lf 1026919677798645812) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107381) (lf 6789077440436839301140) (lf 12685107381) (lf 12685107381)) (lf 119311374647496) (lf 3309867))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1117010363385905238) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 828753596270444582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108016365720617126)) (node (node (lf 7527046286980976582794) (lf 1035913683047612444) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 134701181108260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1062970472097464516) (lf 16175186156)) (node (node (lf 99516339626117) (lf 136347495694376) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 891787498379329544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003002018649834291348) (lf 3227907)) (node (node (lf 121506840682637) (lf 7822338323837052616762) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 7969759133148945661972) (lf 12819325087) (lf 12819325087)) (lf 122059885199514) (lf 3211583))) (node (node (node (lf 11074084997) (lf 126452897726504) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 136347898544224) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 972874283515314224) (lf 57729259987013) (lf 57729259987013)) (lf 66527500738601)) (node (node (lf 1433739) (lf 918820094346887196) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 7305577260705321746440) (lf 11879702699) (lf 11879702699)) (lf 7449862223) (lf 2023603)) (node (node (lf 963857191810515078) (lf 810742499382820908) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16577257623) (lf 6272559594774731063308) (lf 16577257623) (lf 16577257623)) (lf 118211661586583) (lf 3162383)) (node (node (lf 6375858207) (lf 9150503904843137646664) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 6789122477532624715798) (lf 1597507) (lf 1597507)) (lf 122609909481630) (lf 3162443))) (node (node (node (lf 1122313) (lf 109960223260744) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 1103464381204840456) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1071957873766760504) (lf 57729796874249) (lf 57729796874249)) (lf 16175177933)) (node (node (lf 3288604689) (lf 918828887084204072) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 720650712538939400) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 101553901350691461298487312) (lf 2040055)) (node (node (lf 5973155861) (lf 1035922480751755308) (lf 5973155861) (lf 5973155861)) (node (lf 1531963) (lf 7969714092754625363980) (lf 1531963) (lf 1531963)) (lf 8120901719) (lf 3293467)) (node (node (lf 10805813393) (lf 1035937873914544200) (lf 10805813393) (lf 10805813393)) (node (lf 55530505183301) (lf 7969714100451206758426) (lf 55530505183301) (lf 55530505183301)) (lf 15504007331) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150548947436481200212) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 828752498369429540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 108203214782563847118798918)) (node (node (lf 42334217805837) (lf 1117019160485757030) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511147) (lf 1103483073842315286) (lf 103915728511147) (lf 103915728511147)) (lf 44535388921925) (lf 131957436235950)) (node (node (lf 14161207443) (lf 109959619084328) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 7305739390291907379208) (lf 12550824083) (lf 12550824083)) (lf 1531272257522401300) (lf 134156258083004)) (node (node (lf 15944730714125) (lf 8486529193584326639668) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548461) (lf 7969687075554907602964) (lf 1548461) (lf 1548461)) (lf 136354006204616) (lf 3211569))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1035953265466703968) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 8781478932684030279718) (lf 127007486189767) (lf 127007486189767)) (lf 57731273498697)) (node (node (lf 385035) (lf 8486276978811053899804) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 1103500669115629636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8707854107422429315212) (lf 16175169712)) (node (node (lf 810733704834072708) (lf 1117018059967332392) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416606375) (lf 909801896888844296) (lf 12416606375) (lf 12416606375)) (lf 48934106488855) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 7896161328929044070458) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819341473) (lf 7231952420594004721684) (lf 12819341473) (lf 12819341473)) (lf 14832804045) (lf 3350935))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 9150666049822886068324) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 882806687403638840) (lf 44535120453641) (lf 44535120453641)) (lf 62129453998121)) (node (node (lf 1433759) (lf 954848891365916700) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 5903633718300100444168) (lf 11745452199) (lf 11745452199)) (lf 14966972615) (lf 1108019663920054450)) (node (node (lf 5972877333) (lf 918828890439909420) (lf 5972877333) (lf 5972877333)) (node (lf 1107986675349635222) (lf 7231790286609372577804) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 9076798002144061571270) (lf 3293455)) (node (node (lf 14966595743) (lf 963880277863219272) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 6789149499130388987926) (lf 13356277955) (lf 13356277955)) (lf 53332689952801) (lf 3440973))) (node (node (node (lf 110510650499205) (lf 1080976069815566412) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 1103490769484300296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125705) (lf 7969885260326791331908) (lf 119310502125705) (lf 119310502125705)) (lf 15906480301)) (node (node (lf 10805715085) (lf 1080958476085461032) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 6493992579054663139336) (lf 16174686383) (lf 16174686383)) (lf 5839167571) (lf 2039929)) (node (node (lf 5973155849) (lf 1080958477025542188) (lf 5973155849) (lf 5973155849)) (node (lf 105016045559979) (lf 8191093036038052151308) (lf 105016045559979) (lf 105016045559979)) (lf 66526426865737) (lf 3522845)) (node (node (lf 2885984291) (lf 1080973870188331080) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 6789149504627947126816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1603338648727339076) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1117009263874277460) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1071946878650482724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941383)) (node (node (lf 81000834017453136398098442) (lf 1117024658312331376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 134700912672800) (lf 95119232770189) (lf 95119232770189)) (lf 1495239061920104460) (lf 131407076245678)) (node (node (lf 1220629) (lf 112158642372648) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 8781478916191355863048) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 121510599237829) (lf 1040505)) (node (node (lf 1279039888305586188) (lf 9150620987438333214772) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684992669) (lf 720657311219318804) (lf 12684992669) (lf 12684992669)) (lf 14967005387) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794660253702) (lf 126450951569504) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023109831) (lf 1071947978162110502) (lf 127008023109831) (lf 127008023109831)) (lf 62129454243881)) (node (node (lf 647215) (lf 8855247889082935050268) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 134704670769240) (lf 4228259887) (lf 4228259887)) (lf 5436465223) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 1117024657037197352) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416508055) (lf 1071931485487497224) (lf 12416508055) (lf 12416508055)) (lf 122610110881991) (lf 3293449)) (node (node (lf 2214846487) (lf 102263037886522) (lf 2214846487) (lf 2214846487)) (node (lf 12685090993) (lf 828743702276407316) (lf 12685090993) (lf 12685090993)) (lf 69825498701855) (lf 3227973))) (node (node (node (lf 73735) (lf 918836587893719098) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 9150666050922397696102) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852101) (lf 891813888269008952) (lf 48933703852101) (lf 48933703852101)) (lf 108807751488355205487591464)) (node (node (lf 1187857) (lf 1116978477548699676) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 7305586267904576503816) (lf 16040452263) (lf 16040452263)) (lf 62127843434569) (lf 2007221)) (node (node (lf 3825393673) (lf 8855401020266358947884) (lf 3825393673) (lf 3825393673)) (node (lf 3825639465) (lf 7969660049559096819724) (lf 3825639465) (lf 3825639465)) (lf 1777753) (lf 3227927)) (node (node (lf 12819095703) (lf 109959619280968) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 7969822184643240591382) (lf 13624729795) (lf 13624729795)) (lf 1859683) (lf 3178833))) (node (node (node (lf 109960357789828) (lf 117656804655190) (lf 109960357789828) (lf 109960357789828)) (node (lf 837765199746654346) (lf 1103464382010146836) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 972888033719779464) (lf 972885278631592004) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826572574823)) (node (node (lf 11879587985) (lf 1026919677798285352) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 6494001586253917896712) (lf 16174686353) (lf 16174686353)) (lf 14295916691) (lf 136905775325369)) (node (node (lf 10404224882845128286218) (lf 918833286473154612) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 105015911211163) (lf 7969786150348663422988) (lf 105015911211163) (lf 105015911211163)) (lf 6510288969) (lf 3227941)) (node (node (lf 12013838499) (lf 954875279644983372) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 7969885240535582031904) (lf 117111747289283) (lf 117111747289283)) (lf 125909316706469) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 9150611993433217990732) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 747687705076613156) (lf 125908377215173) (lf 125908377215173)) (lf 9003074083391570215076)) (node (node (lf 352267) (lf 136348502524000) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 1103486372243030036) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 130849266532432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110621361578709332567834702)) (node (node (lf 1812127763) (lf 918844280247222312) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 747672311913824264) (lf 12550840499) (lf 12550840499)) (lf 1728659) (lf 136905573990584)) (node (node (lf 12550643867) (lf 8855392017465150701620) (lf 12550643867) (lf 12550643867)) (node (lf 846779546229620890) (lf 828739304229896204) (lf 846779546229620890) (lf 846779546229620890)) (lf 136903762043081) (lf 3309863))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 9150666041026793046100) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 7231952430489609371686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108016365720846502)) (node (node (lf 6346382602072256233604) (lf 810733698323644444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 1103490771363348516) (lf 130304007577741) (lf 130304007577741)) (lf 121509793849485) (lf 7584161873)) (node (node (lf 99516339626131) (lf 125351037239336) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 7969876220142187741192) (lf 101716973625493) (lf 101716973625493)) (lf 9003002018649834406036) (lf 925793)) (node (node (lf 88521223348365) (lf 1116991672091082804) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719070832476190) (lf 6789149498030877360148) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 122060556353690) (lf 3359035))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 8456585312) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 972870984980430890) (lf 1646665) (lf 1646665)) (lf 62129454227529)) (node (node (lf 1433745) (lf 8855274910680699322396) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 5534689829625983565832) (lf 4228243495) (lf 4228243495)) (lf 7449731147) (lf 2007219)) (node (node (lf 10671546515) (lf 810742497369554988) (lf 10671546515) (lf 10671546515)) (node (lf 12013854871) (lf 5903624713299868942348) (lf 12013854871) (lf 12013854871)) (lf 135804250415255) (lf 3260685)) (node (node (lf 6375596059) (lf 1116994970625966138) (lf 6375596059) (lf 6375596059)) (node (lf 104466222547104) (lf 81370840432660) (lf 104466222547104) (lf 104466222547104)) (lf 12913288357382309134366) (lf 3260743))) (node (node (node (lf 1237127) (lf 918844284475113544) (lf 1237127) (lf 1237127)) (node (lf 31339370061833) (lf 136347898544234) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 101162049732664) (lf 57729259970569) (lf 57729259970569)) (lf 1630361895557480490)) (node (node (lf 2214731785) (lf 1116978477951549468) (lf 2214731785) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 6051252706886319079432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53331750363153) (lf 7986798679)) (node (node (lf 5972959253) (lf 94566456492076) (lf 5972959253) (lf 5972959253)) (node (lf 16711622837) (lf 7969687071156861091852) (lf 16711622837) (lf 16711622837)) (lf 6510288983) (lf 3195163)) (node (node (lf 6509830173) (lf 1035937872572366920) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 82470352060438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369789635) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 9150666036628746534988) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 6789194542823244169252) (lf 117111747289221) (lf 117111747289221)) (lf 61029942616103)) (node (node (lf 1400971) (lf 8456503307) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 134700107366420) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 13893198019) (lf 132507192058063)) (node (node (lf 14161191059) (lf 1035937872303685672) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 6789194527430081380360) (lf 1466531) (lf 1466531)) (lf 1531272257522515988) (lf 1941725)) (node (node (lf 1286173) (lf 98963160825908) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 7969669061156398088212) (lf 12685107373) (lf 12685107373)) (lf 136354006221012) (lf 3457325))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 117656200675414) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118210990497987) (lf 7969822193439333613606) (lf 118210990497987) (lf 118210990497987)) (lf 9076870067985174806694)) (node (node (lf 7527046286980775231620) (lf 6641602571436743295004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 1103483074916057126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 990904631520952460) (lf 132507124990128)) (node (node (lf 117108525670533) (lf 8456503336) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 7969885227341442498568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1761367) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 7896125300132025040954) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 6789194534027151147028) (lf 1564847) (lf 1564847)) (lf 1810645) (lf 3244351))) (node (node (node (lf 13221568645) (lf 131948911853575) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061863) (lf 8855473108646722584676) (lf 31339370061863) (lf 31339370061863)) (node (lf 40136939708425) (lf 855785091249979448) (lf 40136939708425) (lf 40136939708425)) (lf 57731139051561)) (node (node (lf 1695883) (lf 954848889352650780) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 666607517010395144) (lf 11879702695) (lf 11879702695)) (lf 13893198023) (lf 1859795)) (node (node (lf 2214780949) (lf 837764097147093036) (lf 2214780949) (lf 2214780949)) (node (lf 855785096216887446) (lf 6493920523659648335884) (lf 855785096216887446) (lf 855785096216887446)) (lf 122609976533143) (lf 3211535)) (node (node (lf 10805829787) (lf 954873078608461896) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 7969714098252183502870) (lf 4765294659) (lf 4765294659)) (lf 53332690018385) (lf 3195211))) (node (node (node (lf 2751602697) (lf 1117002667811340360) (lf 2751602697) (lf 2751602697)) (node (lf 1400875) (lf 1103469878763061256) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7305793463174249873470) (lf 57730333745161) (lf 57730333745161)) (lf 16175177901)) (node (node (lf 5436088337) (lf 94564442800168) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 7969714090555602108424) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 101553901350691461298454544) (lf 16577781975)) (node (node (lf 3825475593) (lf 1116987273641803820) (lf 3825475593) (lf 3825475593)) (node (lf 34638576050203) (lf 6789140486433576091660) (lf 34638576050203) (lf 34638576050203)) (lf 53332287332425) (lf 3326235)) (node (node (lf 88521290514576) (lf 1080973869248757832) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042054213) (lf 6789149501329412243482) (lf 55531042054213) (lf 55531042054213)) (lf 1035953273856082082) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 963886876946251860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 891802893152731172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143526599)) (node (node (lf 80999653353768227677749252) (lf 126452293746699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 134700241584150) (lf 97318390292621) (lf 97318390292621)) (lf 44535388921869) (lf 1080995317645164718)) (node (node (lf 12013756563) (lf 954875276826345512) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 828737103596027912) (lf 1482805) (lf 1482805)) (lf 119311307530389) (lf 8523735135)) (node (node (lf 18143888187405) (lf 8855464075059188760628) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548445) (lf 6789122476433113088020) (lf 1548445) (lf 1548445)) (lf 14967087307) (lf 3244337))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 10846892702916925472774) (lf 125351439925344) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023060679) (lf 7305793449980110340134) (lf 127008023060679) (lf 127008023060679)) (lf 57731273498665)) (node (node (lf 385031) (lf 774704906270769180) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 1103500669249847366) (lf 1433647) (lf 1433647)) (lf 1062970472097415308) (lf 974931)) (node (node (lf 954848892909928580) (lf 1080990361923141672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416606359) (lf 909801898499457032) (lf 12416606359) (lf 12416606359)) (lf 52232641372183) (lf 3211529)) (node (node (lf 8117414157133615890572) (lf 8855392020763685584954) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819308721) (lf 7305739396888977145876) (lf 12819308721) (lf 12819308721)) (lf 14832803997) (lf 3547567))) (node (node (node (lf 11074183301) (lf 837768496066019380) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 1080989263351119972) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 882806689014251576) (lf 57730333745223) (lf 57730333745223)) (lf 66527500509225)) (node (node (lf 1695903) (lf 1026906483659112476) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 6051207670890045292552) (lf 12819226795) (lf 12819226795)) (lf 16040714439) (lf 2040053)) (node (node (lf 2214780937) (lf 954857685445673004) (lf 2214780937) (lf 2214780937)) (node (lf 1107989974287171734) (lf 7305577262904345001996) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 9076798002144061571222) (lf 3326223)) (node (node (lf 10671579287) (lf 9150548940839411433544) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 7969741119849947774998) (lf 13624713411) (lf 13624713411)) (lf 6510338081) (lf 3457357))) (node (node (node (lf 79174032212100) (lf 1117004867103031372) (lf 79174032212100) (lf 79174032212100)) (node (lf 102815948431523) (lf 1103500665089097736) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502109321) (lf 891820485338775620) (lf 119310502109321) (lf 119310502109321)) (lf 1957999)) (node (node (lf 11879456909) (lf 1116987273641295912) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 6789140484234552836104) (lf 11879686289) (lf 11879686289)) (lf 14430150867) (lf 8121032761)) (node (node (lf 1269787) (lf 1116987274044571692) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 6789149493632830849036) (lf 103916399583387) (lf 103916399583387)) (lf 5973385289) (lf 3178785)) (node (node (lf 2886000675) (lf 1117002667207360584) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 7969822190140798730272) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1603338648727339044) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 116556689047636) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 6789167522324991524902) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 135805726941351)) (node (node (lf 95118293082253) (lf 136348502573176) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059277) (lf 1103473179177041956) (lf 103915460059277) (lf 103915460059277)) (lf 1495237412451287052) (lf 1974385)) (node (node (lf 3557007381) (lf 1026937269984591912) (lf 3557007381) (lf 3557007381)) (node (lf 1387137825643986964) (lf 7305766411889671651336) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 121510599237781) (lf 1040497)) (node (node (lf 88521223397525) (lf 1035926878798266420) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 6789140490831622602772) (lf 1564735) (lf 1564735)) (lf 14967005339) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1080990361923141728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7896134315035445444742) (lf 7969786166841337839658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500755017)) (node (node (lf 81605370723245044590002182) (lf 9150395794262824747036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 134706147213416) (lf 7449485359) (lf 7449485359)) (lf 6376005711) (lf 679987)) (node (node (lf 954862087519248516) (lf 131949851967528) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16577405095) (lf 972852293282758664) (lf 16577405095) (lf 16577405095)) (lf 135804653084887) (lf 3326217)) (node (node (lf 4228128799) (lf 9150611983537613340730) (lf 4228128799) (lf 4228128799)) (node (lf 12685025441) (lf 8781478922788425629716) (lf 12685025441) (lf 12685025441)) (lf 69825364418639) (lf 3342661))) (node (node (node (lf 188423) (lf 954865384912748602) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 1080990362862747750) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 8781541992974418231352) (lf 57729796874309) (lf 57729796874309)) (lf 108807751488355205353373736)) (node (node (lf 1140957193) (lf 85770363469852) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 675614716265152520) (lf 16040583343) (lf 16040583343)) (lf 53331750395977) (lf 8523817079)) (node (node (lf 5972877321) (lf 1026915279752134700) (lf 5972877321) (lf 5972877321)) (node (lf 66524279119913) (lf 8191020978444014092300) (lf 66524279119913) (lf 66524279119913)) (lf 53332287348821) (lf 3277079)) (node (node (lf 14966579351) (lf 8486529204579442917448) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 7305793441184017317910) (lf 14161600707) (lf 14161600707)) (lf 6913040483) (lf 3211601))) (node (node (node (lf 109960827576454) (lf 126450683084811) (lf 109960827576454) (lf 109960827576454)) (node (lf 837764100167843978) (lf 1103469879568367636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 118760746303624) (lf 972886377069412422) (lf 118760746303624) (lf 118760746303624)) (lf 62129856897071)) (node (node (lf 792721505079361672) (lf 1080962874132037672) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1080961229026328720) (lf 6789149491433807593480) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1761491) (lf 136905708437720)) (node (node (lf 10404224882845061103626) (lf 8486421107193269551156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 7231952416195958210572) (lf 102816351084699) (lf 102816351084699)) (lf 8120967257) (lf 3162407)) (node (node (lf 15235063971) (lf 1035940071327137868) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 87967910199328) (lf 125907840311491) (lf 125907840311491)) (lf 130307497435301) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p27341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2062407c83f101d1ed63da882a902b1ed440b47ff8f6a1ffa3f3c7b50fcd1efe3da87be8ffb1ff441447f98ffa20523ddc8270ff11de641387788e5b20ec3dd472990821ca200ac72d002936160308d8499c7023c6714ce5811e3392382c6d70e09333e02b8cce8537023c14d40af811602ba055c08b0155180e36c8602865b1b74196432f8dba0cba248c0910921091603482448503023c1404279811e09e213dc08f04f509f6047827c84ff023c13f45278db6149a220c06b088101fe032807e8153022c05440a78116029a056c08b01590536033814c8c031b6430046098db21822302c6d90c09181e36c86068a5b1b6c29645298db614a2292c6db0a4914ae36d852a80f7019403d432b8dba0caa198c6dd06610ca636e83288e071b5c381418d811a0632221c06b088510fe035843e9b571ba46774cb98dba32e2659c3dd196532860268ca0994b013c6524da9851e1e3e3d0882d0f1d369e0c781ee9b4b08b46d1c6710e2906be1cb81ae8dff161c37586fe9ac319d4256444580d611123d7c75d0f5d34462e687b389fe16aa3c3c7fd0f651e0e1638061038a35843c18d108edb1db43c347838f0620bc3d747d18f6a1f426d0c7410ecb20e43b24d9f8106038c1458041012d3676017841c9b37074406d47b183f208b23a9c4370ab102fe05f8753104e1ec46b04c8f811e323a6ccc2d90d39365e032804d00f536563a980be9a3701240328d1a9b2701346544d91809a334a6c7c04919a501de011801d00ed020602780809b1b1a942754d8b810e34b26c4c7c10e691cce02e80890e6635c26bac05d1ae9174e2e984ee9b0f0f4c2444d85858234426c1c7c30f9f20ec3e74d81811e0b3406d474d80ba02fc3a688390e6a01cc0038d6285f70bec06d4d7f81fa07ba2e3c71b0b8d35f603482cf01b535ee23084e89af3071404281071a5935de01b809a9aeb09441768cc91a2135c625d805d07a635c26b9c05d1ae3115421347518ea202fa6b7c7dd09d535b607b86b48ea31d4439c80728eaf1d5c05f43a78e360e9a6b5c5210b29122633084889ad3175464d4d678e721f826b2c74d017d34ae69580be87470dbc1d14d639a2a08e2658c057196135861b783a09abf17542774d5d83723572695cd2b0479357638d83a49ab7209c3d84d5985a61a726abc06703be15040a647bd905e1ef23e5c7b50f951db63fe876c99fb33f46a24d3b9a7602fa6aac053053a34760fd82288e9f1d3c05f417986de02fc68e8178993702fc2778c9b0e99354e16986ac9aa3015c0fc82289a9f1ce43a2427386de09ca6a6c72513b93416032804b1a09351e0328d468f1b1f9c3da874a8e931e343fe87489a7f022c07b82a31a7d352e38e89a08e631cc43f3498f818a0344698483d8e42263a3aac755017d1fa641e87e89a930c0c18d4d4781f634c2532c72314c9351618183189a870f2c693c0f51a4d34a60798d289a1703140658d0a9a6720bc3c14739905e1ce2696c05f017e34b40a247a7907e1e9a3c5c78b1a660ba23a1c83b0e85350668682e89a7f014c0534d3d90761e2a695cd2b0f0534de0308d369a771d3441c87409a53022c02480a68eff012402581b48e671f2c398c0bf0e661d5a395c77f0f0e1cac39887350f9234a269cc751017d34a669480728f8b20bc3e24d3783ee08e269ac3d30a6e10b2699c83b0f2934c602580769a5f012c03c475d905e1d72696c75d1a5720bc3a847998e621e62694c009084d349e04581a71a151d6641c87588ed7209c3b5472f817e1d4439787831a21346668c877e9a4b0b6c1aa4d238efe1cac3c982e69a4320e43bf476790761d9a3e0c8390f81347e05f8d1d8ece20ec3a74d1b81e601da3afc75f104e1e1268cc8390e6908ce04782329a2f1cc43c34d158f0e02fc398875484670b5c13e422b845600741194d1388ee01f2688c1f7046d343e1738d0d817e1e4c41c874c9a170144053407d80ca01f2684c06905b607e41224d07803e00c41144d0581f201da681c6db080616d42924d018406081436a4cff8dae162437f4cfd90621e7641e879c99f71b74182832a99f31bb46774cf7996a00ca67ac053045933ce2d887148fd720cc3f547018dae1c02678c057045933be36b86fe99db0e0c1c2831304f525ae4af872112d51e7e419879e99d70bf417a80da99d300b401785ee99cf0e5c38a4ce585ae09e2671c2d504f5338636c86010e1e149266fc56119bb13d42864cdb803600bc20b4cd987060e1c66bc08f03f60b5c13d429b83f60a6c13c4cd58a9e152408d4cd380ca03ec03b4cd18e2607bc0e983c2999f0c940868134999b042409a445788ae2ce42298b2e88af330459d84571659332e1748cc98efe20e43c94cc7871e0e1a3d5c8390f5533161ca87149987032406b81ee998311a42288b32997f01ac22086ef087d01e603280f900f132f63e38cbb904e1d7a65cc38d060e0ca265bc0cf01a600ca65ac1fd03fe1b52659c06b099e10fa658c327026932be26c80da995b1b2436785568e0b1ba43824cab83a207ba654c0f9194f019403b4ca581f2019423b80788fe720e43f94ca3821204da383c6d70e0d328603280fb00f5327e2748c9d8f82326e41c87dc99330b4c34d4c9783aa07ba64ac227043e00ca649c397192316e438a4c8f85b209f2402c83d1009323627d84fd0065138627084e51405) (q (ReplayFast.packedGroup 6 0x3b9637487008e5320043944ee38dd61c02770c66b0e293b7e2dc84b29dbb17dc76dc8090f413b161ca808b011e0be476247538dde1d4a76cc68d0ffa1d52425c72510953b5e7688ec69dab0844769c5e10bed3b46392871d11213b3e339822e9d9b1614677c6eb19dd3b26048808d0b5e3b22765c50f06361e943f84ded8116009c00c808d1bda06ba764c4f90b553b1e445872111453b1633782b09d8708447374e178986385a760c0290459220e39287231105393636e8e4c8f67024404687b29d7f1bac3814b65832e06445b248638e46218a5b6c19516d93af616a82010489146607e891f03f21bc4167822d05fe08a433585e50c020eec1df83051bde1b5419583530a3206a4651491f859e3ada48bc0550155242648f891707da242275dc20704121b5275cc08705721d5275bc1f904893ad6309842a9cd312442d88e689d67022426288009d6309ac74c8c329d5f0b1c0e68d389d5701447554ead8b9e1712755c0f7052e02aa754c1d906fa0632753c0fd03a6036a752c0fd1d47075406d4ea1859a09ea74fc2cd05263a760fd82789d3700bc73f8c8d026d3a6674c8b1304aa308a74cc269049e099c5834a5f8e3a297a74bc64b0c8a27a252fc72314bd3a5631c863f0c662782749c5e10bf13a4624b849516a93a3e5ae815f16853a3607a8b5a9b1312f422a8d89085509d633082749d1700dc24b80989d13015c09d4d679ace13aa743c6610d153a1604782d701b53a0e081810716893a0602d80329cff17ac73ec6f10da939ee17b83950cea02841584e79899618342134e7781b20324122801d00f539d6182839b065539ce1be8ce4854f0a9c07b80aa9ce30f140d48714932f0ea4186838091ff23fc4cb89010c9226624cbc6530c8a23f247fc9a311fe19344cb4e6f8bbe17da736c4f50abe143a407c80f100539ae37687009cd313fc2d3413f8216063209cc13f003604e2681c4f91a05225e27c852490ff225c390887e9ccf201c40d4e658cd61ad2722c5e9043a180a20fce45093d105620a801f083d398e3d283189cc31b443034e5f8b5e13e42934e5d860e0e1a72dc4f90a553966379855a9caf1bcc1a94e55880e394e27b85289ca31b3c301860100b60f6420b4e4f89ee149a726c3930e29392e182832c9c930e4c1954e47881a181a721c5b31c85391640b87d29c87061c2d34e41880e338271fc5e9006538f639687de9c7717a42f380329c7313e42d242fb85e60bea71bc38f0e2938d6098832e9c6704940cd4e3185f20f1a717c2d91c5b07ec13d4e2b8bc2199a714c0610f921f1468b8d39001a08e2713c089098e2002712c08b01ea036a711c01b0451388638887130959387e1ea8471087d387602a80a89c370c9c02b822e9c331d0c3e14e1787a6116c70ac4271b133624039482d80be14dc4168cbd02890e8615e83a09c2700f4074826b08ce01ca708c5c909fe1692707c1d702220632706c6750969382e06480c70d31382608b83070319381e29d85a49c0b042c0e7819f0319371e1ea854f1b8d380e07280430936026a700c4690df2197213ac28503ea09d26ffc5330289187630b861d0da937f62f786d49bf70efc1e080fd1a4e069c02882a7054602a46ec85b50db637ba6fcc5b70e2937de1f083df0da937d63e5842482f3021c16181789be704dc6f8c39b0651346668c82389bdf0efc38a4ded827616dc0d94deb9a6608da6f4cd19046d379e18283289bcb12fc400489d8e4e22726f1c3bd0e29378639f87e709dd377e00d8ca69b37019c6cd4ddd875a036a6edc1e1195d376609b813f021a0ca26ebc58309ee340a6eac5d909d1374e1e784249ba314bc0a64dcf829a00bc21f4dcd9ae6106a6e5c2390026109a6e4c2bb0c1e1a8c3444caf85be32ba6e3c4d5087d371624d80989b871a7c32f4dc1806210626dec8010eae1cd43e58dbc9b7f32d41164dbd80e600242124dbb8dae1c52665c2bb0c1e1a8c66582389b7314dc0a24d6f900235ba6dbc3d5088936d6297860b088936ce2da87149b6334646c24daf8e7201ca6d6c6a505d9361e3088d7b879e109a3c5c2df055f135c06d42ab855e1c44155427585721e2c13a4d799a661f826bbc7dd09d135d61ea841a85cf1cf43cc82e69ae70f6c1ec86d48553014c15484ab015535960e388009ac7012c6534d5f872e06ca69ac357029934c60268ca6996304246584d2b9a6636121abc6f306a10d3e1a786cd06ad33460308d6299830184695473389861cca420c2bb1ae91cae031872a84e7021c139483f81d635ea41dc4bf1abd20e615e82ec8913022424448338112361a2e3c4cd0b8d20be1638d78905b131469a482b8b723342414c4bd1ae5209e0418d76904711ac660407380ba01ca11bc061046d026e041809a84eb021c13a417b810a05ea0bfc08502fd10a60318428884f018c21340978106025a243c089090d10960318424885b018c216442b80c610aa0bec08502f908ee030823a847f018411f423980c208e211ec0610479051602f8144890b022424240998106026204ec08301391bfe36b86fe903b019c69848079066201a00ac82f0029204e41788128efb20bc3be4801907235923e6c83910451ede41c87cc8f4b1edc3d247918f6e1e423bac7b70ee91fbe40087ee8fb320043ec477390021dca40cc82d10391f5e41687d6901320b44044817907e) (ReplayFast.packedGroup 6 0x2b0c01f8093094614742238c6f004a005c0118b1f1ea20f0438a8b2b0832124c33a8da501ca114c22a806900ca2c1c58984a115f12cae072845308aa01a403285ff160e2cdc5898af9092e128258fc4551ec1128e22380d315ba136c049851d18de1c5422a8f511ec1034e069802509461242250c1f30576091c7b88deb0e89024e2238c6f08aa2fec0128093163e005c20b84a110ea3d8258fc447004a005c20b80d101862c7c2dc81ef1ec12c7e0128017082e2fec259429b86ea0a6a588c2290c0d2c062278c7a95d7065c0c88b6695cb1b3c3154add98ee136a561c4e500ca136c0338ac315b611545ed4ac380ca13940a88f65162d136e27284db02a201ac0338be108da2f9253acc3708c2119c64048818b6212ca434c743012d136e032806b00ce2b742728b1510d2136c57544dd832e038404c44db80d601940338add02062cb4032806b00ce2b741dc8b1f039201a458083c116220aec7be80f109b634b4417808315ca068456144db9ea201940358a75097e136c25d84dd16622cac44085971ece1c527bec0d1018607ba6d0c0451b4121a6032806b10d22c527bdc6011ef31b3c29548698a5e0194035844710d22cbc1b4859295d7053c5754f778b6a13dc2954f7597be2ca42248b3a9ee701ac03486ef0c552f7e2298bde9ee30a2c04d4c37986e31ca398c66b1df113b639884ec9edf1b4c366855a98cb11546324f4988d6316263bc06b00ca3d347a44acd959a31d42378c76959b11945664f6d889e116c22c8c7c9ea707dc6684f4d88b2116c22a8c849a6f0b0469b4f4988ae2cfc035806508ae114459d4acf959e2cba641c2471e7131be01280170db61b6420d4c518042005c36e86db027530de2368c7697f7009400b841b0ce2105a567cb27089a2cfa566c46719051396272888d97c6221c38e888c8c5b18b4235846d190518b663f846f1901139603284e50c5a2b3c31684e5159a01940358b2c97e3008400b87151c9a3d4a5efc44d16492b363168acc97b317943014bc38d9e1b242ac4bc19e9a2c1a566c4e500ca2b342be8b38959b0194272844717c635ac592844d1675226e390889e8c5b18b4272844700d6226c566846f08ce31fc5f1806b1ad631ca566c06b1901226e272844f08b631ec22c845b0c5a13942238be31ad6321243acf510e2921b61d987148c5b13947a484e500d62f02314c62d0d9218a2273c1bd168513962238be300d601947b684e5162a11ac6288c5b09ce35ac5db44e79eda019403584e5162a019c0a88bd889cb1394566846d08d63db42238be300d6164c64144e5959a11842358f6d09b6137c27384e5088e2f8c03580670a5e2f0c43a886d1ad62f7c0ab8bfa90eb2f8c06880c300d601a40338025002e07bc7a8819f03520ee443a8f6f0db61c5444d841917be30dc637882f17e121d636c87150ce219ac43a4bc3959a11b47b6806b00ce2f0c0a88be497873db4566846d00d62f0a44dc66d11353dbe0358025002e165420d8c74959b15f40358f6d00ca2cbc0348b0100ce2b7426d84e7088e2f8c06880c30b2614bc2ed8aeb03de0ee458f81c9058e20bc57281a1033e2b0c5668083020634b27b6c4e517c6226c22a845308a2111c5f18065167e16545f1806508a6114422a8b3f08922ca428e84471ed63d8c6b58ad314f21c547a8814f1ec13dae01280170cda19ac20c4f6781a600947b34f6987a6121244dc72511353d9e33684909ecb01ac0328b1508a62c6a70ac013000e38527b1c06b00ce0194571845315b93d86035806515e2114c5754f5f8cd618027aec3f50e5a1cda7adc39505f20f2a628c45508c231427acc5b11c993d3e39a87c108492ff670c809897c71bb47a7487d8ce61c52436c06b00ce11545f1815717f921a6436887d0afa21a2436c5670ad621b27abcad502c22ba2648c159158d2e2e0a78ada90b321640b7815702c62e3242cc859172e05745c5485982a205a45e6475f847e1d7c0a2484790b232444234bdb82d205445ed4f558a3e1c527a9c39702693d4606880c3072e07ba7a7c3690e013d361238b129e97116c5f34f4988b62f1a57ac25315e93d1e1c6871499230e6c6484f4587160f1a7a1c2510496303a7a0c6730c113cfe03580691e7b17943154f3b83e61f2468b823a874306fc1d04f3985763342395c72b04713cde140827b1e6b0c34799c38f07053c7e0eb85450299368607281c7032a37146d08f1e9e6316cc0db4f2f879e112c2124f2d83e63cae16482389e5304ec09a8f278b6e1492786c4e91b5f36bc3f0404980923c32689c04f1a253c9665b84409e47135c2204f218192031c34e4f1f820a06540bd4f1d84d20bb278dc39119210e9e0e682cb074d3c660e1810702893c5e1f286d49e2b0b0411f441d80b2106420e852108fd3c4e0d2813e9e2307240a24f0f8b62122c7084f0d81e601ea785c4d307ca1242784c14d06b1265e1c589969e0f019c0a6802701b53c1603482450052036a781c38b0e293c0627b8eff8de61b52765c04b00f91ae62f085f48d6f1adc35c8eca9dfb074c7424efb836606c402880aa9df317943004ef78fb2202a77ac6f30aa93bce185812b065d3bc61fd840b0065367600d8d9c9ddf01540574eed95fe309c2278c289cc717842fb8e6310193bae08e831c9a3334640394ee998862e1c1438c489dcf024404685b30b51))) (q (q (ReplayFast.packedGroup 6 0xa3c04a89fd0e4227e2470c95b0e42255a46cca230e422862465c19913161c844c241999ec231dc7bf826f090606644b788cb119b238c39088d8919725bc46b8e2b1036201c46586958d2a1952465c8cd0e42232a46bc8e10e42235a4b7c5b31293061c78186c50b4d1ae63928f4283333d8463b8f7f1906336443a826f1f22063c09e86b9129204940cc8a0312dd26865008721141925be1c58dbb1e0625bc4d08a0a8333049434f84830332280e2cd89428e53280c3908a108e33134c06d45d794b21c8451c419984de3c0c6a586c515122a0c5468a7b1c56169c03184c9010620840bb837d0eea066454385d701c2070438c82c70e51352e1c58dbb1e0625a450389a1812a29ea4a4c949107b20f44d04949890623a4715881f0fb225241f8849f012a25f64a68721128d25264c1872112f923a64cd872113191ae613784830d7223a47cf494387160c341d4838291d309bc392871d147638ac40d880712ce281410a86548d73352c35c871d1306266c20fc09507e2107c71546b99292250c1f88e2b1036201c35c864d11d13eb61c88187027606d24f7c9ef04f531de016802f18ed3eae3ec849e9eff320c7bf803116230f941eb8b109eff12447bf8cb69f530c7c35f85129f4f19dc3564f4b9e963e96390872514553e8e1f285ee9f433e7c522ca670e4229127cfc7250e3a291a7cec8e70e4223727cdc9a70e4226427ccc5070316169a7cbc2131cdd3e5637786249f270c3473f4f9187ba133c24846699c5619a44cd4f8f88f2013c23f4f8d9efe0a02718c3951c613e2e32b863f1261326e0488033026a326a514ca290e3e1c745134a2994521c8c5154f899f123e2c38f871d14913e2e7c48a4b0e4629327c4c7210e4e1c945344f87805e007c09d4f85803e08ba7c1c50100653e063f7880a9eff08240fd86028aab1b3c36485549efb101477c4f7590621e743f4831b0d7e143a4f4c67b0d0627a2411c5030da9115e22b88228ccf199c2fa4f7381e235ba7b0c2f90d69399e26986b093df0b347b046679cce199a334c5e30d0619a24f3c9e713dd3dc620286069edb10447b5c2250c0d3d96202847a94cb299438f871d14c529965328a669ec7073c06d46eb8dd616327b0c2d90d5d3d4610082d505013d36085813c8abf15bc2b8855f13ad3d2e50e871d143d3d0e38e88de93271c744c94f3f85b21a62786c0eb1e193ac60368eb082f307140bc4e6989a639a278ec2bd1e393cae0788dac9d5f01847574ead897e3ab26c4c0eb1b1120b60e5882c87470b0c1d14ccb84a6332a399c0eb0e65210607488409173022c45c4f1f80823dc278ac2551e852f7e22d8bde959b3db45664f01838e05fa761c6db1e0137fe0e58dfe9d6b132c75a4e978c663a5a6e2c0e51b893a9e1688ea69d2b07542e64e158cda1ad2139c2c304e520ee077883a907303b441c4833898620ca2e3c1cd0b8d2db62d78b6c90f312ec43c44dd807e13726f5c1d1029936960888f1e904f037c413429b85ae0a6a671c66f0cda336467180c9186e02b2671c66f0cda33642488c37003e02ba66ccbed190602aa657c49109f2326e1eb852a9907007400f8c7784f603642484c6f8c261caa61bc7110e1e2fee0c385a70da60e1a5f6c0c7019209ec018849097cb136416c80da97c3135429e8e1e97b708541474b6d830e22925b3c30d06a12cde2c18524966b18dc7614b31805a006c1174b2b9002003c212423b9c2a08ea590c6d10c552c7e074872a96270c1c1c683828d2f134c16c86968e5738543954aeb83ee3c52563c057027919561f88e928ca32bac5b68bec82db05b456346478c8e195231dc6470c7619445284b0388aa29d2576c9e713da19e44f849e78cfa19ec4f3462d8de2179431244578c5a115a56fc38705263362411c62d1676208c59f462d9e9a18b2569caf115c6053c5694add8caa278c329890c8cab19543288934920f0fc41f78906958b18c4323864513d52b0e4f18e9513bd22e603280f3195d22ce0258ca2914f07ec11648a589f2169a44ac6d51ae6224e2f6803290f30f4424a848490eb08046714847808e117c2f983f48d2b1a5442388af042622ca423c20f042222e234ac8a51156085445346938d26036434a46fd857a03c43548c9a8acb015405344e595a205745c744db88ba126c02180e5097a0f3c26d8f2f0f861f1439687e107e615cc27444db88ba126c02180e50aca159c1f98e3d09d112862b285670ada287210bc01f087d034e3098f2a802f019c032801709b6034c56f80171ec5040e3a2877d042d034e03384551e95005e2728151002d024e2da852a802f005c26d80651ee9005e049844715ba2b0c26d84e500ca12840a88b13002e2f8c0698aed0a3a111c637806900ca2c0c30888950ca2224c7b5887481a705442238be30206019430586fd01a62bb459a84c307a601942c9852f077210b459087c7039232ec0a246fd888e31bc0a880170a3a1c540328f5115d9005e6378025002e106c20b8bfb108e179479f8f730dfa1642423c06900ca2c4c5628879024604844234b1380ca2cea562c6111605128e1db86b48943053c272409389ca053c04940d183e6320a049c4db08a611542238add01263d8463780d101860194012801703de3d4425084170832147438a867301562b12250cc6f00ca16e438a84ab1589024e26d8add09ca) (ReplayFast.packedGroup 6 0x33663c684e899071edc3a04c7781e21a9415f8d409177085445d4c379db63a4a5fdcd950f7617025ddc5851c9d2dd618a8716917722ec4a64b6d8dda2da61b3870096230fa42fc4a8d8f222032544c2151cc52a1e07c81b6855f01ac1574a839ae61062529cdf7088929160d881b31473014409d4a378c02016c1144a31819217324e8c57d13a128962808c949447140436a46eb8e021bac383465b8ff2196a50fcef10c01286e43a8a1186720e02505c40b0c092826268849093fb0fac66f49e58bca26824cdc6ef1335275621b847e93a707ec75049cf8bca18124d0c4371f29267e3358bd8933b19ac304499b886e18aa0dac1b1036a03d40554995803a00c420b49838db2179473e45778ae615dc4ed457b943e15ec4e9497f8afe287a4bec4d10b9925ae0458091096515866428c010baa32222afc5610abe15fc2508a148ac325f44b5856092fb284c50e8569139d25ae2b1857513a915864ed85611459258e5ee8b1902a22eea4abc14d069d25561c18385011e0c4a47cc08d011e0e12479c56d0b022752189c313062a00ca474c08d011606d2471c0d901920bfa46cc6d91dc1235e1eb849091ab1b6418985e90da92336180831891970ea41868f08918317a42f28f24916b18ac313888789ae10fa41ec6711ef9208665a82288a2b34a423d4369932e0ea44434199833216bc36d83690a2a3e8240fc66f1c6d14560cc85af0a2a1b6c1b4c3691e051fc610a89568fd708543f847d9859e1aba3ebc02f003e04d23bac6f10bda1b522d1c6cf0d96168a38bc38707060b5c13d46638db619b42da8f028bc70c3476145a3848218ba28ac19d03322db444f85e30332168c36d85af0a2a3c0a2d1c1990bc62db42d78f990db63c0c3378ce30cd619b427c85a7107a168c2f08f9102ee120c10a8729012a1dd446a86630e4219dc38b8a4116ea1a5411881f90c510c7e3cf8807063e1f5c2fc45a389f216bc2d386db1e0619b43358f670cde05dc7cc848312d2281c3ba88d50b4629423bac821103e1dd43ec87ea907b16bc27c848312ee284452c8215012a178450083e90a56293409a81e7003e1a542488cc316d1178e0ce81990bc62db435c45e383321c7427c85af0b4e1b6c781866d0cd63d9c33781771f32120c2f185a30bc21b6c781866d0cde1c9450289671486025410a8633140239bc1f4880b0a561dcc08e819a90371bbc36a47f194363a4a3f5c095093e066c3ebc3e9023a14aa3eacedd06411a562d784f90ccf016c02b852a8cab19ac46c45f58cde1ab21b4c66f06d1178e3328a58883f27dc39089da833b233c7cd4199833219bc0ce83691e950c6e29b8b5e833b0664336866f0906178c0ce88cd0cda1c3c41e831b083e27f44d0441f8cd6294c3908a36863719bc4b1419d883e0c6c2fa819d042a0fc432a880b101a1fbc3d281231f5106760cc866f0cda178c33588d7033219bc0ce871d06d2199a334c7f90f91199e33585d6833b0664387841f063617d424180950faa0fac092866b13ca199c52c86ff147628c473687ed0fe21f5c3ba819c8ccf066433586658e4a28ea2fac41f063606642fa866f06d21c7433687288beb19b4335866f141208542fa8369142117d62f0848311c6200c40b8a0b1c551456337849c86370664387841f0cde19b42f185f50cd619bc24186690d2a0c6c45a8665116d0c6e3378483024a199c38e8721093a0c6c401881711aa258218dc3f10cde1954109831b10362354479431b8f3e1fac28a85130aba1afc383835b0635199e337848312da199c1b489769177084c47c4369861a265c1d486ed06d221d41a8466787e217844cb863304de199a34ac66d0cde2552334c66b0cde25aa332c8d51036201c34a441f883e0664337866d0e1e17d67cc8f670e12168e37880911286265c2d18c831d763e4c019441f883e0664337897c8bc71c3c4658c36883f06643378483061a107c4a189970752061c13788750cca206c40f88070fb219a42fa85e3133e1c744ce45f58dda0da41a845e38bc622ec1f885f5093e18cc04a88be917719b43edc9830e3a2602334c66b11d1107e336866b1286265c0c3826f0cd225fc4ca841f117519a634186691306266c460881f07e202547d546f78c12180c2088e3e83331bdc0cc85b10fb63d2a50dcedb064128666a986b4941b356435a4a038de20d5237bc1990b621bdc4a4c6d91e051bde0cc85b10dee25243ed889f8d723e7237bc1990b621bdc7cf87db1489221e43a8b668def3d840cc8a030dee16c424580910fb616c478186c50b4e062444f8721110e283244fc89f141b33ac70a46f7824a120c38e8725147617844b382150d5a19dc331881b0f3e201c19086f70bed282e13789969407233c2d887db1f35280624f8ef70bf127f61f880950fa927e6107892693270d6c380498b80a602ba4c2c6f51e9525be2d9839117f5258e4b8872112c5176e1f18f16893b25dc3908964833b12742ed819c92af084c47741998332265a3edc6d71e051f56092849f0faa1f6c3f587750a2638cc27981770b4d25564aa872112a1238e2fb864d1239238626986ac91b300c400f8b1091ab178c3418662919f1c944c948cb98ee320c66c8fac851f1b1438a419983320a3c4b788d50e42233a147c1991ec231dc7bf88cb051e28943908a1a851f09bc24188d91c5620843c888e1042a)) (q (ReplayFast.packedGroup 6 0x19161078211133118e63298645126618e449846458c66191449b46538c8219343298a4e90430134410506ba0d6295431e8a50a0d718dc3248a5ca0d3193c52a410380820a2c0818f1ea0cf0e4c19383ca97bb0b7c34c4ae197ba2b840ad815916312b865ee8adb02e62b825eec17102de055c5ee5065848a0cfc680506380561062830c037012d417e083817aa0bb3aec13c4b9182ae2e4282dc0d505fd41661b58706a0af0634648c01b20ad05960b281e310b23244574503d8bfa40f2686c2bf1a1a3caa82bc02f083141560a7815916a1343e04382b9050a343a829c2b905d91efe3df874aa0a301341178229209f19cc3004fe582223f92826c04b0275412e26783dd0889412611587b1060a0d941c980570655411e3078f2d0f12205432c4e718c2239c421350459c52109c821c00f002633426eac4511ba941061eb8a08a07f12ec275503d80b608c281dc2410451254e1c6832e92a3254c3928950a07317ac21d862aa06f04c473a50358d9e169c2d583e514113fb636e8feca06716d425b5031991a14922dfc5bf1b2940be3898526a0530e4c814502d8a061562815c36519f540a61b28de69e37016c5c74ced80ce25540888032963f0aec58f439187220e0c3638385011e3c6c33a8cec9b1b073c0c64cf381e236323a8c05d0ea10a5681482950d8a1c2c2d342958d560b64269828104fa00c414a8cf3092140a65898198908f12544235027866a0cfc5295025897a14d47975023811e0b5406d502189860f4c21243b5876a1c526dcc1cb1b71407e1e7844b0a160fca452c5af114940760748072a037101c3398ef891371ef41fa488d911a1c944468be3113540660a8814f15e1405e36886c906a940567bc8606a02719ac2038ef89e6f0b6475d8f36a02318844e84f2b857e3caa1d1c1c5074538360528e0c830f16cc0c34e378b6a38da7b6c6751ed9391e3388e469173078445c4f1f81c63c7a0c2c5b3030939163398e4489cb0e3427248978b5e225a79dc1091bd53a6e0188e9a9abb0b2c6ae4e7184c63cea258c3971ce112be258870f095d3c7615e87550f323c72807c04d19ed403617b82f101b5402e08f8d48a0130e6438a500780b2105a802c2d31d49283650686ac959f0ad415982f1050112d6045809109692b365668acea00705242ac8fc90aad40060a483549fff3eb47d84ffd8bce10043004f958b663e527fdc6d10d920d4a7fcc61f0da93e567ca85ab1c22076c06d4ff78de218aa7fac1b70366042c7444ff380b204ea7f8c5e91fc50f9e28083e694471bcc5114fef98362cfc1258c3a85e70acc15a82f305013c561138f149fdb0c1473f434186821b52146c27105192e2e60a8b870512310a574c85915d22e2c5654feb884628ca41bc7a5106e1bea61fc40109f614aa411c6ef10453046046808f070d303679086b2971f02445c74b7d83c20e0a5bdcb73187e2df41448c1096e72dcc142828b16f52dce5b9828718193e4e7d68efe9277195c31f893a830b06147c94fe9859a09f277fc4ff1dfd195632a84909fcf013c03e4fe583ae05327f1c66b0c0537160218dc49fc307ec13f4fdf85620a0416c85f49cdf39bc4c8496382d2258a7eec71d120528de36881fd146d1396183832a82d313940b4815315c13f6e3928363125d388e0168e229fb30ea41e34fd5872e19ac36c85b30e292e3e1eb803292070d841b1890295a33f545cd8ad102ae2e3a7ebc2f905693f567ea8ae102c62f3a7eac14f02a22bba673c66b19cd3f4e02a84170bce180a7e8c2f9055a0f1c2bbc2d7050115be2b7871d0aed3f3e1aa835103ba0532512c6d91f8a1b647d88a249e2b0e6c78a4fcd85b609124bec97d0b553f2e16f869c9f9313542204fb59f6a25da7e3c3051a693f161828efe9a6b34d41a74fc39e461aca7e0ca090b553efe0c185a692171c844854f15992a0c2c78a4fbd8de23eb436a4f15824e0caa4f6c9ed0c822452437c86f15ee3c5460248f38afe23ca7ddc20f1a893ee61aa8fb7822a1b527daca6704e2271a7d9c45308da2c527d8c6f310453ebe093803286170c2418580329f5b0c3c7d64f9f9e421ac22a3c5470a761b52644c4ff1f2921be7cf886e98e3322c638871b19113eb618880329f571a7435949d185ba09122bbc57713a228727d4cef3065e0c240194f9f84ba091c57f4f9d82620cc277acb1b18920944619457b8de6140c18886d48ae316dc64680330252149a2b7c56f0ae215ea76fc0a51dbd277677a86f313571b4c1a8456f93ee28ac2b78a4c8ae315d42b889dc90e715d44d5486f98423c54587401790de005c38e88729d333a64136826904ae2bf27ccc6ed1f313e6e086810f0da93e6618883509eff3dfc6108259161d38362dc8e0c9f2b16cc2d24f938a0e169a4e2c71d13893dfe129826b15fd37761d58ddc9e2f009c78b4187830e16aa7bec215042623da7b3c3d508853d0e31a8a5c9e4b192c3268645122121be00b886e9e2f006409d88e89e131f3c3ef4ef78b6e149a67ac1fb19e93b862ad84370b2930de61b83189dbb33ac1e54edb8876189273ec6a91a8139be1ae892c9c7f1bbc36a88938bd6224a71bc66d080612b2719c77500652c46326892e900f016c20c803104591e7e403879f06420c6408e86bd162214aa6acc5831c9d354e0c389429a9710dc23c4ce38cda12da66fc5011cfd) (ReplayFast.packedGroup 6 0x3b40e08378813f027c5a68d370f121ed434486610b3316845ac409f89aa07840328a7b05ae3a141be80f90b3e2d1c0de8b431c1e16641a5809f20b902c6058860f04a634dc3c487b51996198485d8b589997372438bc4c116b50de6351860f04a60a6c0438085001a2d345a28ccb06fa0b5c141827c85370aec0308cd101a235040f881f716920a0c5a6829b1ce633941bc87169783183c68c8bc0a177094c2cbc60f017606e45ad8d6f16ae01ac26783dd21762d4c2cb8e85169a34dc3c487e719e6124c24850bb839a071485bcb5f0b422d122cbcb5b1ade2d5c1ee806b0d46183c05d81b91da20aec53d90b7168a070c0e38b4316be153c2ce85972096053400d8fbd047a1e2481a87e7092633ca85bc60f017616845af81cb03822d0c5a3811103da3aa45a68d370f121f9c3da84ef0b7a1a32607cb5b0c160aec68c8ed100da0b8453d874d097a130425f8b5716c62d7c03590b5168e03fc6ed8b5302ae2d0c0ef854f181e32ca68cc003001a346285ac60b03aa1354035862116962d8415d82531da242dc06d8b5b01f22b0423690bd16b242d485d50bd811212ec3a64c0f886210dc76882530c2e182c0358c0f1a421cd40398035029a04547de50bb89aa07540358ed1216e036c07c8ac120f632cc85cc54f1d1d42de5b086211696094c15d860b05b22d3404381f71a6e33446998797216a2d6c35484bb05d22d64142907b19662d242a78d931d1e2b0285ac1d509aa10dc2e64f2b96c235be15f86a501e212f40318453216e3cac135826904a6097c5608b5116962d246c98339168e2d4c0df90b91cf20f3400783d30dfa35bc5ac85d5092642d285cd0b71e56097c5a4826b158209a45a88d93168e094c5a5833916a606fc35280f1057e0bac14184bd00c61f1469c808710ea2d3285bc60d08a60afc35280f1097a1e5c3c9879b0f8a1f343f38e7908561a3467984ef079a0f4c2dd849316b242d65048b5ea16712f45ad50b196c209346c88b48904b0b2c260871b039a173c34688250f76170a857c2cb098210fc220852f0a9e15143058b5f16ba1c6c0e68f578d1a3ab43dd882497ef1a845ad409f873a027c0db444f889e2c9c22a8c78889f11242278b38979f0ca467d8bcd80ae04da5d8cf4b17570674092889e97432e845d582851761150e2a185390da92bbe5e68aef17ee05745e74bcd9eae057c0ba8bcca15b127438e903f8e4a259a4a2cfad1cad22c63798556915f25144588123115d251608f812112893efe2d98fbe978b40fc5e2849916b540fe24d849516b136be0758daf18053bd636c86dd03f208ba74cc4bd0bb211442774e87803e1102493c725124d04f6028813c9aeb12546018661182b1f7c3e78486980f016409e4c03892a40fa5e0c2c904b21d32583c08b213e0aca57ec78d09d52bee75e891f05652bde02a8d7495eb0b147434af395e63054619824b16352bce5798259049a2bda579cc0504ca2bfa130c261180e09b4579426184c2098c5834ae99d323dfc77a4ad5849a096457d4ac9822e063242ccbc110b2300c57a48599782097c132824d15f9059672683970271054e42c8ae902ca2b240a98ad4a157055c5f350a988aa112459450a781f601fa851c059021204ea849c4f7103523a6098839b0b6e23a2328c671214518e632886389da33b4484950a58e4a2242762c99f1d8a08a2851c5b5081a12d2850c407166d427e00c8029045d227644e888aa13b02440458405095d426e36686d10c49426601b865f1262205439f4a7588b629d2601c25904d60994601489d9d8a22723c7cfbb0f1e0a32608c30d1821331e047808d061a331a590c6cd1641425e5a485f316a92bd657a8af2a12b0334067869ca1272f8c76350918a42106a847c7c5084d4236047808d070b0e2c1c24e5d811e02341c68e5c8def19c437b508b8ce218026ddc66f1b753bce1c98ef29ef316d42068f791c8d421e019818b12a93dae33984131ed534a615980f701512a3636c86dd210d0a5e14b8d2885230a4454685f8a11336441e549f9824624824c6c4d71b35257e6be8626928f23ec4c68211128d1fc63f889f912bd421e151822aa10b1b5c7c45083857608e2840c7c10f71327e64f9020a03f0394810849717f9287646e8125143935d636c86db1ae9234e4698123117d1a4634886ae808b011480f4d0d81e2343283fc6f106b10dce181827106e541f60e78d7e9bf31b6c1ce8df8a0f714f465950799f3600ca83bc6db06a20d540ee8fb91d8605321b8c39f06e1370600e8dc0a0eb014405750738ce6180a802c0f903dd3ffe2da840d0a49308e7ff8032982713648024b7d83b62df25e0cc1317822be2609cc2304a2092c6094c23980e0974611505381d209ac354905283d317540f44e1b83f2386a838c6db0b5e1c52818c5b7206141be02c8524a0db13645ee4d238516038c691506b8ce218227aec10b021e169a637c5b70a552cde27b8b36981f0b1c11e49ab8d9626aa5cdc4cb18dd2e562ae86f90e0e246a4ccc03d07a212647ae893181be01ca12dc2d90501093e12d8931049e31241238c32926324c412f824d184124c660782531809096e12d826904c6095c601425b849e092412d8c2290df3a64437424f9826301c1278c1490af217c09288568c732d745ca8193173518c631c906b126a24f431889388ca724d4480821511ed)))) (q (q (ReplayFast.packedGroup 6 0x1be626b84448d2f0ae48768b4e8477116c12c861104751a2e2688b5e80ef03ec6538b43008e2d1c8798b61003e00d4026804f212e2d545b08b5b08be011c5a380fb00fe1a2c23a8b57097a0f3c03b87c30f8e1cb43dd83f509262f145048b5f0baa14dc2e0468ba1ae2d1a18dc0fb059e0c6a343c39919f5197e47e826d0cb30cf45a845d381fa366a24fc4bd007611b447e873f0fce1cf43fc87350f9a1f0407585d316c61a843068e7909de13ac32c8d891ae20f3c5ac849f09a21f4c5af88170b761a1c34682c51c55174e25e803b08da23f439f87e701d613645af86a70ba5121e25d83d1090d0e9e3508b6084c7098c5b04047874e011c34b8b56874f2d841d38b5104c642ba1d3c65f16c1011e5b08047074e197e6c98b4904be196e1e08b4e874f011c1d380790cbe2d8476880f900ca2d44131826916922d3c026891f1b2e188c1a984311f590e9e03c8b611b260cf45a4826316a1011e03c8b611da203e41d381d10cb62d543458b4f1afa011c1e084cf16ba2d442578bc517291a2e17083a700f20cf45a883a700f22d840238ca916ba0d3400e86f90e0640445ad86b316c61a8449e43a796c201e403280f9074e2d7c0ea8ed109aa036c16e8b631afa2d3c3519023169a364c5a482ab050a1acc47a43a796862634492860b00f2197c5a98b630e3607240238b5d0a66204c1d387fb108d0e9e03c8ebd169a26345b184cd0cbe2d4c38d8b610ffa0e9c2678b5b16b21a8457a43a78ffa1e1c03c8ebd169a021c4c68b63099a197c5a9871b0596072402f8b611da203e46be8b4f0d460e9c345827118ee2d6a4c6c07911de4042492cb63099a01e432f8b530e360b2c5a181c916c2011c5ae853316b61a847ab48479d5a2d6a409c07901f203544778245124a10dc03f465b994a2d7402780f900f611cc85f8b5680f32d2c5b080f900f22d8c32d8b4f1b2201fc6538b49088e013c126909717ee411a32dc81316ae2d84351825301f201fc6c9844708e62d2484b904680f32d2c5b080f90cb62d3c129881316ae01e45a6807f1b2611cc5a4909705562d6c14288470d52182433588f490272d841298697808e42fc5ae404796c203e403f8d9316b611d45a4804716ad196e5b080f90d2e01fc5ad84750cb62d5a34bc2d31da203e41e083bb069e2634032834f03a232a400c801b182627740a6465f8cbe32a2023c047217e1a5a32fcb61009e2d540268b4906722d4432f826316ae011c5ad465f80ca03e40e98ed105b6036c5ad84d716c61a842678b5909aa2d7c25c83bb169e1acc13480f10cbe2d74652847516aa12bc748845f1395197e37c84690b9e13bc3f088130cbe38043058eb7212e11cc4ec4dff888e119c22083d516a901e626b80f900ca023c77e82d916a6036c6cd82c703aa073c5a18b5f168a3a0c03c87611a2e42bc0f98237049a2d8203ccf191bfe14bc5ae847500f2007c443478b9da218443078b570f162d8a857cd9316913ae63518b609b572d8c35284c101e2182c15b80d90a5e10dc8578b4300be07240088b4b05aa2d3475c87fd0d1a1c6c5af853d1b5500460e4805f0ebe34e46968d33002208fa3afc00b001a1d7a857c43b215d36ae72f8b5d1b5615ba7b9c6a51ee543ce0de90f2a1ef43c45a150f58d522d6a7dbc1131f6d43ce5a181bf21e30d245a950ef8b9a2d7a876c0fb21d72b04874c0fd21cf055c5a34fb194f6045c7d8802d05b6186412250e586920ce45a190e382ba2d42870c54f16bd35a625f8d68a1bf07842e650dd876e2d4286dc0f921b32d1c23a90d782b62d7286ac60f16c1434e8538b4ea1a3019407d80daa19f021c1618d38a16b02cc05d84bd097612fc2608b5716b22d7c5b180912096304c85a8b4ea19b09b45b04e819ae63a02865c1752189432619c8b5080ef109c73c860b0c222d8c5a5807713a1431e07884490fc2300c3548b60a18b355c5ae50c386922d2a7a9c1df029933962248b55009e3392738c4271c7b18445b048f189822d8a477c1f91692166c03b4847969a2d245a782ab050a23ba2cdca7b003a00c410282030b36080410680f901f62d3c155884691df097c478484784022d341428b5d16b62d1c2ec8b6104be23ba2cdc4750a8610fc064807a863701dc1224047879e207c25e8ed11ea6196c2f98b4f01e21aa4334861116960b7402384250636134c5ac8c031c7a211a18dc0f900ca366c06d8b4303aa0c6a023c5f3008e0f3c3e1872d108e2d643e5873f0f921fe440f88fd15823d4c32d84d3169e1aa42cd865891fb03ac039459b8c1a2d8c3088b4b05ba01a43e5873f0f8a3b4425e806301e2384c2cd8ac101f2036c0dc81d31a720af45a946698cd2109a32dcf53217e2d746528b55079e03e440f84bd1b222d2484b83c116a2098c7388b4b194e392c00e89d10c16273c21388fd0f920d8432d4f53a17e2d746528b55079e2d8c6b786a1169e36445a48f5304c643061e08b50a17f03e4210855d217e11e403f50bf809e32a285dc0f10d5213ba40fc45508a21124560869796ba32945aa459b8c1602145a2808916b2021c5a68a7b1ade18445b18b4b0d2e3d4443a859b103d3d4e3068b55212e113473c86698cd21962529c6d30d9629ec305860d14a62d5a739c3d307a22d5c5aa8473010137260438f529a83094c5b04ce5888e01f2665c0f10592094422a8b9a8d13) (q (ReplayFast.packedGroup 6 0x19407d90d11afa36041688b4b169a2d4c30981bf211e433a1d2cb57097a111c1018079008e03f45608d7d1696184c164872b04aa43021a0c4d100f20b4c868847a82e71f2c5aa820300f229ec1d28b57097a3a648128f2f1baa1a945a1852f09262d8c7858173029a2d4418881150681150e85d8b60874b111c2ec820316c21aa427884931f21098e1018b59178a12ec274421789ae01e41698ed121a1079603c82b7057e43445a7407983ca2b0403c84470cd1079603c8b5b028311b45b0407996b601e425f8b5f02820e94560414196b601e425d8b59097e2d7c3538b5702822d7423a907a82832d6c03c84bf16be077c5a181d501a3056c5a340798eb601e45a38543158207945a981dd16861fec5ad82030d4e2d5c0a08b4b037203140ad8b5d08ea365c8538b4901a22d3a0f2c75b0a862b0403c8b470d4e2d5c06b80c504c62d0c0f284750a8a085a0f2cb5d03be07945af426382822d2c5ad8203058e1a9c5ab80110a5e098c86b47fb96b6080c3538b5702822d2c06b8089010a02d45ac8b4507ba075c0ec81db16862d4c5af80110a5e14cc21f847516b9150e03c8b470a8602145a281d70cb5150e5ad82030eb605045a581b916c209642a1874c80f32d6c101875b02822d2c0dc8079039e074c5608b4516a6021416387d30e99080e07580ef04051d6e30581411696035c06a8b610c1e1a745b146a782822d2c3538b4303ba2d4c1638b5b03a22d1c077875b1582115425e87fb0e561f4e12c8b608eb71d6c33447ab8892374a3adcb5b097a1a9c5a181d7168a02140dc8141169601840e88b4701de07745a982c71a721f140ef8b5f01ae03542238d690d3e204c5ae853108563ad4305869b16c507960f287d316c51a9e5ad84bd02822d2c03081b90d4e2d743ad8b4701de1eac29b8b5f03c2076c5a98b45058e021469c87c502ae2b043348813888e11dc5b08d8716a91eae5ad875b168e03bc25e8141169601840dc80c502ae2b043d58b5303b22d1404287fb102634e43e2842b088e01fa409c7fb16b61d6c5a387ab16a607845af85d5097a03bc0a08b4b01ae0b2416082bb16c62d345a78813088e10ac3e287e109de1a7c79f48138eb62d1c0ab90a715811fee0a08e3d16951eae5ad875b168e12f4077814116960b1c71e80108eb72d6c25e8141169601e40e781d503a62b045a28b5f16a603ac29b882e8d4f2d6c25e8141169614d40ad8b4700f2073c0e98ac1168a2d4c075882e8cd3031403f4543858e150c5a945d184b20b245e0459d9d760a021d2c1df03aa0e922a1c1d303ba0e9632d8b4681db11b43ad40e981da03a4101cb47008e2b020a0c141018a035410181d1168e0e94560814b067a2d44653801d048a182c0628ca7009e2d5403f8447009a05cc5ae826316b62d5c5b084bd079e425c3538668874b1744101c54304062d8c0a080c516c20e945ab860d0ff50e965b08047168e080c5b18b4300be0354477824500ee1bc430d8b4f0d4641545b182bf008e2d1c0768141037229ec19c833516a61b5441c87930f56389c1d28b590e3616745af454384062d8c2a18ac08cb311bc5b042039686050406280d504060914808860b16ae1fec560815702ba2d1c5a881cf03aa074c5a28e8316be2d4c32c8db88ff72d84653807700fe01340278b4f088e2d5484b83cf16b61aa425e86688407031400e8ca716862b041018ac10cb7055c5a1420383f208045a6820302822d1c0e781d302ba2d141c48b5316a20dbc1e0865a8eb712fc3a8465b969a2d245a782ab050a23aa32cc75b0ec634f43e5865903e207e41008b49169a09cc142865a8cb30914808860b16ae2d84264845b0f99098e06b80c508ea085e10b807a828305045a180c50cb22b04653804d16920cf41318b508cb305045a185d183a22d1c0b78658828303540a08ac10a86055c0388b63168e17440e781d503f23adc7418b5f2022182c5ab8db90a6e13243b187cb08550506062814116c201dc5a7825f1a622d223c3c3c1168d17465a4826516c107965ae87871582011c5a3815b02e62d0c5a881e5067a2d2a0f2cb5d0f0e2b040238b4702b62d0c0eb8b45010a06bc0628ca7009a2d2402781b9058e07cc5b09097049a174466881e51156273c45645d18f0e2b040628b5d008e2d1c0ad8b4303ae2d141638b6100c2021403f84470ba206e406b860b16b603bc37e8d69169e1a7c64c47d3818a077c5af81d1168e07745a98b6102e22b0406a8ca7003a2d6c35088250c16183c1228b4a8f0f2d74747817103a22d1a2a1cb610f0e2d1c0e88b4302ba150a3c3c16f0a872d4438b87871696150c19e8b428f0f183c12c82c903721f4c5a181d1168e039c3c38bc08fa70b240ab8b4703aa074c5af8b53047a1e146ad8d5c8a87055c5a3815d16a20504747805f0a8603ac5ad47cd8a6e10aa2a1c1d316a60b2c0ea8b5f099a073c5a2808503721d5c3da8b6103a62d4c16581d516be1c6c26685430d1a1a8c32d454381ae035453d860b0c1a091419a906516ae08142a18a528f17003c5a6842d0c163af2058c06b1da2036c74282db05a22d345a58b4f010e07dc3c580e91e7202c43c3c46d16b516f6164825909721354267868d16be2d6c5ac846d01d642f42de84ee8e0703ac3a84697994e2b02011c201169a14bc018802900460b145b186971bb62d7c29b8b570c42) (ReplayFast.packedGroup 6 0x2d3c5a98b4d169603a41b7806101a605fc5ab88ef16be23d45ac8f01098a347a0bfc0bf00de2d8c16e8b4b02fe0b645a681f7002a006c06382d3169e0b5c71e823885af094434b417f817e01bc5b18111168a0b7c5a982d9169a0dbc14d810102fe1e02069c0bf00de2d8c16e8b4b05b22d340fb82d3169e0b7c5a98111168a00543058b6104a6272c3b6823880df02fc16b8b4f059a0b3c5a68b4b06f21e04037860b1a6e42c43e98ac080df0de43c080bf05ae2d3c1678b4b00c204445a282cd169a07dc14d8085002a22b43a7838916ae034c858806f15810e2605f82d7169e0b3c5a58111168a0b445a982cd169a0dbc089838901b200bc2228cd516be2d8438d860f13810de60888b45017e0b5c5a782d116a60b345a6836f053604040bfc76702fd0b5e05f80d9022a044c0178a7b05ae2d2c1bc8b570c460524222437982222d1414d808506f22b0402e84cb0b2e34345ad459784d62d821bcc0bf018e377a16bcd4101d20a6c05f8111168a021400a837916be13342cb8ac121aa011c5a3806101d21d543cc8dc9169a0b5c3a68b528ba33cac5ad4597853604445a28085002a1cbc14d80bf01b201e42cb84471b9e2d842a2846f16b9165e2e88b6086f31c5c03080e9053604445a28085002a1d543cc837916a6165c5608047168e1d3675c88388b2f0a6c0888b45010a005405f80d9005e165c397cb570c2633022cbc54f088a10fc30584470e990de6074837916c10a6e05f80d9018e04445a28021004e02ec0e381bb038a2d7c5a38b531bb6011c75382db16c62b045a78b4b04a20a6c5ab837599962d6a14dc079016302c45b040bf82222d140178021004e01e405f8b4b0e5e036c06e8a5317822d8c56f8b5915ea2d5c5ca8b470ba62d3c14d81c716be153c21f84470b2e2d8214dc027004201e439780db172a2d1c7468bc116c6174c5a786a50982294c06e837516a602fc5a58111168a02145cd829a972b2f045b1871717292e6e5e08b63017e43545a54b9582222d140dd80bf16962f045b190d5017e2d2c0888b45010a0054013802100f21cbc06d80dd14a6330257acbc116c6294c013802100f21cbc06d80dd017e2d2c0888b45002a184c2658b95168e06ec57a4b9581ba011c746881f17362b0256fc149172a2d5c5e08b63098e294c013802100f21cbc06d80dd017e2d2c0888b45002a00bc222860b15be43ba5cacbc116c602fc5a5861317292f065298027004201e439780db01ba0dd45a980bf169604540898015005e29ec7e586990c16187434f8b5716c22e545ac849109262d6c25e845309d635e411e4b9594a6009c01080790e5e036c06e80bf169604445a2801509862bd40dd8b47008e3a3440f872b15812bd60428cc095bf02140e38cc094a7009c39780bf1696211e4c68b608e5f0dd45a980bf1696211c39749dd8e3e170a423cd41169e42c4560825521b91cbe08881150e5e2d5c26a84cf0b591cbe5ad80bf169622ac4ee8b4d097201840888b45010a00544238b6309b22d7c0e3872e908f07dc25c8111168a005400d80d30c261e246e487cb038e211c5af83d309a22d624eec4b906ea2d4c05f8b4b02222d1400a89dd038e06ec5af8b4709b213540238b6316ae2d6c5608613103e1cac12a833b16a1277625c80bf169601840888b45010a00546ca876b020200b4140836d02fd211e25c80c9084e20a4560844700f50dd6423876b02222d141cf8113005a0dd44e5c1c502020dbc0bf498d80f2094c12c8b4f21a22b02492c4910b62169a47ace690df123be2a786f8908f211c4558111168a071405f8b4b00c2021408a8113002a29ec6ca88eb16be2d6c25e84bb16ae2d642a7861d209523ae25f8b5a908f22ac423437586ea2d32456c1130222133426584c716be2d5c5ac8cd52095211e5b18111168a07141cf80bf169601840428113002a04040168375169a0dbc38b8d950ed605fa1bac2811e6609ea05fc111168a021408a8113002a29ec1a48b53038a211c5ab8063058202dc5b183751ea2132c5a680bf1157080c5ad48478226045453d834d0daa00b430d82448c47186c31186d4858300b41224015802a0b045b182c5169a3d4416583a916a51a9e42381448583040416084d709b2134c5ad8b5716be2d6441686a7168614dc6dc8847997a4082353c01514f6044408a834d06922d4c79b86a6905b11546728ac086eb0c44088834901690c4e4168b428583005415b8027005a01e41608281169a0ae41618b4f16a643448728ac08583009c15b8021002a00bc00d802d14f60c4c28380bd848a02de30c8ff8816b3ccc43a8388802b0adc0108027005a01e45a582c905760b045b18b4f169a005413d82fb0d3100565a582c1169a0adc016828105922d8c2698b5909ae2d5c1e984d916be00845ad82c1169a0aec5a782c716a602f405b80b5020200bc00d802706da0c4c1be8375168a3c043b487c515be2d240f9801500762b046728e70904b01e40a6481789822d645e282630cc20f4460a47b5838235a22dec60f0592096411c87890fce1ed42de47fba1a243ac06d45a3861e168c3ba475b80be01848618b428d4f0b0c5a6466989820b2c69c43a784a240721d2cb57074a18345b043a596ae0f3c25e8447084e1f143f083a710750d065aa8b57079e12f40318091088e080c03c84d106822d8c1d28b4708f6))) (q (q (ReplayFast.packedGroup 6 0x72c0e690f6847b05fc5af84bf040629ec48f8b49007608f426b84cf16c62d645b0846d04ca1a840398daf0e7e2d543f383d509de173c5ae84710886151429c8b4320ca438a11ec14300f23c120bfc07909aa05fc16781431e0905fe0bf84d5169e08f485c8444847b05fc5ae846b040600c41e683d507ba2d545ac84bb1d7a27445a68b630d4a35d20bfc4d517c2050429e8b55088a412c01e802b16b22d840b98b4f04d61aa46d7417380f2050c6be4145873e0f220a1c0fd168e046e0b78b51067a196a05ec55d02ea2d4419e8e8e816700ec06e817100e62d1c12e80fd169d01de15d87391a660ce2037c251057603a430590bd16b2303c5b04021802201e46e84015802201e40a6852f0a9e171c5af401181662d5c08d8b4500221324261859916bd00465ad8011002a2d1a008c0b316ae01dc5a5881f004e00840088b6305362d7c6098b4f00de011c5608e3d163d01be0088b6300ee2d2c14d8b5f0042009c00a8b47008e304c5608251169d00560a1823f115601dc5a580b316ae01bc5a1805f002a006c0de81571a722b040ad87c50b7500460378b43003605145a78011168e055c6698ac0802305145a780bd00de2d0c03b8b4b115600540598b570c2600441b6414581662d5c03b8b4b0c2622ac05e806f168600546a0817f037a2d1c02383751581050e05e8077169602cc5ab806f16860054455814316c6184c0088b5305a205ca0a1c0bd00de2d0c00a810105be0b645a98b4d0392362a05ec8ab01662d5c0378b430a5e01dc5a5829b16be02f40de81c9168e2d4c02383a115822d8c5ad8ccb07762d3a05ec0b316ae01dc5a5829b16be02f40a18b63047e136471e801500ee2d2c01388471981050e03b8b4b01662d5c0378b4300be005430981431a7233043e28d330289050e14d8b5f0236050c5a240bd85362d7c08d8b45017a050e0448598817b02f45a780c700ee2d2c0378b4300be005400d8d391a66050c5b182d9169a0b5c6c2414381662d5c00a86131a8208f205ec077169602cc5ab806f1686017c00a82d3059a2d8c5a68613010e3454575407785362d7c03b82d5169a0b745b18087002a0b3c5a780e900de2d0c02f82db16a607243ab87d102362d140598b570b4220cc5ac407785362d7c08d8b4500de2d0c00a810100f222ac05e807716c608fc26c8d2d03922d4c7d885cc80ef02f45ad80b316ae01bc5a1810100ee2b0422a82c10c1610ac3e38cbb1e222d4c0ae90c8817b2d6c14d8b5f02362d140598b5700de2d0c00a802d028602f45b18077158216845ac85d10e6502f608d8b450232045c0168a7b017901de0598b5700de2d8403b8d6f169d0e8626c8e9485370a6c5a583a100de2d0c0e580b316ae14dc08d8b45002a04044558d2d010e2d341be8f508ba3182c12243a196a602cc5ab810100de2d0c6dc87630f961d7414d8b4b039614dc02f8015115634b4867878a853702cc5ab829b16c6184c0378b43039614dc00a810111561d7c696429b85362d3c0378b43039602cc5ab8537002a040416988ab047e34b21b6c3bb16a508fe08d8b45005a021c11f8b4c853701bc5a181cb01662d5c02f8015003603a414d8ac1008e2d1c1d08b6306da1d5c0ad87cb0b772d74409807c86db00b40438b4d06da096a1d0c0e900de2d0c0e580b316ae14dc00a86131a8205fa1b6c11b168a02cc5ab806f168604041b6837d16a636e43d783a0853703a40378b43039602cc5ab8537002a0944131ce3d02fd08fe0c5828082ff38a4821842c82e717445a74145847e350400981f3169e109c5a4844700e23284560411b82ee01bc1888507023503461dc90e6816701bc5a1805f002a040401780b30972135426784d716be2d645ad8b630396022410187571a5a1f9c297853316ba0344221844708e22d545b086a11805034605984d516be01bc5a184b903962d6c1018101002a133c5ac80891a5a017c3ab87e70eaa1ff426b8b630192006c305843500f62b045b0846d0d4213bc2dd868c81672d6c01780b3087e01bc5a1814516be14f45ae80d10d2e2b02068c04701a10516101802f01661104305843f0a0614bc0378b43002a040453d81cb097e34b4042875f168a2d2c08b8622816701bc0a28cbb0e7605cc56080b3169605fc5a78e8f08e202fe05f8b5482ff00b40bf82cf053502ce0b98ac1028a32ec39d87611a2e111c00a83390e9a2d3c059817e82e705143b187e7088e011c2398475168e2d6c5aa8b5d0bb2098c0b98b4f02fe085c478474d888e00543e9872f800e01ca19cc251074e001e0038236828b01bc5a18145039606f45af8b47008e2b0434b8338816302c45b1469780de0de629e8e8e867301e42e641458d2e2d4c223806f16860054080802f004205142978379088a2b04305815702ba2d1c5a88b5b16c2080c85a838906722d2a34bc44700de2d0c00a8101005e00840e48f110a5e1114305837915823a3c0ab8e1f168e2d545ad8b61216a00f4101817f07122d3c5a586a904d618843a886b310a10e2612c8d1919810de602390d882ff01bc5a1805f002a04040178379059e0b441668b4b16a62d340e4808702fe22ac69c437980de2d0c010802700f21fea14dc71716c61884122417f8eba34cc0a28db515d5034e56080bf9c262d82037c015020200bc0888b45010a02fc14d806f16c60b4c16f82d905ba) (ReplayFast.packedGroup 6 0x2d643e290c68047094c5a58b6101f62d3c5ad86a9013e2d5c22984bd008e2d1c0118b4306ea42ec3f28799107243c2011c25316962d8407d8b4f16b61aa404f8b5708a612f406e81e50c16018c0238b4700ca00440de834121761f843f287dd0f8a1e6421382d7085620e400783d316aa2d4c4008b59009e008c5c7434183ca01845b18253169618645ad80fb169e0374064860b013e2d5c5b08047168e01e453d85d516be0d0415e8b5306863bfc2e64341837a114c25e806306821f04400800f084d0d06354845310221c9432e4253813e2d5c5b08b5b08a612f407d8b4f01ba032406381e50c163b440238b47131a0aec1a0859883cb027c5ab8b611da2011c5a381e51696184412980c70192037407d898d169e2d6c2cc82bb097a114c1a0c37509ce4112129c09f16ae2d840f28b4b0c2201845b18ed1008e2d1c0328079068200845a782d3088a2d6c06d8b59097a114c26c83d316be109c64e883a80432d2c04f8b611da2019403c8253073e036c0108b5a873f2d84129809f16ae18440308b63008e2d1c16c82df169a2d4c69b8cc910710d0604f8b5716c207945a58611052243d45a74291813e2d5c0308b6316c23b440238b4700ca01e4169844516b6036c5ac8203097a114c26c83d316be109c2ea87c50fc213a47488217809e329a0f2c06116c6011c5a382dd1d7a274475b90f3169a00745a48ca7010e027c5ab806316c2037407d8b4f16b60ae4142825f097a39f204fc06116c6027c0f283411692085c5a5859b13a1085e5b0806116c6085c5a78b5b0d520a421a0c1e516c201845b18217169e027c5ad86a9018e3adc5a582918576094c14887e50f3216ea148c1e516c201845b18217169e027c5ad86a901d2135c0238b470522110437c844721b620ec0f8d0e1168507965b0806116c6085c5a78b5b0d5203a476880650022182c3108b4b0576094c0f287970f3634cc3f3823903e207cc5a4804d05d300cc148c3d507ba2d545ac845f180507960308b63042e2d3c5b086211696094c15d8b5b0d5216ea04fc06116c6135c768806500f2036c0238b4700c22d8c16f8b5305b22d3410b8b4f16c20b745a5825316b61aa441c8d2b0f2d01865b08ed100ca0044030860b0c1e18345a58b571d7a2d345ad820309821a840f28b49009a07e475b8033018e0f341ea83dd013e2d545ac84471ae907965b080610c1a2d5c3078b4b0c160794063859b048907965b080610c1618345ab8b5b0d421304101860f16963af45a682c51da2011c5a38079013e111c239847516aa2d742ec84ef102e1f9426787991afa2d3c12f828505d1027e03d8e771d0d01865ad806116ae2d846b78b4f214e027c5ae806116ae2d846b78b4f08a61a841018047168e11dc5aa82d7074a1f145af87e106820a4204fc09f10fe01845ab8b6108a61a8410184cb00c63b440238b471d321f843f387c5084e10ac1e9853116b22d7c1cf84d103ca1d5a04fc06116ae2d846b78b4f01f6114c3508203099619dc7688047168e01e43148d7d013e12245aa847716ba3a643f087c5084e10ac1e985310d162d62244c06116ae19dc314809f16c23b4403c8d6f169e03ec6be84530d42080c0238b4705ae0e943e28b5f0fc21344148cc0316b1027e5b08d6f21a501865b080610192133c5ad8b59013e2d3c1488435194202045aa84af1d22273c84b845f13910a460308b6116b61a840238b4709aa2d7c2ea8a3f00c22d6c04f8b4f0912011c5a384d516be17542678fa70cde19ac3368961146a27fc51e82110bc22f141484489808e2d1c26a8b5f16b6175449484cf16b22d6c0648b61086a32840409097095e3a444e78918813f01842678b590112011c5a384d516be07045ad85d516c21a8410184b9019219dc17082bf0d66027c49b884f086a13b40408e90813f0b845ad80c901b22d84129825f16962d2413a84351b2d01865b08ed100ca004453d8061013e2d3c129825f04d22d2c5a48b51009a07e401983d507be0f8482883230c461b543799026813f0184768807901f635f48588b4a80c33b4403c80611696027c5a780fb1af9027e0308b4b008e2d1c04f8b53037e2d6c2608b610d460b8433b8b5b0d6621444278d0c813f2d8435182e10cee011c5a38b5b0d6643cc3ad84c110a23432030cb611da207940238b47013e2d7c0e0848916a6131c5a780e90d46018441c44c7813e2d7c0238b470382133476881e500ca01e407d8d81169a22ac6e44489899a2d847688047168e01e43448b4f05a2434204fcb611da207940238b47091202ec0df81bb16a62d145fb809e89132d8476881e509122d3c07486a30b7601860308ed100ca00443cb87931a66389c11c8f2d16b207c45a483dd009a00ca244ced100ca01e407d8d8121a22d341688b531a6e1e043e780fb0f062d142d08b59098e39cc24445bb81d20bb22ccc2bb097a114c30890bb0fc21f146998dca888b134c16990d087430044412439f968e07040dd90b686eb011c5a380110baa17648628b5e86db013403e42d7897a11246bd42c1808e2d1c25e84d916be33942ea854280432d5c5a582bb040612e47958b6309a613645ac8b5f105a008471e9044804307040e58b471686011c0108ac120421f243e58d170e7e1cba14dc1c1168d09d65a786a901d2135c2678b6316b209140fc820116922d3412f8274847f)) (q (ReplayFast.packedGroup 6 0x2d3c0308b4b00ee1f845ad84bf0b9e150a01acb4f00c22d2c15d8021158209441d0852f00ce1cd43e08d21006a38f411c8013085100d60338735169e01845a582bb074214bc0108ac108b22d7471e8541006a2d7a033c02115822d3c0308b4b04a20e84297800501ba030c060801114f61bcc0588b5f0a9615045ae8459016601cc5a4803d00ce32d47408b5481630aec0108ac104a20014264809f03822d1c746881f008e0ce40048df50f11027e00280dd04c501865a783a10a5e001406e8021158201740088349067a2d4c5a882bd04ce01845ab809f0e6a432c08d8b5f168e132411f8e8d103e36f40018046813f01845ab802115822d3c008834916a60af41d0852f000a037402e87c116c2116c05e8b5d1aae2d7c264823f165501860108ac10742151405e8b5c806b13243e0800501ba0084560805d085610b422a800f1d1a0a6c40040158c1610aa002c01100f200d45ab809f000a13545af81cb1686053404f803516ae001426a8b5f039603b45a14005813e2d6c01a8b5700d600145a5801500422b0403c8061168607240e181cb16a62d145af8e85011a376c5a68b630d4a2102030c3a101d22d4c04f8061006a2d5c0358021158200540028b4b04a201e40768b430386072c5a28b5f011a376c05840ed96b6018401a8b57000a2d2c00a8021158215142a78b5d16be11ac2e780770fc2150a074c09f006a2d5c0e481cd03e1027e5ad8061002a00145a582bb00422b0412880e9013e2d5405dc03d08c201bc3a88735001a348411b409f81762d340478b5b00c200d45ab806b002a00145a582bb00422b0412880e900ba01e41ea809f1a7202245ac84cf1d0a036c5a982d916c603b43058dab1a32111c65940ed800a2d2c86a887e813f02ec5a6808f16b600d45ab806b002a01e404f80ed08823a1406d843f16a60b646d540ed80422b0402e801501d200145a582bb006a2d5c2678b5904a213545af8eb30f262d6c26b8dad16c502ee5ad8061006a2d5c00a800516960aec0108ac104a203a402e80871b9234e4305873900de2d541ea809f1e4634345b1409f80422b0400a80051696111c03b406f807a118447e406780422b040ba833716a101860108ac100ce3a3c030803516ae2f8429e8b5516b6008456080bb006a2d5c00a8005169612ec2308b5900de412a033c03516ae004403c814d0a9e01864758b5e806b2d6c00a800516960aec0108ac104a203a422a84bd1c7a1caa003c05d1a721d446998006800b00d400282dd16c600545ad86a505c200845608b610d6609ac2368910806b001416e8b63002a2d6c35284c105aa2d3404382db16a60adc066806901d20084560844700c22d240fc80671e562d5c5b0803516be090c0bf403580422b0402e8011039a03b440080350fba0ba2033c0211582165c00a40618076097414282e700e500165ad8069002a03a417080211582017403c8b611da209ac354846d01b612e4030827516ae35bc5b184d909a62d7c5ac823f011200145a1833d06922d4478e8b52800b14dc3539021000a1f2c39f804680c300845608b6108da0054354826b05c201845ab8621086a1acc48840618c16008456080150d5209ac0748d6f16c6134c5ac8d710f921e6482982ef169a0a0c43a4015969e00545b0404788aa23f2011c46b0b9e378447e401580422b0476880150c16027c0b980151da201e4307861116c62d5c16982ae802b0084560801500d22d2c12c884d002a01ac034806716421bc41aa8067168600840308ac0802b0084560801504b209b45a58b5102361e1a00ac02316c63b440108ac100f2011c0fb8b4b0c520b240f28d8101b62d3445582d1010e34dc5a987851a661eec10180151686072438b838884070084560846708de2d545ae8be10e2e3abc5af41f7808e008c5b18ed100f235f41018b5721362d6c0108ac108b63b440088a7b03ee2d240fc86f11d022d5416b803d0f961cfc47e42038972004426a8439087a10d45af8203006a090465b420380422b045ad846d0d42080c47e873d0e7e1fe43f3865d09de1bd42e7859316b9011e76880211582011c0b9cb4b02e60b3c48f8b4903ee2d5c11e8b5a8477340412241f780422b0424f8b5a808f008c5b18ed100422b0403c82c903ca360406d8b4d11560b4469b8b530f0a34843dd873503ee2d5c265804683ef00845608dff00422b04039803d002a2d5474783d508e211020f2c2c900422b0425c88ab008e2d5c26a84cf16b62d7c5ac86a108da42f42de81c7039a07dc5a28b53169a0df474f81f31691011e22d872a80473b440108ac100f20b4c5ad80db040612e426b84d316ae2d646b887c91a2e011c04f8e1700762d2448f80231695027e0108ac104b209945a5891f1691011e7688b5b00422b042698b5909ae2d5c6b887cb0e7e1f2468b84d916be12e4236820300462d2c30f804700e6197c8668b4316a201861e090e6808f0084560801114f6001401e803b16aa2d240fc8e81068e0c4a011c02104762b02010c1e50c16008c0108291169d00865ad802303ca182c04f8b5700c22d8c5b08ed100ca01e425e84530d52008416e80db09a60b045ac87e107a6423a011c1e50c16027c5ab806116c62d847688065002229ec07d8b4f16b612f422982531696187c011825f04d22d245a8804d03f20cd401980b71d020f341f18b55084e) (ReplayFast.packedGroup 6 0x1cce26487cc8e5f114c854472b8db6424a32ec4c119e50946128865c8987130c7b44487892a121a2ddc46d0b751c6625e87aa818719d406142398dde08e238bc29d19e902c61cc80b0888b024422246f783fe40f2355c03712611a9e37790388d47134c79f46978b06395232cc66f0cb11a3e2d78e3884eb069c13a468d80563a6a345c065201d1a263378fd08cfb13fc7ca467b86223ee233bc395159d0bce33782f28cbf0c5c45d465d85c23ac232dc6dd1f8919661ca8fd68c97179c460463f861e1dd231dc64b1f150f7e1ea83df0a55187e65984b28c270e2c4aa45d180ae33da2e5c1350272016444b45c5854600d2262c4c5092a175443c8f09107d16f614390608463015c01981351d1208c420090308b7700ec13288fc889f073438d8ed888971a3c21a862c81db03b4227845908a2112c59240ed81da16ec232845d165916ee639846b164503b60768c748b3f04bc09488928b3719bc6fc459985fa39922cbc5b7166d150e2c48d028a630e5c838416d83aa05b2276c39d1b750e8612183a08417090410544e7881a1cc2076c0ed18fd046e1ca811a89b3136452e868314c5136633d867d14b5133e5308a690cf2299a263c2471a4512e637785588943172c7df449f8bda0a02244c4051ebd10e62bc8a16885b16d4292442980b24242213ce23158d103e2f2881a85b70d4c1aa82db04750f8e5fa8bd502ae2bfa1d2c30514490e7e25e84ea8667010c1f987bf0131095e04f86268493095c12440ff8a823f9200bc4d90b6607846af8397036e005c1cf833320da023467586db0dba042c82680fe8743136434c4333802e0e7c0f085b31abe0e5c0db810b011a13642cf83a50e2a1bc41d086d506663b7483643a7927a0b7e38e893e80d71c7c4a040258dea3e2200bc5b3072e06dc5f1806b00ca00941cb85b305be136434c8c5117e20e24335866d079610741ad847b002d0e9626c8fca8743224c705804b0d5603fa1cfcddb011a16cc6af43898d561c521bcc6d106220c3c7788f5e86eb1f5c2f78ce9003a04d2176c40520d5076e0c681db0b490b7616e82ed12310d06072803717fa35c219fcdf7087d0ce600e802d026d0c4e0168031132a1bdc20d42ed92120b741f5890c85d304b4093889285cf0c9c74442dd920e242216cc0f501590b562d884b68593131424242c1808e12f47a742af821e3e0a14dcd991f960e02148c3051fda38ca142c3950cde41c213ac0f501530144054426f97c6164a136c2130c9a1f52135c641125d09a63928a0484cf09bc4cb89bc81a31c3c38980d11cc20cba130c6dd06161b5212bcaf304ae0982002c0050c76099c325863f149d099e31d826714a90926579826104aa092457c42678be218ec7a14263805a006c116424b84c630f460e824b1681098e56a8b0904ca302212fc943132e0ea40888ebd06b109763378f608127103c04942538bca282a11fc3932052015c815423d860a0ca472b8221029200ca11cc5eb1db508d630187111bcd080e1098e62840310dc79e41f783ee048409188bc83ef234408f8986838712840e185790afe284a034c09100d20b7438c41f18122134475141e58e220f0a0e1c4a1145a12842b98a1482ff0e2c1e24173839e401203cc96300f205cc5c6816b15b505ce0af8155159505b666185cc82d31b2c369835282871b6443e414181aa091208dc2f9078503b62278461165d03a6034806681a72b8457740d18802104c2918fa8818716c405fc6dd201102f61cd8e348177339c7c440b3962228ea003c1330d2a001a058c22102660cba055c6751dbd027e36886c906a101e60b4816102ea05b203bc4bf039a200201ac0f700a602ac6498d3e80430e5c1e34011897e039424b817b0ede1dac3e88747090a002404c400d81de3792005c393205500165618e97158a27ca001c0351686008456090e7000a008456080fd169e000c15e8b53057643945a54003806a2d0c0028021158243a40018b5b097e2d7c8598b57006a00140618021158203fc1bc90b4800f0c1c4a94003800600845608035168605740688b50800700d45a18b53000a00845608007169601dc04f8b5500f200440438b4d040202245ac800501863c6c5a48085168a002c0018035168603240108ac1001a2d3c74780b10e6a1d64788852f1c3e2d5c6dc85a116bd02c60108ac104ba001406e814100e5027e01a8b43000a0084560809f21d22d3a04fc035168600140108ac100f2001406e80211582027c39e879916c209ac35482ec813f00840694077806a2d0c0e4800501ba0084560805d10021cd45ad800d00ee02fc5a740799d1a439a03bc035168607240108ac1000a037406180c1002229ec0068b4f02ba2d4419a833f00ce2d2401d825d02821d42033c1f91d0100360028021158200d48748b42800f00d45a18b530392001406e80c900422b047478157168e3a3407e8b4f04a2019c05d8b551c3e2d5c22a8007000600346f483a680cf00845608005006a2d0c0ab8b47046a2d4c06e801100f214bc379882f06b22d1418681ed031901862ea85c4806b00140108ac1006a01840a18b4a80c3008456087d3000a00d407e8b4716b60e842978021158205c45ae85450a822d5c5af84bd0382027c0b782c716a20cec5a94035874200d45ab854516ba00845608659074200d45ab854f16be15145ae80211582))))) (q (q (q (ReplayFast.packedGroup 6 0x36a3f8c7250fe128c60628a3094bb1bc41a883530486051c78340b38e3a02ca52dc6db09f21b52059c72501652966526803294ab1b6c47a898c80cb019423d441d883a11ea529c6d3068e156a528c3950565141e38486b48a0b141428384911b1a16a2346c01f0d19293e23f8f8f194d2816182833b029a042419542d182660b4205ac30d16ce23c405a4621855a281415846198a8a0d5225cc6210c3212e41a38efe949b41bc293456d8d9e15347fb44398ada10e22bfc56d0afe28ba51fc271188128f61b2903691b71c9446d4a3b979e0ce40a487be85a304ac019417f875205fa12bc6f105a20b4c12b4a359fca0d62512c2411fed287e15e8076942f04241aa467b8cf63f3a50ac3b101b5140628089c2883f282c20f4a138cda3d62505c71d1a991e4e3c98a08940b014c11749df9d7609fa3c3c11f0f0d190632089de93ff13dc4e149e391ea149a4f0c2711c5513f61cc852b108e13f427d8221043600ca4ebc3031511220e44189d7092e12545bf49d798a6126c5c149cb996a08ba441cb8518c2126462a4871910621c2052c39d014918be36786d30c5d27262c88abc911b03dc05647d5911a1f5240dc88d10351efe44687be893f223424f4067911a019a2e8c88d0ba11e0644687808c272234309476d911a1db23bac88d0ee91d7e446875e8b3f22342cf4231911a08c21bcc88d06f107c644681f086272234189423d911a08f2157c88d055d224e44688929387223471f42e9911a0ba2068c88d01a1098644682608523223414849c1911a3a024d8c88d1e3526364468fbc931322348434987911a38ea4bcc88d206125be446900c92c72234609467d911a19f24b0c88d171d25564468f9292a7223478a43a5911a0e924a3c88d1bb915c64468570861722341854945911a3ea249cc88d1f5924de4468c9a912b223444a4933911a3bc2498c88d1b011a36446868c925322347524919911a3a12488c88d1d4d0bee44682fa921f2234712490d911a376a484c88d19d5241e4468c9481b7223406d4033911a00ca47ac88d191923c67f283528c9b02b407b86b0851b0a3476940a58cea0294159428d851a2032319c64d0c66243a320c641121923be0578eef00a214aa475c315060e04d22b2c5af2069136626c856482cb1c440b248e5911a25bc721827700cd1d261fe842c84e7010414481f5012e1d2413948d3911a04b47d748d182120532465cfb702990fce1e783f2918319b43e84847908e0cba45ec131017a1b4c63748bb826202f43698526915b19b472648ab82ae053c535487f826e0cba43ec32715a121a60d48f5a90a304c4637484f8b5e396a426c4bd0849144627a8510908f1b4c295484182620e6c637883f8da60caa05fc66f017d20e6707811103ae232a1bfc6d506fe417231ac6351072294432789ea9073190c31b89e28c6b244c49a863512711cbe3978b3b1602320216fc72305bd1cbe581872f166520de39389c2836b19c420685b51ef5046608c81b490671b2436585891c8120be2f481f90c0520b624b88268ccb1c7433247f18fe2251a412c825032a064c5cc4825800606445b5481f8e121ab240dc08d1ec5195e060807a851b1e4414646478c8e3c9456e89e10cae24ca323c64713e641a449e46478c8e2b743248912902f106c20b867117b11ff6833800a899701941b642d78936010c22483cf05ae42041fa442b899610aa330c38f0701121e33084868f7f1bcc2ac8bc30da61efa3c6c4bb092e13a43c6809a8f7f288c61147ad94b21c7c52a43a3838a0e8c1b787ad0ece05f2316c7231361127e36a80678a0e14140194065809a329c0638eb70de2019c0fc806516d2013424f4065809a329c0638eb700ce07e4032849f845e1794828406586ca013465380c71d6e03040338ef503f2019424f86210c3211e48288305016e323431682af0b1d127e24f804d194e031c75b86f10182019c77a81f900ca186c21890511f5a1efc316c81b06561c4477c449f809a329c0638eb70c5a1ec46c88d930ff9019e0268ca7018e3adc768806503f2207c24f80670bca205a033c04d194e031c75b806503f23b4440f86f11dea019c28386d4893f013465380c71d6e1bc468d8d911da23bd40fc806500ce3e6c08585e50f6208bc1cc812b1b3a19d41588943093d207e18883051de208ba40dc1f90f6208bc1cc832a902f002c117481390d21f0a408c4c10d4a13ba3fec39507951fee29081388aab1b3c2aa8f910b491fe626984908fcb1c6470c8e028fab023c5f2437b810a35920ecc1d906f62b223e9ccfd0df51f4636d8db28f9b0e2c1c047c983321a3a3c1c78319591efe032804b20f11ebe473871f11c91eae2608f728ae728ac2b98a4c8acf07740e883c4810f021c15c8d3889b314bc479856713b5133e26c84ce8f37130c6c190208f0319cc3c08e451de1159647989d70afa28b2259c4b30aca12b23c9c7d7195d18be19f862e8f173ffc3678e468f0f20dc6a447858032418a3c0c7810c011e0e7e48bc28f0338ec11286088eeb391450f476d819a3eb43b6476f99b6301a3b6c6f31a4a2512090c8d30242047c4c44763973a40645e847618da20b6a101c30304051d7e3688311143d1d764db88c7024a25e2161c2c70586307a3adc9410eb31c8449647558d9a1b1c369859c8e9b076c2d5473b8e4228ca12fc31104bd) (q (ReplayFast.packedGroup 6 0x27d662d8c651631247616f806a88ab30a422a8c2c9237247448d488787260dac1e54323864640a243fcc01162e2cfa3e6cc7d18f211b4593451985ea0edc13d87cc8837016420d432386da27d41c98b4f16a6163482c851906460f043598e6510fe221c22b841e8d5b2b3420f4519969e2d4c2c6905913ea0e4c28c866b12b60c24116841f003e2d4422b451995062d3c5a9858d20b227d41c986dd0d6a1ab41dd8b55044e14641a74b5592b60c24116841f003e221c22b4b5384ba27d25a8ccc3087d2d3e0058327150616340694b4d82ae2f525a5c057196a1b542e885e704590a266028b770512307a5a4c02f003e04da58bc15717d125d6391871d12e9257666e895c95db031c06a81ee95070e4c182832880d701ac49e49d38526274a502c393060a1bc41a883b1060a1bc45024a75a0b607ba19fcdf7196e0cfa4f4c39313b1239657689e88e5f29d439742ab92de0aaa2bec52107fa23922b5c57d0ad628b2228ca83162e114458a4a8388b23d224eccecb06da0cc248aca8313b1139636e84e48a2f245458d8c6708aa3172272ce5d060e139428b85eb8da217ac2f68b4785a20caa4fac3651f12163438349e993d227d25a2c4df141d2a0e39089f486530ca419580571945186e30d835493e3245454145178a2e1b524f3c9e713e12d0e4c389391d85247638e891c912739fc449898c917b397c45e884e804712fc01146bb8d76144a583c08f01160aca4dac66f011e2c1a4d4c5af2141251638987112029211e61f8847082625122b4c9a90ad226d2472c8e506552cbe27c8fc111492a1e2f2872a92a72104474840112a5294e03f80491d962a1a094c12f0252261a472c6d3165d105e2f2841684af0b3c12b48118d9a294a31acee711c918ce319863481e303c440845bd81be16f2189c0290625018625f8060962303bc58841e981de07a22ebc6650bad22ee2db88ba95bf179c56f44c78352147c09c435f8576131a11ec399047909b61af826c85231b7414840bb8db202ea5a0c305179d008e07580228f570afc3d54689872a1a22160c45505810d0624b834086270074189400d83820032030c1c100c100460e38010931342344c44b33859e4192588c4bd1ba907a60e081e891f323e4676495392a6234a541cc5718ba11246334a7b9dc232b2531ca630922035c09f8a7a94cf09d41e549c381ae299a058c6dd01622a0a28dc6d51ae6146c80348bd8806164a05ec8e9117a2c4405e439b87363e723d9c7b309fe270a597c30905a2024c1854b2d9b26422208cc70f0daa3e6c08c4183818a060a46dc72311b52cae2c18e529647101c4ce426b8b1e09aa0c4c189164616a43698b7c964706242d545578aae11c42ad451592663d7a25bc66d1bae16d42018e37096e412c28a4b1f83162dd2053c053014d21fe018802f003e08b443f4b1188120fe418548d3873637c4198812d061513361cd88d306160caa227c4cd089d2c2602b803292b70ca4195826317991bbe38e895a84031bbc1004b03812a2dba580c139173d2bd6336853095e7298c72f47d18cea1f424ffc6db13fd29d653a8bdf1646117c59649159f662c5c22d8c589217242c48a4aef8e3a1c944974aeb82123d4a570c6f50b252b7e1ff908a95bb3e6c09b4adb80a6015c0db48b58bca3cf41ea88b4944700cc4c38a2295ab140c51b47d988021f62010c02100492b1e0188ac68eeb19cc3ba4acb81aa031417f40358d921b4436786d905b604240a680d503ba00d2563c02f003e341c339869092db031c70e482f8dc225b2032c0650c091f662f2841314a91a467688933130e1802135cac7149d0086010871d0e4a09ac52144a3848a27443ec4239926611ea059c14906b100d62f48245013d008637880b304723b441bc86d90bca19ac77c840b133e008410f849e804302cc11c84a30cd6112c4cf90130db216641cb8691076207ac0108e31078a00d471182e71e61128e05982390cd63be4205844b133e1bc480986f509463b441bc85990d220ec412e8229159620bc10081c2959719ac77c85991c3a404c09c840b133e1bc4114882f1e7a41fc21b8471107232ac31c86b8904311cc2658f3c894712242f386c905da20f476883790cd620842518906814f029c69f8c0c89470d9400581090945208624486c90d9e0bb441e866b0db209743568a0d1042135c7b24ac78df21ab2562cf6500a6412c2574a378de6400a4f6ca09033124ee368893a89731b4425c493b8d92128a3c1c9070bce0e9225cca370c05128e1aa8353105e3f3220bc5e70f0508e611c871d127627b211cc0b30dea1cc44cf805b0bca1bc43358ed10472105c7fe893914b5105e2518731133e016c378866b0db23b4420b8e5119b60f5479e898305220d0c19a811b146d128e398899f00b6179437886d91da20ffc45a824100663e6c005825d045108e6398899f00b6179433586d91da2128c11c8ffd09ee263211cc6d9082e39442ca86a7097208e2251ced10e62267c02d83ff12721b642f286f10cd6260c2bd80e90ada0d54251907e88fb132c23e4ac399d215ea2b8c3f90ae12b06018801f04592a263928a4294f722942688a628c833cec1a7418383d60e5c2d981831df5128627f84a08c7707ac1e246338c7618cc31d864094cf213c82b88a494c713e42d7874d021616aa502ca0506a91a4676889090d22) (ReplayFast.packedGroup 6 0x21462cc8e1d133921060928840908f0fa44ce48418d6e3dd437d483f81f60ad241bc7d714c50a061f780a9018e0a0233bc67712da0a02411c99f0049203e75e8a108c9b02b4790864c900f128c1ac47cd9d420edc1c047bf964600922d4c8cb1fca3d4c06b84910b511d8e6b986ac840b08144c380cd04891d664c3849e8e0f00a401585ee8dd71b746df46e98b1e293a2f5c5eb04f50ffe1ff906a8d5b32d46fe4649924228843248a268c83098c77945659d92225c2b28e5e8c4b20dc4dd461b843e145230acbf317a6055c57c4515930e14522f5caed078d163606b818c8aff04cc4ff457d9fd627da023cdc11ae617ba01dc03b008d115e22b83828adb19b420190328acb0fe41684527a082270c65745239dce019c2d345018bbe185440785f689db031c064869a87df34a415643ed87da28841f583ef140d0fb61f683ef13f5138642a827110c9123e270848e89cb169c2d6870f11c22492271c641079111f6394871d04d110b63908a40867f25f42d342dd886235cc23e862a8447128419f867c81db0eb458940bf8e3a15fa058c36513d213940768fd506ca139400580ed017e40a411f8ec1016102fe43480be81631394005812701621bcc182823f20520d9436e82231d7e1ec45a582558a760d52111c0b10de603b411f830509ca0d9481b86dd1b9a002c09390290ade16543d88b4b06aa15b431984ed18762cfc6348c7d0352095445682dc81db40a405886f309ca0d9481b8305047e1b7421682231b9a03b45f184e310e103b611f830501621bcc2728365206e1b74814842d044637341108cdf1bee2f8c076442d89ca002c09380b1205210b4768878289fb15341aa442d847e40a4760823f060a02c437984e506ca40dc36e8dcd0016049c8148b4b0f621b3c1aa85470a9a33e47fb80ed8d2615bc2ca800501da10b2110c8d30436088426644e586ca02c477190290a4e088c10d84fd01621bcc182823f00160d941c986dd09ca373429182af0a020ca416d4523811615f2280c6f30a02148a272d0290a4e086c27e867501621bcc182800b0dba13dc2da812b09ca12d42b24527816208fc005902909fa0d941c986f3060a1b7429386dd09ee04ac65a8b4b0ca208b22bec091095d15ae577875a8acb32d45a589c10daa174433a83e50959140618286dd15ba0ca430d44fd86ca02c477184fd1f110c2e1858c6c89fb13f41b28ee3016113f61b280b107261b7427e82f92052002c11f83050de61404293c5950652256c20b8adc8a470c1436e85951475140637983050dba13dc0958cb5169608b4067866b150e283227ec39306ca0f0c1e581d301621b740f780c109fa165427b9029001608fc18286f31d8632d4095851f0bd6261c2f780bf158113f61c9836507860f2c0e981ef018202c436e9029001608fc18286f30752381427e8ca30692159483b44fd8de60d540fc87bf055e37dc3118fc289c7138c2ca845c89c713dc428446395a61d8c0b18b9088bb1174271846f08c611a4592446b8e3a1d62232c8230a0200ca22ec4e308d6119422e8b3a88d72ca42358c7a88ab2cec5e3815117cd034606888468737249c49a436b967642ac5ff40b186d602c41c98ecb00fe01240f68f3086d702c41cd836b09fa163422a884089fb41641cd40358bca00d21cdc39b1f1113b659f8c6902de3002271c7cd09c6117c2308b3e89c72ce42338c84891f27cc4e684e313b50e6e058848f0b260dac1cd89530dd50e6e27e80b1091e164c2c6852306d60e4c474839b0afa13b440345238b6e16e420a448f89fa02c41c985231faa15ac09888bb091e149a2b5c0b11faa13f445684148a4713f405885b70b723f5420a44fd89fa02c42c9836b1082163227ec0b11faa0d9412e902909fa41245608a05088513f6058836520b221042af86ac81630d94058448f89f6016c460841881630e4c4ec80b088af3f941a7445188a227d222ac3930e021c1c366852106550cfe24780da8647115457f42919a12247c1e1426f9a7e350a058d02904de0e4c19188c101620a4440388d90a46002a148c32316da164c44b426f84de0c8c27e833f0726225c02d8f67052218cc22b44fd84de1c1a19fc32301620e4c19f805b0dd20a4610f84011d920a4226cc56b09b10cfe27e80b106460e4c36e883f026604ac1928887043e179467086cb09f623d419f8cb7019a1a64312488786460e4c41f81330dd31ec450244fd9dca164a058d029016213f417c866f1eb6046c0e9868d9f3e07ba27ec0b104460c8c1379059112e18cc7b3845788ae1364349842d99160c2e47289e685230c2c5a340b1885a02c41918221044619d4648821b0f0a23d414840b18646002c10d8223064a139437880b089cb148c1fe896b05a110b63468323072610b438781e50796074c110821b0dba07bc06085eb09fa23d419285250daa1ba42c9442d8d1a088410d83230726139441f8887011623d42168a66910f0e4c41f83250256088410d86dd0562023c47a889289cb0c8c1c98593110e1ba41e18aed1986074c48782b109ca15da346c22104360bc417b8ee50b261a322b5c8f30ad520fe41f85288d1b0c8c36e800b060a1a3409582d1196e032c78381ef01a505865828aff02c22b620bac175185e057c5ea417582ea05745eb40df8e061d4406f8b848c1b1834307861118bd1836614860d1869))) (q (q (ReplayFast.packedGroup 6 0x49c31d8fc70b1e070c0a0814d07521b2c2d9833f1c0a034a05ad029072609bc7ad82f9023619bc10d80b515da330c0e9890f1fbd09be8148393001602c411f83050be2229c560895b04de265c2b68a6285bb162c7c4412d80160ba43789037016240a418286dd0b1e04b416e8220865b250431b8a6082bb057419643399afe0f0a196c58b033905762c5868d06ba1d6a05ac395061a02d44cb83a90de23af422b4141860a057434383990282086c6f342638e3e19320aec305025a057419682631f9e342475b835301aa0532096c305067239d409681270f623f3a2c5c6ed13250ce61828df082bb0ce40a0c1411f9a285c7e7414186a60d440a088d082b30564573815d179505be2c5879082b305640b78ad68e3f1c9c38f892e85eb0da437982f48f6b06740918f4a8f2f1c844e34795862240020b4c14b03aa05a472c43cb8e220f2a3c9c5830ae204bc2048c6e8f233e644ab478d9fca0cfa31dc397076218ea3c3c6cf0da619ea3becfe510e21dbe2d7875e891f123c5248b4513e51d8675d83ee885b10b4530457d8afa29823afc4f9067d1d661828df31c951d261b188fa8ddf280c0848fce8dbf0d8c425468f811e022c158464d8c9a24fa2b2c5830ac91a3638e8fda816b0ea405a467787522d9a2b8c57112f1034e43e80d28af315e44bf46658ba2197e0188f848cab1edc6bb464d8e4224aa31cc7730335027e04f8ace8a270fc4289422384ce40a47ee402b8056088a291c5b30a4518be2d78b2e8c0b00bc56a40e38bda038a0b2c71302c9180e27d87488bd720cc67f45c5862229722d4c4d10f25113e165844e8b4703bc3da4577861e1d7a2baca8d0b8915a62c781c318d1158e2c78ab0878f15d442042698dc61bea133c6f51f12097438e82690e3a0f1c2b18021207e1c941338d53137a275c52342678ac60f1c010871d0cbe40fc39288df012a15a440687910f4a2f6c6a282668ad31bd432f8ed31f41158e81488ce83ef1c8c0fb43c780821992140c5690ac621ca12fc14905b508ce1868a3507050466072878c813f01441404041a052010412f8397013e17944e7825317b21bc420390730e1e354c1e3823301c63c5c1fd86d91272046449943c78e1e0fec20386f10bca0e5c36c8f171272046449987b30b5209041ac409f80821efc04f41298d9e04a4637409f90d2097c1cb80412052027c1e383b7077637b401283970cd616644ce8ff10432245c49981091e61027e1e3825f205200941cb866b1fc616644ce8ff1013e128c36886c9122e0f041ac90a31e61097e02086f504be14665918f8884bf1bd47c4825f078e0edc1d483af20520084335885105f23e347ee85a28a2b1b3c3b043c78dea39947c4425f80821efc02086f504be15741e3899f0aee070a1e3c02504be1bd40e186f3008219ac7f1899d1fe2128c368840b06b2052438e90a50a29097e41186f51f1240a4010866b1fc621447f8809f0da2196412f8519078d027e3358fe31fe2128c04f45a382722e2c4578bbc8aef27944ea82531c16329a2b0c4f7080228dc29f404180821604505453f882610045a143b395e6397c44b83d714c5010637a82eb1046010401242f5861a0e2c1d4899710ea115a020c66b008240a4010808104bf1c74481825f0dc22a2212fc6f50e3a1c940ce86b90f0e26f2040c38b20e1010602080210dea0bd4339839505f20bdc178825f0c1202041598afb20e63e3436886c90752250c1ac8b670782075c41c89310b921a4c2ca856118e23fbc49742f580820bd41d98fe9111a14fc4ba902900423f745c542f585ea40a41d98041111a1b6437a83b70782181409c86cf0da21b2459983591c1e165431c88db0a7f267417ac0250dea01044ca85770b2a40a43b783b305fa0bd47f382450a7e0eec0f7858b83a20d3a2bbd0290ede0ecc02086f51fce16541e0853f911a1ae431c8e0f15a10ece02089971d4226542f486048083208c020420b906e213a071c30f04150366378823310ea09fc13e8c8f13be081c06c85a320fe1534317404180821bd4175404181c61bd47c490291fba0104814866b078e180c32680211716162a020c6f51f1219ac1e390290aee010437a85eb076614fa301cc8f0d61162e2c586df105d0c4e27b8e4f149a0c4a29fc7130cd613e4579868f0e9a164c2a0853f005a0c4440345eb808219ac83843c787160ea44a183c7039e1a322c5c6fb10621e7438e88b7129e402c4a645778cd6399c32a43138fae28dc09a40418dea0104175cfd51f11010602080e38ce60e5415680e30569097e7e9860883eb0ea42bb40e38626097c36490728083009437a80e305d607d42c5804085d70e2c1d483c281c707d4071830d07160ea44cb8943101e3f941ac86c90c0a26542f541f58eb207d4339839505d60ab2189c67305d718247228676843324ec30141f58eb2038a020d0291fe209fc3358fdd0081038e81480210dea165409c80e30cd631345e481f7115e0b9416f40e3a05204e437a8595004218241898c4d17923bbc13f8b73115d010634f864d205204e401085f116f622bc0018ba3175a2ecc02081f50572038c17587970f2a1df43a18219012e210437747598de60e2c4438673056a097e4cb82770ce6097c1c58c11061a1b643ac80550c11221e379899707160ea427f88d50bd521c60ef88a490d31bd4432c25d1f11) (ReplayFast.packedGroup 6 0x1d2c3f38553184203f407d8bf50b762bfa38fcc310dda0dc461583dd01821c7c57f80fb01f230845fa82bf057230d460f87f909263c7c26e85b1180a2e9c7ae81fb16111c7e1b88c2b185a12fc38f8c2101fa2fd42ddc5bb02c62e9a38fc3dd08920afc2a98c350fc21fe439c84930d560b8c41346ef82e230ba30bc19317dd16ee5fa806d018a16ea1b8cc2d097e031437787e10fbe1ce43e7874306e2308407b80fd01f62ddc5fa8aff092e13745d385bb82e20f8c617854511a10dc62248c2d155e0af415f82b9184a30d460f85bb16ee125c78f8c0503f621e4613805b0e0a2bfc07c861706e22fd230bc0c901820f542398033088232fc30b8f9a8e0b094435545bb983e30b40798aff186616ec602829d19ad1bbe2248c2d01ba13a424b8b7701ee135c61046ed985a30c425f844900022ddc07980f701ea308426b8aff00ba2fd461684bf01ba1f741bd817107c62fbc6d28c2e8aa7112426b8c2c800330b461884bf08920374064808300022f5402f81cb10021d5c3ee87ff09d2126c61385c10a5e14cc234ce1f185d00066168c31097e112406e80c9018e03040008bf501f2174c57f8c21006e11a4039873f0fce135e85d8c3288d3135c57f442f95fe00dc02e8c21010630b425f844901ba031c24b811909d23c3414182870fba21bc60f837b00ee3a745f7837d184900060418c2d186212fc22480c7085e14bc234800d00ba000457f80fb1842154c61581190dd70a0c1458287180a38b460f455380ba2bfc659904b08ea30cc3828021110911a62248c2d01ba03243ee84e90936125c6138c2b1c3e32cc617847302e22bfa217cc310382020c61684bf01ba2fec22480c1155e017457f80fb10d611d42398075109221ec1278d4b085e154c2a68cb504bd11266168449185e11a4619445f8dbe30aa224c447185a03240608aaf089230cc236845f15fe309c07d80f301f2013c1ea8e1f17c230845bb8bf5088214bc2a28539186217540e08bd500be1bac15f8c350c2e2632375cc2d097e020c06e8bfa8893111c6168323185211247f38c268dbf064c2d08bee8d9738bc60f46bb91a22f52345c3e302c615045758ba68137026c04c8287031e3aa460f465791a22e9a26bc25118410dc626e8ba686b72a3c38a428d860608547698271051a398c40182e106b61e9c1b883c2873b189c31584d71e7d0d5e49c835684df1b641ce826e89c717e43f786ba87a3002c1b290291d7a274c27142c987a212641648c830131194e2908ff28c8b22e400b458b8d4213aa2b9c22b155a14a629486528acb2b6c11445298a5219147be894a8a5324d4322896887ff0ffc02044e18db2288a264c2e5041e1e3a23dc0190cad11e6112821d0065112e2bc857287c33e4423d43a58cd628321afc7591fe5091e07d83c883e707cc1af824721050e7e0db81b3021641321cdc05b00aa2b3a098c13100160e6a098c13107372bd401a85f104ce166c1154373a13e199213ecd5304f90d8e0ad815f15e10c7e3388f7085bb085418185e102ee13e41b9831f0f510abe1ca87d0852311241cf426b91ea14a211ec7d7026a24e450b42358082103483542219ef201020fbc1f70241086e365878682bb30a42648c308283138444c40b5803200a47624035806a2f8c36f8ec6806b02d401a815d06b605042f283a50469050605a80350de60574814823f016210dc0a086eb20922b920a0c15d016a00d4182800b028202c421b835b1dca0e4c11f90290dba337c379821b044208f423281f500660abc19483b114f60ecc265826b0b9225bc3fe902884d7325c73d841c816b0d6c0ae80b5006a40a4096c23f043e16cc1d240b5806a1bcc0ae83050dba0d6c81480b10726002c14883b306aa02d45a084ff0cb632d42e883db1f460f8423c8541191102d637986dd09ee32d42b2403582ba002c058823f205209ac182835b024e090c01a812d0c3616642258a150b8900d6135835b02ba0c140058127048208fc37886dd016a00d424f40b586b609ac77280b505ba0d8c1cd42dd816a0d6c1358ee50f5909ae16e86ed0e4e0574377868b044e162c33585990c3600bc13546ed82ba1a2c37786ed0b16089c393812b0e3d1c9e058815c8e3f186c7c446efa0520572376c15d060a0d6c724468b816a2f8c2eb45158d921452343c40b07f615fc49946779eb63e22326c407025218021c0c82517d620945b28b9286c33af47e6838086bb0d741b0433986720f122d9c6d90d9e179c12fc6f31272097c019457f82920ecc3b68244891319cc11284130c11115e3678f6b11e90d861b08e6e86bb1c84392835c87671bcc3ca43998cd61b646f742318db22c8c27b86970b06388c65a823087071b6441e840505da122456f8e230d9e1b244c3868b15890d764a0835d134d0d861b08748867f1bc4398899f116a016c81d42e9861a23c41c1426f8b72368a0b7c16f078902d60ae85f1016a00a400c868d0b1640a444e822c835301ec1244141825615fa093c6f10ddd02d60ae86dd0be240a411f82dd016a0974093412d84ba4122069c6f300160c1436e835101a604b47ad866f03520ed2096d029047e1b74093c22d158207fc4aa40d3860a1bcc1aa8677072602c419485831bae0eca05ac2dd02ba162c2f8835b016a0974096826e816b0d6c16e815d20520e4c596800b0b1617c414880b5206e)) (q (ReplayFast.packedGroup 6 0xf41e782c10192031406383e3121e2ddc24d8370808b14f42a78174801b30b400684bd18522f842a78045013603ec07c83c881830dfc60f4045985a003425e8c290a9e2f846178045013705d457f400d801a30bc2a08bd51a26002457f811102a22e9c08680590a4207b409b400d801a00242ae804515fe0d140ba40458aba002436686d30182013c022855907aa24e2022c3450011003600480c9018e0304612803b16ee00345fa80f912522bfc61082bd008a30bc04d81c517de05ac5d3830d1c09026e57f80371842020c22480dd04a21d42022cc2501820324063800d17ea24a461082bd00762ddc07c8aff006e0174041852f0012112406e853d0a8230a45ea81c90eae1d440a887cb10de2e9c81081fd021a26c4615400d83c600341238afe807703cc07a8aff17ea003608c86ee8013026c617800915fe00345bb80f502e22fd2006c00915fe026c617800d185a031401d8c2702ea05ac26d8ba71852153c468403b85220304064800d018e01145fa892900122bfc04d8c2f185a0314557817502d62e9c46881090aa2153c2a58d730ba200ec6144291801a30b4249834a808b002457f809b0ddd002604d8c2f001a112461680dd01e603e45bb8bf50bb20024613849b008a1b7c61584bb0caa21e2022c0f316ee30b40048c270936026c61780f917ea176407d8c21089203746e2874b0fce01bc2784009801230a407d8c21001a112461680c9155e0f542398fc9087e1524619861d0d520d7a004c0f316ee026c617800d185a011461380090926125c8208c2a801330b425e80f917ea03cc5bb809b185e003422480c516221f843ef87c50f9e1d0c26e8ba7013a0024212852f0a6a1aea04ec0f316ee03e415c8bf4808b03e45fa80f316ee112461680dd0936010c58887e10fbe1f143de8743204a0fcc022809917aa14245d3818f1165026e0068c2d01ba026c614829f16ee027407d80f918422fd41708c270936010c61986a905221f7c3e7874305710d7e359891485c3344c04ec29f16ee30b404d8c29097a003406480c701822bfc1708bf5125230841af809c86e3030406480c71252308461680dd104e0b9414887e10f8a3a54297871880773084602803b1a9e3c7a1afc493001a0a7c5bb8c2d0697125c615849b2082309a170c1e302210ae606e80990986117a14fc00d01e603d408841198a822d32088cbf50d162bfa04dc00d0a7a026a078c4c10b15026e518800d985a032406280c7186212fc00685d517ea03e448780fd15fe2ddc610809b013b112461680dd18661c143548d66813700340308c29018a031c0648c2d186217545fa890f16ee124c24b8f911855018606280c7019230b461885d517ea243c5bb80611856026c06280c7019230b42ea8bf5121e2ddc07e8c210dd6031406380c9185a17545fa890f16ee03e457f80fd1842112441380890e89018661685d517ea03f461080c5018e03244878b7701f22bfc25f83d3092e018441687410f6e1212030c0c70dd500366168c31097e11241b88c29001a2ddc0308bf501f203f457f8c21006e003c6158497085e04641718f0c801f03e457f803701fa30840078c2d097e112406e809d09d23c343ef886f0e86209c14182870d95027661680c90137124c24d88d7184d022639c870480c3020c0318c2d097e112406e81c10112168c69c806115fe03ec0378c208113003c61684bf01122bfc07d8c21057a0ae46128c1f0aa61f7c3e78743013630ac1e984970909026e61680dd018e026c78f8c0503f638b412d828306fa185c04e409b8926126c3fc83d7184d02260e08c2d097e112406e80610fc21fdc4ee84ee80c301b40f18449185a03140608aaf0f8a05c41f18163185e2e9c08488d10a5e1bcc29d8719109a309c1e680590a4217441af400f986a003c61080fb15fe03f45fa8063089230b4062808901e220ec3f087dd01361fcc342806107c6058c297865681e3003c61080fd17ea070407d8aff185a12fc33f868101361fdc2e1409b889203143e2842b0e6614bc5ea81630cad02265fa8c35010630b422485a30d4230ca007c08300c630b425f844901ba2abc17082bf0d4a03c42d187e10fbe1f745fa87390e86200403b837b01f200ec0e58c2517de2bfc2178bd5006e30ac088809b09363f94613834b09fe32d44d8400d86e230a40318c31089230b407b80f518422fd40068c2b0112003c61a82bf0d4a168a007cc311856022407a8bf501ee30840318c2d0892003c60f82b90b4601be3548c32801f30ac07b80f315fe30b4063800f00760a74716403b95fe21bc01d8c04801f30b425f844901ba1cd439f87c10fce35c4277860b0d3e13b2006c0f7184230b425f844901ba003439a873f0f821f9c00784e901e20f3424987f91869003607b8c21185a12fc224800d09ad003e2248c2d01ee30840788c35097e0374277869f01e62bfc414860b09d9003607a8bf501e6018c61684bf089203743f087dd0f8a01bc006837b001e0f8c5f78425053714bc7f2406f81ee30840798aff185a032415f82b9186a307c037849117da00c41e6829f04b620a4305829a80df03dc61082b9183e0afc61a80f315fe01bc6164371985a30c425f86ed06e230ac1ee85bb16ee03cc07b8aff18420afc15c8553186a307c3f087f90e7201be05084a51c5e309c437806e8b7730c461684bf0e3e) (ReplayFast.packedGroup 6 0x1b40b1817107c62e9c6178109022230c4004800d0a8a053409380d71b6e412c6138c2b098a30b2006c00900da078c0b88c2f0222058c5d383e30212039c614801717de0034007803b0a1214846138eed079e00f409a805116ee064c199849b185900f61c98566807704e40b28328801f07744d58fbe801b005c03681e302e230bc088815d1852002461881c102c62e9c1f1810901ce01740008aaf029a1bcc297853b0a8e00345bb808b00a2261c01d800f1472194c2c18c271dda00f46e987cb0e7e01cc33281a8801f022c6148aaf1be232d438b8dbf0546270460f8c21184e3bb400780868077058c5d381e300da0f8c0b88c2f0222002400b800d16ee01440458109029a1bcc11e81370b0602c2006caaf021205342a3853b0de62fbc0ae8c291862039c01b8193001a00ec6f88ed100c10036084814d0a5e0032030caaf196a17444e083e5184e0b24615403b8a76169c4528713065204e200bc06d03c605c4617811102ba002461881c102c62e9c1f1810901ce0174000808d03ae3f9469a852f00762ddc0418017031e079c0c68ea9128e307c5fd85c1058a1eec61a87e309a630b41918c2b092e13a201dc08d1e2606944a38f0f0151005e7f2853b0a5e075c614810900da00dc01d8c2b00c2194c00b8c27204212645fe40618a5e1bcc0468c29155e018465a80570f0627046df8c271dda0a0c4098dd280773f9429d86f303ae02340848aaf0bb6174401d80619be232e40c6403b9fca14bc084800d8ca6005c6138dd30f861d0c6e28c2c801301b40f18171185e044461881c102c62e9c1f1810901ce01740008aaf0da61b34368800916ee020c01b8345061a0c3c1828c250ca6309c00b803b1852057404d800d17de02347078fe5031e00ac29780610ba230b414487e4801b30c40e080e70326003204dc0d5056e232c69c852f001f1f146e9400d82ee309401b8c3100ba003c0308c1f05860032030c08304f2096c1418c35012e0b2c69d403b82122abc2a2814d1fca032c5f78193059230ac1ee904b0ba2189c602825b04e6307a00bc1090ca6309c2308c2c801f2fbc612800f184e0164290813b064a0c1c60282730eaa307a007cc25006e020c618805d00020b246e98c2b0f861f143a190cf1a72025c60f82bd05960a0c6108c35052a0bfa004c06d03c605c46178111186207040b18ba707c6039c02e800903ae0144084830f060a148c09a400d86de02140be83a30ed616fa004c05101161b44366811107c6042455788cb068a0c34187830506ae14bc2a28c251e2604ec1e68c2902ba2fbc29080851dda10943e290cf1a72307c165825b1869000600680090da630b4000800f17de169c38787130b62005c5bb8193032a2fd45d380f901fa308401d805700b221bc60282b5184e0a2c24d88ec80770024000800f17de005c5bb8195174e0034452818f0da21b345578adc802f003400486d3001e169c2d887130e1e22945f78001031e03d45fa8191174e043483a813d064a0c1c184809e801f00040c78009018a045c186818c800330b40068c31097e002422480dd002e2ddc041809b17ea03e407e8aff1842017401b80010b9e01846178c29001e02e45ea80f320be2fbc01d80c1012e309450f874081e700dc02e80830ed21dac39c87471b2a1aac1718096818303e457f800903b2067c0a88ba68173044c2a28dea801f003461880090396073408c400181362fd407e80f9002e2ddc0068c31018202e4000842f1852003c61540c181ba30b4224800d186212fc00b8b7701362fd407c8aff01fa3084079809d184e00242e0852f01822f540898dea81e700dc3fb87f50f761ce43a187e30d56025c17284ee8137005c5bb8c2d001a30c425f8009089203740f185d5013630941a28bd5013a309c0a78ba707c6056c1288c2e8183003461880c90a5e14dc29984691851027624d8cd91b89026e0068c31185a07a40068c31038230b42ea84bf08921ddc3bd87f30fce170c41d871b0d3e382c61a4017985a003461884bf0012037407980f701ea2bfc6108bf500ba17540e08017068a309415e81e90eee1fcc1bd85c105362fba00bc0f501e60f8a006c09d002e026c5fa8009018a03cc5bb800d0326065c5f78ba71592012c475400d801a309c61680f316ee005c004809b17ea06f46e287410eca03041a281d917aa417c5f740c181f6026c1e44017801a309c04d8449185a063c04e80fb01e630845bb849b1b8a1d2c3f3865d186a19141e4400d8012026c5fa81bd185a03740608aff01f603cc0278c2116ee020c0068c2f17c230a403184bd037e091c1288ba7035e00fc01d80970e8205144008c25057e005c61a425188ee3b2a123c09b17ea030457f804f01e62ddc0068c2f037e11dc5f080090da21b342248c330c562324790860c837f0024062818f0326065c5f78ba71c1214847a641bd837e06f408ccc25068a2f52006c09b17ea003400486d10d9a0314557815b11962f52060c06d013b026c00680090da21b340628aaf11960f8a04dc00d01923a5201dc0090da21b3436980c7155e0a0c14380c0801b00ec07c8bf5001a30a429e854f185e056c5ea400d801a309c0798b77008630b424d852f0e321f0c3e78743013900ee0068c27185a2bfc0228c290136150461784db00762dda04dc52f001a309c6168aff008a30a438c87c30e86)))) (q (q (ReplayFast.packedGroup 6 0x2bfc0078001155e05d400b84a71989005e6938051034e09d47108d610a3e20ac69f8dd880232bfc0078c2708c203ac0048bf502a205ac5ea8c2f0a8a37ac0178c330022412c37c8c2b186a125443c8f0901e100460048bf515fe05445ea81d102d630bc2a280b91bd600446198021155e086c006808b000210d42e2861d122230d43598ae90d4239ac49e40119fca2abc10d8cb31b9e13542d6400f801a00245fa8aaf001e2e9c0a8816b17aa30bc2a2847117c23f9410d8cb30b59003e13a8d27095212ac662400d955e003c613801117aa003406580d700462bfc0ba8151174e0164290801707aa11c470f841b197e110429c85e504c23e6c329401796ee00245fa800d039e07546188c2900460c8c0088bd50a6e005c615800f184e2bfc0ba8151174e148402c80d703d604dc5a4810f1249008e0078c270002085a00bc4970f3500360088bd50046003c6138b7700122fd400b8c2f02ea055457f8ba71a5e30cc2238473001a0eec612400d985214d4768800d00be039404181c9004e30c44b18c350c1a19a43e2842a804f30a407280830b9e009c2228c2b092e327a013cc350c1a1a842274017804600245fa801117aa2abc000800f184e344c57f8151174e0eec61281c900be2ddc07281ef031e067c2588bef020e005c61884bf02f2307c166829904f9005e072808300022f8461484bd02f2307c16687d503e230d461582cb1a763a2a008c0230062005c57f803d00220c8c614800917ea3cec5d38b771fca2fbc0ca81d1029a009c006803f000230cc010803b1856018430686291cd627aa00bc00917ea07440a6801b002d00f62238011185200245fa80311e762e9c5bb8fe517de065401181d1029a009c006803f000230cc010803b185601843068629085a0eec3c8403b892e0d0401d863d007900460048bf500623cec5d38b771fca2fbc0ca81d1029a04040078c27002211c4239806f185d00466e38cb3186200446154031804600245fa83bb1da22ddc0078c27004600c4022818f174e00fc1d9852f00122fd40e88d35061e01b41ea80b906ae30bc027806f82d62bfa036cc331da200046148453203e30ac4b089b1009e092457f8d890c1a018616984d31b3501160048bf503a235fa018c00f184e01641d9802316ee00245fa8c331da20084022803107b20f6c1eb83d50cb630ac6148043199a3fcc24b84531d7e15c41fe89cc808b01641dd8356804700040078c27042e2bfc011846d1865008e011818f16ee00040078c27042e2bfc01b8c21008a30144378d9f1a9e23f2022c023031e2ddc000800f184e085c57f80371842039402d8061185602441eb87050e6e1d0c2de8097183e0a0c022406180122fd40308bd503a22ddc000800f184e085c57f849715d200ea030c023031e2ddc000800f184e085c57f8037184203940a88ba700b230cc5748ed108da23f439b87431b3e3a2c2de8097180a30ac60f828307ae01160fd84cd1a39008e610806f0045010e0848652804730cc000800f184e085c57f8c2116ee03940048bf51efe008c236870511521cf439f87990fce325c61884bf09d602541774023888e30840078c2716ee020c0048bf500022bfc7bf80370046325c238815d03de06e40e980df057a3092011caff00122fd4617817508fe05ac0118ba71862011479d403d81ca2bf404c403b806e23f439b874301ca369c04c400f8002003c223846100fe2bfa007cb7709360fa40048bf5001e00ec02183bb0079010e0048bf5001a2bfc02e80e501060eec61280430506380c3a287430e721aac0308d7f03721d3c161829304910186178800917ea0efc1418e030e8230940068aaf03d625bc03082c305960a6461a87150962258c0d18ba7186236845f74061984a03940418001100201dc0e481c518622f545f784d10cfa3f92021c00917ea0eec612800d15fe017424d80e501060004021818f1b8a1d043a587b70fce13ac34f82ff056e0b34169880100ee307c61a81c51862121c5f785a11855010e0048bf5001a2bfc24d80e50002010c3f087df0fce1ce43a186ab1b8a00245fa83bf155e0eec6128aff00ba020c6bf907d037207445658bef0eae05d40ca82c305962e9c61a838904923f8407684c6808713ac34f8a74807b3094046808f012242345f78c1f095e0dbc42e403b801e2bfc6108b770112126c3a287e1104e3c7c32e8283050e30143658c34801f2ddc24d8043002e006400d804d009630145d38c330be6003c01d8c21049e3c7c08187450026226a01dc49b008600ec01e8c290f7a11d41fb850b185d00f60048bf50e8a37140c7819502e62fba01dc49b008600245fa8421079e0b5c1fa860d0f72258c3e08c310e3214dc2978deb17a9003626084bf186a258c61840098002002457f800d17aa053c6b18ba6802f0004653400d986600340048aff0076005c616403b80122bfc0008c2f02ce20745d3401781de3f9429781d71b4a344c07f8c29184e30c40ae844d0e3217543e287e1217620ec2748c210d42125461a8445185500360048aff000200345d38167185e377c6898c2717de2e9c0828191037602145578d571862003c2238475185a30cc614815d01de1754031809d16ee005c0a681dd0436309437e81791842307c7df8296802f064429787190f8e1de40f4400f800201fa006c00915fe000440e400983c6) (q (ReplayFast.packedGroup 6 0x26ea01dc71d1379001e04185af050a00ec5098e4d0cd628f42c4806d000e40a4453899680db1ca424e889f012a16bc27c875b0bae08447d085e10c821d342418a0107d2213c5318ac1205100ee2c482850b5e3b2436d803b0bae19ac809840700da3c0c25b820a807716247d0819d050a12742d785830076227c6a98af503061d7c16e8797137500ee2c482850b5e160c0c7803b0ada009c45e8d0b1e261d7a01dc19d023e063c142849d042a1df42d784f911de1ca404a80030fae20dc31787c9071600ec0bb816d026a066c34a804b0ee205643cf40838b123e2203bc11f11b901d60bb863880e704ac099861b164501be723804080db19ac326406390ae210a030c6e30fa5017e37286e71465014e2f38606807b0eb47a2403b805a2c7a018c42d1246108c4894027804e19b42d8803d0062252411540378db2103a018c5b10cda00dc018803d0332168401d8f02809b14a455040459fca03fc703403f8c06296201dc70d0d8e0e1a01bc5b10cda00c401d8036807b1b747a3403b86ee168438a86dd033100de01380310b6219b4246803713de082400e887509161ad4506803b1336437c309403b8412081c00e85b1007624c42e680f70e56205c671403b87162df201bc4e503321b147a340318cda16c4781866d11021b140c380270b6219b46b684b2804f19b42d8838f0062009c0c482f9006e0ad415680a10faa1ac201bc0270cda16c41c7871511b2030c0188037053a220201bc2f90d8e0e3c4da866d05621984050890d0d61009e018838f0cda16c42d0848b006e1c541c786c705f22df479983871232028401340378062123424585a101220e3c336802d00360c544c48b7d070e246417d80a1056a16c446c80c3166100c601885b1071e19b414785a48063030c0cc4027871e19b415882b519c609dc4d8402380a2042c0d28134802f2f8c7a5401594a60e7c3bf80751035004e3f885288023004410080270dfe1b6401a83b300023b44096802300260084563842d0c2200dc00a890100622e0400b803300ae1a5c4fc8002802b004c008803500021bfc1008021085a18443078ed1002a1bcc01386d915d2096458a8b1d0866005c3438c9906f21864240403780220ecc0138ed1040204b456384790de607ec13f8cd716cd00c600883b3004e3b4400a8035040204b40098ac708f2008437f88f7000210b4308860f0be2111c0188b1516162c742198d85050e1e2458788151b863262018c013002200d400086ff04020084216860f0be2111c84c80310d3e1a4c62240178de607f427e8cb48027008c0088035000200542238b1b002e004c5c380311885008e00a80110402009c768812d07661bcc36c8053130e1dd46838229127232d41aa85470a9a11fa009c017002a00d458d80110402009c768812d000217c422381fb1aaa1a1c5c38c57006e1aac4e989990e6a1cdc6248c631a421cb415d823700260fd424983e0802f005c0a58011002a2ba401a8b1b0402009c768812d07661bcc01183790f0234d411883bb1d122fe40b18bbc802f004401a801515d208040138ed1025a0ecc37986ff202e0d541a7877506f20c3c2bb822907761c3c38880570aca428400b40319b621aaa008ced10db200442f2802703f200542bd84370471004601381f9002a1bfc297891f1d7a342475b89d1006a0334096801100620d1c0a484e100a6015c11286970076008448088f7007a2482018c0271d6e03340fc86871a12247c36c8515006100460138eb7019a07e43438d09123e0044018c1e50c0100460138015006a3adc066812d03f227446848ebd123e1bfc29785fb1ff616cc0a4805300ae089434b803100760084216863d0022268c4b9803d8246000c5d48287175d00ee01a8b871636313c6248c4318da2ef477488af031e16f43a0816b0fe631a46ab85c718d500c64e886ae804f0054011899d1fc6267c335840b004e00c4124821902920812018c02700463f8c2f4899f002a00c442c89d10d6500c601880270dfe0bb40208023133e10b47f186cf002a1b64599803b019a033c44c869d0d06092a01dc0231fc6267420589870046267c7f186cf0db22ccc36886c9029200e61db83588063008c4ce840b1fc60bb402086ff1146261c36486cf029200c421985c90ab500c6011899f0749009e37f82ed00821d6a00ac023002a26742058599194d008e37f8f88802f07dc5de4015809a329c37f85991f110046513863d1241003e06382d312bd00361ca8142801339946508fe2800330b40068d1b001e30a40048bf5000200440f781d117aa07546188537039e2fbc04281d3184a06e46618aed097a018c0068aff064603ac0a88ba704ea349c6fd8493023630843d582bd186a34e434d87c5002900460078c29097a018c006800917ea2abc0c781a7034206b40d58ba717de04140088aff064605440b5803917aa30bc0138017184e0f3c0118031084a14bc10d816f0a56163a018c7c30ece05ea011c1ad0046074401c83bb006214bc57482c0806306140a6402383a2008a013c00917ea07440e38c310047355c2a081150f19005e57f80eb010a2abc00b83b51bde309461082bd15d21c0a00bc05500020aa42558c05122e0a9c1508c2110de343c60f40119a360032007c00d1a3600340048bf500222e9c0d38001195600340048bf500222e9c13a8d270cea) (ReplayFast.packedGroup 6 0x306462581f3171100de1ca87d11d9a107c015800d000a1bcc1ca84f70db63b0c0238c6f0a5600dc3878df7007d00de0028ec300560034379839509ee1b6c637852b0e5e1c3c088801f007d00ae0158ecd0cde3e22015c00d000a1bcc1ca84f70db600ac01b801d003e01445288acf0bc617bc022862303ea0d62022c39500561bcc022403780560e5408880371d9a107c1ca8112808b13dc36d8f550ab100de1ca8b07000a1bcc27b85210ab222c41ea8fc909ee1b6c76188930b3e03e2015c395160e003400286f309ee1b6c0a4802b00b235cc20c80331d7602940588048805700dc379839509ee1b6c02287d10056027a022c037029605241ca8b07008a379c09a8051056a35fc0bf4045800a3b0c00686f309ee1b6c19e833b1e6a19842d78897008a3aec2a285db1f460b4406586a30c5100de27b8f270a8204bc2db814b0292003400286f309ee1b6c52d86350f6616944528fa31e263aec528400d801a19cc1ca8b07006e052429f8608806f0e540028ec31352105c01b851d028500de7a0800d800a3b0c2fe800d072a016c01b884e80b717f433986db0b6e04a46f1868e806f00344d480051d860e5465884170a3e050a006c011072a001476185e909ee00dc2f386db006a1bcc16d8149001a16d402d848904bd016e339801908f62c1c32585fd0121012607c8134807f17bc356802b803a1d82002c02b000a1b44827402b807e0014188830f061a0c14024802b0b062cac2cb806b0269012601f800506220c3c186830509ee16140358f291ca500ae01f800506220c14379803509ee1b6c02d8c6f06e6099c024803f00b613dc0028c6f060a0c4436d86f306e60e542db8a530056030c187830d066e1a24323848f06d5012601f805b060a00ac1ca8ded061e0c4427b800518de04bc01986db0de60dcc1868035087618cc1338689091e133c3498c86807f0014188830f061a0c14024803e80b70c340028305041501262da8675096a028c7bb8033026a0f74706403f800a0c44187830d0da216d433a84b5014600cc24683e6800b00ac188830f00b600fc04580330a7e0ff41ea83f900923b34187830d060a00d432f868904ce00142478647066e0daa061c59b000b00d428b8035020e001201fc6f3018613dc02d830f062200fc01983d50ab20cdc1a3830507f2043c01a81170cbe01f443784511215045e37980c309ee016c1878311007e00cc1ea8559066e0d1c18283f9021e00d432f90a708a20924485403f821e0c14186830f0622030c01f805b00560e543c28ded026a045c6ac410f86223b4429f403f872a13dc2da8675007e194484f8ace81871b6c1ca851d00b6160c2c2802b0a4206dc187831112c20c3427b81db01861c5418783051d9d030e56782f30cea088c061405b80560c44187830d0da20e5427b8f6b0146016402d840900aa0e6c03582f30e1e16140db85270446076c061c48f07021eba015c0c300561b447b5866f05f2046a061c30d061e00ac06180a3872a13dc33a80a30126015c56741079642426c1d08810818700ac186830f00d616147c4406b872a13dc526870f0b6e0e6c7298ccf013d00160028693061500ae1ca87d1061e0c341828119005637e45768755045e0fba015ced100d60c3c1888033061a0c141ca84f70e1e00ac49b81db026a330c08783df018634447b7402b8cde01ac08c8ecd1da20e543e8830f006a021c01582a504ce191c083402b9da20c3c0f6839500d60c4401983c3075e00aa035c3051d9a046418783111da200cc1ca87d1006a0cd41e08ca90cbe099c08d866f10b201aa08dc30f061a0c14379839509ee1b6c6fc862115da167208cc6731da20c441878ffd0065045e387822f160d044e36d87150a3e1172088c049107e01ea087c14b068a0cdc19c410d87f22caa083c48f18cd041613382f9214e123c59d8bc718ce0f040b18bfe81f303e40a486f3020a006c01685030ea60c44083810d0272101c117410d8dba0c9c16d4107a05203e40a481050a061d4c09c86db080e2b0a082c0f90b0604e481480f90b0604e436e85870de6140c0a48557062200bc00d83270eda0ecc72b80111d6e02dc0f08dbf020a1acc7c441059afe19da07cc02f020a106c64884290db60524379902d025616d418981070a060c4431183590772052437983110db640b428185b50626188c1ac861d003601f408383b70d6603e4677864681f321fc1b180f8820f140c18886230765041600d850302920c4401786f30db204143b683b3006e08ea082c6d902920c44379810502721fec20684170a3504162818311020a260c302410586ce35aa048c0910116220c4f888668207102c1fd89390db210dc2f280c108c904065428714809f14b402789e281ff04e468d8d05073d03e6571817117a103de17c8e6481eb084c1f8831d0f421e8c40484e281e7031c06482fd1f5503be59882e681db12443a640eb861a02a417a40e79a9201b2072d09d0705037e02d8dbe81bb00a400c8228819f1c9403640cd8e4201b2065c02713d9030e0e98168818317b4512405f8dc2017a05cc4070ac102a61de87cc8143089c30d409d82ea0582041c30506a20d4c0fc808311f1026e12a8dbe81330f1c00b4097919e2f8c4c8408987f63be2043c4f70f2502161d4811b05e9020e183838d0dba0d841a4834d19be0ba2036c03b17c6))) (q (q (ReplayFast.packedGroup 6 0x157c03c86710bca028c01a804710621e740678d45041a181c1f48067062e018c137833f01121fa4045872312ba2562045c20f05bd01e604480a3008e20c43f4879d006a01041068d4500f226b44d78cdd07d201041068d450e6218b203cc0a3006a011c418879d008208346a280630112019c3f48fd50e4626dc4dc89fd1229018e04480670146011c41887e90f3a008401a8063008208346a2828100f20c6435f8985108214341f588c280f326b442088c480c7022403386f50abe1bd4031820d133e01e40448a2880f319c42f28063041a181c20883e907fe028c02388310fd2008401a88410bca1b642868cdd09e621144c64063814a022c10e85e500f202240518035008e20c43ce8d45062e1b64378831906420c04031849e811702240518035008e20c43ce8d45062e267c04540a58112028c18b8035008e20c43ce8d4500ce0cfc045c3210e461d72044c06701460c5c2f2806f0112022c19f804710621e74106803506423514391811f118d022e0518035008e20c43ce85e500de083476486d90de2087422b88cd0da902262db808b1faa1794037821d014600d402388310f3a08346a2886308ae179436c86f1006a1f6404486d48117019c0518317067e17940378035008e20c43ce820d1a8a1c8c4e240898da60c04775852a80cf028c2f2804710621e7401a8067011608346a280ce80cf1bc40328067010b0c341d4838b0109019e0518035008e20c43ce85e5011608346a287e92036413c1f480bf00ce331c4308cdd10bd019e33985e50112022c10e80790db2019c4c640a3919e021e058836500c9021650d823280f308947b68040808f1bd47c480470e3a097403c86f50e4a259c01485d70b02112c4d4841e80f31bd43928021006a1c7412e89670052175c36c8891008e01e406786fb0dc2290c2f28731133e3f847d08271188e040c04340478e4a008401a871d008d01e639287230e3a292c38e8079017e1bd401a85810af2107c0028dd71aa6015413340798e4a008401a871d0dea1bec37186e1145e290c0428365012e01e400280170f6a1ada03cc7250dea259c6a9802900aa267c2eb403f807e168a032c0a30bca01e482780a50c021c443878f5f1da220f436c86f1002202cc12184cb00ca10d421880b706860d241d8898301b603044838d5102a607b474a850481833e6c1958e22816f1c440f283c5159603f46be40658bca0192059c5e500f23d7c30086f11e7a189c21a8bdd0d32095c0f240a58bca01e4378904f06d101e6378870107f63b4420589390de21b642f280a50182028c4108103130617fc3488079080e163a052c6f1014620841fd8ed1081624e44c181030bca1b64238807901d219ea051ced10bca1b643788fe3139e094c1fd898d014611c42398079126609041ce80e281473b444e783fb0db2179412989390de2030424f4079822a3e6c03c409b8de60c1436e87b10135027e817832e812701b43928624809f0fc4109803501ea1af435f85f91f02144a025ca4502710066010812080030e5459680a50126111c68d8be304ba0e5414180a305ee027c10b8ca7003a0064025833101661c3c33a81b704ce013c0908000809f001c0274001977a2e5c5cf8bb500062ee4318824d0be6380c070849b0c16000416b874b176e1f9c80880f1177d02ce68d83950566028c17b8ca7003a07d41e240a3872a028a052cd1b072a429c1b680a387960ad204fc2f71b22085c7a0409384ba098a048cd071c4603b2045c31f0081021e2bd853f0b2900f61cb80d5075a060401e81b103660e44755838480e73b240398407010e087c113800704d5021e4a280d080e701cc7c4406b81aa0ec475b834e80c318dc7cb405b930222fc04a894a807f00fc38e803f0e4a223a02ac99713a600dc7164045841e36a201fcbe311421c84444403b871a40a411f8365132e0ea41e886f3010500a602286f5113e00a437a81311f1100a638e80450dea00a46a9889e805300a421c803f004200d437a8725033a00ec517821500c100fe01a8029050617c437a902906ca08fc45389970e3a10e4392803b148e163c51f4029850617c437a8055205208fc1168029007e3e2202ac0450dea227c6a9839700421bd4467872500760a347d040458e4a1c740108035050617c437a892f11223e245238ed5101220d4022803f008f02fc1348a2e808b1c9438e892f0042291c76a880d0f4a178437a8f89006a0a0c2f8809704563eec136822300da04943318f4a807f40a41b2904901a500de1d58aed1e8900ae0738096800b00ac36d8005001a00dc01f86f309ee32d42c187630ea6052476489c0807f160c44b403780561a5405884f70db6003437989cb005700ac2c18dd7001a0014379839509ee1b6c01b8ec3008a35640868ef70e1e00fa022c037001a00147618707205200ac2c18dd70de613dc36d83750b6e021c75d8997094240d42aa8f130b920aaa01bc02b0b0613dc3a981492052001436d8e7f0c7e00dc76480870b9500de1ca8d5916561c3c2048b07006500ae015884f006e00ac0068ecd000a00d427b86db1fce01141578267016e17d4323848f08aa0cf46334045806e182c0068ecd072a001401586f3006a13dc36d86a7008a16d433a8093160e011c1d98894808f0e5433a8b070de621b40598894808b099c20c80550cb2191c24781051872) (ReplayFast.packedGroup 6 0x5401085e500c601bc00680871c460374012853f0e6100860148015004216dc37a80ba8043005401480210076265c4a1818b046a3b2434a81fb1a3a00cc3398ffc80431bd44328021002a011c418879d00521a34013802b0441009e00a8ec90052388c683869500ce2d0c0594021802a00a4058902906ca002c4d4877d00d6009a00ac6f5002a3e2200dc02d003600bc2bf40158052008434686f5002a02c41b280110ad10056014825d00421a347ea8041002a010a020c25d008e20c43ce868d0082083402a872500f102ce01184f915c23ffa014c6f50052175a03cc079012d02ae7c88e588053009412e8028807340a411f803880531c74055802912e102ae0238831100a00842f88ed3041a40a43f840a7825e31ba021c043010901c6038808480c319b403040a5800e164a051c2150641000600080de8133000406c4091800221b2045c0011b7d0226000863e810700046f14069800232d2030c0010e29017600086d4809b269c18189c6804f04fc3b74023855e150c7c48dd70046284c072822a8047009c2b68403109e375c01180bd1a163c4c3b74023880619b4427856d1bae008c3b785311a15012e1828365024d010e37a819d01321ae201fc2fd1f3d00f62008413127100e61b2803b07521bc4041401984e22de200ac66b05da20f420280a705a9003e03980b080034214283800f00021b6436b86dd214e29e4323802105f208ac2948a70801f0054000800f19661c2c38480390032187a01cc0010db21b6c20a8038801f000404280150dae1b6c0078ab908b22722007c6db0002021400a86d708de116c00740398002021400a86d70db6157c2c88ab508ce2af200ccaf70959003e2c88ab680033b4400083c10dae1b741ae80150db6070c2b14001801e00040108a9d014a0054385870d0e120534468801b06b6334c0b18a78801f000438586c5001e008454e805d0149003e06b80d50d821b1c00740018d821b1c00c80d501ae0004007c3c10776174c1a9400180321b5c36e835d0e161b6438686db00020be4115804d0a52003c5388d8f01fe0e7c0908a80801f2a6436e870b0e1a1b6c0b180911502075c0a3804a8003006401c86d700c21b741ae870d001e00f400083c503ba010a01ec6d90dae1b6c32486dd11fe048c31880150e161b1c38683b700d241fc04480ff027202ac01e803f1a921e8c3f7808b152229bc132815f0145022e36b8123007e35243d187ef0db2022c536826502e2028e49a89230be61442045c6d70db6056c0ab858f14ed022636c86d70db6192436e88ff0246005453f8a7d02b6163c54540698e161b1402ec1d703be169a01cc6d70dba1c2c38686db0e122a740518a9703ae051c522813902420d6a00cc6d700c21b6436e80190a520be417880db007218c402e403980c2005436b86db086a1ba200cc6d70dba0d7438586d90e1a1b6c384808905f200641e08ab3154223fc3248b310071006636b80150db6070c36b8061002a1c2c36c870d0db61c2436e80690aea2cc46988e891fea053400c8121011501a600a86d70db601a2044c6d70dba005436c86db0456070c034c58f1551018636b86dd06ba005436c80c5019203ec07e82f700d201840268529153229c4048816311a22a02030c6dd0db21fc40108aac807f1b6436b86dd137e25ec1098904801f1b6436186c10dae2b2c47182ff00c2003c3184015807e0052034c6d90dba427c4b7822a802b01a436080b30296005436186d70db6266c315843d0a8a15bc7688abd12120222059c069002a1b043638355076e41fa055c6d9015629b45378a711c3622aa055c6d901222a4454c81511c3629fa048c6d90db61b740b1815714fa03bc549404380862a52034c06907820cf40488a9d014b2a5c051c70b0e1a1c240ab814f14f2351c1ad409180d20cf41e086d90dae1b74010908505f208ac2948a991526055c0a78a711a8e2a02034c0150e161b64361870d0dae1b6c38486dd1566008402682f905ee23fc3238649086e2684091810102723e1c31d8069015603fc20e404d8db21b5c36e822b0099022e535815714fd022636c86c30dae266c32340399d12048c08040198dae1b6c36e8a97003229f200ac0150db21b5c3188039002a0172030c6d90dae1b742b9405d8dae1a4c2678abe808729cc0ab8a9a807f1b5c36e835c807300540108693157e297c36c86d70dba00e4341867914ae26940238831100a01841d340398dae299200aced1007e005438587091432207c86884d31c21005606b80d5007e1c2c38686d70db61c2436e803919a6263c68d835d0202005400c8ab28073052c04486c10d8e00e201fc6d70dba0d7436c82f90456022434f870b0d821b1c36d808b085a14a45388a9f154201741e083b715320d64551816302e205241638a811552010c51c85410a8a2a946718aab154e0fb401f86111575022e17c86dd0db208ac0108aad05f21b6436e87f081130c6c48f82cf0db61b741228035003a00b409d808914e60cf41e08a6d115629ba044c08b00420222045c03505f21b6436b86dd0a522a84540816302a20f0419e8a90811300d4559833d0782118a042cbe3083d01de03b809680f33514036402b823a00aa033c5af09f2341c71180910b1a18ba015c7250055014e200805280c7019c3788063010a0da2033c0f70049018e03386f50112)) (q (ReplayFast.packedGroup 6 0x974000800d001200142eb400d88fa097400580090026175c7d08d53003215ac0ce8035001e035c18182710f4230dc010881909322782000c0090bae0384005800904ba08ac00980030002164c26c8c1a8013001c001825d2026000406a400790ca001c0058f890012003471180571faa04d2006c0071f12000c0008b23001a164c3c5400d9f12001c0018b231faa00043358053088600240649075019e016400590ad0ad60674107801716e10026004800b000e3e24001866b001a101c2b5841309723f8c2f4803f094601ec35a824901520042004cf89000e000c005866b001a101c37b8009010200467c480070cd63f5435a8003036a19ac7fe85af09f2006c1cc80831c1e054a006c84f0005001e7c4800304ba3e84005822b00260004064805f0bae003400f80070c6601f457c807100d600c43418500800f000c00684fb07f2000c2d78006801b0974005822b002603242eb800d002218dc23580c0802300d406485df0bee20343d2800300460974005800101e6004457c85af09f2006c0bb8fe517a618540a8832100522e940cf80248023000c10b8d63109d00367d080c9000600043198443182e00c406280710d062be460e8f2100fd002e00180b1004601cc814800b06ca00e481b88651582298a002c00309f216bc7d080230002005c0528005113e397c292811d07d20fe4749801b00ea202a001c0dd1e96009c0918011033a01040018f4b0ad6003423e804f1faa175a006c0410056000e008813900820054001866d0b62020c70a4003801a00b4020825d002e0074001838b111a3f6200ec04104ba42b47a5847d002e000c777888d015e02b44c5801d018e09e45d0884700b500b6020825d05b2003400b8002801b0044006819c802f42b444f809508f90056020801104ba00b400b8427005e2ec401a8014805f010412e8017005a015200ad0ad1f423f8400a8ba8805b010412e801700223f5411540278022067200bc011033a15ac020825d002e083c85640178082005c013802b872e16e40304027806a00447a58bab1601005e2b580350022010400b87b5173d0036008800c802f00d412e811d215a3d2c23e804f0bae3f5483a8b03113d0046814804106ca004200ac0bd04e20332008c01103860044005811d04ba00ac00b806300de021c00a84f50bae4124013850e80573e94008800b023a0974390805d00d600cc00a8e6d0bae4124013c7ed10122cd402580c8802b02c4008800b1dae00d41c9866b043e028403281090946163c5968569002a0272008c01101620974814800b047e0c1482486f319e20d540ff80690136266c2a680f3149d004600880b08043011406b4007800e149200dc5ab1412169a006c00d004e00ba00cc25d2159003e066803a800b15ac10890ac80033b34000800f000a13dc00c8021080e10347f3802b0036023404780b5016602ec03390951286032406880710085006e000866b08021bcc27b803d1686260c0168149003602e428e84a301220d62015c40d0802101c00780bf0056034c2f280890132295411480b7008e030c033820f181500ae05f80c9010a2cec038891c804300ac00c8001001e13dc01b870f0ce214ac09a8149021600842d5403789ee00143798001001e00643048069045100ae17580008033000427b8413014e000400c869700ae146200cc019003a001401b401980920004209804d00ae41ac0028001001e032c028801d04fe3e8405f802b215a024c04a8018809b000420984f70b5e14aa024c001009213dc2d786668093104c4ce40439f422cf458686830179008627b85a901550006379800509ee00840008133011640a201bc99701d600dc13d40218b5e3b342eb80430042001408e8035215a01242cb83e91f421fac0ce40498bae00d4024819c8087010c00285d70042047401a819d215a012605187a1101215ac06f8ed51f41010e0108049166d008601a84f7177614ac2eb83e900f2025c02680210bba067410a85f9101a1e9405180770e42010a026c06d033a175c01a804c812f01e45dd84f70a560fa42eb80351aa601b40ce804d8e420854026809e80db175c01a809700da0854181809f986e3e8203ccbbb000a42b2000c6f3000a13dc18280b10b062cac000809e80b70fc42eb402b92a201e448d87db01b200aa014c18f101620343b987a503360c8402d40278052049401340438052047c013404180861c8402040cf819e021a070c0df0ad50216042826280431bcc01040858c86021206fc64f0109016621180848097012c005404980b2012206ec69f1f110296052858e81b700d410140d9806a132201cc38b0071035e01a8fba80e717ac03940d581620cfa069c5e50de20082068c4df01090036390800d1439029600680a4809b0034026400f801a003a067c00d0e7501de0068076819700343d7405b801a016a039c00d00e5001e00680068063003401840c9801a10b2062c00d0af9030e00681408183003419640bf801a123a05ec00d1f6902ee0068876816f003442d40b3801a222a043c00d145901e60068a0e80df0034496406b801a2502033c00d10a5018e006896480bb00344bb4047801a2152021c00d149101060068a68807700344e34033801a28ca017c00d145500ae00689b2805300344d34027801a239a012c00d117d0086186805c802b096458c400d8052) (ReplayFast.packedGroup 1 0x17c63e24003800b0006000427380230cc63e842eb856b01be067406d800e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27341 : (runProg 6 (evenMask 217) (s27341,get4 s27341 0) p27341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h91 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R Z5734 u112 112) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R Z7484 u116 116),Z1746,Z1746⟩,(R Z2607 u116 116)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4662 u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),Z6114,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7825 u104 104) u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z2834⟩,⟨⟨Z387,(R Z5086 u84 84),Z387,Z387⟩,⟨Z1235,Z6811,Z1235,Z1235⟩,(R u121 Z2123 121),(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z628,Z5371,Z628,Z628⟩,⟨(R Z1495 u125 125),Z6994,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u12 Z2262 12),Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5777,Z907,Z907⟩,⟨Z1765,Z7578,Z1765,Z1765⟩,Z2658⟩,⟨⟨Z289,(R Z4731 u127 127),Z289,Z289⟩,⟨Z1112,Z6362,Z1112,Z1112⟩,Z1955,Z2884⟩,⟨⟨(R u12 Z453 12),(R Z5155 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6851 u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2177,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z680,(R (R Z5414 u117 117) u127 127),Z680,Z680⟩,⟨(R (R Z1574 u27 27) u32 32),Z7087,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u109 Z2336 109),Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3887,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z958 91),(R Z5845 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,Z7648,Z1814,Z1814⟩,Z2675⟩,⟨⟨(R u71 Z318 71),(R Z4951 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z6713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1987 7),(R u121 Z2949 121)⟩,⟨⟨Z493,(R (R Z5192 u84 84) u127 127),Z493,Z493⟩,⟨(R u91 Z1377 91),(R Z6883 u116 116),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2222,Z3372⟩,⟨⟨(R u7 Z714 7),(R Z5580 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1649 96),(R Z7153 u104 104),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2423 u45 45),Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z5868 u127 127),Z984,Z984⟩,⟨Z1831,(R Z7754 u104 104),Z1831,Z1831⟩,Z2735⟩,⟨⟨(R u7 Z336 7),(R Z5046 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z6760,Z1182,Z1182⟩,Z2042,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z556 12),(R Z5293 u112 112),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1410 12),(R Z6899 u116 116),(R u12 Z1410 12),(R u12 Z1410 12)⟩,Z2244,Z3428⟩,⟨⟨(R u71 Z751 71),Z5695,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z7273 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2512 57),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5742 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,Z7500,Z1753,Z1753⟩,(R Z2612 u116 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4667 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z6142,Z1082,Z1082⟩,⟨(R Z1897 u45 45),(R Z7849 u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2848⟩,⟨⟨(R u65 Z415 65),(R Z5128 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z6817,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2136,(R u126 Z3204 126)⟩,⟨⟨(R u109 Z641 109),Z5380,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1499 u125 125),(R (R Z7029 u104 104) u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2282,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z911 u84 84),(R Z5787 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1789,Z7590,Z1789,Z1789⟩,(R Z2662 u116 116)⟩,⟨⟨Z295,(R Z4909 u84 84),Z295,Z295⟩,⟨Z1121,Z6386,Z1121,Z1121⟩,Z1968,Z2897⟩,⟨⟨Z473,(R (R Z5173 u84 84) u112 112),Z473,Z473⟩,⟨Z1336,(R Z6861 u116 116),Z1336,Z1336⟩,Z2186,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨Z691,Z5522,Z691,Z691⟩,⟨(R u96 (R u91 Z1580 91) 96),Z7108,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R (R u109 Z2345 109) u125 125),Z3593⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4161 u84 84) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R Z5850 u112 112),Z972,Z972⟩,⟨Z1819,(R Z7695 u116 116),Z1819,Z1819⟩,Z2679⟩,⟨⟨(R u71 Z322 71),Z4997,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z6733,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1995 7),(R u121 Z2955 121)⟩,⟨⟨(R u91 Z535 91),Z5202,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1384 91),Z6887,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2226,Z3378⟩,⟨⟨(R u7 Z722 7),Z5657,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z7168 u116 116),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u109 Z2438 109),Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4478,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,(R Z5872 u127 127),Z988,Z988⟩,⟨Z1835,(R Z7764 u116 116),Z1835,Z1835⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z340 7),(R Z5057 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z6783,Z1205,Z1205⟩,Z2052,(R u121 Z3046 121)⟩,⟨⟨(R u12 Z560 12),Z5301,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6932,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2250,Z3445⟩,⟨⟨(R Z782 u32 32),Z5699,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1712,(R Z7288 u116 116),Z1712,Z1712⟩,(R u121 Z2542 121),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R Z5752 u127 127),Z877,Z877⟩,⟨Z1757,Z7518,Z1757,Z1757⟩,Z2623⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4672 u112 112) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6174,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z1920 u117 117),Z2858⟩,⟨⟨(R u65 Z424 65),(R Z5135 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6832,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2160 u58 58),(R u126 Z3208 126)⟩,⟨⟨Z653,(R Z5401 u112 112),Z653,Z653⟩,⟨(R u126 Z1536 126),(R Z7051 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2292 u76 76),Z3534⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z5806 u127 127),Z915,Z915⟩,⟨Z1794,Z7594,Z1794,Z1794⟩,Z2667⟩,⟨⟨(R u7 Z304 7),Z4927,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,Z6554,Z1126,Z1126⟩,(R Z1973 u104 104),(R (R Z2928 u104 104) u128 128)⟩,⟨⟨Z485,(R Z5178 u84 84),Z485,Z485⟩,⟨Z1340,Z6866,Z1340,Z1340⟩,Z2194,Z3326⟩,⟨⟨Z701,Z5539,Z701,Z701⟩,⟨(R u96 (R u91 Z1585 91) 96),Z7120,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,(R u126 (R u109 Z2382 109) 126),Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4179 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z5855,Z976,Z976⟩,⟨Z1823,Z7741,Z1823,Z1823⟩,Z2683⟩,⟨⟨(R u71 Z327 71),Z5018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z6744,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u71 Z2018 71),(R u121 Z2962 121)⟩,⟨⟨(R u12 Z548 12),(R Z5261 u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1389 91),Z6891,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2234,Z3385⟩,⟨⟨(R u71 Z736 71),Z5670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z7200 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2461,Z3670⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4508,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1032,Z5974,Z1032,Z1032⟩,⟨Z1846,(R Z7792 u116 116),Z1846,Z1846⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z344 7),(R Z5067 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1210 96),(R Z6791 u116 116),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2056,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u12 Z564 12),(R (R Z5309 u117 117) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6952,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2254,Z3454⟩,⟨⟨Z811,(R (R Z5704 u117 117) u127 127),Z811,Z811⟩,⟨Z1729,Z7370,Z1729,Z1729⟩,Z2560,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z889,(R Z5768 u112 112),Z889,Z889⟩,⟨Z1761,(R (R Z7559 u104 104) u116 116),Z1761,Z1761⟩,Z2652⟩,⟨⟨Z269,(R Z4716 u117 117),Z269,Z269⟩,⟨Z1106,Z6294,Z1106,Z1106⟩,Z1931,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z5142 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6844,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2167,(R u64 Z3221 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5406,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z7077 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u109 Z2325 109),Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5841 u112 112),Z940,Z940⟩,⟨Z1803,(R (R Z7625 u104 104) u116 116),Z1803,Z1803⟩,Z2671⟩,⟨⟨(R u7 Z314 7),Z4946,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z6646 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1977,(R u57 Z2941 57)⟩,⟨⟨(R Z489 u76 76),(R Z5185 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1372 91),(R Z6874 u104 104),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2217,Z3353⟩,⟨⟨Z705,Z5556,Z705,Z705⟩,⟨(R u96 Z1638 96),(R Z7132 u104 104),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u126 Z2394 126),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R Z5862 u127 127),Z980,Z980⟩,⟨Z1827,(R Z7749 u104 104),Z1827,Z1827⟩,Z2689⟩,⟨⟨(R u71 Z332 71),(R (R Z5038 u112 112) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z6751,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2023 71),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u12 Z552 12),Z5274,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u91 Z1393 91),Z6895,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2239,Z3422⟩,⟨⟨(R u71 Z745 71),(R Z5690 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z7250,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2472,Z3677⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4570,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1070,(R Z6022 u116 116),Z1070,Z1070⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7808 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2826⟩,⟨⟨(R u71 Z365 71),(R (R Z5072 u84 84) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1223 96),(R Z6804 u116 116),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u121 (R u109 Z2115 109) 121),Z3091⟩,⟨⟨Z620,Z5337,Z620,Z620⟩,⟨Z1484,(R Z6977 u104 104),Z1484,Z1484⟩,(R u12 Z2258 12),Z3472⟩,⟨⟨(R u65 Z840 65),(R Z5710 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z7451 u116 116),Z1740,Z1740⟩,(R (R Z2585 u54 54) u58 58),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5736 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,Z7490,Z1749,Z1749⟩,(R Z2608 u116 116)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4664 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z6118,Z1076,Z1076⟩,⟨Z1871,(R Z7828 u116 116),Z1871,Z1871⟩,Z2836⟩,⟨⟨(R u1 Z389 1),(R (R Z5087 u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z6813 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2125 121),(R Z3120 u128 128)⟩,⟨⟨(R u109 Z629 109),(R Z5372 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1496 u125 125),Z6995,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2270,Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5778 u127 127),Z908,Z908⟩,⟨Z1773,(R Z7586 u116 116),Z1773,Z1773⟩,Z2659⟩,⟨⟨Z292,(R Z4732 u127 127),Z292,Z292⟩,⟨Z1114,Z6366,Z1114,Z1114⟩,Z1956,Z2885⟩,⟨⟨(R u12 Z456 12),(R Z5163 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1316,Z6856,Z1316,Z1316⟩,Z2180,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z682,Z5415,Z682,Z682⟩,⟨(R Z1577 u32 32),Z7091,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u109 Z2339 109),Z3569⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z961 91),(R (R Z5846 u112 112) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,(R Z7650 u116 116),Z1815,Z1815⟩,Z2676⟩,⟨⟨(R u71 Z319 71),Z4967,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6724,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1990 7),(R u121 Z2951 121)⟩,⟨⟨(R u12 Z500 12),Z5197,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1378 91),Z6884,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2223,Z3373⟩,⟨⟨(R u7 Z716 7),Z5584,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z7156 u116 116),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R Z2425 u45 45),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,(R Z5869 u117 117),Z985,Z985⟩,⟨Z1832,(R Z7757 u116 116),Z1832,Z1832⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z337 7),(R (R Z5053 u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1183,(R Z6762 u116 116),Z1183,Z1183⟩,Z2044,(R u57 Z3021 57)⟩,⟨⟨(R u12 Z557 12),(R (R Z5294 u112 112) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1414 12),Z6900,(R u12 Z1414 12),(R u12 Z1414 12)⟩,Z2245,Z3430⟩,⟨⟨Z758,Z5696,Z758,Z758⟩,⟨(R u65 Z1703 65),Z7274,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2518 57),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z5748 u117 117),Z859,Z859⟩,⟨Z1754,(R Z7507 u104 104),Z1754,Z1754⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4668 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z6154,Z1088,Z1088⟩,⟨(R u109 Z1899 109),(R Z7851 u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2849⟩,⟨⟨(R u65 Z418 65),(R (R Z5131 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z6819,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2151,(R u126 Z3205 126)⟩,⟨⟨(R u109 Z644 109),(R Z5381 u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z7038,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R Z2289 u112 112),Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z912 u84 84),(R Z5788 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1790,Z7591,Z1790,Z1790⟩,(R Z2663 u116 116)⟩,⟨⟨Z296,(R Z4915 u84 84),Z296,Z296⟩,⟨Z1123,Z6390,Z1123,Z1123⟩,Z1969,Z2908⟩,⟨⟨Z476,(R (R Z5175 u84 84) u112 112),Z476,Z476⟩,⟨Z1337,Z6863,Z1337,Z1337⟩,Z2187,Z3318⟩,⟨⟨Z692,Z5523,Z692,Z692⟩,⟨(R u96 Z1581 96),Z7110,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R u109 Z2346 109) u125 125),Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4164 u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R (R Z5851 u112 112) u127 127),Z973,Z973⟩,⟨Z1820,(R (R Z7725 u104 104) u116 116),Z1820,Z1820⟩,Z2680⟩,⟨⟨(R u71 Z324 71),(R Z5005 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z6738,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1996 7),(R u121 Z2956 121)⟩,⟨⟨(R u91 Z538 91),Z5206,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1386 91),Z6888,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2228,Z3380⟩,⟨⟨(R u7 Z723 7),Z5660,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7188,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u109 Z2440 109),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4485 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z5958,Z989,Z989⟩,⟨Z1836,(R Z7766 u116 116),Z1836,Z1836⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z341 7),(R Z5059 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u32 32),Z6786,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2053,(R u121 Z3047 121)⟩,⟨⟨(R u12 Z561 12),(R Z5302 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1433 96),(R Z6941 u104 104),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u12 Z2251 12),Z3446⟩,⟨⟨(R u96 Z787 96),Z5700,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1723,(R Z7302 u104 104),Z1723,Z1723⟩,(R u121 Z2547 121),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3795,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R Z5754 u112 112),Z879,Z879⟩,⟨Z1758,(R Z7520 u116 116),Z1758,Z1758⟩,Z2632⟩,⟨⟨Z247,Z4698,Z247,Z247⟩,⟨Z1103,Z6178,Z1103,Z1103⟩,Z1924,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z5136 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z6837 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2161 u46 46) u58 58),(R u126 Z3209 126)⟩,⟨⟨Z654,(R (R Z5402 u112 112) u127 127),Z654,Z654⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z7063 u104 104),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R (R Z2293 u76 76) u112 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z916 u84 84),(R Z5816 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1796,(R Z7595 u116 116),Z1796,Z1796⟩,Z2668⟩,⟨⟨(R u7 Z306 7),Z4931,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z6562 u116 116),Z1127,Z1127⟩,(R Z1974 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨Z486,(R Z5180 u84 84),Z486,Z486⟩,⟨(R u91 Z1368 91),(R Z6867 u116 116),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2196,Z3328⟩,⟨⟨Z702,Z5540,Z702,Z702⟩,⟨(R u96 Z1633 96),Z7124,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u126 (R u109 Z2384 109) 126),Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4184 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R (R Z5859 u117 117) u127 127),Z977,Z977⟩,⟨Z1824,Z7742,Z1824,Z1824⟩,Z2684⟩,⟨⟨(R u71 Z329 71),Z5019,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z6746 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2019 71),(R u121 Z2963 121)⟩,⟨⟨(R u12 Z549 12),Z5266,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u91 Z1390 91),Z6892,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2235,Z3386⟩,⟨⟨(R u71 Z739 71),(R Z5671 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z7213 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u64 Z2462 64),Z3671⟩⟩,⟨⟨⟨Z164,(R Z4510 u127 127),Z164,Z164⟩,⟨Z1044,Z5990,Z1044,Z1044⟩,⟨Z1848,(R Z7798 u104 104),Z1848,Z1848⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z361 71),(R Z5068 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z6793,Z1212,Z1212⟩,Z2083,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u12 Z565 12),Z5310,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6955,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u12 Z2255 12),Z3456⟩,⟨⟨(R u1 Z814 1),Z5705,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,(R Z7409 u116 116),Z1734,Z1734⟩,Z2576,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,(R (R Z5770 u112 112) u117 117),Z895,Z895⟩,⟨Z1762,(R Z7562 u116 116),Z1762,Z1762⟩,Z2655⟩,⟨⟨Z270,Z4722,Z270,Z270⟩,⟨Z1107,Z6310,Z1107,Z1107⟩,Z1937,(R Z2876 u127 127)⟩,⟨⟨Z436,(R Z5146 u84 84),Z436,Z436⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6846 u116 116),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2171,Z3231⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5407 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z7078,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u109 Z2330 109),Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u27 27),(R (R Z5842 u112 112) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,(R Z7628 u116 116),Z1805,Z1805⟩,Z2672⟩,⟨⟨(R u7 Z315 7),Z4947,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z6682 u104 104) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u7 Z1981 7),(R u57 Z2945 57)⟩,⟨⟨(R Z490 u76 76),(R (R Z5186 u84 84) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1373 91),(R (R Z6876 u104 104) u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2219,Z3355⟩,⟨⟨(R u7 Z707 7),(R Z5570 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1640 96),Z7133,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2407,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R Z5864 u117 117),Z981,Z981⟩,⟨Z1828,Z7750,Z1828,Z1828⟩,Z2690⟩,⟨⟨(R u71 Z333 71),(R Z5039 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z6754,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2035,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u12 Z553 12),(R Z5276 u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1394,(R Z6896 u104 104),Z1394,Z1394⟩,Z2241,Z3424⟩,⟨⟨(R u71 Z746 71),(R Z5691 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z7252 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u64 Z2474 64),Z3679⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4593 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1072 u117 117),Z6030,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7810 u104 104) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2827⟩,⟨⟨(R u71 Z366 71),(R (R Z5081 u84 84) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z6805,Z1224,Z1224⟩,(R u121 Z2117 121),(R Z3095 u58 58)⟩,⟨⟨(R Z621 u45 45),Z5338,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1485,Z6978,Z1485,Z1485⟩,Z2259,Z3475⟩,⟨⟨(R u65 Z843 65),Z5715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z7461,Z1741,Z1741⟩,Z2593,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5737 u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1750,Z7491,Z1750,Z1750⟩,(R Z2610 u116 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4665 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z6130,Z1077,Z1077⟩,⟨(R Z1893 u45 45),(R (R Z7844 u104 104) u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2843⟩,⟨⟨(R u1 Z392 1),(R Z5113 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6814,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u121 (R u109 Z2126 109) 121),(R Z3121 u116 116)⟩,⟨⟨(R u109 Z632 109),(R Z5375 u112 112),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1497 u125 125),(R Z6996 u104 104),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2271,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3822,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R Z5785 u117 117) u127 127),Z909,Z909⟩,⟨Z1787,Z7588,Z1787,Z1787⟩,(R Z2660 u116 116)⟩,⟨⟨Z293,(R Z4904 u84 84),Z293,Z293⟩,⟨Z1115,Z6370,Z1115,Z1115⟩,Z1957,Z2888⟩,⟨⟨Z459,(R (R Z5164 u84 84) u127 127),Z459,Z459⟩,⟨Z1322,(R Z6858 u104 104),Z1322,Z1322⟩,Z2183,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z683,(R Z5416 u127 127),Z683,Z683⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z7093 u116 116),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,(R (R u109 Z2342 109) u125 125),Z3570⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z5848 u112 112) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,Z7651,Z1817,Z1817⟩,Z2677⟩,⟨⟨(R u71 Z320 71),Z4968,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z6729 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u7 Z1992 7),(R u121 Z2952 121)⟩,⟨⟨(R Z519 u27 27),Z5198,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1379 91),Z6885,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2224,Z3375⟩,⟨⟨(R u7 Z719 7),(R Z5585 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z7158 u104 104),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2426,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4416,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R (R Z5870 u117 117) u127 127),Z986,Z986⟩,⟨Z1833,(R Z7759 u104 104),Z1833,Z1833⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z338 7),Z5054,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1195,Z6772,Z1195,Z1195⟩,Z2047,(R u57 Z3029 57)⟩,⟨⟨(R u12 Z558 12),(R Z5296 u112 112),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6927 u104 104),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R u12 Z2246 12),Z3441⟩,⟨⟨(R u12 Z769 12),(R Z5697 u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1704 65),(R Z7276 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2535 121),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5749 u117 117) u127 127),Z864,Z864⟩,⟨Z1755,Z7508,Z1755,Z1755⟩,Z2619⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4670 u112 112) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6158,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u109 Z1902 109),Z2850⟩,⟨⟨(R u65 Z421 65),(R Z5132 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6824 u104 104),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R Z2157 u46 46) u58 58),(R u126 Z3206 126)⟩,⟨⟨Z646,(R Z5397 u112 112),Z646,Z646⟩,⟨(R u126 Z1533 126),Z7043,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2290 u76 76) u112 112),Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z5800 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,(R Z7592 u104 104),Z1791,Z1791⟩,(R Z2664 u116 116)⟩,⟨⟨Z297,(R Z4916 u84 84),Z297,Z297⟩,⟨Z1124,(R Z6394 u116 116),Z1124,Z1124⟩,(R Z1971 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨⟨Z483,(R (R Z5176 u84 84) u112 112),Z483,Z483⟩,⟨Z1338,(R Z6864 u104 104),Z1338,Z1338⟩,Z2188,Z3321⟩,⟨⟨Z693,Z5532,Z693,Z693⟩,⟨(R u96 Z1582 96),Z7114,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R u109 Z2347 109) u125 125),Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,(R (R Z5852 u112 112) u127 127),Z974,Z974⟩,⟨Z1821,(R Z7728 u116 116),Z1821,Z1821⟩,Z2681⟩,⟨⟨(R u71 Z325 71),(R Z5011 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z6741,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1997 7),(R u121 Z2957 121)⟩,⟨⟨(R Z541 u76 76),(R Z5207 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1387 91),Z6889,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2230,Z3382⟩,⟨⟨(R u7 Z725 7),Z5661,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z7192,Z1659,Z1659⟩,(R (R Z2452 u112 112) u127 127),Z3661⟩⟩,⟨⟨⟨Z141,(R Z4486 u112 112),Z141,Z141⟩,⟨Z990,Z5962,Z990,Z990⟩,⟨Z1837,(R Z7768 u116 116),Z1837,Z1837⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z342 7),(R Z5062 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u32 32),(R Z6788 u104 104),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2054,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u12 Z562 12),(R Z5306 u127 127),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1447,Z6942,Z1447,Z1447⟩,(R u12 Z2252 12),Z3447⟩,⟨⟨(R u96 Z798 96),(R Z5701 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1724,Z7303,Z1724,Z1724⟩,(R u121 Z2548 121),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z5759,Z882,Z882⟩,⟨Z1759,(R Z7529 u116 116),Z1759,Z1759⟩,Z2634⟩,⟨⟨Z267,Z4702,Z267,Z267⟩,⟨Z1104,Z6194,Z1104,Z1104⟩,Z1925,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z5137 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6841,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2162 u46 46) u58 58),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z657,Z5403,Z657,Z657⟩,⟨(R u126 (R u96 Z1541 96) 126),Z7064,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R (R Z2294 u76 76) u112 112),Z3546⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨Z917,(R Z5838 u112 112),Z917,Z917⟩,⟨Z1797,Z7596,Z1797,Z1797⟩,Z2669⟩,⟨⟨(R u7 Z309 7),Z4932,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z6614,Z1128,Z1128⟩,Z1975,(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨⟨(R Z487 u76 76),(R Z5181 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1369 91),(R Z6869 u104 104),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2198,Z3351⟩,⟨⟨Z703,Z5542,Z703,Z703⟩,⟨(R u96 Z1635 96),Z7129,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u126 Z2391 126),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,Z5860,Z978,Z978⟩,⟨Z1825,(R Z7743 u104 104),Z1825,Z1825⟩,Z2685⟩,⟨⟨(R u71 Z330 71),(R Z5020 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z6749,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2021 71),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u12 Z550 12),(R Z5267 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1391 91),Z6893,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2236,Z3388⟩,⟨⟨(R u71 Z740 71),(R Z5673 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z7217,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2463,Z3674⟩⟩,⟨⟨⟨Z180,Z4542,Z180,Z180⟩,⟨Z1046,Z6002,Z1046,Z1046⟩,⟨Z1853,Z7799,Z1853,Z1853⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z362 71),(R Z5070 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1217 96),Z6795,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u57 Z2086 57),Z3071⟩,⟨⟨(R u12 Z566 12),(R Z5311 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1475,Z6956,Z1475,Z1475⟩,Z2256,Z3458⟩,⟨⟨(R u1 Z817 1),(R Z5706 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z7413,Z1735,Z1735⟩,(R (R Z2581 u54 54) u58 58),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z5772 u112 112),Z897,Z897⟩,⟨Z1763,(R Z7566 u116 116),Z1763,Z1763⟩,Z2656⟩,⟨⟨Z271,Z4724,Z271,Z271⟩,⟨Z1108,(R Z6342 u116 116),Z1108,Z1108⟩,(R (R Z1948 u46 46) u54 54),(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z440,(R (R Z5147 u84 84) u127 127),Z440,Z440⟩,⟨(R Z1312 u58 58),Z6847,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2173,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5410,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z7080 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u109 Z2332 109),Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u27 27),(R (R Z5843 u112 112) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1808,(R Z7632 u116 116),Z1808,Z1808⟩,Z2673⟩,⟨⟨(R u7 Z316 7),Z4949,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z6694 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1984 7),(R u57 Z2946 57)⟩,⟨⟨Z491,(R Z5190 u84 84),Z491,Z491⟩,⟨(R u91 Z1375 91),(R Z6877 u104 104),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2220,Z3357⟩,⟨⟨(R u7 Z710 7),(R (R Z5571 u112 112) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1643 96),(R Z7135 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2411,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5866,Z982,Z982⟩,⟨Z1829,(R Z7752 u116 116),Z1829,Z1829⟩,Z2691⟩,⟨⟨Z334,(R Z5040 u112 112),Z334,Z334⟩,⟨(R u71 Z1174 71),Z6757,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2036,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u12 Z554 12),Z5282,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1408 12),Z6897,(R u12 Z1408 12),(R u12 Z1408 12)⟩,Z2242,Z3425⟩,⟨⟨(R u71 Z748 71),(R (R Z5692 u112 112) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z7253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2507,Z3689⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4594 u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),Z6102,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1868 u116 116),(R Z7813 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2830⟩,⟨⟨(R u71 Z368 71),(R Z5082 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1228 96),Z6807,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u121 Z2119 121),Z3107⟩,⟨⟨(R Z623 u45 45),(R Z5366 u112 112),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1487,Z6988,Z1487,Z1487⟩,(R u12 Z2260 12),Z3491⟩,⟨⟨(R u65 Z845 65),(R Z5716 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z7470,Z1743,Z1743⟩,Z2596,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5741,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,(R Z7499 u116 116),Z1752,Z1752⟩,Z2611⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4666 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z6134,Z1079,Z1079⟩,⟨Z1894,(R (R Z7848 u104 104) u116 116),Z1894,Z1894⟩,Z2846⟩,⟨⟨(R u1 Z398 1),(R Z5127 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z6816 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 (R u109 Z2128 109) 121),(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u109 Z635 109),Z5379,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1498 u125 125),(R Z6999 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2276,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,Z5786,Z910,Z910⟩,⟨Z1788,Z7589,Z1788,Z1788⟩,(R Z2661 u116 116)⟩,⟨⟨Z294,(R Z4905 u84 84),Z294,Z294⟩,⟨Z1118,Z6374,Z1118,Z1118⟩,Z1959,(R u64 Z2895 64)⟩,⟨⟨Z472,(R (R Z5172 u84 84) u112 112),Z472,Z472⟩,⟨Z1328,Z6859,Z1328,Z1328⟩,Z2185,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z689,(R Z5417 u127 127),Z689,Z689⟩,⟨(R Z1579 u27 27),Z7097,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R (R u109 Z2344 109) u125 125),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R (R Z5849 u112 112) u117 117) u127 127),Z971,Z971⟩,⟨Z1818,(R Z7683 u116 116),Z1818,Z1818⟩,Z2678⟩,⟨⟨(R u71 Z321 71),Z4976,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z6731,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1993 7),(R u121 Z2953 121)⟩,⟨⟨(R u91 Z531 91),(R Z5201 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1381 91),Z6886,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2225,Z3376⟩,⟨⟨(R u7 Z720 7),(R Z5586 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z7165 u104 104) u116 116),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R Z2427 u45 45),Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,(R (R Z5871 u117 117) u127 127),Z987,Z987⟩,⟨Z1834,(R (R Z7761 u104 104) u116 116),Z1834,Z1834⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z339 7),(R Z5056 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u32 32),Z6779,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2048,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z559 12),(R (R Z5297 u112 112) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1424 91),Z6928,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u12 Z2249 12),Z3443⟩,⟨⟨(R u12 Z771 12),(R Z5698 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1706,(R (R Z7285 u104 104) u116 116),Z1706,Z1706⟩,(R u121 Z2541 121),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,Z5750,Z875,Z875⟩,⟨Z1756,Z7512,Z1756,Z1756⟩,Z2620⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4671 u112 112) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6162 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u109 Z1908 109),Z2857⟩,⟨⟨(R u65 Z422 65),(R Z5133 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6829,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2159 u46 46) u58 58),(R u126 Z3207 126)⟩,⟨⟨Z652,(R (R Z5399 u112 112) u117 117),Z652,Z652⟩,⟨(R u126 Z1535 126),Z7049,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2291 u76 76) u112 112),Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z914 u84 84),(R (R Z5801 u112 112) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1793,Z7593,Z1793,Z1793⟩,Z2665⟩,⟨⟨Z298,Z4921,Z298,Z298⟩,⟨Z1125,Z6410,Z1125,Z1125⟩,(R Z1972 u104 104),(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z484,(R (R (R Z5177 u84 84) u112 112) u127 127),Z484,Z484⟩,⟨Z1339,Z6865,Z1339,Z1339⟩,Z2189,Z3322⟩,⟨⟨Z699,Z5533,Z699,Z699⟩,⟨(R u96 (R u91 Z1584 91) 96),Z7118,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u126 (R u109 Z2380 109) 126),Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4177 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z975,Z5854,Z975,Z975⟩,⟨Z1822,(R Z7739 u116 116),Z1822,Z1822⟩,Z2682⟩,⟨⟨(R u71 Z326 71),(R Z5014 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z6743 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u71 Z2016 71),(R u121 Z2961 121)⟩,⟨⟨(R u12 Z547 12),(R Z5234 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1388 91),Z6890,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2233,Z3384⟩,⟨⟨(R u71 Z733 71),(R Z5665 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z7198,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2459,Z3663⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4506,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1023,Z5970,Z1023,Z1023⟩,⟨Z1838,Z7769,Z1838,Z1838⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z5066 u84 84) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1208 u32 32),Z6789,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2055,(R u121 Z3058 121)⟩,⟨⟨(R u12 Z563 12),(R Z5308 u117 117),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1461,Z6949,Z1461,Z1461⟩,Z2253,Z3449⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5702 u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1726,Z7322,Z1726,Z1726⟩,(R Z2556 u117 117),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R Z5760 u127 127),Z887,Z887⟩,⟨Z1760,(R Z7550 u116 116),Z1760,Z1760⟩,Z2651⟩,⟨⟨Z268,(R Z4707 u127 127),Z268,Z268⟩,⟨Z1105,(R Z6226 u116 116),Z1105,Z1105⟩,Z1928,(R Z2874 u117 117)⟩,⟨⟨(R u65 Z430 65),(R Z5138 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z6843 u104 104),Z1288,Z1288⟩,Z2166,(R u64 Z3219 64)⟩,⟨⟨Z663,Z5405,Z663,Z663⟩,⟨(R u126 (R u96 Z1542 96) 126),Z7072,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R u109 Z2323 109),Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u27 27),(R (R Z5839 u112 112) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1799,Z7605,Z1799,Z1799⟩,Z2670⟩,⟨⟨(R u7 Z312 7),(R Z4936 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z6638,Z1129,Z1129⟩,(R Z1976 u104 104),(R u57 Z2940 57)⟩,⟨⟨(R Z488 u76 76),(R Z5184 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1370 91),(R Z6872 u116 116),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2207,Z3352⟩,⟨⟨Z704,Z5548,Z704,Z704⟩,⟨(R u96 Z1637 96),Z7130,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u126 Z2393 126),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4260,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,(R Z5861 u127 127),Z979,Z979⟩,⟨Z1826,(R Z7746 u116 116),Z1826,Z1826⟩,Z2686⟩,⟨⟨(R u71 Z331 71),(R Z5036 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),Z6750,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u12 Z551 12),(R Z5270 u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1392 91),Z6894,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2238,Z3390⟩,⟨⟨(R u71 Z742 71),Z5678,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z7223,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u64 Z2464 64),Z3675⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4548,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1054,Z6014,Z1054,Z1054⟩,⟨Z1859,(R Z7801 u116 116),Z1859,Z1859⟩,Z2825⟩,⟨⟨(R u71 Z363 71),(R Z5071 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),Z6796,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u121 Z2112 121),(R u64 Z3089 64)⟩,⟨⟨Z599,(R Z5312 u127 127),Z599,Z599⟩,⟨Z1481,Z6961,Z1481,Z1481⟩,(R u12 Z2257 12),Z3469⟩,⟨⟨(R u1 Z823 1),(R Z5707 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,Z7449,Z1738,Z1738⟩,(R (R Z2582 u54 54) u58 58),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R (R Z5773 u112 112) u127 127),Z899,Z899⟩,⟨Z1764,Z7568,Z1764,Z1764⟩,Z2657⟩,⟨⟨Z287,(R Z4730 u127 127),Z287,Z287⟩,⟨Z1110,Z6350,Z1110,Z1110⟩,(R (R Z1949 u46 46) u54 54),Z2878⟩,⟨⟨(R u12 Z452 12),(R Z5151 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6849,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2175,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z679,(R Z5411 u127 127),Z679,Z679⟩,⟨Z1553,Z7085,Z1553,Z1553⟩,(R u109 Z2334 109),Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z943 u27 27),(R Z5844 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1813,Z7639,Z1813,Z1813⟩,Z2674⟩,⟨⟨(R u7 Z317 7),Z4950,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z6710 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1986 7),(R u57 Z2947 57)⟩,⟨⟨(R Z492 u76 76),(R (R Z5191 u84 84) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1376 91),(R Z6879 u116 116),(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2221,Z3359⟩,⟨⟨(R u7 Z713 7),Z5575,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1646 96),Z7136,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2418,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R Z5867 u127 127),Z983,Z983⟩,⟨Z1830,Z7753,Z1830,Z1830⟩,Z2692⟩,⟨⟨(R u7 Z335 7),(R (R Z5041 u112 112) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z6759 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2041,(R u57 Z3019 57)⟩,⟨⟨(R u12 Z555 12),(R Z5292 u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1409,Z6898,Z1409,Z1409⟩,Z2243,Z3427⟩,⟨⟨(R u71 Z749 71),Z5693,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z7265,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2509 57),Z3690⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4655 u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1074 u117 117),Z6110,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7823 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2832⟩,⟨⟨(R Z386 u104 104),(R Z5085 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1231 u84 84),Z6808,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u121 (R u109 Z2121 109) 121),(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R Z625 u45 45),Z5368,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1490,Z6993,Z1490,Z1490⟩,(R u12 Z2261 12),Z3498⟩,⟨⟨(R u65 Z847 65),(R Z5733 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,(R (R Z7481 u104 104) u116 116),Z1744,Z1744⟩,Z2605,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27341 ok27341)
