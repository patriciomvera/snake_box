import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s41673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227927) (lf 57349) (lf 57349)) (node (lf 10625756967207516225552) (lf 100065759592502) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575611) (lf 1053959968065929302) (lf 12953575611) (lf 12953575611)) (node (lf 15101288663) (lf 936833390257569818) (lf 15101288663) (lf 15101288663))) (node (node (lf 1253513) (lf 3211583) (lf 1253513) (lf 1253513)) (node (lf 96768164659336) (lf 963856089681149980) (lf 96768164659336) (lf 96768164659336)) (node (lf 15369543813) (lf 134703328296992) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 8560226095687728234544) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 981883682330198068) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 7010456377123196321800) (lf 44535388872717) (lf 44535388872717)) (lf 1067481769849749676)) (node (node (lf 10268885140) (lf 1116998268757737483) (lf 10268885140) (lf 10268885140)) (node (lf 105015642841239) (lf 954868681635692608) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698602707) (lf 7453223273088327909388) (lf 14698602707) (lf 14698602707)) (lf 16577781975))) (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1035940074682630220) (lf 1351717) (lf 1351717)) (node (lf 35738356228129) (lf 1117015860944175200) (lf 35738356228129) (lf 35738356228129)) (node (lf 1843297) (lf 108856349229088) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3342663) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 8633913990591875072044) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503777987) (lf 134701583368234) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 130849266401336) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182836931262867980292) (lf 3473779) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 7527136373262611120182) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 7674593206973476683784) (lf 121509793800333) (lf 121509793800333)) (lf 16040911023)) (node (node (lf 120407060603027) (lf 119854284357643) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405158271937331252) (lf 1026926275673751616) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1098999269653364932) (lf 1044912086343680012) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007261))) (node (node (node (lf 4630814725) (lf 3260715) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 1026943870544150624) (lf 15369412773) (lf 15369412773)) (node (lf 13356277955) (lf 1103486371437723656) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 7453250307880231714852) (lf 15772475619) (lf 15772475619))) (node (node (lf 81605370723245044590002182) (lf 3473749) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1026915280557473836) (lf 97318390292645) (lf 97318390292645)) (node (lf 127557309087940) (lf 134706147213368) (lf 127557309087940) (lf 127557309087940)) (lf 15638257893)) (node (node (lf 117108525670533) (lf 125354526932999) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 9150548930943806783542) (lf 12148170899) (lf 12148170899)) (node (lf 14027448519) (lf 8781587002582412951560) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 1279038238836817932) (lf 1117019160485757030) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844221098) (lf 8486529206778466173004) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426882133) (lf 747678905762365460) (lf 66526426882133) (lf 66526426882133)) (lf 794689))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 7896026204447548293148) (lf 12282355879) (lf 12282355879)) (node (lf 11953940565911115702338) (lf 134700106973204) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 130307497681061) (lf 1071947978161717286) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 3288473609) (lf 3539291) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 7896071253637961613364) (lf 1433647) (lf 1433647)) (node (lf 113813212455107) (lf 1103512766159634536) (lf 113813212455107) (lf 113813212455107)) (lf 130307900137643)) (node (node (lf 84023517546408279781031942) (lf 98963563118603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319574676) (lf 963872582355566650) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14027448525) (lf 8559955859918876213260) (lf 14027448525) (lf 14027448525)) (lf 2007253)) (node (node (lf 4228128799) (lf 810742501127651372) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 8486529211176512684116) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1044917583901818902) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)))) (node (node (node (node (lf 548869) (lf 3162395) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1008908581313708090) (lf 2885984291) (lf 2885984291)) (node (lf 12953575599) (lf 9150593986731289870426) (lf 12953575599) (lf 12953575599)) (node (lf 15101255887) (lf 8560145018799807512602) (lf 15101255887) (lf 15101255887))) (node (node (lf 614411) (lf 3350935) (lf 614411) (lf 614411)) (node (lf 127555161342088) (lf 1008892085954936860) (lf 127555161342088) (lf 127555161342088)) (node (lf 125908377182341) (lf 134705744511008) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 936856480001851448) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 9150593965840568942644) (lf 16040583343) (lf 16040583343)) (node (lf 1495239061920055308) (lf 738665108095631368) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 13503521126143666995278)) (node (node (lf 1269787) (lf 1117004865827602443) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 963875880890449984) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569875) (lf 765688906225369100) (lf 14698569875) (lf 14698569875)) (lf 8121147497))) (node (node (node (lf 1597587) (lf 3326241) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 1008922874964869204) (lf 55528894275589) (lf 55528894275589)) (node (lf 35737953509409) (lf 1117018059967430756) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101305041) (lf 130849266139168) (lf 15101305041) (lf 15101305041))) (node (node (lf 918820095555379332) (lf 3375437) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 864785693971841068) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 127008023044291) (lf 134701986021424) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 909835982286176326) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190675) (lf 3375481) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686289) (lf 8412580088802280210486) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 936823494652919816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856913457)) (node (node (lf 837756402579759250) (lf 1053965465221333003) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32439015923739) (lf 1053947873438023744) (lf 32439015923739) (lf 32439015923739)) (node (lf 1098999269653250196) (lf 891789697939456012) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1810621))) (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 1117015863091724384) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624729795) (lf 134699301928968) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 90165859516452) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695889) (lf 3408215) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 7527091336166825705524) (lf 130303739125901) (lf 130303739125901)) (node (lf 127557309087880) (lf 134703328460868) (lf 127557309087880) (lf 127557309087880)) (lf 16712016101)) (node (node (lf 7822122132367603810436) (lf 136349643374599) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 1008906379606097974) (lf 12550824099) (lf 12550824099)) (node (lf 1695947) (lf 666609712812425228) (lf 1695947) (lf 1695947)) (lf 2007267)) (node (node (lf 103914386186381) (lf 136347495825415) (lf 103914386186381) (lf 103914386186381)) (node (lf 855786745484361882) (lf 9150621000632472748108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1549304248486510676) (lf 81369766494228) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 837755300114546716) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115702276) (lf 1103512760522489876) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108474179749) (lf 8560081977201117233194) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436219409) (lf 3391845) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 8633941016587685855284) (lf 7449485359) (lf 7449485359)) (node (lf 129206509461699) (lf 5534689829625983565832) (lf 129206509461699) (lf 129206509461699)) (lf 129207851638955)) (node (node (lf 118208171548823) (lf 100063074762763) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 1008908578629353530) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 6125012663782550487052) (lf 14027432081) (lf 14027432081)) (lf 8121147479)) (node (node (lf 10671579287) (lf 819754098428919860) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 9150621005030519259220) (lf 35738356211759) (lf 35738356211759)) (node (lf 990912328639266970) (lf 1044917583902081046) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)))) (node (node (node (node (lf 548875) (lf 3293467) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 954868684320047168) (lf 12013838499) (lf 12013838499)) (node (lf 12819325111) (lf 9150639022727563657306) (lf 12819325111) (lf 12819325111)) (node (lf 1843359) (lf 891802890870751264) (lf 1843359) (lf 1843359))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 9150611967044938924060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687948871) (lf 1103496268921569316) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 108857557303352) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3244399) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 1035926877858742324) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 909801896485847048) (lf 114912724082829) (lf 114912724082829)) (lf 13503521126143398363182)) (node (node (lf 50029725442067) (lf 1117009263874179083) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107989974220161174) (lf 8634058116775067467840) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 46734814781461) (lf 8560054939110678544396) (lf 46734814781461) (lf 46734814781461)) (lf 8120901689))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 1117009266021957716) (lf 15369281699) (lf 15369281699)) (node (lf 12953567420) (lf 1117021358502314090) (lf 12953567420) (lf 12953567420)) (node (lf 7181475939) (lf 936857579513495584) (lf 7181475939) (lf 7181475939))) (node (node (lf 253969) (lf 3178833) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 954857686519414828) (lf 26941055131685) (lf 26941055131685)) (node (lf 13356277897) (lf 1103509463866605616) (lf 13356277897) (lf 13356277897)) (lf 66528037642343)) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 7453376393276635529224) (lf 1695823) (lf 1695823)) (lf 7584161873)) (node (node (lf 981886983952621714) (lf 1117015861950873696) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414162721943142426) (lf 9150539935839179931724) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12618104419557713788950) (lf 8781559983183671934988) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2023615))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 126454038659174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 1103475376589717516) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 792724797640802342) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 3227993) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 8412535051706494795828) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829174317131) (lf 1103509465343000646) (lf 58829174317131) (lf 58829174317131)) (lf 61030076604459)) (node (node (lf 7822230220957885309060) (lf 1116978477548142603) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579221) (lf 9150620988537844842550) (lf 31339638579221) (lf 31339638579221)) (node (lf 1958095) (lf 6493920523659648335884) (lf 1958095) (lf 1958095)) (lf 2023635)) (node (node (lf 990878240020267148) (lf 819740904289386524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685107357) (lf 8412679184486756958292) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 1044916484390453268) (lf 50033349713947) (lf 50033349713947)) (lf 3178761))) (node (node (node (lf 145136138895364) (lf 3309881) (lf 145136138895364) (lf 145136138895364)) (node (lf 15637733541) (lf 9150449837458353291292) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289283) (lf 1103509462121775126) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 909820589123387434) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879456905) (lf 3539301) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 9150503893848021368884) (lf 4228243495) (lf 4228243495)) (node (lf 1053955576194228418) (lf 5682272789415183171592) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1062978719843958954)) (node (node (lf 6715326495144419672198) (lf 102262098051083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65425170178103) (lf 1116994970223247418) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728595) (lf 7231817308207136849932) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 1302679) (lf 1026919681288339508) (lf 1302679) (lf 1302679)) (node (lf 11732417495893935570990) (lf 981902374027870294) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14832853149) (lf 738675005042491418) (lf 14832853149) (lf 14832853149)) (lf 3326223)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1035933477612863552) (lf 15235080355) (lf 15235080355)) (node (lf 12819292319) (lf 1035951067114553440) (lf 12819292319) (lf 12819292319)) (node (lf 1794207) (lf 891803990382395424) (lf 1794207) (lf 1794207))) (node (node (lf 95118293082253) (lf 3211591) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 810742498443296812) (lf 102816082665643) (lf 102816082665643)) (node (lf 12027736550504854511622) (lf 134701314932774) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941351) (lf 1044946171204288568) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 1116991671688364084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871693) (lf 7674584199774221926408) (lf 130305886871693) (lf 130305886871693)) (lf 131407411994799)) (node (node (lf 85232590957989897410068490) (lf 1008926169741606923) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953558581) (lf 8634085138372831739968) (lf 35737953558581) (lf 35737953558581)) (node (lf 1531270608053633044) (lf 882782497342423052) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712122612))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 1053959970750283862) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 1103473177297993736) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1044949469739221024) (lf 15504023779) (lf 15504023779))) (node (node (lf 647179) (lf 3342673) (lf 647179) (lf 647179)) (node (lf 1351106279510458404) (lf 981879284283686956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15638077637) (lf 134703730999352) (lf 15638077637) (lf 15638077637)) (lf 1621361844068098150)) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 954863184077553718) (lf 3959873587) (lf 3959873587)) (node (lf 5302214727) (lf 7674755336560062316552) (lf 5302214727) (lf 5302214727)) (lf 974947)) (node (node (lf 15944730714125) (lf 125351842578443) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 9150566957436944203852) (lf 105015911276715) (lf 105015911276715)) (node (lf 14430036119) (lf 675621310113693716) (lf 14430036119) (lf 14430036119)) (lf 991329))) (node (node (node (lf 73735) (lf 3326257) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 136349643374704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021443) (lf 134699570364428) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 909818389160460326) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3391835) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 837768494254080052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 58829979639883) (lf 1103509466014089296) (lf 58829979639883) (lf 58829979639883)) (lf 1630361895557480490)) (node (node (lf 10256632915856606773254) (lf 1035922479140667403) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 864793390553235514) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396644407632502292496) (lf 7305577262904345001996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1728691)) (node (node (lf 990895282651824268) (lf 1026906487148806172) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685058221) (lf 9150566961834990714964) (lf 12685058221) (lf 12685058221)) (node (lf 1558295504352788506) (lf 747680005273993238) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293449))) (node (node (node (lf 1122437) (lf 3473723) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 8265096193911231774748) (lf 11879620745) (lf 11879620745)) (node (lf 15369609413) (lf 134701180551200) (lf 15369609413) (lf 15369609413)) (node (lf 57731273482279) (lf 936845484885475376) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 6051225685288554807304) (lf 1679437) (lf 1679437)) (lf 15906726061)) (node (node (lf 7896026205551422750854) (lf 1035933474257109003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65425170161703) (lf 7896161332227578953792) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430150867) (lf 882782497342226444) (lf 14430150867) (lf 14430150867)) (lf 16712130743)) (node (node (lf 10625612834976808796176) (lf 864791194214334518) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732412989545260630046) (lf 9150593984532266614870) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832804045) (lf 7453250302382673575962) (lf 14832804045) (lf 14832804045)) (lf 3277077))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 90117) (lf 90117)) (node (lf 10625756967207516209168) (lf 1116992773347541046) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691372719) (lf 9150639020528540401750) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101288655) (lf 84668301377562) (lf 15101288655) (lf 15101288655))) (node (node (lf 106507) (lf 3244351) (lf 106507) (lf 106507)) (node (lf 127555161342116) (lf 9150548916650155622428) (lf 127555161342116) (lf 127555161342116)) (node (lf 125908377247941) (lf 134703462531104) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 909831583300042808) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 9150566944242804670516) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920104516) (lf 7305604282303086018568) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1957999)) (node (node (lf 84122707067016) (lf 1026932871938015243) (lf 84122707067016) (lf 84122707067016)) (node (lf 100617327796375) (lf 9150539929242110165056) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134467) (lf 8560027917512914272268) (lf 14430134467) (lf 14430134467)) (lf 16577781943))) (node (node (node (lf 1335431) (lf 3244321) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 112160387498060) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356162593) (lf 1035953266137808996) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 111055640920096) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835717) (lf 3162443) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 837764096207568940) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430101703) (lf 1103496269324222506) (lf 14430101703) (lf 14430101703)) (node (lf 8781695141208057757862) (lf 1071984262045827128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182981046450943836164) (lf 3506547) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 7822284278442500816950) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 765686707202113544) (lf 130305886822541) (lf 130305886822541)) (lf 1076488969238724782)) (node (node (lf 120409073885339) (lf 1117012562409111563) (lf 120409073885339) (lf 120409073885339)) (node (lf 1405189058732695606) (lf 9150611986836148224064) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1098999269653364884) (lf 7305766414088694906892) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007229))) (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 1035951069798908000) (lf 15369281669) (lf 15369281669)) (node (lf 13624713411) (lf 1103489669972656136) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 8560054952304818077732) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187975) (lf 3490133) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1035922479812231212) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362498449544) (lf 1103489673596534846) (lf 114362498449544) (lf 114362498449544)) (lf 16712016103)) (node (node (lf 117110136348821) (lf 125354527219812) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 981884781841825846) (lf 12550856883) (lf 12550856883)) (node (lf 1712335) (lf 1044909887320686600) (lf 1712335) (lf 1712335)) (lf 679987)) (node (node (lf 1279039888305586188) (lf 1117019159478976523) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855787295844221082) (lf 1026932872743518284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769431) (lf 7453250299084138692628) (lf 66526963769431) (lf 66526963769431)) (lf 3162371))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 8264961085922410414108) (lf 15503581351) (lf 15503581351)) (node (lf 11953868503918561476612) (lf 1103490770289606676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 125909316706469) (lf 7453340380972290916390) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957257) (lf 3318163) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 8265006135112823734324) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 5460866824533992112136) (lf 129206509478091) (lf 129206509478091)) (lf 131407411962059)) (node (node (lf 100615582834835) (lf 1116991671687872523) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 981886980865081402) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085573325) (lf 8781316788803793485836) (lf 123709085573325) (lf 123709085573325)) (lf 2007221)) (node (node (lf 2080595991) (lf 954857689203769388) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 1026937270790029396) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698569931) (lf 1071939182068695062) (lf 14698569931) (lf 14698569931)) (lf 3260685)))) (node (node (node (node (lf 155655) (lf 3195163) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 1026922979823222842) (lf 2886000675) (lf 2886000675)) (node (lf 12953575583) (lf 1026940569324912730) (lf 12953575583) (lf 12953575583)) (node (lf 1843415) (lf 891797394520850458) (lf 1843415) (lf 1843415))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 127555161325704) (lf 9150593952646429409308) (lf 127555161325704) (lf 127555161325704)) (node (lf 8412670172895966150788) (lf 134701180715044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777063) (lf 107758045659192) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013723795) (lf 3506539) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 8486529193584326639668) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 747672307484590088) (lf 114912724082885) (lf 114912724082885)) (lf 13503521126143666995246)) (node (node (lf 32437673631771) (lf 1008922871206674443) (lf 32437673631771) (lf 32437673631771)) (node (lf 135801968320663) (lf 9150548936441364922432) (lf 135801968320663) (lf 135801968320663)) (node (lf 8043744303020015894674) (lf 7010528436916257636364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147449))) (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1026937273474383956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362477601) (lf 1053968764158951526) (lf 4362477601) (lf 4362477601)) (node (lf 15101296848) (lf 891817184522125344) (lf 15101296848) (lf 15101296848))) (node (node (lf 918828891648401540) (lf 3457357) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 9150449846254446313516) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8486466157489704943750) (lf 1103489672657010736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 936859779073704010) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3408249) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 74772696727560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211025)) (node (node (lf 981871590655615122) (lf 123154362925152) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1414164371814629418) (lf 9150639008433912496192) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1761367) (lf 7674755338759085572108) (lf 1761367) (lf 1761367)) (lf 134156258083004))) (node (node (node (lf 10000375941) (lf 3506477) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1035953268822163556) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161600707) (lf 1103509461182251016) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 1044925280483213348) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695879) (lf 3424599) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 7822239241346715402292) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557309071496) (lf 1103509465208782916) (lf 127557309071496) (lf 127557309071496)) (lf 1908965)) (node (node (lf 7822230220957885309074) (lf 136349643497592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824083) (lf 9150593966940080570422) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 6051198665889813790732) (lf 16040714443) (lf 16040714443)) (lf 2007251)) (node (node (lf 103914386137229) (lf 136348502524016) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559227) (lf 1053954470507790412) (lf 12953559227) (lf 12953559227)) (node (lf 1549304248956297302) (lf 1044916484390191124) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 3506487) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 7896071240443822080028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931139) (lf 1103472078725873686) (lf 13758931139) (lf 13758931139)) (node (lf 130307497435301) (lf 936842186350592042) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731940489) (lf 3424613) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 864790092018352180) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 5682263782215928414216) (lf 129207314800843) (lf 129207314800843)) (lf 1071986469458690250)) (node (node (lf 118209782161559) (lf 1116992771199516683) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772796967) (lf 9150593969139103825978) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 6272586616372495335436) (lf 123709085556881) (lf 123709085556881)) (lf 8121147447)) (node (node (lf 12819095707) (lf 864790094702706740) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 1053958868554301524) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305051) (lf 84666153697306) (lf 15101305051) (lf 15101305051)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3326235) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 963875883574804544) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 1117012562409291866) (lf 12819325103) (lf 12819325103)) (node (lf 14698602703) (lf 936838887815544864) (lf 14698602703) (lf 14698602703))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1035913683719208988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027664488512300269574) (lf 134701180977188) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526567) (lf 1071965570347876408) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 9150620987438333214772) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793849541) (lf 936823494652723208) (lf 121509793849541) (lf 121509793849541)) (lf 13503516619794991923246)) (node (node (lf 50031738724379) (lf 1035945568885194763) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 981890279399964736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48933972254741) (lf 7453277316283856453644) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 1008923974476496982) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115624304816) (lf 1103463281693196296) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778806339) (lf 1071965570347876384) (lf 6778806339) (lf 6778806339))) (node (node (lf 385041) (lf 3211601) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 9150539918246993887276) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077639) (lf 134702925594680) (lf 15638077639) (lf 15638077639)) (lf 66528037642341)) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 918834387058524214) (lf 3691421747) (lf 3691421747)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (lf 7584161841)) (node (node (lf 1286173) (lf 1117015860944044043) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 963882477960216652) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14430134471) (lf 8560226075896518934540) (lf 14430134471) (lf 14430134471)) (lf 1958079))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1117019161626607718) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8338874188302428700867) (lf 134699570102284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 855775192826708006) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927837191354318982) (lf 3277145) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739076749) (lf 8486322028001467220020) (lf 130303739076749) (lf 130303739076749)) (node (lf 50032947060803) (lf 1103496271471706186) (lf 50032947060803) (lf 50032947060803)) (lf 1630363545429098570)) (node (node (lf 1237015) (lf 981879282806915083) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 1053942375879884854) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 666609714423037964) (lf 1712209) (lf 1712209)) (lf 2023603)) (node (node (lf 990895282651873428) (lf 864776900563173404) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 963886876006727764) (lf 12953559221) (lf 12953559221)) (node (lf 190221619183690) (lf 693636809745448982) (lf 190221619183690) (lf 190221619183690)) (lf 3211529))) (node (node (node (lf 145136608681990) (lf 3359035) (lf 145136608681990) (lf 145136608681990)) (node (lf 11879637129) (lf 918820093407363100) (lf 11879637129) (lf 11879637129)) (node (lf 125907840311491) (lf 1103478676064174106) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 8560199070791429079082) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14026940553) (lf 3424615) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 7896161325630509187124) (lf 7449468967) (lf 7449468967)) (node (lf 1053962173398221003) (lf 7453160220494521352200) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1071985919098699946)) (node (node (lf 7895918115861830975622) (lf 1116994970222805003) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 8265060184905422045248) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 7453178237092054122508) (lf 5839167571) (lf 5839167571)) (lf 2040055)) (node (node (lf 1564831) (lf 1035926880543096884) (lf 1564831) (lf 1564831)) (node (lf 11732417495893935570974) (lf 9150566962934502342742) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101305045) (lf 7453223280784909303834) (lf 15101305045) (lf 15101305045)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 105563317731392) (lf 12013887651) (lf 12013887651)) (node (lf 7084410014100092207262) (lf 9150621011627589025888) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1761487) (lf 909818389160312864) (lf 1761487) (lf 1761487))) (node (node (lf 112710479126669) (lf 3227975) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 9150395803058917769260) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821735768159698950) (lf 1103496269055787046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 114355115524152) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004465157) (lf 3359091) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124826914795126800) (lf 8264979114614571089974) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 6494001586253917896712) (lf 114912724033677) (lf 114912724033677)) (lf 16040943823)) (node (node (lf 102815008792731) (lf 1026940568519524363) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136309) (lf 1008911877164236864) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531272257522401300) (lf 909804095509299212) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 136905708437736))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 117657945636950) (lf 11611185285) (lf 11611185285)) (node (lf 4765294659) (lf 1103475376321282056) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 1071971067906097184) (lf 15772459235) (lf 15772459235))) (node (node (lf 385055) (lf 3375445) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 9150566939844758159404) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027366537) (lf 134704133701688) (lf 14027366537) (lf 14027366537)) (lf 1621361844068098148)) (node (node (lf 117108257235077) (lf 100065759780918) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 9150539923744552026166) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 909801897425715208) (lf 7449731147) (lf 7449731147)) (lf 974931)) (node (node (lf 18143888187405) (lf 1117018059967332363) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 8412724216084984234060) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577650839) (lf 693635710233821204) (lf 16577650839) (lf 16577650839)) (lf 991297))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 810733702350274588) (lf 11745419427) (lf 11745419427)) (node (lf 55531042086981) (lf 1103509461450686476) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 936839987327336486) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288473613) (lf 3440987) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 9150422829054728552500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99739700883462732043010058) (lf 1103512764549021776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407546245323)) (node (node (lf 10256777031044682629126) (lf 94565516541963) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387139475112755220) (lf 9150449853951027707962) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12396716465226540220432) (lf 7453151215494289850380) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1108019663920054450)) (node (node (lf 1302559) (lf 1035913686403563548) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 8412724220483030745172) (lf 12685058205) (lf 12685058205)) (node (lf 1558295504352788506) (lf 7453232285785140805654) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326217))) (node (node (node (lf 10268844169) (lf 3506491) (lf 10268844169) (lf 10268844169)) (node (lf 15637815461) (lf 954848890426392604) (lf 15637815461) (lf 15637815461)) (node (lf 13758931077) (lf 134701583253536) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616135) (lf 96762929283120) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 3228009) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 6272586614173472079880) (lf 44535388921925) (lf 44535388921925)) (lf 15906676941)) (node (node (lf 84122774184073) (lf 105560632983563) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 8043735284817523802176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698586323) (lf 891789696731185164) (lf 14698586323) (lf 14698586323)) (lf 2023655)) (node (node (lf 10625756950164884652048) (lf 954863186761908278) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405495) (lf 1026938370301657174) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832803997) (lf 765696604954247194) (lf 14832803997) (lf 14832803997)) (lf 3326229))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 864793393237590074) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 1117010363386036310) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843419) (lf 1044919782925074458) (lf 1843419) (lf 1843419))) (node (node (lf 221195) (lf 3277119) (lf 221195) (lf 221195)) (node (lf 1044931881714614408) (lf 981870488190664732) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111747289221) (lf 134704133701664) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 936853181466918968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 3391851) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 8412724202890844700724) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104460) (lf 693629115311538184) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856929895)) (node (node (lf 10268885128) (lf 1035940071326973963) (lf 10268885128) (lf 10268885128)) (node (lf 105015642742935) (lf 8043744292016778559552) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 6272640659568023879692) (lf 14430134419) (lf 14430134419)) (lf 16577650871))) (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 1117004867975446604) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592305) (lf 1053967664647323748) (lf 4362592305) (lf 4362592305)) (node (lf 6510288929) (lf 5906038816) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552966797) (lf 3195211) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 8265006130714777223212) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15503843527) (lf 134701583630378) (lf 15503843527) (lf 15503843527)) (node (lf 9076843046387410583718) (lf 1044939574134636606) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182981059645083369476) (lf 3539315) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460911) (lf 7896071254737473241142) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132676) (lf 891787497708126216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211049)) (node (node (lf 120407194820755) (lf 1026943867054456843) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1035933474928508992) (lf 1531963) (lf 1531963)) (node (lf 1098995421161226388) (lf 7453340366678639755276) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1941725))) (node (node (node (lf 10000343173) (lf 3375405) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 1053965468308422752) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161584323) (lf 1103490769484300296) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 8560081973902582349860) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 3539285) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 9150638997438796218412) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044949476048404616) (lf 134702925807678) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1908967)) (node (node (lf 117110136283269) (lf 10201464839) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 9150566945342316298294) (lf 12282388643) (lf 12282388643)) (node (lf 16040730831) (lf 5534689831825006821388) (lf 16040730831) (lf 16040730831)) (lf 1666396739890462770)) (node (node (lf 86322065875085) (lf 128650377510923) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844155546) (lf 9150611993433217990732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769429) (lf 8560054943508725055508) (lf 66526963769429) (lf 66526963769429)) (lf 3187075))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 819740901605031964) (lf 15503646887) (lf 15503646887)) (node (lf 11953940561512599404548) (lf 1103496267847827476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307766132933) (lf 909818390100131878) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 8412580087702768582708) (lf 3288719399) (lf 3288719399)) (node (lf 129206375243971) (lf 7231754255613330292744) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962027)) (node (node (lf 118207768879251) (lf 1035927978913873974) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 9150566947541339553850) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206735) (lf 5682272791614206427148) (lf 15101206735) (lf 15101206735)) (lf 2023543)) (node (node (lf 4228112411) (lf 94568201453612) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 9150611997831264501844) (lf 35738356244527) (lf 35738356244527)) (node (lf 14698569883) (lf 7453340372176197894166) (lf 14698569883) (lf 14698569883)) (lf 3326221)))) (node (node (node (node (lf 155659) (lf 3244315) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 102264782848058) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 9150612001129799385178) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101255839) (lf 909811793030365210) (lf 15101255839) (lf 15101255839))) (node (node (lf 42333143965709) (lf 3178821) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 8486529180390187106332) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1103486373316771876) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1071964470836232248) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161207443) (lf 3539307) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 1026919678603984948) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301387) (lf 74770549047304) (lf 121510062301387) (lf 121510062301387)) (lf 110620845065368920025317422)) (node (node (lf 50029859676187) (lf 1035944469373550603) (lf 50029859676187) (lf 50029859676187)) (node (lf 855784546461073558) (lf 8265123235300205346880) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1744981) (lf 7453250294686092181516) (lf 1744981) (lf 1744981)) (lf 8121032793))) (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185315) (lf 1035944472729141332) (lf 11611185315) (lf 11611185315)) (node (lf 106115691421873) (lf 9150639029324633423974) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 107758045659168) (lf 1859683) (lf 1859683))) (node (node (lf 918828892453732493) (lf 3490125) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064422562) (lf 918828889500385324) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027382981) (lf 1103496269726875696) (lf 14027382981) (lf 14027382981)) (node (lf 62129454243941) (lf 1044946171204403274) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460881) (lf 8633941017687197483062) (lf 12953460881) (lf 12953460881)) (node (lf 8707854107422429315212) (lf 1044909887320424456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584210993)) (node (node (lf 981886983952629915) (lf 123152819290123) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1414164371814629402) (lf 1116998268758130752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106488855) (lf 909804096448970764) (lf 48934106488855) (lf 48934106488855)) (lf 2023663))) (node (node (node (lf 11074117765) (lf 3522861) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 125354527031396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 1103512759717183496) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1044925280483475492) (lf 1876069) (lf 1876069))) (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (node (lf 130304007577765) (lf 7896026217641687826484) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1103496271203270726) (lf 1663051) (lf 1663051)) (lf 2040041)) (node (node (lf 7822230218758660702340) (lf 136349643374603) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6863008549520194945170) (lf 1026920778115612726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695943) (lf 6124985642184786214924) (lf 1695943) (lf 1695943)) (lf 2007219)) (node (node (lf 121506572181645) (lf 136347495825419) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107381) (lf 9150639015030982262860) (lf 12685107381) (lf 12685107381)) (node (lf 1549304248956297300) (lf 7674755343157132083220) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 3227961) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637157) (lf 8412580074508629049372) (lf 11879637157) (lf 11879637157)) (node (lf 14295802051) (lf 1103478675795738646) (lf 14295802051) (lf 14295802051)) (node (lf 9003074085041039229124) (lf 93464394399786) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456909) (lf 3457381) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 9150449850652492824628) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 7305577260705321746440) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458690218)) (node (node (lf 118209782145171) (lf 1026922976333217803) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930791) (lf 1026922977138868282) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206673) (lf 693631312187310092) (lf 15101206673) (lf 15101206673)) (lf 7986798679)) (node (node (lf 1302683) (lf 963869286505037876) (lf 1302683) (lf 1302683)) (node (lf 34638576148527) (lf 9150639019429028773972) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853205) (lf 909811792090497050) (lf 14832853205) (lf 14832853205)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3375389) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1008911879848591424) (lf 11476983971) (lf 11476983971)) (node (lf 12819325087) (lf 1026943867859796064) (lf 12819325087) (lf 12819325087)) (node (lf 1794263) (lf 90165859352608) (lf 1794263) (lf 1794263))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1053928082228723740) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12027736546106338197510) (lf 1103509463061299236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 936859778536783928) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 1053941276368257076) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 1044909887320227848) (lf 112713566560397) (lf 112713566560397)) (lf 16040943847)) (node (node (lf 85231410240267290920763402) (lf 117656804786262) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220062870) (lf 9150566950839874437184) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1531272257522516036) (lf 7674638245168773726220) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 13872496543862660726840))) (node (node (node (lf 2483101701) (lf 3260711) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 1026938372986011734) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953567408) (lf 134699301470216) (lf 12953567408) (lf 12953567408)) (node (lf 6778806307) (lf 936859778536783904) (lf 6778806307) (lf 6778806307))) (node (node (lf 647185) (lf 3244369) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 963864885774172204) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027382921) (lf 134703328297016) (lf 14027382921) (lf 14027382921)) (lf 1621357445551800420)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 9150503894947532996662) (lf 3959857203) (lf 3959857203)) (node (lf 5436465223) (lf 891787498916200456) (lf 5436465223) (lf 5436465223)) (lf 62129454063665)) (node (node (lf 18143888236565) (lf 1035953265466703883) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 9150548943038434689100) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430134423) (lf 1044912086343942156) (lf 14430134423) (lf 14430134423)) (lf 16510730430))) (node (node (node (lf 13221798021) (lf 3260721) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 128653061914730) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 1103489670241091596) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 882796790993584166) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1187857) (lf 3342681) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 819754095744565300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829040083011) (lf 134703731114058) (lf 58829040083011) (lf 58829040083011)) (lf 1630363545429098538)) (node (node (lf 47832446984211) (lf 1008900880973791243) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112869924) (lf 9150639002936354357302) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192783) (lf 7010429357724455305228) (lf 62128917192783) (lf 62128917192783)) (lf 1859795)) (node (node (lf 990895282651873420) (lf 963856092365504540) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 9150548947436481200212) (lf 12953559213) (lf 12953559213)) (node (lf 190221619183642) (lf 693636811892932630) (lf 190221619183642) (lf 190221619183642)) (lf 3227913))) (node (node (node (lf 10268778629) (lf 3391803) (lf 10268778629) (lf 10268778629)) (node (lf 15637815463) (lf 9150503880653881835548) (lf 15637815463) (lf 15637815463)) (node (lf 125908377182403) (lf 134700509626394) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041038983332) (lf 8560226092389193351210) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14027202705) (lf 3457383) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 8265096207105371308084) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173263995074) (lf 675614716802023432) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 15906726117)) (node (node (lf 7896026202252887867526) (lf 1008911876090232839) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307680295) (lf 918839884616663104) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 747674506507845644) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 35736342749213) (lf 98966247964724) (lf 35736342749213) (lf 35736342749213)) (node (lf 11732417495893935505438) (lf 8412724221582542372950) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305037) (lf 738675007189975066) (lf 15101305037) (lf 15101305037)) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1116998270905679936) (lf 15235113123) (lf 15235113123)) (node (lf 1581121) (lf 1053965465624068192) (lf 1581121) (lf 1581121)) (node (lf 1761439) (lf 936839987327189024) (lf 1761439) (lf 1761439))) (node (node (lf 112711552868493) (lf 3260743) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 819749697698054188) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893165251) (lf 134701315194918) (lf 13893165251) (lf 13893165251)) (node (lf 135805189808295) (lf 1071971067906097208) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 837769593765707830) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510062301325) (lf 747672308692598792) (lf 121510062301325) (lf 121510062301325)) (lf 16040943791)) (node (node (lf 120407194837147) (lf 1035947767908483083) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023607) (lf 9150593972437638709312) (lf 66524816023607) (lf 66524816023607)) (node (lf 117112149942421) (lf 936825693676175372) (lf 117112149942421) (lf 117112149942421)) (lf 16712106216))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 1117010365533585494) (lf 15369347237) (lf 15369347237)) (node (lf 5033730115) (lf 1103478674856214536) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 127550328864800) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 3391829) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 1008900882047959084) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15637979273) (lf 16442392632) (lf 15637979273) (lf 15637979273)) (lf 136904835916005)) (node (node (lf 117110136316053) (lf 105563317338119) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 8486466144289054965814) (lf 12550840499) (lf 12550840499)) (node (lf 7449731143) (lf 8560199052099731406856) (lf 7449731143) (lf 7449731143)) (lf 974899)) (node (node (lf 1279039888305635348) (lf 1053968763756265483) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911211163) (lf 1008918474234003532) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108003719927611542) (lf 81367618813972) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 925793))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 9150395794262824747036) (lf 12282290339) (lf 12282290339)) (node (lf 55530505150469) (lf 1103475377126588436) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108474425541) (lf 91265371144230) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5435957261) (lf 3473755) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 7527136372163099492404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 134705744511064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407546245291)) (node (node (lf 10256777044238822162438) (lf 1116987273641295883) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 918836586081779770) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078771728) (lf 7674512144379207122956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2040053)) (node (node (lf 2214846491) (lf 85772108431388) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 1008922872280514644) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 909809593067438102) (lf 14832853195) (lf 14832853195)) (lf 3178765))) (node (node (node (lf 10268844169) (lf 3522875) (lf 10268844169) (lf 10268844169)) (node (lf 15637717129) (lf 9150539909450900865052) (lf 15637717129) (lf 15637717129)) (node (lf 15369674949) (lf 134701985955872) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 1071953475719856176) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 3260777) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 963869283820683316) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 6493947543058389352456) (lf 44535388921869) (lf 44535388921869)) (lf 15906676909)) (node (node (lf 84122707067016) (lf 1116998268757737479) (lf 84122707067016) (lf 84122707067016)) (node (lf 93696104730989123407855638) (lf 8412670166292385923136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916739) (lf 1044912086343483404) (lf 14295916739) (lf 14295916739)) (lf 2023639)) (node (node (lf 10625756967207516225564) (lf 1008906382290452534) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691405487) (lf 9150611998930776129622) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738461) (lf 792718202718519322) (lf 14832738461) (lf 14832738461)) (lf 3162391))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 963872585039921210) (lf 2617548835) (lf 2617548835)) (node (lf 12953575607) (lf 1008926170815397978) (lf 12953575607) (lf 12953575607)) (node (lf 15101288607) (lf 855768597501820954) (lf 15101288607) (lf 15101288607))) (node (node (lf 352267) (lf 3309887) (lf 352267) (lf 352267)) (node (lf 127554490237064) (lf 9150566931048665137180) (lf 127554490237064) (lf 127554490237064)) (node (lf 125907840311429) (lf 16442392608) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643271) (lf 909834881834975288) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161191059) (lf 3441003) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1008905280094470196) (lf 16040452263) (lf 16040452263)) (node (lf 1495237412451287052) (lf 8559982879317617229832) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856929871)) (node (node (lf 10268868744) (lf 112157702848523) (lf 10268868744) (lf 10268868744)) (node (lf 135802505322663) (lf 8412679173491640680512) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569923) (lf 747674507715854348) (lf 14698569923) (lf 14698569923)) (lf 2039929))) (node (node (node (lf 1335443) (lf 3293473) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 963886878691082324) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592289) (lf 9150639028225121796196) (lf 4362592289) (lf 4362592289)) (node (lf 6510223393) (lf 127550328602656) (lf 6510223393) (lf 6510223393))) (node (node (lf 774704907479523460) (lf 3342667) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 8633941012189639344172) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15503909063) (lf 1103509463463952426) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 1044942872669519940) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460909) (lf 8265006136212335362102) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 909801896486043656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856913489)) (node (node (lf 120409073868947) (lf 1035951066443415563) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 9150620994035402981440) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002017000365523092) (lf 8560172032700990390284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1941693))) (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 123155503775840) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235326147) (lf 1103496267042521096) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 936838887815708708) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433745) (lf 3359063) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 1116987273641852972) (lf 95119232770189) (lf 95119232770189)) (node (lf 127556637982856) (lf 1103509464806129726) (lf 127556637982856) (lf 127556637982856)) (lf 16712016101)) (node (node (lf 6641530511650192507012) (lf 10201653360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 5682263784414951669772) (lf 13893198023) (lf 13893198023)) (lf 2023669)) (node (node (lf 103914386186389) (lf 1117021358502264843) (lf 103914386186389) (lf 103914386186389)) (node (lf 846779546229620890) (lf 1035940071998275660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1549291054346977364) (lf 7453277320681902964756) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3195139))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953940565910645915652) (lf 1103509461987557396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307766132901) (lf 1044926379995103270) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436088337) (lf 3375461) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 8486367063997741006900) (lf 4228259887) (lf 4228259887)) (node (lf 129207314784459) (lf 8559919828922833928200) (lf 129207314784459) (lf 129207314784459)) (lf 131407411765419)) (node (node (lf 100615985504407) (lf 1035927976698888203) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098981675319459988) (lf 8486511182484352008250) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101206733) (lf 6272568601973985820684) (lf 15101206733) (lf 15101206733)) (lf 8121147495)) (node (node (lf 4228112407) (lf 1116987275789402156) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 1035944470044786772) (lf 35738356244511) (lf 35738356244511)) (node (lf 14698504347) (lf 909809594007109654) (lf 14698504347) (lf 14698504347)) (lf 3162383)))) (node (node (node (node (lf 286731) (lf 3277083) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1116994972370796602) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 1035947768579670106) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843407) (lf 1044919782925336602) (lf 1843407) (lf 1843407))) (node (node (lf 42334217805837) (lf 3195205) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1026906484464451612) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687883331) (lf 1103489671851704356) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 936857579513495608) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3162479) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 9150611980239078457396) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323595) (lf 891787497707929608) (lf 130306155323595) (lf 130306155323595)) (lf 13503521126143666798638)) (node (node (lf 32437539397651) (lf 116555749425163) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161190) (lf 8412697187890150195264) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48933972369477) (lf 765688908372852748) (lf 48933972369477) (lf 48933972369477)) (lf 8121032761))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 116558434009172) (lf 12148056227) (lf 12148056227)) (node (lf 106115624304816) (lf 1117019159479058534) (lf 106115624304816) (lf 106115624304816)) (node (lf 6913040483) (lf 909835981346619424) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828892453707908) (lf 3539277) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 15637995717) (lf 134701986283568) (lf 15637995717) (lf 15637995717)) (lf 66527500755045)) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 864791191529979958) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898083468) (lf 1071931485487300616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856716849)) (node (node (lf 981886983818403986) (lf 1117015860944044039) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814563866) (lf 954875278705459276) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12618104419557713788998) (lf 8560199054298754662412) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16577847487))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1117018062114979940) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 1103463281961631756) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 765703199876530214) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695903) (lf 3178841) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 8264961099116549947444) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081294923) (lf 134703462678598) (lf 50033081294923) (lf 50033081294923)) (lf 1925227)) (node (node (lf 7822230220957683957892) (lf 85769423388683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1035927977370370102) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 6272559594774731063308) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 846763051944411276) (lf 774704908015599644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107373) (lf 1117004865827897420) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 936830092259754004) (lf 1794139) (lf 1794139)) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 3277113) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 864776897878818844) (lf 11208532105) (lf 11208532105)) (node (lf 15369543875) (lf 134700241190934) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229092) (lf 1044928579018096682) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940557) (lf 3506533) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 918833287546896436) (lf 7449468971) (lf 7449468971)) (node (lf 981897982156300482) (lf 666607517547266056) (lf 981897982156300482) (lf 981897982156300482)) (lf 1071986469458493610)) (node (node (lf 118209782210711) (lf 1035930175722176523) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930775) (lf 1035930176393625658) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008921229322190992) (lf 7010456379322219577356) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986798647)) (node (node (lf 12819095703) (lf 1008905282778824756) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1117009263874408532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 6272631660065350516762) (lf 14832853197) (lf 14832853197)) (lf 3293455)))) (node (node (node (node (lf 548899) (lf 3440925) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1026926278358106176) (lf 12013854883) (lf 12013854883)) (node (lf 12819292335) (lf 9150612004428334268512) (lf 12819292335) (lf 12819292335)) (node (lf 1794255) (lf 91263223513120) (lf 1794255) (lf 1794255))) (node (node (lf 112709673787525) (lf 3162439) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 1116978477548830748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12027736550504384708614) (lf 1103478676869480486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941383) (lf 111056580591672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 29139004465171) (lf 3342703) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672337) (lf 9150639001836842729524) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793849485) (lf 1071931485487104008) (lf 121509793849485) (lf 121509793849485)) (lf 131407411994831)) (node (node (lf 85232590831888008332066826) (lf 1117010363385823243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 8412724209487914467392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522515988) (lf 8560081960708442816524) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 136905708437736))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1035945572240769110) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953551024) (lf 1103472077786349576) (lf 12953551024) (lf 12953551024)) (node (lf 7181492323) (lf 1071967769371164704) (lf 7181492323) (lf 7181492323))) (node (node (lf 385035) (lf 3293521) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 9150548925446248644652) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637995657) (lf 134703462531128) (lf 15637995657) (lf 15637995657)) (lf 1621361843598311524)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187619) (lf 8412670160794827784246) (lf 3557187619) (lf 3557187619)) (node (lf 7449747535) (lf 8560181037701221892104) (lf 7449747535) (lf 7449747535)) (lf 7583965233)) (node (node (lf 18143888236557) (lf 1053967664244621323) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 981896876469731404) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577650887) (lf 5682272796012252938260) (lf 16577650887) (lf 16577650887)) (lf 991345))) (node (node (node (lf 7231862348606289805445) (lf 3309873) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 1117021360649863274) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530505150531) (lf 1103496267310956556) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727339044) (lf 891803990382542886) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1140957193) (lf 3359067) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 9150404814656219037748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 58829979623499) (lf 1103509465611436106) (lf 58829979623499) (lf 58829979623499)) (lf 1630363545428901930)) (node (node (lf 47832447049751) (lf 1026915279751708683) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387139475112869908) (lf 1116992771199991862) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192781) (lf 7231790286609372577804) (lf 62128917192781) (lf 62128917192781)) (lf 1859763)) (node (node (lf 8117414155484147122316) (lf 1008892088639291420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 981901274516242516) (lf 12953559197) (lf 12953559197)) (node (lf 190221619118106) (lf 8559982887014198624278) (lf 190221619118106) (lf 190221619118106)) (lf 3260681))) (node (node (node (lf 10268778629) (lf 3440955) (lf 10268778629) (lf 10268778629)) (node (lf 15637733513) (lf 7896161312436369653788) (lf 15637733513) (lf 15637733513)) (node (lf 14295867589) (lf 1103509462390210586) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 1044928579018358826) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248239752) (lf 3178857) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879702699) (lf 954862084565925940) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173398212802) (lf 8559964864919107715080) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15906726093)) (node (node (lf 7896026205551489900678) (lf 1026926274868150283) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 9150503900445091135552) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 76969572302860) (lf 6107619411) (lf 6107619411)) (lf 16712130775)) (node (node (lf 53330676293661) (lf 1116991673835913268) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893667069982) (lf 1008923971792142422) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101304989) (lf 747682204297248794) (lf 15101304989) (lf 15101304989)) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1008918476918358092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356228145) (lf 9150639026026098540640) (lf 35738356228145) (lf 35738356228145)) (node (lf 1008926177661403294) (lf 93462246801440) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 95118293049477) (lf 3293511) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 9150404810258172526636) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430036163) (lf 1103509463195516966) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394310) (lf 127550328864824) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801122309) (lf 3424627) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333661712) (lf 9150422830154240180278) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130306155323533) (lf 7453232278088559411208) (lf 130306155323533) (lf 130306155323533)) (lf 16040911055)) (node (node (lf 102814874558611) (lf 1053962166686400523) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023605) (lf 8486529200181396406336) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510330671253) (lf 76971719983116) (lf 121510330671253) (lf 121510330671253)) (lf 2007277))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 1117012564556841050) (lf 12148056197) (lf 12148056197)) (node (lf 5033746499) (lf 134699301666824) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 747687701855387684) (lf 15369789603) (lf 15369789603))) (node (node (lf 647215) (lf 3424597) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 9150593961442522431532) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15638077577) (lf 134705744511032) (lf 15638077577) (lf 15638077577)) (lf 15638257893)) (node (node (lf 99516339626117) (lf 105563317338123) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 963870383332311094) (lf 12148170915) (lf 12148170915)) (node (lf 14027448523) (lf 8781559980984648679432) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 1279039888305635340) (lf 126451354222603) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 102816351084699) (lf 9150593979034708475980) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348821) (lf 7453223277486374420500) (lf 53332287348821) (lf 53332287348821)) (lf 925761))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 7822239228152575868956) (lf 15503515811) (lf 15503515811)) (node (lf 55531042021381) (lf 1103478675661520916) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425509) (lf 1044926379994841126) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 2214731785) (lf 3490139) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 7822284277342989189172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291233317385788735498) (lf 134706147213400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130307900334251)) (node (node (lf 10256777044239291965446) (lf 1035926877187244043) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098981675319574692) (lf 954865383100809274) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12396716473473078755344) (lf 666609716570521612) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2007269)) (node (node (lf 2214846487) (lf 1116978479696379932) (lf 2214846487) (lf 2214846487)) (node (lf 7084401006900703232156) (lf 9150593983432754987092) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14832853147) (lf 82469278122006) (lf 14832853147) (lf 14832853147)) (lf 3195149))) (node (node (node (lf 1187977) (lf 3162431) (lf 1187977) (lf 1187977)) (node (lf 15637815433) (lf 8265105201110486532124) (lf 15637815433) (lf 15637815433)) (node (lf 14295801989) (lf 16442130464) (lf 14295801989) (lf 14295801989)) (node (lf 65427989127207) (lf 8560199074089963962416) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812127763) (lf 3309929) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 9150548929844295155764) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 693629113164054536) (lf 42336231399437) (lf 42336231399437)) (lf 15906480301)) (node (node (lf 84122707067016) (lf 1116998269764829248) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015642841255) (lf 8634031095177303195712) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916691) (lf 7010501415318493364236) (lf 14295916691) (lf 14295916691)) (lf 2023607)) (node (node (lf 87046201075363972919820304) (lf 1026920780799967286) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405471) (lf 1035945569556414550) (lf 106115691405471) (lf 106115691405471)) (node (lf 8265136760400524181660) (lf 855768595756941338) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p41673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x376c1b78e589bbb0ddc1b68ddc914f2224453480992662022818c08301b60adc01d8090a05f00a4245502d83da407a815c7bf040140a6015848aa04f15448055025894e16f27e3cfc7052d408e5a18b93073a304a3f6c54d0d51094e02e825281831fb4060502181ea1504069501f81ea40762a180d2a0370c9406948339066220a3fcc9130ff14066397855aa02f108c0fc5015810e3efa809c8970fa140463de831c9fab3f54100500f887e3fd27cecf9d01813da61758f68a01b03d47cf50079132229649a88a49f3f0bdc06947e780b201be06087e712661f440378007126d226e0608f9f02b51fae06087e70fd624cc49387d11136401c249500b80ca0be4069407380e63f04100500980b2401e004806ea00b0ddc7be500386ee3efa800c031012920fe3ea883e9fff038429c87ca9ffb14cc02c843f09293fee02c84949ff322c42ad47f18fe203027fbc05902b53fd636884de9fe71f5445a47cb80b21f2a7b6c7e7018124de7b68252923b24dc48e87449fcf01647f34ff1874e0fba7f7c7d510a53fb67b080729fd7037c7f4c05900e53f9e01a806a9fcb037c1728f7c9fc7016401b806c9fc3108c18e4f7d80b23eac471883704a2004c0038f7c9f5701643ec88051f553e767ce8256910b244c4424f7f81823dfc1004fdf9f4620327c3c01901823e1c3e3484391c6210a448c9271121228644488a09023238c4084fdd9e9a3f323f4c7e901813e261d380c11f12065276cc0c10aba3b643f34fdb9f8207e27ecc05901ae02440368fd78faa1f82148c0870521217649b885c90eb24dc43a4fd59f46208a7e9c8b911121f927dac0ed05963ed246cc93711b13f467d1883e8fdf1fbc06048bd926e22f27e7c33506ad3bf619a83ac907720ec77e83189067249c4198f689f9b0cd41aa47f58fea24d43e94fcb8a8a034a3e6c0eb0f993f260c98fbd866a3ef27e3c0c11f0e20f27e2c93310753f0e49388329f83208c3eac9270fa93efe02d80c11f3e05827dec3551e820eb2439c93910e53eee41e88510635217642e83548fbf24d43ef4f639ec60c6a7dcc6571ee71d147b988e69f6f03bc7dac04d014d3eb649a883c9f3b3e744194f9980ba3eb2417c0c101261f9c49987dc8f9b010c05347c5905e20dc3e287cd0fa2227c7cc4fb38fd603023e5c0c10fce1fac3e287cb0fa2226c7cccf9900dd3ec6493889a9f5f20dc471889e9f5b082c129480180b6038406087e70fd61f143e587d110023eae035800502b13ea604883190fbe214649a88509f4f14fc0694fa59f3e03027cdcf9b01813e8e49388009f4303942148f649f3f20047cec9270fd53e6e3f68ef302b1215e3e688569f33002424a47fd92661ff27cbc05b006a3e5606f8f9380d63d860608f610fa1203e489880e9ef33de44174f9183c605627c7c30507253e3621483189f1724cc417480b926a202a44bc933112d3e264058f87926a1fa27c2c81f03f53e0e02e842904a207e44178933103d3e060fc80c11eff3d8440f48039006244c41a4f7d82b201ac7bdc7fd1ef324cc3e84f7790423dd649a87f49ee724e448d4f718f9a20da482c93712093dbe07381f89edb20dc06087cd0fdd3dae18082a89ed3082c1284f67821206c27b2c3191ec703044278f6192661f9a7afc27b086d3d7602580a69eb709045e44f598ec211dc2fc85a09e833d0443947998ec21e6210bc21704321d6a7abc3d71e393d5603f84c49ea701ec0c24f5182d60e4a7a7c19303793d364958f4b926e21727a4c76306760d827a3c7791e753d16776802c90cf24e44334f438ec215e42fd81370b453d0649c885a9e7f1d8419e813d06c13cf62ba85969e771d743cc491f923e1d1279cc817117f24b445f48d791ae24e440a4f378ee61ed279ac5d5075a3cce46f88e510f53cc645d8f2f9272235a796c19307611f3e2d784d71196174c3e788da9e571754794c74511b624b448f4f278b5e22ec463c939118d3c961e183c506920a9a42fc92d10bd3c8e2bb85d49e43009c014864a9e3b17f478e4f1f843a0c0c1534f1d81360752766c7491d993c6e1eb87aa9e330c041524f1785fe0a9a78ac5f90df6120c2924f1388c6006444689330f853c463af866d0f4a1682787c5730b293c36108820f078d3c2e18082a6858b083c16282a49e1310041e14f078b7216cc0894f0586ba04140a34ed588923b52781c547089213da5e4c76307a60d7a5e2c101028d2f065e08bc397861ab43598bc897872f3c3578bc697832f145e186b117813c0618d8eff905e3bf6499884e9df70f3c1e34ef98a9a07c42dc861e90ff24cc43f4ef787aa1eaa77ac89d1de7244c401468d8d0e1a343ad4ef1879a0cf41af4eef819600b2776c21104261d6a775c54909ed3ba62a880d29dcf041c2c54ee58bea14aa771c7750f353b863be8bf89dbf17d42974edd95560f3c5ad479d8eba1e7276dc75d0ee61e6276cc93311613b5e094823300593b562a384ee9da718a43d54ed18886142c29f84ee846f092c11b802c9d9f17f41ee87aa9d9b0f5c765c5fd0f553b2636e8ec786060aa2762c21505493b0e26b86d691d324dc4744ec18bea1eaa75fc7590ea207a40f583909d7b135c2ec4ebb8d363ac275cc5650ada034a75bc11103553ad675a8bdd0b822fda75ac5c30b8a2f4a759c57d0afe00b2758c21505fe09aa757c5770ba5) (q (ReplayFast.packedGroup 6 0x442e044853b11c944267ab80d2a20f1e9c3d48524a20b013c0545103874e0fe2880c4f309ee110c76f50ff8fbe22626cac0e301ae03846ca50fd887e43a287dc1bb012143e6173842307dd43de01b90f581c201b2879c6410dd543c617384230fde221c1f750ef81b613fc01e8094a1db17dc0ec50eb806e43a624a90e7a02601b2872c043015137966ed8de49d070ddc1b98e82a1c7183c30280d3004206aa870c1e9021206a286fc6ff0a5943762f28eb6a1b71df43da50d986de0562844c091211207ea86bc10f067a06a286ac42303c201aa869c1e706ee0562868c18702e1433e06e803d0a02025281bc6f5206d40f6324903c8d2f00a4082810709561a4634886970eb54336325875aa19717ec3d5444d89561312225c44d08961d6a7c4c08705da3e22864c3db06bd3f1e04382ed074e3f1a7bccf7904a5431e2bc85a0a09b0b3c82650c5921e236c2e94fd19fa20a5a861c5750ba5430603380d2a17f108403550bd85fa1ed285dc2071fce3de412850b986760d7a85bc54d095542d603181ef01a542ce0188501216301b4857cfd7012542b63ed88b90ab942ae0f88170a1531bdc3784f858ffa3e12853c63b0cd942961b68f68a14718bc32c50a181ae427e018806ca13b0bbc7d9509b8b9e066284cc1f30835425e07682cb065d0ffe1ff80d2a12b0bec0f9901ea0ff07cc83f509382920544082835ea12315e47ac508f8c461562846c43b0925422e08081789fb707bc0318fdaa1131f7c4105087806206dc035508586e63e42841c253002e1252840c38907021d6a830c54d20c141fe1848ee8a0fb1fdc3f0507b9fd23fcc2ac50118fae1f644128857202208027e0c6231fd23f040fd5049a0923da283cc335075541de2808092a0eb188c0fd451d83961eaa0e6c0ef039a147405450738eba1eaa838cfbd02413c06172867d0e523c04129506f91ca3e127fcc8e51ff141b643e8744a0d7194c11550698b26048a7efc15b1fbe065a833c623148d419622084aaa0c712cc14450618b7212aa82fc5ab20bb19dc255505b8bf21eaa82cceed0499415e03690559ef23da2829c7c910b51aee47d86baa0a310ec24a504f8a8212aa826c51f0155412e0f7810102e1412641a886f0741411e1cf89f4a08b0c2416cc54f01a50b5616c87a705a93eee1718fbb0525410e4588558a04311e437d8ecd0cd9403e1d2841d083540063ea8fe89fff1f540364ffb83ba06d4019806a9fef03bc28d80aa9feb1be416d483b810e0ac4104883a9fcb3dec036483f907e01b27f0c447088a1d6a168c2d305a13f660368f7b1f213e5e06d803b056e3e5a1cac39502e53ebe31e802c872b1e141c7438d871a1d4c1ca4fa99f5e12527cec79307453e0e0728f8280e70164039483b85c620ea7cbc0831f5124de02e89369edb01747ce4ed781123ffa3e2c05f0f8924e60ef8f96926b04e476b493381c61562496c2e71fc1249e0448ff4924b0224807492381063f6248fc067204124660ef8ff6922f077c7f249158a6a3fea489c083200101c602c807080db01640364195810a0652128c05d04a1025604180948527021c1494197810a065a0ccc0850331125e02f8496892b017c24a40918106024226ec08909b9124e02f84928937017c24d449980be126212ac05d04a9096602e825884af017412b416180b605820adc05b02b5057602d815c82bf016c0af415980b6056226dc08909b5024e0418092852f021c14b44df8112137a14ac08705291e5e3ae8796921f24b448f48f3925a23ca465c92d119523ae49688ea8033249c00c48fb924e23ea468c92711a121b6493886c905b249c41647f7924e1fda472c9331ed91f0e49987c2914724cc487488b9266228a43ec88b10f921964458864909b222c426481d9116207246fc8e511bd233647288cc9187239446148ad91ca22b240dc8e51035242648c890891eb246447a48ab923222aa476c91911d91f2649c87c8920724e448148899112245a480c8891201235644488d49173222445c489591122252471c8e3122923fe47188fe90e3238c43848d39226234a437c91310dd209648988248f8f24d43e3488f926a223a415c93510551d1649287449243248c3a2491b92421d123e4c91b0e8900663e480188f8f1f1c00c47c38f860062035c0df00b201aa820c3a703ca0bb41f74f6980ba3da27c8c0ff00b63e4281fc1dd207d1e663bb87989e7f0f3479f4ee38eba3b8a782c0511e0919be3af866e86c71d8c1b143658ec60d9275dc0651d7509ae032826a8b471d842d1417180c605c20bbc06302ed05e6031817882eb018c0ba417380c605ca336c75f0cd919d63af86748ce31d7c33846738ebe19ca2d4c7610b5116963b085a48b431d842d045a78ec2169a1b0c76306c10d9e3b1836686bf1d8c1af479b8eba1e6a778c7631de13ac60328eb085a30b443d54fdb86123f2a41dc83b052501ae7ed806aa07f021407e81b5032901ce3118072a07b191c016503b8dee1eaa81cc8611093246442450378c761bc20e8c6fb0f55073e0e887a9039d1e5e3bb879690a30b9c0728423063120f6428883c910302140f283a705e2082c1bb8297107a24d444083f8a06b1ef41004ff1900a221c1fc44ab80ce12aa443c8e3110d20de0708f7c90670bc402e81e510663fc2408c811106d40ce3d4842e9bbb0dcc7be4ddb9bba) (ReplayFast.packedGroup 6 0x3ffc45a523d8e2e190434f523b8a2a48e622184eea46f031430a81789f0307842108f80a46b03f40dc8196a4671dfc3da523185d2036c7d9522f8bca06c2765c3d11d9548b60f180ff02c148ae2c1922988a21d6a913c5e71da948961758258a447079c0b0522189120144339521fa42e1d6a90ec3dd03aa43b490dc103036148665d287151751485e2a586e308a213c290acec323eb242446e49959206216a39dc7670ed21dac3b2873b0e721ee43db87bb242a242c46f92190c162cfc5c4899517fe101c30286110c1e1ed45f887210e2a17542e980d31802062426684d7176647d45408193242e2d8290cc9ab18322d245fb8b9b080e185430e861b0f6a301c39087150baa174c0698c1d0312135c5de8f571512064c5b4921786860f2c1e15215a42a26ac60c8b4917ee2e6c20386150c3a186c3da8c070e061c8438a80d3183a1b4c36a84d7051a2ef404e8abd051e456c5b452158c162cfc5c4899517fe101c30286110c1e1ed45f887030e421c540698c010da61b5426b828d1766027455a828f16c2456e1e5915aa427216c43287c91262193c3ca521193e2276408e8a2a9e570ce40c98f2aa41f175446b81bea41b0f2c3d5520b8af248263c2875aa09f131c82784caa40f18c432a52058e761cf48dd52038f4e10ca2c8c73f0b221962900c7a70f4a07540e9804b0155451631d9037228a1baa8ffc4e70a59479631c91e4a3fb22b4477513d8c6244f436951fb868204c41b251f98e0a18dc36951f787ba1bfc05282daa3eb17d42b5809b1e3a1e9c29551f388de120401651f18102060a817c01b205d47be02780aea3db393c72c86d11cc147ae3188657227344e447851e984720b527bccf7900d9479e32087150de5479635f866ca3c70f843da508783ba421a8f0c43f1f0d477e3a88f3aa3bb159c31551db9242476646185949cdb0a3c73651d7918624828eac5fd0a5536f604086c5094e131a6ddcdbd1b7606dc6a951d38cae47464768860a39f0ccc1ab50258f0240928e6c5f31379472e29d8d6f8e22238c3f74d69899e134c7c34d659aca35a41bb8d6ea3933d2c7e651c78c62195a8e2c4d70da5470e318828f0da9470626b85d29b7336dc6a281b71b7146fe318828f237b135c36c51bb8b2e46e61ab91b790ca23128dac5771d7946ce14783b10daa46c64848878a35f23b432a51ad806243f629c90fca35709e421b49b58ec626d28d4cfff10453f5e018806d1fae244a8d3c3d708611dde3bb8f3aa34b013c055421b843608743ad51a3810e0b8c3f751a1a2760f7405444df8a7210fc24d900709bd467e07a856ea33b14ec21f86830935466e09c8366a33303b416180aaa32f07ac1de81a8a32b0bdc1609193841e0a928c8c6310cb1463e27e84fb1aad46363dd87bf1861462e3df8c12a313439c249518791aa1f6a8c2c53521ce12628c1c03109fa024a8c0c051029945fe34d826aa2fb1b4426e5069807e41a28bdc30101a545e67818ed522ef1bdc37647f58b261fd40365175821e0eec30a81b0a2e703ec07f8d468feb1fd4091451f8a3e15ba8b8c10f036145be3e387d29137016c44d516d80aa00b28b5c6430f061d6a04ec32b07aa1bfc04e82da907b0b8c18c883d052145a6171820905620a4a8b3c53d0cf612528b2c72f0639458e0f4810902f13e960ef8fa502bd458619d83db06c1457e1de8f18859f0b3c8aec0ed0155456e1fd8343078145662fe80a503b1455e8ab8436a28317cc8a05157a12a18aa8aac62f0cad454e2b985bf0b2d3ee63178fb8a2a304d41b0514f8be61eaa8a6c5f30b41054608181a88297054400d814aa2971d5433651498af63d628a3c57b0b41451618182c4a28703bc2b751418c5610dc84a8430a27f1b243cd513d8caa23ac483513b81de02aa89cc86506a944de46e88ab0a0d44d62f6857b0b4544ce45e88e90caa1cfc2ca51318af6169a897c785072144b623e91158af216927d7c47d0b513a0e1e9824106cd26fe48486d8937b15e42d149b587a61eaa4d3c33b06c526761e98360931b120c3394985853e3bea4bcc8bf10ed25be31d86ea92bf0204265495988fa3c42363c63f0059176e31f8fae8767176c4df8e83134e1efc1d989788bb726fc4ce88dd121222ac74189a70112020c381912b137a44544c2850708aa25643d285f3131a116c4da863b0cda1b1c2ed4959933a23744848703225626f44ce88dd137e238443e884912be25bc37c8958a22b26fc4ce88e110fa23744248e83134e17d437b895f810a020c043912d0f56257c4ac82bb062a44544bc495f810a021c1e783d912bd44b63ae85da92df2674470887d11ba2124041808705760c2c18a897912de10d2895c089010e1b5a894c3cf0f55449e0a18364a24304dc2d1499d9d06269c89086051339449608e81c0a247213415e5121810a02242eb511f853e1bb288ec3010589446e31d866e92df021404383e1075e10044b75119853e0f0288bc8ab11b944561e583d312bf25bc4af9113866a0ec2741c7bd137d398e10782a69387022404189c29bcb022404391109bb70c9c21749c38aae14124c9c7b10785259e6f28ddb1d06398a1d9c3b30ee6176e3db89c28767021404480870f6a181430583e1080e10044ce899312ce25bc2bb833907663ccc2ed51118c621b62887c5750bb1443602e889f1f623dc47d9800f04a5))) (q (ReplayFast.packedGroup 6 0x3b8e0f692a89d8b0f6c8a84e4180724a826fcc5fd24f137ce35691549bdf0c1c8bf4d7381de46824e2c0ef209926de1e58f0893530cf4977496f8dea25ba4d2c1ed245d0b1618082c492db04d48b0495383da43720e6c04b039922b63728f1e8eeb0bfc7624315a5fe1e9404280890106021c18a89530eea1be437a895b1372089c15e8845109621cc45689870a0e25c422a845b131e26944b68d8d1ae6360436e82a3077a093402885a70ea21ed24b6c9a50eea254c37a89b925fe0c540418089010e1be44ad8227057a2114439898712e23cbc27c808512da37e4720804d015e175c0d189a092db26943ba89530dea26e497f80830112021c37c895b044e0af44228873130e25c479780850dba0a8c4cf8df3077a175c4d08f3712da27324d2c77512a61bd44dc92ff0106022404386f912b6089c15e88451e5e021437089a51ad6179c2eb89a0934b1dd437089530dea26e497f80830112021c37c895b044e0af44228873130e25c479787a7010a175c4d085e71bde3c344cfc04d0499266e22185a693331a0c3e24987810a021c889477592a6271497f89530ee925de2a8830301a525563a987b48eeb0c544aa84f9010a02244ad87010eea23742eb897713411dd60448083010e21244558909057a141c36c822108aa18b431b86710d820eca35ec7750d7925de4b68957139925b63dc8605135925563d280850112020c37e89b91bca242c45688df0a0e175c22a845b1342451c4c74953a5fe254c4b68085011225542eb899f0f7a261a4aac96d062a1e94044808311ba22ac4cc4953810a02244a985d711ba22ac4cd49538dea1be497f896d0106021c4cd88af109a1ef44aa860512ee260c4a9499b8f4a4bfc18a8083011225b44ccc9c312aa14142a9862a93171e9431549878c0a25524c1c2270579255618a87a50112020c04389a90df21bd44aa89a5044e0af4422884b1e5e22b4283845508b6262c2d08085011215c42bd85d9133125de98289a492db0c544b680850112020c04389771bca1b5c8fc86d907661cfc4c187bd0e56269428286051152266c79785d893071dec37e93030d7b1af43cd4977862a0224041890b115a14142a987b713861e9476d862b136525b60448083010e25b436b890d1216213445692fb057525b6041808712da1cb415d496d8112020c42588ad0e56141218ac3150df6261c3db898912af1b243ce43159dc61e9c0428083010e260c37f86f712ae26e44db930705760c2c18a897725f2243443e842f07c210041d7896ca60f02140448087108a3cbc48186d90f7a1cfc4d285d9260b18144cd4ee38106021c7719305130e1bdc4e2895b22473794113912312194c1637f89869dc73b8c98286ff1db61edc4c44ee38106021c11382bd108a240c6f28ee30c5e0ecc3db92f7260d3b8e0438083044e0af442289031bca211c47586570d561ab435983b31dc64c1e4e386f713114c1676d93038f6e2572980c343071d4bfe4b087b71db6258a97ec45522994bee39b8504a5f30224043872d0dad4bde3618ee2a5eb10043da52f3880e48ca978c3e124654bbe1e683c0824b164c09247eb8fd6000c0089188a5db0f0c1e483cf1e3d4bae3ab86a4a5d318ec37a866ea5cf00cc86a52e58876125a971c17725c3422c0c352df81de02b296ec2b110a14b6e2a583030dce1c8a3e2d0e90f8948961059224a5b301440a752d79d323a8c3688e6ea5ab116c8c852d38be6168a511ca4d1446116c51752d18f0618e434f49238062248a917c111245d4b3e311855ca59b02fc05e82511006057a965c20705e20942872c0eb21c94b26022810102f60522963c1ed02a14b163ad8fe12587191401652c1887a13ec26d4f17842a3c5a95fc2f106da3db295ec6f70c8e139437550bf83c242fa95dc6a30d3e0e2c3c08178a573083413552b7853e0b5a76cc7351db1490e3419242a56b17f40ec52a783764a9a959c5f90b4d4ac62ba8594a55f20c412952ad8366465a955c5cf0c3d4aa62f381aa858b0ed416248438522210c8d152a7856e0242952c58d02454a8e06f806c83eb07d418c52a183764a823e3c08704161f1a950c0d901254a7e01c81b902454a7627f8092a0fb00e406c907ca53719b494cc7550b4d4a5e1bb8916a52b0adc04a5293840e0942948c3d10355244e27c8912a51f082c49b528da3a2196a7ccc2eb1f314a2e38a90f2a513037c0188fd8a50f077c10049b18e2a1ed24d5cedb13621edc4d552858f2a1f244945283913a3ec47798fb3001a056a940c6390cdd401617890048d4f3d2c1ad46a38d4e1d3c351527f8dfe3bda83ec1bb20f949f63fe8158a4f7139c37552798dfe02942975277840e493293ac43f09b549ce113865aa0fb024c83e8122a2df45bc03650e9802e001c874525f87a2497a938c03700da49be232888f0fa549b63178654a1ff43fc049526b8dfa3bda934c6fd0f5543ae21d90eaa4cf414c1aa5139a2724552932cfef0635498e03380630af216f2930c259100605823bcc7790f3545661ee9158a4bf17c40d181d2a4bb100492dc3cb086521ae466886aa4b317c43d55257a36e3f3a92ac06700ca494e31c86a4a4a31f5c44e90090925493e37386e90d3d43e60f090f8a49b0b9449b47c58f8a094a925c10f020a074a924c3cf0785491e2f881d8a48b081c921c2f304a549062fd85a0a47f) (q (ReplayFast.packedGroup 6 0x11542668526a8d304541108364a8cf17ec86354658c621b5281cc227057a40e41ad5463909a23c2a30c22723d5517e2a4861ea8bb152c91484f6a69715849a5545ba21e51668fa86d285b3019c16c54578056162aa2ac5992682481a9d5c22727494c7626b845b25624c74460818912124eac1e354519e160f1c0139450a8a7112c25554518056162c10d544f88b64ac49a0865aa89b116c8ec4b738f762dca8ddc3330aea46eaa25c1d303aa5126025814ca88f1db4a22c57323b5510e3b885b0a883034418190db0c3d50fe3bd87b4a87b160c9b3543b8a9213caa1cc2410ce150de29f84f2a86b3cbc2ea5433827e092c1b25431a3e619b2a09c4810ce123d62a484f08d0b24bc47a8684a823504c58453738f725042792d3731e4950be25384c8a85b083c9fb542b8c7219c29b6c4a726d950a63c184a70d49509e20091a6a84b22ac46054238f4a074aa10c5750ba9507e2ba8ebc9647090c33a4ae3873e2c8a567cae3073a2b3aa0ec47928371b2c33654198bfa1bec00f80a1090e4d8a9fdc3330ed60dea9fccc090aea2f7a56fd3fb13d227ac1ce89f695972be456f839d15952c9e59393f8a7fb50041e053fba7f64ff450e5417867a050c1b054158f72504e3de8b18a8231edc583540f8c6e1c1436a540d93de170c4f6540ba8020f0aa04c3d1280200b4a03c19f1e155016064861ea80710443bf939ea8030d241a5802ca7fb0e7c9fe53ff880210c29fec39914054fee1cd839f13f14d8e9b1852ca7f32d2c1cc8b9ca7ef0bdc15353f5848619c2792c4011e4a0f149f9c3030f694fc62a887b4a7df0f04456875aa7db048c7bb81faa7d71d643a8841107214fa622184f0a7cf0e6c4fe53d58bf64f529f2c13703b14f8e3c182650c724d3e36086a08e8715c43a1934f0b4d4f861fd9300964f0e6c1cf8b26a66b1bec99a53df8ebe1bec76553dd831217629cfd39f07814f6e1a1841107854f661a1841107814b163bd92c4a7af110c27a53d5826e16a29e9d1d122a9451e2f69146a7a3120c2d053cf8f0619143ad53cd838a169a785c3c71e160f0a4ffc39b13fd4f2e3ab83c0a7931f0454553c78c7e08c43374a9f87322a7a9e2c7810eb54f0e1a1840d07814f0608a913491e70db448388f30d094efe42f9394a77b0d0c1e451d9a40e476447753bb8ae62fca9dcc7b90f762e5a9dbc45b26394ed61358280a767238c44f513388b644ca9c4c26527114ec604084c8a75f009c1534b478b8a2d1a9d6c7470e921a7a9d5c28d222146e68dc859aa75323fc44f537ba6f623ba984c33320a64c229d3c3330ede1f22363c6750cde121c36353a586660d529d1c78307254e863c19380a73f3c5c980539d8f1e195a9cdc3330732089c1aa53998a0e47f432c5397809a02ba9cac33307360d52914c44f24512fd62e085c517e94e4e0478506a723089c04782bca71f21941ac538d86660d629c5c3cb06860fec1e153898f064c029c3c04d01514e168e88358a70723bc478886511864df41ac52c1873e4b029c0c2650d494dfe11e82d6a6fb1d0c2cc537b9186166a325c4510c954de65bb87c1177d4dde1f0886706f54dd614590e505bd4dce3a989b6a60704749815371982e16fc5fe536f88b63c3a9b6c7810d3d4dae224854709e129fe2e08a7e91af235c8874f399e72454a9b4c5f90a1614fc2d0857d0af613da9b3c77d0eb54d9606484f6a6930f549a4536389ee14fc297499b805a051c4cd536187362d329afcf3307612f765ee87bd0f6e2f7a5eecbdd0f722fba5cdcb9b0f7e1eec3e08c2097374d7c3dc87b717354d7e5d687bd17394d7631b9312a6b74d6c3dc87bb15c54d6e58487c115d94d6658b87bb15d14d5e014801f02994d564849110a6a746dc2ca5351873e0e6c594534f822a0d5a9a6c7bb17514d2e2b480d2a6930c9c16f53478b0600b29a2c45109ed3d067a09078a68716649a0c8c311dd4cfe0c98e02a67b1dfc1c7533b8ef61aa299cc21d041e19ba978c70325e14cde2c2802ca66b11e48f253338c721b0434f533187224cbe0f4810903554cb61108672a65724ac7a588bd06ae1d0c2cb5329847a19d2993c327047a0b7a992c76f25f54c8e773875aa64300b41a5931f8b0a1d6a98ec575221e3cc42ca4ff981d23fe246bc8d722494c6e3a387aaa6334b8c0c25317a2264c567a08fcca627243c48386d8a6231db47b9530f8f7e1f04583530d95c61ef4575530b88f219ca984c399239d4c1e2b4847b0a5d4c161cd91cea60721948e74249849219ca97fca97023a2fba97dc90f120d3e9602d8fa4a5df04744eb52ed90fa0ec2960c39b165906f60fb81bca56f085417f82aca54f230c8a952a18206053a94fc5c3144d4a562e285bf15fd49e63569138a43b17dc90e508981b24222868c1f121a13e260f28f889f83038c7e04fc783ca3f1a039c0e300e5049601f8124a4a3038c967523181ca4a9a917c0e324a1482e0419230a2cb03a48b251ff81be07ea8c2c0e3230945d60f991749f1b03947c6510385da440a871c1ed21c51a5e2a78696906f0b9441b51a18eae4bb28bfc03300d9454637c92b6a28b03f494f50fb80764a523e3c05d0f8d43663d39144a16717bc8ff50778ec2482a28fc0ef0a3d413606e90769e6f00e487d4f1f83ce4362786c0dd216524b6072892c924f14ec49349258a722492784c5332581) (ReplayFast.packedGroup 6 0x54ba571cae3159555060e7916302f954fe1c6826d0cde54f63ab874f072154ee12e821eaa73202c3e955378d321d6aa9ac3d721d954ce2ba8598aa630bac3e2552f8bd2184c0f680d2aa5b05a40c2552b8af615fc0d855298c7e08d43375339a6720ab2a93c1d903aa040c8c0552580a60532a91c3470361502e016819f281554862c18452aa3f04dc0e789a50b45547614782b8aa37265436a55199eee048aa8bc3d12969545643289310f29544e23a857d0b4d54460f983c2aa1f5364904550d85ee0aa2904c5812411542e17b82fd0dd9542614783aa9cf739246cf82b71cf5541e0f48172a09b00f48265505841e0aaaa81c33d06c154060f4810902e1300e0f581b0965b2fcc5968c02a9ff110c01654fd82b6003447254fb81f6056a149c6d1052553e622784eea9ef0e4c1c781ef02e553d60e28186872b0e541c654f18be253c2a79c585022553c62c481a129df23d42f453bba96e4eec5ec54ed8f0653643ad496789ae259aa75c39329d304343ad54e7a9b20e3a98fc785263d5396337875706bd538e33787570c7a18fc1b294e1825a00b2a6fc33f068200b2a6cc34529b13fde0278ff6a9bb07c40c254db82c605faa6cc3470059535e8fd8365067e00b2a6ac14306cd28465088a1ca9a71e142c283470eb553462fd8eb3005a04bc2d151d5814a4752a67c16b0719533609a8366a9971d641c754c9869a1d6a3f5c05f0fd5531e3d981f10719531608281070eb5530e37c87aaa9830d1c1c754bf8bfa437a58dc33506662c6a7e3c20b1f8d487604c921ca7bf0f7431d86f9053e1bb49ef81a30f660f129efd3df0c761be414f86ed0de2152c2778443047a19caa5ec6f929770f74a5ac5f70f5552c62bb85d887ff1e1c5cd43fd87fa0ffaa4ac7b71d69284650885c11425524e2a684c8a2033b9488084e11dd52b8e571878707362b2aa3fc50f0f5551ee50e94798f7e2962946d28d06a9505e85585bca69b458c0e94b118d5e1acc58852c18f6e4d3258ac7b71629462e0d185e897230adc4914b7f8ea21682012d48d0bee00943b0918a965b135c5da4ae987a2505a553c92b0f290096a13802492ff15d42b98bf0804b0094a46897f067a0d0c57487bb16fe18145534ae992fe0d0c19e8025291a2ba43dd87b7165e2bac30294770aea2e4a574d40900492a9e5748b91154e2cb411392c1066615d43b5835510c6484ca3f54778c62523aa3ac33328c15146040818692ff52c4a28802528ea1eec39d8aeb17022e4c5d48aa9044e15d4318926712fe2cbaa3ac7b700495146a288024a8d7528c1af545b8f761edc55454518f6e1eec7628a1a970b15d42b98b84a8131edca03c7bb17010096012874d291a17dc8c5c3d12315009601294038c1652329cdcac7044e2c629acc56712bd4d4ea3182bea63b22944594f1d8c62089c1999478804b2f34a4683d10bee0094200843307820bdc15380231e390096a4685f707a200943a3918b8f562b1438050739ee637ca5e6c3d1082a066c1e14ac5a91a15ae2fb91dc804b0f44012856b231652dc83994b9158a10449cf4ac5a63a2b145d58bcd16aa116c9a9939aa63b18c498e8b77155e2ed448d8b34a0e700942b5918b291a0f442fb94b920e61d8ca3d507395e24c749ac456ba91a0f442fb870120e5009676d918b296e00943b184510ad61efc4bf8c31158e3014a4a8b570c6251da48dc77128ea4e6a2b5d18b296e00943b1845117562e2c318856b031225fc48d8b3092ff0f44a01491ba8de236c2ea445195da02863df8b18804b462ca5b94b1291a501c1e89451004a52d43ad8411082618b4a04834f01421efc5638b57180a51dca4a40a18c5a066ca58948d15562eb4598897f1716089c3b8833308a2246c05088ed1be62e9aa04d4b907a25234a0394b128a20094a5a84130eb6066c8c594b728b61efc4e58b1908a2524ca048eed06ca04d452c545b8eb618b41e8948d296a104c0cd8189296217dc5d6897f17562bb4228856329260284a048ba71dda1ab4382836523b2516c0e2946aa9732e0c3df8beea31752c48c58b949e3b10041e0843305ee407c315456ba91a0f441e18f0b078e3c7420a80230c1e45ea050d48d03360f4432294090142183c9a292b500a615aaa5bc5750aee2f52228cfe108a215aaa49c13f292552d69f787b4a96717dc315402583360f443a8858b004a3f84227856b27e7104c9f983c08ad717dc2b185270136183c06945638ad6158c06954b18c0a5232a57c5fb0b4547d68fa8ebc93ff27fc4f854ad8b8628d25e8c5c317a151f6a3e8354a957089c9c29190a9531b4c8fa85d6a587190c961548f8ed6523aa53c64504be1a92a52c4710b4d522e208948aa94708bc11f802ca9431e0c132864309421a92a4fc4a709813d463c28f50a93b116c9bd92d4a9371ef4614549988022e6aa4bc081098d525658c939b16ad524e11f836490870b8c42154919db62f72a47c33307361f248ed921312520d543298794a4cf0ccc1cd9266a91b509ca43548b8efe4e7aa44c5c1146551a647488bd238e51a42cb54879db62e6aa42d1b70b31520ea1a885aa9031dc41998920a8ff230c958547da3a24642281d1170a0551ee38087aaa73f0d0c9cf540787a2009ca0354798f92239c8e354778ee251d61999052a8e7028495a54718aee51be1998771121d51b60c481d2a8d7)))) (q (q (ReplayFast.packedGroup 6 0x51c0f8860b080e4c626fdc5f30c5610dc17d901e9baf0f5c0ea4d0184360a92678c5490bce48e2674c0d92bc233ac045953519d21634310841d2a3237ec0c3820310461fdc8a28d011bae33c26fdc621083a0364674803919d637d68d4820299d317cc674862a99df152491c4ce9abc2061c045953519d633a4018841d19da375c6808db703ba01aa676c1df00d533a68e68dd719d212b46764ce999de33a42d689d49baf47342f981f10b4615fc0b94dd58b9e06aa6e9c21b1e31341e7f783189a0317cc4a985a299f30b9c7bf4ceb99f21e9c675843099ff20941004ceb99d63404098813d2aba33e40d995e10b1a12e42b684ad21c606dc06c841d0c42341c6e995fb19fe33c484f91870b99374e3d38063212a10da683c1f3036e1884683860b02e5341e20e95fb19fe374c6eb4cff81b233fa680ccf90f4e10dc31080d92bc233ac0298d012aba33e43d38543036e06cc07a84b91a0e427c3eb8dfb11a6163421882fb216a37546fa8dd69bf7040c0a38431030a0bec85a4d078a8603d421882fb1bf6040c85a8d069bf742d46784d01aaba33ac02981b32bc21074310858d02a634040818d07830a051a681c5ad0b8d34060ef8153036e0364afd820110461f54468909f0b8e16b42568d0299f355742f98ceb036e06cc06c95e1083a18843b0858d241a4b1c3d584b9095a33e4afd8dfb19ff4a1c41187d511a2427c2e385ad1a0533e620e81b3258e06dc06c858d1a0237f43eb8855213e341c67f87930b9a234441182010176078467c4dfd83e210742c6882511a608042e685c703c216ac84584071bfe1e4c7044dfb883a06dc06c95fb19e2375c84f87d711a637d62e68dd38f26374a680c1b71be933f621f8539092933ee192901e99f334042168cfd06320acc15b8cfb223a33e26fac0d9083a3414018806d0fae1f644128857040202ec0f08e07085a37f418c82b3056e37ec88e8df4abf703646828dd50062077c6dcd1a9040133ae96980d92bc2061c8e681bb036e06cc045841d0c4215fc4a98ceb006201b43eb8825250e08046dc81db02e557e60868178a7d314fc9f455f7811e279aafac339075957ce1cd89f495472a647e78aa2abe3215c49650e38812438aaf7c385086957b633195c6907b0824158883cabd70bac957483b9aa2352c41d8d4eaa3303eca8c55e99aaa35146a38d4d1102353aaf2c02b00525792af3c1dd1ba554660ef81bb0072546410055e5869a3f827eac1df1faa0562af1c2e3063957862f984bb0c55577e44a87e4a0eb039c83a55078212541a5e2c04517895776022814cabb7151c22484aaabb3443424a95d78022575600b8936aba7110c47a53b3a7661c32ac3c6f52b0d56b631c95aca55f1f1c9574b2187aa376a56ec10102e926a61e583fd13523e7c2174ac995ba2c841cf8ac895bb0e741cd8adcaba304748e755cb82d60612557d5cb155d573e1c783930512100c19690b4a4cb0384932806cab9b0c1c95c502980aa40a412655cb8f6e2ab2ae4c5330ab5571e02a824cab8b537c016812906c1570e1e68364ab8312c414255bf810250baadec2410c720d7c3d3866e8953190c25486a4ab770f4cadcc407086156de0a19160ab6b152427755b39d661682ad8c405086956be1e990b8ab5b1b0433755ab848242e2ad4c5850b79569e7588282ab4b08947e655a380aa53fa8a1c51122853cce79985d496a32d445d38399162540660749018ab4307140d5559f80b23e4aacec0e90636156c45c8858aa7300cc07e81b501be065ca9c806cab370dcc7b455998a6a16b4846559781e601840f9901cab2b112478191790c8212aaac9c2ff01a5564629c843f0925563e07e81dd032d42c627f90b0843b0aa4152821d0dd556360848ee28feb00cc3fa558b8876164c231511b8dea1b2c88d55898df21b2c31d823d0cdd561e31d86ecab0b3f3c8db9152ab071f5c03655818d8a1a8aabfc641223d264e3a981a307a2264a4e5c53d040e3ea24d5c9ab0f72272aabec6e709e155ee1138df2aaf3064c79155778d9e1c8aabad153022a05faab9c5fb1e35272e3b989ab0f7a272aab8c7570e9e0e4aab7c3350f9155b619887c8a2330f3c88c556b8dfa4a643395569a23e0a7c9e5511f8df2447aab3c47d228d559623e91e4aac70f647a4532787aa4c9a918c039246148be29a922ea2cb0ba48b2510383ca440a41bc373106d52fe05294bea99b0f6ca6655618bea47728c5c5f1231544862fd9120a9431b14a50543387b650ca4c6c6fb131945461e79150a1f7036c87d50b38dee42ca79bc0d91e6d54a637e9528aa070f34a814d69811235a28e5c08923953e6e02d8f9aa1e30784878528385fa0cba7c1c2e51f0514a602d92828a4f14a43d28526aabf0db49654fa98d063ea492154fb83be53ea8c4d22f1de6246400a800523110cae0238f4486470cac19180d2aabb17cc315555b880210cc1958f2496a73b6c5a9555987b208e41af55578ef61c843da55558cda4f1c8f95553823a3f3a9f9c3d90f552d563da830327e60f1408781aa96a72d543db8b52aaa310c4aa7c40b0812034aaa6c4090f6a0bf4901554b87964ffa9fac325086949561a383450f06495431c94a123e64fd4a6c46a98dda1dd4354554982c60e4aaa3c7510ea6044aaa2c0eb0155550e31e84750cd94bee19a92fa959f2c9c567552f8be2) (q (ReplayFast.packedGroup 6 0x153c1a895cf14010d463ae876315be45fc4f6411f88b204641cf839b06a6047c13d835088b30d4cb378c9286a300cc3a3874d191232547fd92a304da31dc3e88c9f0ffa3e2c7b49681194e31c4160820f2a02457c1c7411f82320e6c3af87610ec61aac08f921113aa274435986af22fe294208fc03300d204641cd8353022a06cc7f7811f04da31e463590bf2a020e14646411f8f4604543d081d903661aac019806902320e7c1cd966f0ebe1d8c14382cb133e081410780710fa23e2c64e8f6904a231ec05d806a823359bc08a87a10ebe1e8c3ae87610ec627dc5188a4f129a25241a983512c8e047c08c81d9011632bc1858c850cf2164406f916f19220b2c4f3899f040a0834107827b057e326c651806d19b2211c3e888eb0f861164319467984f2324a2c8c30b0f4604543d087630eba27dcb2381d901161d845188119023e1d7c5278c370596279c4cf8205041a083c13d82bf187230ec625884705d623ac2c8863308b2193c957867f121d18ce175875d0ebe293c31986590cf24aba8b7c7630eba27dc1a987611462047c08c87a3022a1e84b2381d9195e321407387a3022a1e843b1875d13ee591c0ec87611462046408f8949129a1d7c527966f2d12116422d916f144a08148ac899f19255a2608a87630eba27dcb23863306161e8c3d081d901161d845188119023e25244a6875f149e45bc31a946313ce0b2c649463386161e8c3d081d901161d743af8a4f0ec210e4319946313ce4564165809f0916323aa31c2bf28c61962642c30b01161d744a4894d0ebe293c3b08a310ec6321463c8279059630d44f3899f01c60afc102884722de23ac31984590cb132be3d1966f086e5a246438429195d5a2e3de8a48ac8f1d74b23811d13bd5a263ae8a1cad0f1edc57549fb873e1edc50d49f18ebe1d8c4f4ca17073e27c24e8c7610ec627a44fd811d13a14e0627186eaa2ff1d243a384a7270131ae61b8c9118d6038c8bf80fb1ef60572585cb1116161ac458656858f6e2e224f6c75d0ec627b451e839f1425128e25185bcad07038c0708cacad0303ec0ae567f840e0952b3ec7bb170d59ee28491fd0cb559e63a0835490bb21744345677864610cab38d607148559beb1a966f2ce21714b3b87b7147559de3059604ace31d74b3896758f7a2962b39d0132b2159c63ae8a3d0c162922b37d66f0ec21d745ee566f8eba1d843058bd50f6e2f4a7b9cf730ca959b63db89f4acd71edc5c05669840e0b941295667912e2232b32c515091558be26384c92c5e598e28d9104acc316e4aed565f895a12cc665565d823a2bc287fc0dd2b2213f487f565b8ebe1d743b18b0f023a2a42b2cc75d17352b8e0718fe295972b8c5658b3b07322e0ab2bc261071d595608e8a82aca72a2c08e8bdeaca30474545564f8ebe1d743b08be8ac9b1d7cb228a4b2c971ac4526564993ee089c52756478eba1d8451856458d66590e3578a50ac8317145234be997ca2fbc3568be8ac7f2e9c3df8c2eac7b1f04598563b8f7e2e8ab1cc75f0ec258e45f0c6b10d662f82b1cc75f0ec258de5f186af17cd58d60409633822a061ab18c7a10f46034c07681d8ac5f03bc07584c8ac5b1e84513c56d0c5527563b0876313da275408e8a26ab1700fcac54a6b95c20474535562b8f060e5aa54c4d7295158a619a9627851e0ec2b12c6f90c821bb2b11c3bf12a64fbab10c6412c3f1c54376561d82063b8ab0dc1f30c3d432e3b083dd2195113e22785e309ed5866a62802cac2f1d841c7839303de53ac83b8172ac2b0f542038ddaac2710449c4561187c20eaa8f1c70323c5583e38a869eac1b1b14143560b809602bab03ca470f6e581ab04c71525e5091e37e82472501581e97b8a48ac0b1edc5235603847a580637e866ea7a317e49e855ff8aa21524879551183da5442afec77b0e2a1a827cbc42305ce3e5aafdc7a50f4e0752683cd071fcd2a363598a8cabc315e43c2816b0b7956ce3b085ed0f554fb607d81df27d955163d287a905b554662fd95b2a997010caa251c1809a44ea793cf0f0ae63c9a7d4c57723813c1637c829f078a0f043ab810f1dc61bc26f5c0511e0a051c0d383c299d33ea467481b91bd549be3e0855ca30f1bec33a511d8bf6169a871c36d1c0d427e2b38b9a9fdf1e8c3d081d29f5306ec6744e098dea506a703c2f104ad37fe3a894ca9aef1a04aec44a98f02529c254802c933314f44cc4d6d8b5a53ea69dc037087a13fc93780d700d934de0f080e70fe1346e2a8872299f70c0c1564cf784ca0a0a67ac5f90b5133ae20193f499d335dc0da8d6c93b314f47d44945806202424a1c0ff02b525066ff841d0c4233ac06c820310461f5467d85f319d218ac02995e10116020c236847d097212b484f81850b1a188420e82031046234467b85f3104e215c7e18fb1103e18ac4ec8dd703da25044a38945149a534475c820505c233d42e686af04a6294418e8263064a346a4a0c3d70b1a188467b85f30c5615b469b89431282534475c82e119ea17343588a4b064a097c351907f086533d667a8d351a76077c29c88e49a6f1acc35685cd1a6a33f469d49d993b227743598edb13bd33de67b8d431a0634da6ffc5f30c5618147684dfb81fe065a67dcce92bc217cc3158dfb19f537f617e901e99f710d40f8806319f537ee0f8810100c6014c6fd83d707a6) (ReplayFast.packedGroup 6 0x3ccb684fa58a6e35722efc3bd134a07cc1808c4f042a4adc3ba86f91f4a37bc758841b21e63bdc91385fd0bbd3e9603381f30a9a45ec06a8c4f06d20dfc1c383850eb6351437486950dca356ca298d63011214ec2d582e91f4937766ee8d52ae470dcc6a95721802a005c0ad880304a55c7e44e889f1de63dc40ad801304a553f645a88b11f4653f2b8ec06101e2034ab8dc369070a3e446a2571986d20e942088d5508420fcab8bd58d0bce43b41e88f66816f021405b80031a8e0fbc03583a52e2b06cc0d4571383c20b9c472571180d2061ab87c4952027404c7f44f818842078404382ed01823e0444281b320820fbc6a383a503515c3604382ed1f655c2e39182710d9e20eaa73cf83030d403617282eb1aa240346a74f83a9ce35747c18d55096a356429e97099e020c246b154e782d6018c29a85330a6e35646ad8d630892576cb8487830d3601dca734f839f0603cc0c34f83830e35240b1816700c60da405e85311aa6108425a8d590a7214f46ad8d6301a60c1c18182fd1a9a353c6a8820b1f0620cc0d98ee31a8d5c2629b8d6300fa41fa8b6cfe122d95c1e0328c4f1fce01b46a5802f041a00dc0168fe11aad5b0e073805f0a66022413f8d512de25b0c45a8fb303c23554b819705a59e357ab81c72f2d7d5c060f88172ad875b0c13e8d4aad8710fc7e182772d86354c6a68d632abe5bfe3d98d54ade30b94b7856fd88520802b7dd0092df315446b156f7806a5bb2b49c03521f94b3629b8d6282bb4b346a6969302ba0b8405f82e305ce0ba46a78d551ac60854ac884991ab619dc373826b08224adab49c89d1de65a9c6a4415da59a3534b498ce301c23f9c3e887fd02ba057c00a80bd09255a4eb49853501d2124c0088fa59f4a3522b49cd5d2d2602f429e815f1ac620141838f01110e3554b7ac41f07ed5a4e84684bb1aad4b361728373040e4a4c966883510723bcc450969302b95bce13f8d50ade309dc6a656ef8b5a357ab76c0e300d94ea69d48494ad8b03a439a855cad875b0cb6256eb85620c6ab74c41f2bc54ea69d486b4adcf059c1c856e584f2352a947c087251d5b8e04380891a9e356c29f917aadbf09f46b087290d0614f46af8d530f261ae447b88971f165b7ab70c6830a7a3ec47e196df892a5b7600b9242adb75b246b096d904fa338ab6cc0e927d30bcc4cc52779aae3d8e28593e89e0314d4acb8d5c926f179c78142c58cfa3e6441c8889058a1b3c3688d5b2db23c0a162c7290cfa0b9438542058e5219f41728205010e02140078d4f1a8e3c0412983bd06020abc41c82a911121b3c386420585ca017449b87ef24ee3d8c102820b11c6352c1578d4f0e1a0b148af8f190d9e0ee478556d98bce5b5e6a396d583ba3522b69cd4901ee078483f8d549ef3000c0078f78906f20dc6a956d19fd2338ab67c1db03be07746a28d470212179cac681b12d970f4495a56c5ad8a338ab64d6c92d964592b66c4231aa95b2e39782e90cf614d4b6589110e215b2e397867b11f61eec35c56c98cf60ba439785352d8f213c4518710a0133544174872f0a6a03a4b628d612d8e227c3ec900922cd5b1e33d88e30e215b1617480e913323534397853504e2352c01a806d0fb21f6c42b88b924de0c72b61c27704fa35344e58d4aad8310a46a456bf8f66358ab5ec20b096e5aee9218d58ad731c9c3948d5d1aa20bec48f56b78d0610ec29e849aad6b0f7404c81d8ad67168c89081509b772e8c5cb85c516f933a66748dbaad6316cc2db82169f7703a47dd56afa5720a2ab56c0df03f15a461e79690988330f42118c40a25f2e0c538811d15d92786a6c912e939f278c4e7811d13c15aae2bb917ea93b089ca4e4dcdad56373427f8d5cad57140427d8d5aa47f038c91f95c8ad5310ec8b356a783be16b40af52cf8a6a4b3ab52c5372d355a8e02a848a9faf035c7eb56a18096053ab32c04f0ebe1d84b32569f89f6572436888b3114a1372b4ec053029d59962219664ab9313ecae4569b81c648fc2ae56999fa6156a619c14f18655a5e288936aad2b226c2949693802a124ab48cefb03d60f022efc1ed0bbe06b2b47c10f03515a360c98f34936b26d41eb814aad13528c1b145dd8a26177467751c58c6e47129e2c57927895a06256866cacef09ac14252678ed6499ab23c265051158d61328286ac1f023c08e81c2a8b315cc2e08596a64f17cc4da52eb88fa452c8a652af88fa431a94cc5f31f5d478637e9326a2ff135ca2c85d29d9f1bfc767516f8ea61d5c34f5151811e14227fdc6371f0f15dc9d3418f8a7247820c5c18b031e3e1a7f7c7570ce132be3a992ea9937352c3298d56990b06dc0fd4c7b8f0631c613286a50eae0e3a635c3cb078928d63bd86412c1d1b1e37d86c693f700ac014834c93e31bec33649ed847253324eac57709ae51bc48386d293a317e4241929913191f0e1ee967684931bf424482488cff0a7c1e791510cf30b7407680a88c6718fc11a898c8c270f6411c82d68b231ee43db8b4888b31e84315435188b6481a08cd6350231047e30d954e823304643d1811f086e27ec3b18350823f1d8c08f8351acda046208fc1192cde0d4c1cd811f192604543af87470e9a1d843b1827904f609b46258351146a48444ff89f11fde0e3c1c983fb080a573c3098f6686a31d243a3874d0d661abc52886a10d4a))) (q (ReplayFast.packedGroup 6 0x124ab72c5372dc93f560b782e105d23f52b72c1df00b61adc311872729fa15727ead71d1aa109567b8922482df357c0b78d4d04aa35740f98d5503e235141bb8d4903da45cc35b86232e9a3f5235bc0e71a91095635b97531aa25d7c671816f1a9a354c12a8d4503de3554aaf96e484ab5d7c6718d530d6e5d4c6a897671ac205bc6a6837304f2352c103976b04a90fde21083f68d6f20e445097671ac25d7c671816f1a9a12d425d8d5f1ab2355c34092e50b5a1adaba9d7671ac25d7c6718d4902de35340ed82e501ca12d425d8d5f1ab2355c340843b2bb25d4c41c88a103e2125c2d68d44aedb10a46a9576b8d025da625a8d58aecf5d7c25f8ce2aecb09ec6a5575faebe037c6a457639ef63fa2bb0c21b05595d7e0b78d4d03b607c40f98d452ebb40146aa5753817e05bc6a6868104ae07c40f98d4506ee355284dc2ad09ee0e9484d574f81ca35220b7cd5302de1ff40f98d5503e207b46a291731e3d1ade0f88d4482df05bc3e8884f11ee5d3c671827304de35246a98d511a961adc7588d4f208b0b8c1588f8c8d6f09dc6b082731aa2354c6a4826f0cee1adc49690448d6f1cd46ae84bb1abe326c35b574b85d25d2aba7c93f1aa25bd61368d4b006a43c69518d48927f03847f4416f82de338c49f826d1aa20384b94893f04da35446a9836903b621fc3fe90f11aaa0b9cb7a493f82de338c1b48d4b006a01c43e887fd21e235540b78d4b2e9e354413a8d611aa6338c01a83691a92108495187d710de24faba7c16f19c600d41b481db01c201b43e8887f0ffa43c46aa89eb1aa543c60f781eb2e9e35124f5c0e1083e0b9c68383ef055e0ac4878416f86d209dc139816f13d63512878cd4f074a1dd24f5cd611aa63544ba989d39a9210a47c8880510e224fe7ce8d5e82df09bc4d3826506d2354c6a482731aa210a40728d4b03b6033c62781ef03d257bc1c1838b02de059c6aa8d47039e24f44f58a1313a6514c49f8a1905ce3564248848f1f4243c4111822503155d6e01a8d4aaeb3201c4508498aeaf17cc2d357558fa21ff478f8d52aea707b46a357518ffa5d3e7c88d46ae93338c6aa842305ce037cba48d4b006a341c15782b11a9e085475d8eb1054e356433b86e721fa356aba6c4211aa55d2e394831cae93054c6aa826d1aa210d46a9817d08460dbc4fc504583e63552162c06701a645ec18282fb1a9e35346a880870416411407082c524995d1e2a784aaae870bbc6b182e31aa2403cb985111817e02cc1708065087e444433b8eb104d64ae46a780271a960b8c01a8d5100da1f4444b84930b565bec6a2973120fd5bee0f78178a22310fc05f849511421f6c0598fe89b2b02cc17080f52016247c2a2853f1ab2358c6ad867b04e6338c13696931a9522a61368d4a8e1314d401a96ed0fb622e43ec88ff0fa2228c44b80e30aa2358c393867b22ce156c35a8ffd0876141c45489030e121c44177911087e3154c13b827504e21a2c6718d531aa2352c01a97431ab25bb43e887d91f8a21fc42b96fb19c636546a883070e461b3c8b48d4f1d620da4ba38d45070a355420f82e707e20c641d282af0ee95d1e6a8815d82ba357aba2c06507061d6c7f0810d1d66162aba1c0350d16154c257973b1aae1b3cb7687d11f8a222c8b48d4f25b6356c6e697418a665cfe21e84dcae7b09d46a8573b860e153c391573984e609dc6a896c91ac15cce6a8827f1ac1409e02f8d4903be14d407397391a9a0dbc210973b204e20147d1888710e2208cb8683a103f20fcc04280c105ce5cca1f9c1c1102a21cc88983f2a04f35240ef805f02b200348b980c103da0b9c17a8d511ac603c4813573b9a92039c0ef88250c4e0802b9cc36f040e0bc412888351f863bcc7d9800d02b15cd6139843482bb16b40ae573384e63542b75c36f1aa51ade3c986b6a08b1a0433e8d59208a358a6b7c2ff1a9e021c17c8d51060e358c02d82e101d214dc3978d6ea4c30e9c0cc425983ce016c1bb92611f663efc7e1801304b14986006800f24c13bfe39780e905c20c141808d4d1a9e5b6c6a58f991dfe5baa401c2e105f20bec6a68d5504160ddc12c880324593fe63978ff8ae0b077c0f091859a8a0e146aa500f8d3635643458d6101aa032406280c7201e338c079971d1aba35246a8873505c60ac418d885911725c12807c20904421a6c6ac868b1ac219dc06a80c9006a01b487e87d10fa61f646ad8fc5201e20ac42b8d5105c60ac48b4822b06361b3c64d87350886357428584f0a01f03d46ae900f0a6a14dc6ac869b1ac5403e6a480f51aba035401a8677010e5ccc6ac91850b565cd4176900eae6f0e140bc94e9821653a2b9ac059127223946a281dd03c2351c6aa838522c55cce6a480f51aba00d4b7686770fa21f6c7c588b92e66353434d868f1ac6358439392511abd5cce10482eb04a55cc60788ce3006a352407a8d5d01aa031c0ef97311a9a5cd429985352e66356c6ac826b2bb60da42d5806d1ef6057ab9acd4901e2338c0ef808700b203547f387d10faa2394b86900f85de403ab99cc4f0a6614d46ad8d592d62576ab98c08703be0bac49c90050a6e403eb5f8d5485230b8c1588d07201e0a42b97d00919c55cb60f5854f01a601fc06a96d0ae57225c3fe972b06d20e140af8d44ae573aec7588d590cee1262b94c7d11fd15c9e06a97259aba) (q (ReplayFast.packedGroup 6 0xfbc248c0d50d6e4c8406943efad26356402f81091a8e36541c28d5503ca354c085810d189e0e2c3ad8369010a274cb9b8d630922357429a87ef110e0fbc20f8d5104da09cc6a58ce3006a567a1f7c1e513a6009c82083ef1a9e0e943728cfa892304246a38d9506d20e146aa8d532d263564b9b8d6300be07940b1816d010a274c010816f0a8a3524069842101ea03ccaf78ce31432284c2488fecae6f017c0f2808513a60084013816f0a7a1fbc44388570f96357499080d301ea35246a88f8d084243e41579041074a0a946a747cb8a7a5ce4671900904ea1f2c33d8d60ad273654085810d189e0e2c3ad816d00521a5485b4d95821a042c0138c4f04d636546ac869d8d2a1a743ad4d95989e0434085802704d61a4c6b181091a8e274c2468d951faa338cb8785490a86356c6ae969320115c3e35b93218a8635727eacd630a7a017c24680852ede09dc6a48d511aa635840ee842901ca1fbc42b974a9b2b313c086810b004e09ac3498d63004205bc0698d9519c65ce40798d5c9b2b00840b780d301aa313c086810b004e09ac3498d630a7a19dc0848d47010a274cb6a87ca93a7009c62782e12f1a4c846b189d304d636546a2810b021a1a4a6cacfd51ab202ec07c8d952da75bbc0ad500fadde05826cac2e1004e5e344e9826b0cee3f546ac80bf100e2284b77849893a70d1c1b493211ac6403cbc680bb016603e46278d951aa20b8c1738d4f1aaa1b941c283870eb635146a981111a8e5dec671827713a635826cac16f04e609d46718d612eee36546ae53219faa3564bc680bf01660ba46a893211ab610fc139827519c6358433d970ead273564135826d0cee5dbc6a5969319c54c861748d511faa403cbc682e1004e4c84135827514694c8680782ef1a9e1ba41748d5105ea3554bc680b3189e0da41a38385070e1d6c6a281111a8e09b41398d4b19c600d47ec4fd5a01e5e3462796d31ab64c7c6b182f51faa355298fc029004e37bc34d86e3068e5d6a7eac2e1004205bcb698d5b0a8e034c807978d0052006c0138c4f05de0ba47ea8d4f1aa21ba498f826b0d1e1a74194832d1aa60a9499095030f3a5cdc0be8adea63f5b4c6ad8547201e0bbc6a786e92f1a313c1a38387263e0994a2956d3af1a02ec05980f92f220da4bc98d55070a5b4c6a287b31ac60bbc1748d4f1aa246546a5827319c65e5601a8fe59fca0562bc9c347201e5e340148c4f05ea0bb46b18d4f0d361b94badd31f2e8d5b4eb698ce30a9a5d6abbac3bd1a8d5d6e170802102de5dd2b69d7912f1a0e146a2836901760b8407c802102de056477987d72da635742a0972dae4e034ab69c0bb2f225e341c28d4506d203e40ac8ef30fae540c1a384cd05c200a401096d31ac61a6cba3972d1e0d5b4e807801b004e1c0c177896f1a9e0a7cb69824d2eb55e46266900f2f1a0b84014801b0042009c0b78c4f04d637bc32090f30d1e1a746b1896f0de61bdc37c8d6105ea0ba41528d551aa25004b5c891f04da09cc3ad8d5d1a96338c7598035247e122c6ab500faf1a0b84010816f201e358c17782e91a9e354478b82c11a9609d419482731ac2034c6718d951aba1c24a9bc54d1ab1403e2a8978d05c20084013816f01a654dc1568d4f05c63544391900f115154de17080212f1a00a400d8c4f28025e4439186938d2654dabc8c0290042006ca00978d02221eccbc7d2491e2e0f22bc6cd4d2f170bc4bc4cd5505e65afa806c2f31ac605bc2a2900caf0f4b6c6a757859f165e0e3e88fe6af03077c6a4577f8a6e14f46ae891f1ab15df66a480d51aa2354c0ef836902de10a47d588872e325c54bbdd76302b15de66a582711ac15c560ef80f9000a45ccb8a806aaeef354c6a487b31aaa078421080731abd3c7e6a48d5302de054c0ef8f1f02b205f46aa83690836540c3ce8adea17f079c3ea805b0d6e5c346a787d1112e003400a800501fe239417882e71a9a35441398ce32eee3ac46a983691a920fce3eb886f0fa221fc0f38421217e0fcc1d057778cee1a6c48a8d58ada71adc03656cd84ea3582b52c0351151543e29b82f51f6542968528d529f7714f4341849499f322846ab86230d6e21546ac805f0a6a4b3c21d872f092a358c33b92db0f66353c6aa808703c2108c67c48559aae188c42a84b72d9a338c6b180370e5e5a9242ac4490a8e019c31186b70aa605bc6b084cb0e6a5b142af853709f2358c9b592171daa215436786e70db6429c2f18d4b1a9e3eecba387192ee93eee023873500ce313c2db950f06563bb43ad8def068209346a682af04163eeab66c6230d6e154c033830b096e12bc67180f71aae3f8c3eb88252da641fcb66820099371adc2a98d5b1b9a14cc2ac485580ce215425b85530616326a42ac55300ce0c2c42a8c9bada65dda42acd610442019c2588d5719362154b30cd5500fe41fa42ac7350c461adc2a98423125a214c42a885911f6209445c86b5250e157c33b8d452cc23732bbbc5530616338c07b907f2d9a01cabbac07f01a5153e2a7816f05fa5c72b99cd5d1abe1adc6a68d59040e490c41c88b91a924b3c39787272e655dce17e8fcaaee320e47c588a10fa212540048070aedf09fc13986a285270bbc1495767aece5dae13a8d4caecf09fc67186b702de1a0c6b1855105fa1ecc6aa80d32ebf0bc403197539a8a079c6ee574d8a52) (ReplayFast.packedGroup 6 0xfd604382051a8a274c07c816f189e079c1fa8d5107f2353417c891f1aba15343488f9b2efe1a562998d631ab61a6c98f87228d230814b758d4487f3153434843f5840a35140f389d301f200a41fa8d4d06ee15341fc43f58a9a313c1fa8d47021e044434e86951ab6021c014802709561c4c2d5853b0dca358c1b48dee8d2b0fd46a38111021e08146a28029189e151c34a8d4d0d3a12ac2d596eb0dcb08146a281e713a603e47f892228d2b151c348c2051a8a079c4e980f900520ddc1fcc4d911060fe226ccfa31f86058482f922487eb08146a281e707c20a3407c818907ea06642e7854d0d2213646ad8f030d9e57a226cc0f9040a35140f383f50332274c04385cf0a9a1a446a68377041600a434a84ab0b563efc91684d91fa11a5633b9225106a221487c8d488d23021c4e982051a8a079c02d828d03121a440608ef32346238c01480270dca358c38986770d2a1a3c8bc8d611ab61ca4368870c8e2708146a281e713a603e401484ab0b565bac7df46e5860e1a6c1ba4691840a00a401385310d2237bc34d834729e612aa348c5311ac614ec6ad959522f21d5c78343f5840a35140f3808700b6274c406880f0faa3e8c06082971a9a0fd41838d630a6e357425684b51aae43dc67143f58a6208146a280290042009c0b780d306ea1a6c6b185372e4d0dd613584ab06d216ac9164297901a3f0c105837704a1081601482051ac60fd414b96931ab10a5e1ba82051ac60c1c6a683091aaa0c0c6a78297214917461b68d52852f0dd41028d63060e353402e81091a8e0c246aa83031a9e0e9c10582fd1aa25d3c2e880d1010a274c07c802910623f0c7d6880b1f660a5c0cc85390d9e1b921fac375040a358c1838d4d0606353c10582fd1aa25d3c1848d5501a204246a3810d0216274c62786770d2235641fa881104a508161ba82051aa20bdc17c8d4f1a9a1c4c41887e70cee3e623f3c71310620dd41028d5105f2353417b8d4f04165aec1ba8109021603440148f0709551c4e0848d4706ea08146a882fb1aaa0bdc6a783a705f2353410585d101a2274c07c80291f5a202c14b81990d9e1b44372c5cf09ee356a102c2051a9a1b9467180590212351c1ba974f0ba202144e9826326423fb2372c1091a8e0dd41028d4d060a355417f8d4f074e35546a484232e9e20f41378d4a87df12bc6ab4205840a14dc29e93211aba357c6ac8677095a12d42598d5719c6358439490f70fb223fc35c87931aa5081602e974f0ba20dd40848d47010a043408589d300521fbc42b8f71040a35541f78ce31a9224b4394872f1ac21a1e25f8d5c87df174402e81091a8e02144e98fb306ea034401483ef2dc235621f7c5b9095619dc3f34205ae9e03440638301040a353c6b0820b2d7a490c67183ef1ab1174608496d687df05bc62782c50b72358434684aa86eb35243438d5906ea356c3728d6307de174429b93211b2a357432084b32bf917460848d4703ba21041ba8d5b0dca358c010816f0ba2034c06a83ef1a9a017404289d301f200a401380c10fde203c471928f0e26353c367909a90831a1c6ac83751ab60424085867720811a1e3728d63004205bc2e880d301aa0fbc6a681091a8e274c341853d0d0d0dd63728d63004205bc2e880d301aa0fbc6a681091a8e274c29d83751ab21a0c343cd4903ba57621bac6e51ac600840b785d101a603541ba8d5507de353402e81091a8e043408589d30052313c42084ab0cee1dec3ad86871ac25ae4b6a91ca908304240858f068dcb0dd4b7f45d1ae1e04246a396d50a620fbc6a6805d0212351c04289d30fde3ecc7b88fb10aa2358c2e885471ab21a0cb6e86e48a27144c3d546e58a6212522e8c1091a8e02144e9853107de353402e85511ac63ecc7d88d5b0a9a35643418379887e12521bac8410aa257bc4078841257e04246a383e107de3534086810b004e313c1ba86770d2235641fa83791a9d0fd60f289d301f200a410583a7251e3e640cc85391062173c6ad8fad09ee1b3c14b43798e2a284a1bad5ef101e210495f81091a8e07941f083ef1a9a043408580f90052009caea83751ab65cb45098eeb1a9e173c93043758052210495f81091a8e274c0f283ef1a9a0174085810d2baa57bc442880f07c203e40138c4f0dca284c6a787ad074e3e24881875b03320fd41bc83750c5a17444878817084e070a372c05d189e1b3c3d6875b0dca3f1ab96c05d0d9e1b9c7e3cfc71a9d575662796931ab2575429c8d5aad2716e4ba355ef90824afc0848d4703ca0fbc6a6805d010a043408589d3189e0304af785350a6635646ad85b90d22576aaf7c8410fae04246a381e5010a274c1f78d4d00ba4afc060802102de14c4b9655d58e461b8e37187ad0eb54afe010816f01aa1adc06985451ab92106010816f0922358c0848d4703ca0fbc6a6805d010a274c42093211f663ec495f85ab0b72356434195d509354afe1f78d4d0212351c04281e5264200a485b8d590d064afc6a953218216042429e853b1ab2356c820cf072bb521063bd86771ac604246a381e507c20fbc6a6805d021a042c4e98027189e1d6c3208a131a9e082c1d38841052e1b446ad928f1b2b00a4010816f0a6214dc278934b1ab9210604289d301f221047d6880f0fd2066429e853b0b9e35647818d5a94270ab492482a687df3654132802102de))))) (q (q (q (ReplayFast.packedGroup 6 0x153c6b1868304b2355417d83011aa2353c77f8f991aba20e4450919d2d6e356c7688d5682c3034426c80211a9a05fc6ac82051a8a03e405886b72e9e35746a8869505fa0bdc0b08d631a9e201434182548a9f13640108d4d040a35144e980f906120c0c6aa8d4f03ce0ddc80a44df89b200846a681991a8e08146a289d301f2179c6ad80890a9e137c6b183091aaa079c80144df8a9e06646a385e71ab6173c26c80211a9a05fc6ac82051a8a274c341825909be355436883011a9d153e06884d9040a351407c80b10d6e5d3c6ae8d510d2a0bf417b81611ac6353c3ff88a50a9d008601082ff1a9e0c1c6b1808713a60be46a8974f040a351402d83051aaa079c3f888a70a9e239440f80d101f205bc6a484231136079c2d5861f0c4208022a7c1991a8e05fc6ac85cf0bce24946ad40218332351c088810f040a35144e980f9004e313c24884d90042358c34983f504d60da47df83f983ce5bfa010c4d9004212440bf8d59040a35141fc8ce32312352226cc17f1ab20814b778d4487f305fcb9c8d58804312440bf8d59040a3514010816f1aba150c6a480d303be03cc67196ef07f10fd60cc8d470052009c04380891a9e0fd46ad449b8d060a5a1fac54b0dce0ab40d384f6852f4434aeb849a833306642a78d6309b235341028d4503c602140bf8d5913a603e4010816f05fa4afc14b80d301ea357429a83f51f350a5e2a796f8833308146a284d91a9a5c8c6a8819909b235340bf8d59040a351414b8d550d223c0467189171a911a466a8974f10810a5e0cc974f09b23534420817f1ab208146a2802102de14c429a80d31aba03cc67192971a910666ba7854f1ac613646a682051a8a078c0bf8d5913a603e401480d106120c0c6aa8d4f06ee0e9c14b8841033214e42e78d5b0e3a13da2a7c4d91a9a08146a281e302fe35644e986830a7a1a443728d512e9e153c1bb88311aa91b96348817f1ab213646a68683040a351417b8d4f2dde200a348c491040a351426c8d4d2e46153e0bf8d590a7a08146a281e313a6021426c8d4d0d063db2248c02102de124226cc02102de136435b974f1aba354417c901e89b313642a782051a8a1a441828d552dd62102348c085040a35140f189d309b2153c0bf8d5901f2009c13583690dc9153e0bf8d59040a3514010802702de14c429e85351ac63574183901f04d6034c079977d19c513660c4854f060a1a441028d4503c602140bf8d5900b6274c3e58d6309b23f5429e827119c62394bc18d4a8f971f2c6ae81890a9e0c1434882051a8a078c0bf8d5901f200840b7854501a65c943e887fd2da51f2e0c4854f060a1a441028d4503c602140bf8d5913a61f2cb5f469182fe0814ba792bf1aa209d426c454f8a9e3584348974f2e791a461028d451aaa153c6b0868b1ac61a440bf8d590a7a20f2420c17f1ab208146a2883d810a078c07c89d30dcb5bbc7df454f9aaa06240bf8d59040a3514010816f0d56136418392bf0a9e14c429a80d31aba5c9407a80f31a921f446a887fd1f220da4ba4454f840a05fc0c486ab09b20c1c95f8d4503c602146ac805b13a603e40608ef30d22403a26cd54722de1a7c3aa811282ff13640bf86911aa905fe1028d4500b605fc627854f0dca353441e8d4703c6274c042868f1ac21a6c6b182630cee00840b796b91081238e2a08d5c90831c442a6888901a603543f8483d821e044434e483185f60c046a88d4f2e9e4a3a372c2051a8a5c8c26c417f89b208146a2817f089f5bac6aa417f82fe338c298802102de01fc06983091ac612d47d2417f82fe02d47f4417f8a6213641028d4502fe357429985371ab6358c2278d4d07eb0ddcb7f417f8a6203e405e82051a8a1f443fe815b0b5601a42a784d902de12cc6af8d610d2a35441fa856d0c3e05fc89a879d2c0e16fc2e18a3087eb1f6442b87d11f1602d4298854f09b200840b780d30dca353434d83052b26358c6aa8d4f2e960f8c1fa46e58a9e19dc26c82051a8a00840b783771f3235548bd8d4e8d2b08146a2802102de20c22a7c2051a8a03e4014854d095616ac2a78d5d096a338c37280bd016a056c7bd86948dcb153c6ae854d09b208146a2802102de1b946a88831a12a03d46aa900b06ee3532372c54f1aba12d467182051a8a5d3cbc086e48a9f08146a297810a9d1f9e01b86b7247e156c6ad84f9244d153e014854d095608142a78ce30d6e16ac6a280f90e1b5d8c0ad454f805215342558d5f0b5608146a289d301f212dc2588d491ac2355c0ef86232dca056c6b188070a9e22e46a8885519351b96014854d095616ac1fcc2051a8a274c07c815b07f2226a26cc54d0dca3bcc3eb87e719c61c346a684d91aa22046ba78fe88d2b12b47f18d56889f08140138c4f0a6e358c6f7931f068e24dc227811289b305bc62784d905f2247cbbf86951ab91c363f38ce30dca3bcc3eb88051ee2274c389870d1aa202d426c47e78dca201c45c84b5096235246ae8d571abe188c64d8cf91aa213642a792cc8e1b274c386806c8e2743d4386c00704a11b961028d452f0208146a280f902b113661028d4500b6274c07c80290dca0bf417c82fb05ee358c6a68d551a9e079c04384d91f661adc6ae84b31ac219f49128f71100a434a372c2051a8a274c07c802102de034cb8e80d519c635240ef81591f360fe677980032b05) (q (ReplayFast.packedGroup 6 0x2e66a4805d1a9a05646b08735004205bc418808102e20e146aa892d107621646ac88b90a6a5b1202ec1591ac21cd4010816f05ca01746a288310172356418e885911725b142dc81791f0605ca18ed74f1a925db418e40b985ca14d434096c5116a3ec47e1908280bb0b94ba781591ac235240ef805d1ab214d46bb405d9062357c05c8d4903be05646b087352e9e018403f84b100ba14dc2998d631ab641fc42a8d552be222da02ec2e500ba3b6205ccd4903be0b9402e974f02b2358404480b9001e356c22485472d8a22d4a7e8fc30b56417412941599a921a1c6a2805b03be12fc6ae86b704fe09dc13e8d511a9a352c6a996f108520dcc94988351f863dc4779882510a6056441e831d001a15543f740118a6a077c2d687e700225a52343c7f10d0d20f6ba796fc8fe320f46a4802102de313c3f881e103ba35546a385b90b763564b618d5b0a925b3c2f384ef03620eec915483d9a9212dc25f8d591aba5b0c6ad87f11a9205bc0ee8d470a925c5c2f3861e8fe35bcc3f884b71ab120ee010816f106f16e40b948319a92188c6af47f19a925b0c6ad853500be5bc435b8d5f0c46354c214827704023534411881f2dc22394aec8d63010e19dcbc347e783be16b4ba646958a6a41421f7cd591a9a0fbc6a582070aa2358c9218fc310a63524bb6916487df5b6cb7c43758a9a0fcc6af854d00ca01640b78c4f1aa21a5425585ab0b725ac46a288110fa21f6c3ea87fd11721fc4135837506d2351c0af80bd03ce034c6aa81992e0635843f383ee8fe31adc18282ff060e35546a78d6303ce021ca8746958882355c01b84491ab6153435b806d247e1cd43978d611ac60c1c34a43f382de02dc805438b9a9e35444188d55071635444188d5508465c141b4974f00b201a4010816f1aa610d47c0826507e6281450c83a71a8e06a40d981f91046209c43688570fe20e8a418d7052e9e00841c2838706fe35146a984292e0e0da40b787d10ffa05642089714900709946a88d5308525c141b4974f00d200840b78803106235541c2838706fe35140be970714321f441fd87fd2e2a0562418c2651aa2200c1d9825d04c2354c214970500b201a41f082e7071610d41528a19055e05f4a738fa0900709741308d532e9e200c6aa82e707160a941578f8d100b4004429438bae0a0da4ba78021074a0d0c87c8883110e1f547d5970707163512401cd5308525c141b4974f00420e141c3837f1a8a3eac42b887107461fc46a797070fa21f5c3fe88251f225ab49568d468fe310a4ba795e3208a1ac4bbc43f3a9ce05f205bc26d1a9601a401080b71d62353cb9890d11a8902de07a8d5d1a92354cb82836900b20354010816f1fd21f443ea887f07e635141c28d55084202dca8797771ac50fce06a826d1a963fa43e887fd1a92354c1b480352e623e446a78d4707e608546aa832922bd06666a98d510f961f5c43786ab00d2031c0cc96ae8f9703547f446e5ae9e4002371cd57006e154c0349703247e356c26587db11720b94ba795db095e355c2dc8d452ea63554b818837017a078c3f38d468d2b1f6c45c87d1111614cc2578d57231e10f480c84dd2aee358a348c63b0ce5153e96d8d5a840b0784102441f9ac212fc6718d530a9e35442a28d490852107c6a686950d21107e6b084bf030e35246a9854f1aa2338cba78fe90fa23e2c44b841f0972355c2598d59087600840b786e31a8a018c0b8817306d216ac7b484931a9e02f417284292e9e1b946ab803720224a8a372c2e52e9e0da485d8d4b041e0164214802100aa53fc0168d5b088202246ac85391eca1fbc15788872e320a92371c373122d1a566a88d490852031cba7868b04e21c8c6a586cf1fce20ec3e88eb110fe0da4b82977d13d6461220fd74f05c20c2418183071aaa353c6a6836d083e3da47e18f8b10a61f4418c82b11a9609f4b6846919aa25d3c0b78065060e1a2cac9970a8a9f354c6af8edb0a9e018403181830f22252a2a7c16f1bf9137e03180692e9e354435b8d5d02de0fd480f44d9ae9e354435b8d5d02de01a41fa891f1ab23514b778d452e9e354435b8d5d02de01a41fa891f1ab202d405880b3203e01946a686812e425c7c24a43f599c65d3c6a882fb1aaa13641fa8d5289b33514ba78d5105f2353417d8d5506ee0bf46b1867d05ee353c7cc8f8b0fa220d477980b102b2001403843f599c60fd46a6974f1aa21adc6ae80b501aa05bc03197731ac619f48718f8b0fa201c4bb880371ab212462568d5687eb5d3c6a886b71aba03540b7806505f209b4139900b2ee6247c6a58ce30a7e358c6ac80351ab610fc8b388a10fb643c212cc4b300ce05bc12c8d631bfa0a2212cc4ad1aae12cc0b78259123e0a2212ccd611a9a19f4671803704b2353c17b828884b33e647c587d100e109563e890f0840b108c100419986d235242148f9c82c3338c0b096ff016a02f4032817fa00a35320b0c16f1bfa35246718d5102c214c40b780d302fe35343d9977d19c60584ba4417fa52e5bfa0b0c3070612353494b8d548043313c014817f1ab206646a3810f02220084298853d0a72358c6ad85e70dc613da010c1610042358c1fa849109b208146a289d301f235240ef889a804305fc6ac80211a9a1a0c0b0849109b208146a289d32f020a5a0b0c4d9004235340bf8d59040a35144e984df02c2) (ReplayFast.packedGroup 6 0x57687b8490817301bc6ac802102de539c2dc817880df00840b780b9017a01bc0ae85ab02e6539c0bc40b980ca353405c8d5d04aa008c172805d19c65d3c3e242558d0609520aec06f00c60a5c29c815d1ab50a5e05c8d5d004601946a682e52e9e0a5c24d82558d02107c6b1415d817235740b78fa70172357401180651a9a0b9402e8ce32e9e26646b1841f06061a046a78f9910723e2c45087d1092e002487a406f804601946a6805d19c63514037867702ba358cb7796ff06ee381c41a8f8b1de61f44911800521e9057602e8ce3004601946a682e52e9e2662037c02300ca3534172805d19c65d3c02c815d1ac61a0c29e83b300dd057605c8d5d004601946a682e500ba338cba7841f0d023b5c6ad92db07ee353a05cc48d004601946a682e500ba338cba7816f2db20fbc29a8d630f8a19dc05c8d4f0606034c0318d4507f20564044854e817301946a6805d19c6008cb6c8d6301725bfa0acc0591fd902e60328d4d04160174671802300ca3534172974f01720de412840b980ca17446a6406580ca0c1c6b18023017235741828d5500ba338c010816f02b235641ba8677094e09a40bc8d4503ce35ba0acc30b00ba5cba05cc06500460bfc6a78087060a35541838d6305c25d3c02e8ce301721ca46b084b3097235646ab853d006e567c065c1e11a9102e617083071ac60bfc6a783051aaa02e4ba7815902ba213c065415d91461c3a0acc3071ac60bfc6a783051aaa0174671974f0a7a35642568d5721ee1f6442b80ca81730174671974f0d9e1b446ad8f631aae00dc03687d10fb2225c42b80b901975ba46a940b98e521c1c3828d61096641446ac406581723574032816f203902e6032802302de02e46b080d30a9a3564b6496f8817302e46ac802306160174671900907e2358a05cc05d19c61a3c1ba4023817235746a8815d004502e66a8802300ce056405c8d6100ba338c0b7841f0a82358c7cf8d4f05de09d46a6820b04f6094c6a58f8b006a0952011c0b91ac25dac6ac80b91ac2008c25c8d570876107c6b189cb2ec9008e6ac81591aba008c6ad805d19c63ff445087db0d6e3fa2011cd591aba14d402e8ce30d6e032c0ac816f20163534011831d2a62353a18ec15900ba338c0b782f71f3e0cbc03182c11a8a354c6a583730639008e065816f201635346ac86b702b2017467183f51ac60bf406980230852353c37382ad08025d7c6aa44298a6a017467186b72a610fd617983f48197056405c80ca87eb017467186b713310fce13682dc819703440658d6100ba338c0b7827b04ea352c6a680350aa2358c9228f8b0fa25bb480f8d5c82b302e46b081591a9a0fcc6ac86831ac6107cbb38d5c87e7056402e815d04b235720aec54d02b90b662a98dcd247e10f4b7687050fa2222c26e415d80ba338c05c8d6104f6352c01a81591a9a354c0b796ed0fa23e2caaf8d5505f643020acd6cd01730174671816f017219dc0ac8d4d00ca0fcc1368d4b05b2356433d8d631bfa057216cc05d19c60dd44714159817205bc33e86811ac6356417e82d8817302e403180651a8a35340ac83f52e4625921fac0b902b21aac3bc89c11aa61e4c6af41598172019c03280630d5632bc9d18158863b5e14b3f41598172019402e8d4d00c635146a98373030624ea05cc0b91ac60174671816f063a35340ac8f9f01a6353c1fa83f79f320de67c59728863b02e46b1805d19c605bc805854d1ab20c746ae853f1ab610fc8b388a10fb65bd218ec6b711520174671803521fa356c29f815d8e1235720acc2f300ba338c29881590f8a54da0acc05d19c6137c26c40b982de0bf477440b58b723512059c2e91f6501760ac8d611a9201840b7805d1aa209e41398d4b1aa6353405c80b301621adc6ae8dfd1ac619f49228835110a02d40ae891e816b01746a882791a9609cc6a6816f02b2358403080b90d6e35746fe8d630cfa491441a8885016202cc6a98d49016a5c740aec2fb1aaa0db41fb40b59ab201746a882791a9609cc6a6816f02b2358403080b90d6e35746fe8d630cfa491441c88a1016a14fc1bc8d5a817305bc02e8d5101725c74b7c816f00ba354405c971d04e609e46a585430a9a5cca05cc05d1aa209cc6a681591ac2352417082fd05f60bdc6b18d551a9e19f40f0928f0a6e14f4bb48d5c80bb01746ae84b500ba35746ac80b901e605646b0806102de1a0433d8d4d1ac60c1c7e540b99ab202e46a2805d1aba03cc0ac806102de0c740ae808701120ecc6a78d5b0a7e034cac983030d450c760798061004205bc298853d01a6358c18383031a9a353c04084bb1f3205cc6ab88390b562284972415d9a9205746aa81e108460b9c02f80f32e9e05646b0806102de5c4c427974b1ac6151406983072bb235320aec0f302b235847ed8d630cf61ca4174853d2d8e0c7205cc30b1a92354c21480b91aaa10d41b7855504de05746a545559aa635541b78153071a02044fc40b99aa635240ef805d1aba03ccba7830b02b23584030816f2dc602e46a68283201a1a041b996df2e123db205cc3052b2d01766a4805d1a9a354c21480b91a8a077c34385551ab11a1e0ac8d610e6a5d3c6a488310402208c4138fa310ae578c496831f2e96353c6aa82af1ac6085475d915f2e36351a2aac05d1a9a02e46a28d5304de352c0ac8d6100c25b2481396611ac5))) (q (ReplayFast.packedGroup 6 0x351405a844f00ce35340078d4500ba338c006802301aa031c010816f002e09b46a580352e8601b46a787d1042a1ff40378275065a45cc78f4017816a0da40338d4d00ba338c00680bf004603546a880f705d20b8c00b8d631a9e356420f8eb122221aac33b86991ab643ac9279276816b019c6a6800f1a8a0174671800d00460354010816f016a354417182e71a9e355410a8fe900de5d443e840b580ce3534006800f1a8a008c05a8d4f2e8622a205ac0b51aaa019c6a6800f1a8a0174671802301aa00840b7821500de351cb528fd8816b008c07a8d5d00ce35340078d4500ba338c00680bf0176035417a96a51ac601b43e890bf24f901be1de919722be06c42f896b480cf5e2c0064017801a0b9c6aa82e31a9e0ba46b182e51a9a02fc05d802301aa032402e8ce30042313c34d8ebb06fe0e1ca2985ab2e0e5cac3e8400d801a017405b802301ee35240378d5904b2017467180b71aa2019c006806f1ab2008c06a80171a9608341388def1aa635846b188050169005e02e8ce3016e3544033802301aa031c0b78fe70fa21f647e288570172353c96e80171aa902e63ec88570fa2228c05b8d5100ce00340378d59004603547588ebb0cee1a3c6b18d610e520c6c1578f170d9e1c2a05bc00d017a003c6a2802301aa031c02e8ce302de03d4bbf8d5d1ac602e46a687b32eb9019e006836900ce353405e800f1a8a008c06a805d1efa338a033c36900de356405e800f1a8a008c06a805d19c602dc6a580b91aba03d46a497951f560e2c8b988570966358403380230172357407a8d511a9201bc6ac8729125a177c6aa40b980de356402e8ce30a6e358c34d8374816f09b46a4805d19c6200c1c540b580460354b60974a80df003c6a2805d0a6a14f46ae806782c2358a032c33d2b85005e1048290801b00340328d4d002e008c010816f010e02240428d4f1ab6351c10a83bd232e457c0d885e12d6901960078d450046035402e8ce31a92077c6ee4017801e35140118d4903be035402e815919c500360078d450046035402e8ce31aaa079c0bf800f1a8a01746718023002e35446a48d5501aa09b46a58035127201b40069754802f008c06a805d19c601640078d451aaa079c0338fb31f8623943e880171a9a0ddc3894017802e003c6a28d5503ce017467180590046035403388e50fa201946ab806f005e00d46a5820d0046031c061805d19c600841358677005a53fc2208d5b1dae3562037c00f1a8a35540f3805d19c6016401180d500ce3e4a032c05d19c600dc03240679aaa003c6a28003001a5d54032c02301aa01740368ce2802f355400b8d4d00ca00340018369001e35140f3802301aa01747f28ce280cb003c6a281e700ba338c1b4806510023542032c0b50045005e0078d451aaa079c01180d500ba4014671400f80ce02dc6a680b9001e0bc42088d54801f02dc6a6806f1f16019c1b48f691a9e008c05c80650f0a005c6a480d500ba338c02c8251001e239498081dd2ee9005e011801701ea35740328535052d02e605b8d4d00de3e2c03383691ed2353c011801701aa017467191951a9642ec9659788816f019c0118017016b01746718265016d01be3e880b4802f019414b8d5100de353417280650b5602d43e888971f1602e412a8253002e125a05cc05d01ee008a05ac05d19c61f2c011406f80ca008c06a805d19c600840b7806f02e21e141c180b50fa25c1a05ac05d19c635440378023016a358405c81991abd02e60b7802104ca05c205ac87f02de00840b88d53070a35541388d4b00ba338c1b489eb2e0a3522037c06502d6019e02e802121a1019602e8ce3004205bcb888172804701bc6ac854d00de35640328d4d02ba008c6a281e71aaa05bc033917b1a9e0b143e88f8b2b36354a011c0b50196357405c806f1ab2019c01180651a9a0b9402e8ce3004205bc0bc8369058a1f447c58f6904a2095c6a780070cee576c83280d31ab6355c18182d91ac50b1602e8ce31022008a05ac06f1ab2019c02e8ce3004601946a6974f02de02d46aa917b1a9e0b1433b83f6858b02d46aa80cb1aba02e40378d5900ce0174671802300ca3534ba7816f20fe358c1628fe91ac212bc37142978b72356205ac15d00de35640f380b482bb032c6ae80b900de3564033802300ca3534172805d19c65d3c0b782971a9e05746ab803715c6567c3e88089001e3e2c6ad82510a8e45ec2e88d5482bb0a5c6a780b900de3564033802300ca3534172805d19c65d3c02c816f02ba3ecc0448d5b0a8e034c1818d63063a19dc7bc431d80de35640328d4d095e0ecc33e8d60852f02e401180651a9a0b9402e8ce32e9e01640438fb302bb017467186e50045032e05c806f1ab2019c01180651a9a0b9402e8ce32e9e01640b78541052e034c1818d4f010e032c7d987d502b9032e14b806f1ab2019c2a0816f01a60c240658d54852f358c0378d590172008c0328d4d05ca017467184b30dca358448887290cfa1c4205cc06f1ab2019c01180651a9a0b9402e8ce32e9e05bc29880b92ea635548bd8d4f063a357414b8d63095a355c01b806d09661f446b08f8b0cfa3e6218ec02300ca3534172974f00ba338c05c97531aaa01bc6ac80670a6e41fc6b14297804601946a682e52e9e017467180b92ea635540378d5900ce41fa05cc06f1ab200840b780b9106d) (q (ReplayFast.packedGroup 6 0x1b0e7a883d50d861ef45d646c38f7a0f54361879917011b0e80183dd079e0f543de86c314de1ef408e8f3d11763cbc5ac8dbb83265082361c7771ea20f5450e8fe507aa3d441578edd07ba29c42c6860b0d862e9c2ba8b310ede3cac31786371b7656245d55005a36e3cf2801c60b07b20f5498683d90c164c3a800c87b11be5082361c3d50d863ff63058b9a92f325e42cc41bd837a30249fc85d49fe326f45ef46c38d861e5a4d5d5151f9d08664d582189fcb0204ae54f5187aa358630583fe843315e44de90c71ac211b47f28f9329b208647a84fefa9b200b432490769fdb11e43484fe5a9a641dc0a394d9088257827f1c4b32d013f7e0c985751e653e3e7c788229e673cccafa4fdb9daa53e42de49e1a9b227827ecc22d047600b27c7cfa30d2927863c28f8f13c13f562bc914c9fa328c44ef811d13ed2d9e5b486b116cd3f2e3ab8347286129a65af8a69023a2b627e3c673095e19ba7e1c0a3028d2b261408eb105a90bc65648af116ee0e6459a42ed85e20bb472749ab9356498a7d5ca47143607dc4ee4fa5a36e0d627d0cba10f7630a27cec7530e9a1d64bb04f9b8f721edc5fb4f9982165bea10dc7570ea61d6410d92b719f61a820d4c1a90bd13e5e3de8bce8f9f15dc3e74f93825604ec016483983ba20e2509c641142517861a385e08ba309042e84f9183ba54e2008c0e700213e3607392ce9f131d849e24f05879e3c127c1c6c12b793e0629b9018804b19340124e69819a39a27bec53924e93de627d97409a9f1bfc6a74f778a6a42327b6c69b2e75030e1ec80c29ed303d49414f678bf252925e2c17b17893d9632095fc9c1318ec7044f45842657b2792d6392c9d3c7e29f91429e0f06d4ac74f038dea429a780c1e91ecd3bfe07796629dd317cc2d44b5588262d52195c06106553b7e1ed94e29db30f44a054ed78b0254ba765c34729d53aee2fb951e9cd31024a204c8587963c924a2c39b27f5250e1a293ce812f025c983438b8bce0e2a444c0511e8920e606c8c848e23051c0a58053228d1a560f18942892b17d431542f385662512103c20724863e2c3e888391112228434182f30a7a1a54745849500125bb469584bd1d3e1c9c3884e4583d645ea721c42d0f5538b62f38eea9c2b0c0c3738e629c0f17d437d856708f214926b7c62f0d5e17046b74ddd8d8a56fa451c62f11461ab49a0859a9b9b1bfc7654d978eb217944db4d958796556a6c8c3d7110d35be6278f0e9ac7132c83284c89ac304ec23f85a4962f099c10f4b159ac22c5479d8b169ac32c543b98b169abf57e484585a29abb17dc1eb9157234d177e36585de9ab711b42d04d59826e061a6abc26104ca1c8a6aac77f27b60d0c20893309aa715d479e85d5022a51b26a8c6391319353e23c8d4d8d964ca26a5c6cb10d93526132838c9a8f1bfc8944d458c5e116c627936e99f308c435b4ce38ec2453a64dc4172465313e8d788c096471bf41ea832726fd2b3e32b91d113a528a65148aeb16320e7456a4a2994522cbc1cf8b5694530e641cd8bac94271c5487986f30df21dd24fcc77f29ed27ae2fc85a093b716f4080941693a70cd41ac46c98d921de24e0d3d306b5266672783a71ca525961408959860a09aa105c20b2bd524ee26b91f50da524de0c995f4924b532c0be46918dea1a4226ed0db0dda0f8426e491786722472488d1df2241238e01e84632bbe024a45bc22711d23d2c454d6790cad229e05a86a0914716fc9b7489b842e0d32443c32d086d221629a91889107077c0fd487f8c5e1db43a24871866a4a32436c479230d21663579138835307b40d4400f8a76003a42ac3052131213e4ed8a2d023a27ca420d0751eee41a241ec0fd0fe920ee0ea804b03a520de8739590831f02240c74835851e503a418c45b28a9209e083934690235cd41c6480384c2100ca6748018be604f42d187590afa15fcb4447f18daa46c41d547e78cda429c31e93628f97040c0d547c5809602a2389cacf0e251e4e37882dd0a9648ea389cb2716111c3e040870b8d8a0a2a384c6f724f51c1e01582a505560c0c95e46e5a6a6195a371ce150ca638b235bc5db0ce11a6637c829f079e0b72343c73b0f2917861fd938b02120e422efd555278e176c8f98b228ba33d6c3658fee8b37116c32a4555890a4aca2a7c3d306cd140e31c86bf2825137e19d813906c5137614683aa89b30f740e9449b84ca5602023c051008e060a248c66f0f4e42e2227c4a724a510a61ec82392171107e78b962a87f34a441e043f78052007c0a343f58a7e144427940218042365c6c182b11b210fc62b38ede87df0f2c218437986f2292451885bf14790e2e0f6945e870f07b40d8437f8686548a1bcc379291228a21bcc5c5253d0dd613a8434863b1d443ac839085b31d7c93442c589ae140c7d4429785d64a3a148c335044e58a4147898303720d6212cc11d24ae166a12bc76327e5095623b8cf484a71bf433942518e9e1d444ac419987b6449a0bfc6f90dd505be07f8fde82c317049b7415da69a05f20acc6f9053e1bc2065c4e72151030e122814506c902ee0168eb308e2447205cc0ef014d02de37f91d4816b1d5c3a7838e81671bf411e95ac80df040cad0406781ca02ca02ec1bb1f2d008e1eb84328043008473482b51c89008615b82b31c85005e1e98f48801f10f48be400d801e) (ReplayFast.packedGroup 6 0x169c0fe857f0afa0914119802ca9af0c8419480d2a9a317ec2d481d9009e0b3a744c9770f693a1e0cd83229b3b186c0694d999b3a3a1c27e84fb1b313a1e74385011b3536766ce8e9509fe3a22a67c32d01a552fe30881b0a94b026c307861101a64fec1929202a94706c46eb5489822a26aaa36c1370bf607643158ff722e551ae13e815ca8bf0a0cb8e82869d7717ec75d9121026e45cc315804f0a362694923545d8ae641caa2bc32d203551064a981ab06964fba6edc4010796376aa1ec0ed01590e0ea2e852680c301841c1516580c24592871c06121c525de0308976a86b0184aa850bf80c242fa2c3c0610b0d437e03090dea177018485d4fef80c23fba444c06111113f660308fd89f2701847c949e180c227827e5c0611f9539160308e449abb01846ae480180c2200235bc0610d6d209e0308826a58701849614fa780c23e9a8b6c06122d950c603095a29bfb01846fe40bb80c202ea08fc061023d1f0e03087c2a8270184a7645db80c2176aa05c0612c61406e030901aa8030184a8c44a980c212a29fec06127f90c8e0308322a7f70184aa749a980c226a29fcc0612b89177e03085de9db3018476c4ed780c23b5a76fc0611dbd4fce03094fe87fb01841fe53e180c253429eec06129bd158e0308562a7a70184a6b53cf80c253629a5c06126954f2e03094a2a7930184a0052c580c24b12363c0610d8d266e030899aa3e701848f94f9f80c23e7a8bdc06122f545060309140a2130184884507f80c241fa84ac061212940b6030902ca03f018480f493580c224d211bc061046d034e03080d29d73018475c402d80c200b2759c0611d654f16323943ca76f541c1c8539d867a556212bc6ff04ad4dfe81e911ea0e718bc3b69072954f44cc55353118c5e4c448aa537d844e047479e88c1118a23b4432835906b61d049ce51d78c6e475a0ebc3dd014a52fc0eb84cd27b91aa632086a8a6f71bdcb0f535590ee0eaa8a1d143238d4d4e1938436a69b09947b25143a28623c287cc3390ed6243a1d4c63109ae15d422d90f926de476c46083a926a94d1e030843108160c8c21b5337804e515a994ca351eca4c8676a8a12a63f064c04781c0959f089c08e8acea61f01843d388872aa126c63bd89b0a61b0a7c9e58158a60f02bc8f7804d0d214b3e1139278a59b1d6c81ec06120794b2e09492aca57f1c54abf52ad80c251aa94fc061045e528c32390bea537104c94bc71d0f694a4e2f786f7241926d63d389b4a523101c8d34cf980c233e2947c47113d54a36030813f29c149f607a900aa4f704040b95277a9d205ca927c43b08c5252e21d89ca928f0f4c2184365866a2162101c3d7086d07f692783648163080c05881fc80c7023c15f40619db6252c3db894700c601840c25275867a40422ffc5ff0f55252e0318061030a252a898c5ed226149a6110911aa4c714d424952618b9e13ba92bc5cf032d493e3ac85a6a48f074c6b981cea4874df41ab523f88f23822916c6c5098d3dee7bd8694a457050c1ed911d0eb20d82912c45b1add1a163178684a44711f470451d5822a16a28e5c62f0d5a19528d8c2a3078d0a4647388f110e621344328290a35f15ec75b51a3a1c24f848b14d018eb60efc680519d8aee5a328c7c13d0a9e0f4c8d581869f3b1bac37883031a010c061808f9ca3130f8421851878f7a2dc2492c1d303b2458c49251858f6e2da28bec6fb090617e494d517988f227c28b9c5fb0b5145963b094c50b3a22228abc7a3086d450e426951ca273023c00651278df64a021c1c38302d642fcba251118bc61524a7c510daeb2056a881cba30f7e30a287ec7b9182943e626b93b69fa714cc27e85591fa60252878c7b720a1439e3db8ba0925f471c476892f0d0d438e75985a6a1bf3e4c2d24b7b8aee2dea233c593007e119a869c0291dc543060d98ee2a17f1d6c2c3c5890b0d42ee8128583266d429e2fb84d88b0f161c01643e396ae2eb41f18b70a14b1eec3db8b7487e31bfc1f8509b87aa10ca84cc5370e5e1572841c6370e0a45fa83bd2d92d3a19ca82fc521220941760ac854b223d416e362936c81ef01ec07b50519d6a308460285bf17dd27a64f48a4ea08b1be4324829d0dd941061e7829f1fe90fe61fc83c8a04f1704517501d8a9655f2089c589022540660f583bb2d1d3f767ee8794a02b1d8482d501188020f2c1e0500f80c20114b0c500d8092122a7fcc38512b13a064ee811d13e939d629b8ff89b6739d46d982b31d013a8675081cea00f073c0ec85f118053bd677a8694a0070f6411c83669d43491c7804e91810e0b8c7d942079d42392474d8e91040e39727f8cf7d200e56427e1c40100453d4622d937b0b353d3e2bb819312753b762a59238964f0a74324953a902b0f741ea8a710f7e2a5a361c4172aad10862bf8fc284334f443aa898c837b0f743058f510d861ddc9e4860b1ea20f7430a87770d86400c1ec83cf07aa1ea43d18edd16d630240c981bd164e292410c8bdf27f20474210887710f622fc40d88df0b324494887845509fe022c26690df177d10860c98efd08423d3ca1a8814837b1ea40de900d022a3fc2806cc092013064c7e7885b10c621cc40d8efd084e3d3a0decc090326163408e955310b6218c797881b03793b763e086c39ea2182c1ea86c30eee2e72361c61507aa3d4436187771729)))) (q (q (ReplayFast.packedGroup 6 0x113635585df23e61e9c37e95b9065e032407a844c80c31aac040828704ba5a543af86710eb612040308fe10b0e3b9c0c0447388e627c29c4c38529c54a060b196bd2a790e4e1a3839299d31064b734491812e1aac31c8ce904821242674c0970d561dfc13286391f3a1d7c67492552a75425e03f84ca99d3025c9f187210e3e4a0430880d30d561dfc13292530c721d7cb09807b28be3b2cb2393892d12425c22086050cda52fcafd92d90f1e33a4aaac7b72aa94a0604b93e30e3e1aac3bf826524a61e1c94082312d7619ac2588fcb2b9e2e6ab5dc787012e18e435596bb0cd94a0604b86ab0f0e5aec94056cdab0e40dcb64c71b09dd58c6b189252ad8f53140a456c38d563c0c3bf92f32b72538c18387a7016a19b284dc32321355766740897f0b2d534e026805103b14b461478ad89f3b1e1c30596bd012e182ca69848108de4f3c7ce875f02da176c2da93669f3b025c9688f9d0c16534c240846f279e5b02a69c09725a21e1cb5e94d2aa4328643588a1aa9a73e743bf86ab29a605b42ef86fb29c616e4b3c84c0a9a73e743bf86ab29a6090c1c88757279e27c424f95210c2a50eaa69c6710eae5b02968c77f012e1d7c3c386ab0c724cd4253860b29a64b44929871f04ce47cc8f295d90f4e58e45cd56c18efe0e5cb5fc26129c55af62038b9aad771e9cb5cd5b917355ade24189f0ad6b11f42f996ad8d5654dcb5685a0902320440be56b1a29a54dcb56c57d0afe5a22788c47d0102413c31e857d1e21353637e8d4c9e3717dc78d56a58f4e177ab4ac6ab0eae0d1c8f98670ad270c9c1015641ac8228bab46caef162a135c5804f9d8f0a1d7c355863b0dea4ba4781964f2c064f1c222d689286245b422283431f395a26121823100595a0621b8431212a18aab3fceb9098954de33886750eaa54dab3cc0c701a215baaecd5d90ce158e68cf8436ab7b006c24496390d56550c3af866d0eaa1d3cade566381020a2ab30d28d22c1593e3af863b29a5591623e93d4a1bf11f486f4a7f82ce103c1c64405880a059c1c6439382c60e4c13794c5030529e653f8a78a1bf1aacaa1866d0eaa18fc86f56398d5619d433784890bb5452e241914b27a127ce1cf89f2946f47bca6584ca945b28b42e08a36ac6309bc2635563a26a558c8a3561f88da4f82b0cc5eb0f5557f600d80aaa7cb0f5c9f255f18a9257b20cec3d70be20674af7c83b0156375a10ec21d0ddd57b62bd85ed2bd706a408185e8883f0d0c1fd938b22b64cbc20f55e98ec215ec3ad407780ee11fc26355e38ec23acca0955e188fe132c02285a8abbf26943ad55d984de13125edc4551e1d2f465e88bdaabaf105c069440d881a103c06950b5871e0e4c20690b4ab030514ac044858bf212142d185a108e23e4a242c5f90afa3acc7c984850b51575604d80d2ab9704cc0be55bd9112169aad0c4a50d4555fea8391a084d307cc069409784d2182c04b44038d661abcacb426984d2025c20195a12afe5912ad0c2690d5e1acc20187bb17491b0e36195728807025c20195bd04ca1e0c20395b91a9202d430887a324ed100ead081b3012e55dc20155c5820606ba909c3350ae6554c9098258ab7b09a404b95a10d6656f4ae1c7bb143556f60d98402ab43568404b957799d655daad1c7bb1711568613486b32aaa025cacdc6c30341100e3618402812f09a435986af012e565e3dc8c18ab1f15449795389880e4bcc21a957d0aa20bf40694097ab1e06cc04b83fea6630d0c1fd93312715025e9c486ab269a025aacac7bb15d5563e134958f0d66564e3dc8a88ab1f4a441ff5047a08e286aac1ca470b8628ea24dc49b050d55563dd8a6e84d309a43058c7084d31edc52687b718e209a4abf9554a907520c7e75581826200b2134cc710d56556c1349576aaff1aac040818502ce33ac75c906592be4ec485b849d20c955f61968434aaef56e43d495738c2255a675c862a88071e0c355826529420204aa49647050e3f6419793cb0ada061c4af862b0b3e4b621f7c3fb07dd09a62018269114e10d2ab1c46d1f25229e3c182fb05fa229aaa4c3472a91556e3db95558f762e820d0d4b30c223ae2089c1a102251f0e2a887c2aaa302046ac554f8e421c7c069538987f64e2294fc77f08224a7c6aa449b89365284132878300f201fc9e7838f0726105c85a4c718f6e43f224dc4a50e3e126a04bd4a104ca1e0c355840725e656e4aab8c711a920e3c6ff94c10aa21e9c3d481f11df24f3c06981a9012e4daaa9dcecb29ed50a613294289f4b15cc08e8fa50b2d137e11f84de926b0f6419d9563126a0d7aa9cc3cf2ad154de3d285a0aa63040c0a4552f86160f84011552390ce251298ad31520f1547e2ba94851f9d54661ed87189e67064c2bb8f32a47b17d412b41d78bfa075a38cc5f703a63c040c047178e2e1c6406950f38e2e48f42a390f2aa2b0ce49afc28f26bd543e1a181f103da5e3c1cb54ffa65e0e5aa79c40107961dfca7992f2a9fb15dc79554f98c6221dc43c88eb1092242432c898309fe1b62a79d62322b553b61479312a3eb064c2bb91f4a9d70ccc42c54e98ec255ca9afc4d70aee064c9af85d8a8db0f44a3651f5a3ea46fa976d2ed0e89539e20392f31bfa10d2a41c1932905538e68d87b4a9c3221ca1a54df8dee40529cfceb30b454a7e94f939ea9b349dc1c641fd87b2) (q (ReplayFast.packedGroup 6 0x30543578c188d471a8c390806121fa17e43b087870f722e6c5a48c1d24fe18c455e822724ce15c47ac472180ee01843dc878f0f1a2d2460e8c150666291c35593b10102257c9b584551d3634ac74b947d01c65bdc29990ac8d47124403090fd0f0e4bac5e887b917ba2d2460e94770aea15ccb7c4077a42626fc35180772d6a2c2a03bc7b7242626fcb5a8077242626fc35186050c1617cc2b387610f0e58bc3908bc10e020ccc9068a9313e230943578c2a95272a4c3578a8e93e327c43578bfb1582302c9af8b6c93e32b0c5ff8c0f184647d45b749bfa6e61e343db93ff24261d8403b80610f0e1aacaa2847d1b1e15a42fc86fb10da27c4ade82210c5a029c29684cd0f721e3c5cd920d157a2d2460e93a516ce218414789bea7ff1edc03b93ff266a484c84885690ac2018487e83ff27f6555c9a581ed0c323214ac995a70f723e6c5a48c1d180e2da431894fca7ff1e343db8d8fab2659e403b92df0f0e1ee45cd8bbd157a30749ff808f05522da41478d8ea7ff0f2c9ff5213a4265bfc2b39372a4275bfc2b392132b271edcac952138f1a5bfc2b380610f0e1aac90987b70f721e3c5ee959716923074aa283332ba218dc436885b04424e9c7d285752df1484eb7f85690ace158403b8787266a0ffc9fd9557269607b430e8c850f121edc3dc878f1f3643f45b4921317b95bfe3db807725be1e3c3c697092dfe2a6457796fd14b55c2603b92df175e2ac4b7e8a7aadff0184b7d860b0f1a1e3cb7f970313ba5c1e04097058c224c62b81d5d1023a218c46194591e7a18145f856ff80ee4b7c0308a9d14ca2cccb7ec08f1b3d5bee03087870f721e3c3c68bdd16922c1c54495d1023a218c4618f3d28b25be660386151f3558be0308b4d0d5e2d3a975d0fd0f1a4baa57dc11d28b10b562e285c115f501de03b856505aa15b4b1756078aca15b49fd86112aae3ae28f0c3d526a501de16a80771a9a3bfc8f040778f6e01da248c7b9160d01de24890fd0d5e565c16a87b900ee581a9ffc4010a86467c219407787aa0204443943527fe15042a2807697a32f4487e96410d5e565c0b2c78102c9124624885690ac20b54b17d3fb164112463db82d507aa58bc2488bd0ac5f43f4975c0610f0e1ee43c78bdd177a2a245a4962f160d0b5635582d507fe1c8437e92ea8e431a8c30285670f6e01843058b3d2df11a8e2f986ab0c223ae43909557060a2dfc3518755095a4532b7cc0610f762dd45d08aeb17522cbc5c98b890c625bd6199857709ae431216ac2d50ace0ffa0b2c4a70d56525ca53846b08f600b40b290ba85ab018435596f501663534b01823d1dfe1d3c16a832107fe3ae40f994e2adeb1edc7d0c78d072f0e5c03087871f421eec5ba8b8115d629bc597962f88b60cccb6755a78ed21dac59f5545ab2e1abc87e42d5ab4e0b5277dd1af1df54ade0c3810103090fce1998b1c80ef1aacb1786a300ee097c95b8eb31ab61e943d483f32a895bce3c387bb14212f4675a86b317a10e5e030878714521acc1cb4b7f8d461a842568b7eade311fc02885a8addf3acc6ad8147005a11b48714d5b8b46356c7c956af8992132c250848a97eb5abc1444bd197ea2f4259ec76716792cae9b58f63098d2b9e2bb926695a72b4c1cd839d15cd2b4e595839f15a55bae0f98430a03340640f5815106c15ba62fd8f432dc948ae0a183db24560d84b73c47f08da4f72b72c781094e15e44ed89bcadc75b6411f822f2519160e2c19416adbf04d4a2856dd904e276ab6dc7590682505ab6cc3db21920d9c09f93dca51b0f6c94693dd06c15b5e39f865894c71ee453156d5894a187ab69c4550f1a46e2227c781089d28de96f8a36a9db0ce4a764b3d8ed21dac59e5425a84a141ab68c3cb2281452e37d914aad9f04748dc56c39e5e174ab5fd5ed2269405637f9014931704dc4c59172a8830f2c3bd8401190a18143da81ed28815af631c96b6924b17ec1eb8f43026e2492b4ac75f0df63b02ae7c605297d449e120912693171e9c4c58ff721d954be22a942aaa4352345a48abd183a2da49d2828f10c2216c42488732a3a54bc83c54db9d02517e0a5800c9f3b2a745328f9d16654d86a598ff72a693e76047811d00192b4619a8fa489232c84443811e89130f4c222c61b29c10e5e9a88ad1073a2b9204bd3611619018635580970ebe1dfc03083970c761bd4781954309124f3c3ad93c71d650e5e04b80610f0e5ad41cb82310486573c31c94a12bc50e5e04b806108fa5ad43c386ab2856573a1c9c1012e0101863bf80970ebe1aac030863b0dea4d349748f032c064f1c1cb83470eb60e4c08696bd07210e4e31d875f0efe0e4c1cbc6f50c761d7c22240619f3a0184b4a8611012e1244a2f952086ff0dfc1cb545f8efe1d7cac7840725e6517c6ab94daad7b101ca9056bb87ba0b62a90c7bb2a415a5624887872b9f4a045cd54db816a49daa2fc77f2d7e0e32940c77f19d7101c67594e2954b532c0ec444d8f761ee4552406189221dfc04b875f0d560184308844d0462020494084171d72257c33191f3298a536a226c4910d5602041439281070a0612030c491012e1e1c0308231089a2e6a940c77f29c61ed413082fd051111363bf958f080e4bccb618d572a9247ca030c08109223e743bf80970f0e1aacb31828704c20974030863d250211322c3c7bb16b1) (ReplayFast.packedGroup 6 0x2e845d48b81171217042b991d9289a11545ba86c526b1286e500839d14352a5669183d30f6e2a52691c7b72b852ffe1ed94d497f704c49564555867e56042aa93dc97a339dc74f90491ccd2dee315837885b31b142538781294e0b625bccb7b16f11a8e9ee86a2970f0f4c3ac857f0afa4ab2523c47f08da560475992d293e350dc260411f823e436a4a3c5f72a6a040c6eb4609a9661834304856d1d720ff41928022848f05742fe824691fb11540eb47cf970e51645be45d18dfe2ffa03bc7b700ed15ae2f996e4875752b4520415d87ae057216cd6db1792267411f96dc833b03140ce424787ae550444380aa82cb0ce4b134077848e018447e83ab0ad601dc12382d900c21e1caa28b9b299a1aac76296e3094232bc1368341026a02040b284351f3205f22b5c56b07570b6404080770366091c3c387b90f1e1eec5cd8c1d160e0f5caa591a7066610dc5b483e1064e543455e828f0756348c70f887701be37d442f95a480ef174403b46a3a7f2009c956407780ee091c16c87870f722e6c390918f0d45174635582d9058a01da2b5c2d90d560b161208a9306c60d7c09496a4848f182c3c687bb0e760b64355824700ee17dcab0862b1aba154c5ba8ba9171218145c982c50f9e11542469496848f0b6440087bb05b217442b58c2b048e1dec3028bd1026a54622b5c0610ad5174616c80610ad61eec5d4878d0f1e1aac1208a9301023bc4aac828b16b25434736945a8ad7251c040824a85b301842b588fd13e217442b58bfb05b217ec3b080610f0e1ee43c78b9b182a2c1c523927f157a089ca904a478ad61ee403082d917f6174439096e91f361d843c38b9b07ae17ec3d58c1d182a18c43bd876b13e22c1c3c786ab177a1c041938a472dea451c6034a478666307422a847f08da51f411093e104be5704a5349f197f648ac16c48fd8f722d222b5c2d90ba22fec3dd8a1b296615942b6856b29d21c0419393fb240517465fd82d90bf611f4b5642d98ba228bc30582d900c22b0447e8a01149a28ec4f889f491fb2fec1ed86210f7623f450d42d985b217463dc8a4685b317445fd87bb0c160b6450d960729650b663dd80610d56286c81083d70bee1d7c3d582d91b3e36243a9924b2a9a538c0a684011b1e08c41a64d9f87ae1d7c2fb87ab0036090c240883b0ce21d3c302954d29c61004a5f4d8987ae17dc16c875f0f5640846c48d8f029a009c0819201018e0cb403f96769b1f0f5c2fb953503a602aca6580ed018e0a147e184330f6209ac4d282169b130f5c2fb82d90ebe1eac810866b2a4e10c405580ef2996032426287b128a517465fd85d12b852a4e3ab833f068247cca1c45d19d063d6c2e8813f15250b2e165915c98572e843578ba4984b05d456e857f25a5308e8a391490c065afc23684f0981f590c5264bff87a61d8c11c8327273a556410d82d697f7570c03b83d3152b1ee447eca470f13183ca70424780ee2a54123807700c2020430588fd0f121edc3dd8a6f17422e245978ba917021dec30285730c622e4c5e88f2b16b12f4604087630d560cf4a818ef116de04a4117916d0942131a5b7c3cd2596540a47ec94704974c640f78184848f1edc47e933500ee1aac123824b015e01dc3c387b90f1e2e6cac98c1d177a2af4aa583d3011e2da4218828f1ed63622125c24b0a052a5631c86ab16da50e47c18a9388de4f7247ec7b70d45059635595bf02ca1e0425394a707a6153c85d92c302d22a3495d46a38f0e23f45ee80770d5656fc03083ff07a61a8c3dc8f9b1692307460a8abd2a9610c42b9863116d20f84547c33921f20a3c9aa4a8d8a8a58e247ec07707fe0f4c44385432869153e11f81390a9d1a8e19382390e1d09661e68b5880ef01dc3db825913e901de351825911fa2c2cb5a86ab00ee257c24089dd810223e247ec7b70d4601dcaae825900ee2bdc4fa873b0d564ec44af95bf091a115457e85c11e4d0e5e54986b11519096612c86a300ee557212cc7b7072e09644ee439784b228bc12c86a3072e1e34305839b2ba2218c46186052bb10e5e12c80611401096603b86ab0102257c22a825907360ccc1cb878d2c6646e21cbc6ab00ee257c040839717ce1abc5f1848111f10966355807712be11540308b3914ca1e3c03087bb0f1a2cbc12c954b16390e5e3db839691f3061c95b814e872f1e3433b83970c9a1ad447e882511f21f7c99a80610d4602cc5b680af0ebe01dc35587bb0f1e2a540a58a8f14f6299474094db066646e48268dce951f2a3c5174b6d8486140a547c14b266a02cc3dd875f151e1154a15949f048602bcb818f9c952b18844af8a3708aa2a540588e24952b2a3c5d796fd15612a3eb67825906662c74a208b2e872f1edc03080770d560e5c53d8a65152a2a3c1cd83330c622b0c54095bf293e3a04b694ac38b8215cca474397872e55843514ac1a04e28ea4f8c57328ee29521cbc397205e5a7456194510f1a0184560878f13e12d9e2008b4d8c22426a561d1e11f410e5e03080770d561e3c3c6839712be2b044f8c33313e12b065a68b5316722ccc54e811d29390e5e8f0839693e328bc51196ce8d471edc03b86a32df627c423e86ab212217e499a86fb1e2a14bcaed84c51a9e1f324f8c6a32df611f435587b90f1e1e34ac98bbd1a9a2af40478a371b3d26fe5a485c516711a8e35184908e43))) (q (ReplayFast.packedGroup 6 0x10c4205943529c253bc229846b29e2295c51e8a4f144a2ea451854f18f725812a77c4431f4e130a251d5af07a60d9c5e4832d0ea61d6425154db8d8a12848b784c7099211aca5fc545233d339e1968325179256bc1e98ce7293e50d46e784a522dd339e1e98325065a1b14a5f94db003e339c218840b216e407c26154e18eae1c6c2a486f2a9b70cb45e487570eb20f4c1b3909327ba5356b739435093a152422954bf97921d4c3ac83d306ce56bc251c43120960916251943484675b641198245251952b6145868f0501527e5e48287067e09aaa4ecbc905020cfc4ac84349f1319047c450879a8638f671e8db5210e383aa4bcb4b0f7a2d5a4d4c2a70556031c06680d11351523e7da8436a6074f7498154778bf214b2749c5f31ded32be13f8273195d19f6a3b867d0d023a4aa3bce570cf63982a34c3030549516681e86ec9eff03647bf544d9c7e361c15a8e4e94ab1edc52a54418f6e1ee460e54398052007c0a45433a1260d9a1b9c3731d3d50b63b1833d217d2f463db8b3286e737a4733837317a150a6160942ca7ff092c21853f9958e1ef455f53f38152031cbb053e1ad1629629e9c28912b210ba9e5c0df04014d664b2842e99cf014c02a8366928334544a08ce6a6ab221c053532d9d3a3a543688e6aa61b1d5c2295303ab020d82961d51d16e14aee17e8722a427581c31551f19862438e3de8c1e9e2b1ab43178f508c671b2c23e96b089ef274424185f90df6544c9b1804d21c618cc05380c901de13dc78a4b478102159c5a3516b8af6484c22185e8a0a745ac7ced2c32825126e13286c5093533ee316932c84b309648ec4b8584420af25bec3070f692d1e4af84c30dfe1b14aed8524966f27444c6812b0276176a592c6372add2bd61cf8b2495e72d1c59b4aa78b822a9a12cc259258123f679e92b1022a23f2572d6c310b5245e3af94b48f9f4c0c47842599ac209621f5c6fd0ebe496212cc7bb04b10c063a98cfb06021ed216ac2d515e6170c57a415787d6055c1be425984b21f3c1628d228f9f47c43b580770f0e1f3c3db8a2915d62e0453792bb1e9a57423e7c3ff1a4609642f9847d1f5e1b2c8a6812b2a6e15f4b444259a1ce096457283ff00ee1e443db8b81171215cca26956116e909668738ae50f9e1dac03b86310f6e2e045c492bb0ae617044958929122e09647ce4b79970a2de2572c7cf07fe2b0e4008d228f9f1e1c965905323e22b0c5728a6d16fa4c3408e886311861f3a561d0530f6e2bac3188b8115862e22986cae514da57445be50538f0e4b2c1ff87b70be61dac03b905325a616a42b88455261a2e849a9c6311ee54c361998aeaa0a704549868ba10c62481c22a9052a61b23c443291cf15d5414e08a85f30b4215c4575833320a6473a92ac483226147c669183ff0bee47c409a83db24a947c68f8839b2d0d4bae3c392cb8f6e28a2962d6892b594ab61e88ebaa3e347c46919451022a04d43b5807725764ab449552bb8f2a1704b4252ad9e96473cb4351f19a460ffc95685f723e2458c0e981cf2ac218ac0f88d73003605e2956c1372cd549560e991630301484e2bd94eea3bb17cc8ee52018b1e481a510c7870f6e3ff45c4473d86aa1cf43ca45579486155c51051fb97022a9c5ba51e9828204bc2ed40b79bf24fcc05b4283816608f437e82d71d621b2c14151d98f761edc5974e819d0228ba8dcc6fb2b5945763c39127a96a2e6a6cec61d1b3943f67588280a1f30be41354edf84821b2c37e8a931dbd436e07393ec9dbf50cc76f509b81ae426a2aac7590aa90b1636582c495271b2c5494b6f867a2dba453c2f9114d103e207950ea1331b14a1440e981d24262179c0d705e52d460738b50910b037c44246c787721b1a227c6bf089d42ee1e7930c88e700a4a7843b98c7a11ca180c3b906013e661c08f989ecf15f47b3418b810a062a858c3bd2c451e4e3c986eca15b14ccb4f418f80be063a73ac2e91ce937d606f8df496ab03345aa509b807a42c27ffc0331ffd20de01b88368fcf1bec3f3508f81ca5c4a824d52b2d6519fe37c867e945b28b45294d0781c2341a5a8c535211d2b4e5698b50a04f1b1492a50218f761edc5d088b728b529e63db959494ef29e42e285c314ed26762fe815c82eb2b740ba834113393e86360942a9f3b18c47ce4b998f722e627cec5732ada51a26cfc6c1224d2a3e37d866e84c70c84140421b951e0f649a98d610f0e2e6c5478429043608e430786c504c6367a10dca8f04723bc410d4f8385be0b7419082ac84371b1410d4f5babda57c4278421b951e0f649a9821a9b131e1c7608b9a84372a3c21490032ab21d643a9821b094e276a10dca8f0852086c03b96f31b11098e1318f2786420a0a74dc7b715813a0e7f085d180a6122a10dca8f04721d8c7418bc9064e1744915828b043643948f44e6d8f0239b212bc5f904ad3a0e5478e830f0e55643ac914d17353a0e54783d9047211fc23691fb0ec65b9c9e9859d258939b62538579282d373e38f94349b3f1844069807b26312a3e5478d8f8d822a4c7c14d899d3e286e3db8a1a86c71d642bf857d27960d8a523ca4722992ea62b9944c951f2a3cadd8ba8951f2ea41e98789152a2ea48c787b70912552c1e9878708621ee45ee8f9b07c22d2455e8c15183a2da42b98631151d2ea654a87b700ee35841ff88010f76) (q (ReplayFast.packedGroup 6 0x5d45cd4f5f8c8e1dec38a844b267609c434f4f559e163c843e54e71878e39c43e54f21819a0a9c7384edf84821b2c436876307b21bf476f8d4d2c0654a424087550e9e3e0c9f985829ddf116c9a1859a88d7029423583f09d571edcac14ea98c8245dc3ba86a09ce30f040f583c69ccf2b0452c4e65aa02074a309c6f90c25383e1b185a2944f1ea45134e0d897218aa673c14508a5303ea85832e9793467c1454bc1a9ba4c621aec44b1dde514a1a0c23f047217dc1a0835d0c02074c5c3cb8703b11c6609a8718947743b416580ab299628ea1e9c34103b20f4c0e98b87815603140d84b2d8bee04d4a3594cc951b1e741bc4a3b818e2fd2517c759261926a6079856e91471124b714881adc61c1e32384e58e0e13923c4c4c9297e0a2a385c07b030d19e61258ce68b0719e416b454fa1ca43f2293d63717dd144e11f919a89c30a2c87c828689471bdc85494690dd512763568a5889131acc60742d9819a031416c44539d66291a1e9c33d27ba1c1c7064373805217b427681a885b30cbc9da4175ab7605d41e98788848b196c8aa845b178d05fe3db8a2308a505d60ba96df02ea153c1e986a3058a221c8c7808102fe0b64122943501a21222122c081231e0f4c44382c50a9e1a8c16c82390ec609141e9861728690b661e9876317921c2c3ac8757064e50d424e86170946091638085fe82eb05fc76d83d3083a0d3c1228221045e08e4120823f135249d416c87530ef61df41b0817509c200b4981928d02060de48d593550a264f4c196826d286a0dcc30b80771ccd144e8d5877d06f21aac70744e187a60b643be877b048a138421885130812102c29345139db60b643be84e124560de40ba83d30ef6091411c817f045e26a4120841d069e10c44ac843704f60dcc03b851289c300a416c877d07a61d4c1b0877b048a08e40bf822f135249d411f82411db605242369147044253c47334489819e138459642d9848a05fc117823f04820f4c3b184310812102c16c802d26064a349ee91ab06c25b1c0838f210d8a12249a584c9094a1a749fd832d0511122681796af098e1504b1c42d987a610c4122823902fe08bc4d492750ec600a416c8887286a12742a18bc108d645b48d2835d200d114e51d8a51145e35bc52642d987a610c42058409048a46ac16c846b26963d7c26542d987a6091411f802908a605241b0875705b23b6c8d58241091253c4289ca3d149228c45278a53144a228c52c44898d8a1284b578a8d0d3d114e1e9824502fe46ac5c3846d09120d847b391310eae10dc196827b286a1274262943708a5122623683d30ec60d742258f5f098d0b66122817f045e08fc1208763091200b49ee858526ce0b6479044898052127c2c1417f87a612242a788870d46191c01594350a261c6c274817e89130f4c122822f04721224b7188870a27552c21894351e323aa2244c8810d56091411f8241045e12241e987632a9639943a9874f0ef60d847388149005246ac9e9904f232a122c37b8513215139c6122823907a608fc732954b110208bc244930308da537c3bd86ab08621ebc78c8ba92bb613a49fd96391ea93996aa588810d56091411f8241047208bc244876307a610c48d58f191cca39c4b63836129c23834b1c96af1ac539c6218840b0812191c320904f17ea122c196934b292650d2732c239045e0f4c2188f19081208fc3b19303170e11b432384e50eb60d74a70913127f64ca41968bf49103091411c822f07a6399444096e32a96221c21887af1e3239c49fd488187a639943a983610ef6091411f8239045e12240ba86cf1db6552c75583790292040c3d888809d5753c412283d3047e39943a983612a961dec120822f0442122476d93031d56399e52c87bd17f22dac5a58c171812306c19c8e6691034fd421782a5257209ec4404eab89da57b2732c245047208bc1e9954b08623c6473296e3110e50d4754c71b1ce313a45d44e6587a610c412282392a9608fc2448edb203246ac7388e649d4b221c9fd4e71848a0f4c117823f0ec64c0c5c3846d0c8e1d6c1ae85a49ccf15dc8394e6586f24d54707c41d086e09ec8434e0d8eae13949ee4de9a7ee3c5c1444de789421b148b74d77977a17145d74b2d88d62cb2673c33d0786458c0c24caf97de2d5c54b8c131fbe2dc2616c0d31d721294264470b87a642e4385949c8a4f11ac9a58bc12bb61274aea85269783130413e84c289cb13948544ba98c8e1bca596d34b291e149a549c45b17dd27c622d8a30848b0f4c1228436894711ac2708452848b1d8c1e9836717921d4c3ab833f2b5e128c807807f1e762a4c1a08759022a3bc420e834f04fe09cc1928327054a2ea4657922b086250d482594e1048a0de41b9861700ee12742988c0313e2114c23584bb234a2f046738b2d1aee30b426b8dad8f7a30226bbcbef16ae30a45b88c13185e30c43b783a8985b2fb46168f15184d339e7328e711c1a36b47548de71d560bac0f180dd1aed27c622184e113e122067338e771bd2383c4408ea4995f2f2419f876307a60d9c3a987570946403c03c807f0eb2535484949f1abb627c25d4c4a1195d128e5e495af067e0f4c251828b0d8a4d62251c3d3065a339cb6c84a3093a50d2251cce724562f243a98f3b09460de4ad7832507a63bc419f8327054a5b64a6d949f0d560cb454987570eb2) (ReplayFast.packedGroup 6 0xf64aac833f17361d4c18089590b061e9404082632ae504c60ba8b9b1dce32bc09e81390ec604c419d877f0742184416280812ae63ae474184c30f52112c35141318252028c0ba860517f504a676d8175173604c437c95590eae0cfc6578ee7025204e401684e9085208e41ec85831d6202044b6828082633b6c5618caf1dce04f40ba812902721d8c098833b0efe0e840a287a52ae62e6a098cf83195e3b9c09e81291102028cae2960b02ea440c16c8221045e04c422386e30f7e2ddc22d8b828dc72a4c5e74447888e1efc5988ba717162d6c5bc833920e5111e6098a97179e2b1c5b8808f032635c2098c5d12862111c0988ba90de21c743d2957282635714b058eb123263c64066908b02621b8a16cc081025204e40ba8b9706be0cfc16c9318972f02043d387a9144e2e5ca2c871d2ae52e5e758903d181d1f065cb87bf0f823052561c17515852e5e5cb87bd1741303e60782809dcf51446574c2b8de21bac38e9192948f55643ac833f148d2fee61587bf17f53b1eb668443206d383e3df8a1c9b13023c9cc4d659db61bba673d6c90de132be76d8c4f82ea028ca3d4b7d9db63e0a377d4790ddd2566135895916f930ae5558a7116622ddc5c58b5b172a54545d546ef8dde2eb25fdcc31179e2d5c6028ac7152e304ca8a8b70965b4e5ca1e87cd015a02bc14280c7003a09aa50dc6110835285e7638f6b0f6904c63df81311555269e1528f19252d228e2fb8b9a8ddf2e8c5088ba716ee3c545c146e387c632ba309c6ed0dde191c277455583da06b2098c13116ed138656387bf155508ce3df8b76826329c45988b5b172a023c4d340a382ea1d8c3c38131055e10a411c83d904b21be427095ad0e2a1dec320904506be400c45184f91d824af42aa823327ba403c051805302721b149b68379142e184c3598fab0dc5228e09883d9047205d421482590df21384945877b257e286c7b28a3521e64ca44519375065218648054a1b8d8a138250bcd431fae36d2270c763026205d421482590df20f646c484e08c271eec50b44e1826210a40ba82590df20f64270876322b913860ba8d6102ea1e1c5cd81310c260f6411c835f0eae400c0ba842904b21be427081390d4613a44b6c61129ad13863b1813102ea10a412c86f907b2453c11c835f0c0a400c30983290f8a0b74146833f1de250cc02284e10d562e7c50d896c8c2704c40ba842904b21be41ec823905be153c30944e989d21c6c3754a958cfe012c34c4a3b8f761ac205cd363009602e4053852501924d12098c131058a2a524d3c1931ac925b6343892b10ea1edc3dd91d90b0e2e4c53783391e592206120911a8c971eb4ada86ea89cb15dc6154471a07a13940164131952a28ec098813d1e921ea470743a18efe105cb2b4131965a04c21b1c6050c2a0de210dc271098d051681e81450eb600ac7734145a07a00b491486eb0de21c74152413194760cec3b183a102621e0c132821b0c821d6cb0b813d06c504c61d08a3b06761d8c09883cd2a063cfc6278bfa82630e843c3817512da220451d833b074256dc4d38131027a192c0ba81452ab61edca2d87bb0b0e28849608b9314de47d45ba4145934e04f4098814521721dfcadb833b0ec611c4ac0825d212227e2238c7a708e248a4a3b80b9220d192e3bf86152bd257b44fc825d0c9522061d0878702ea22044b6c22f047e114c5cd488194760e8419d8763134e0514098813d0efe40f43ad961704ba3aca1d0ca3b06760e84864822f07b625b43b188812cc2313e3bf948b27b610449e293b69103339c51d833b074243241109161022a01840ba8c4f11021edc3dd955b2582501c5c991c726823cf2627c7b70f76556ca038b93289e2dd21d0c1751a4628ec26f83a12a0604a477883cd06761d8c94f43a1947640bc1d0445f817214921d0cce71476421c30881ad203201841b48175069e1edc3dd955b0b0e2e4c5c08a6f174a0e840c9862f10de1f5c22f8c4f2561117e22f807101023412817c21b20471b149a6501982ea339c8438611035a1edc3dd858717264cfc53750078f6e1eec39d91fb2ab5339e0ba8787158718145cd4a3b82ea1d8c12c8a3b067a2b0c57496e3278a2e7c0ba8a3b067a2b0c7628a1b02ea09643b18a3b067a2b0cb718ef11ebe2ba48549018958728ec778822f2a06421c6738ac3165b05d487c9086958728ec778822f210e540c6738a3b02ea096484386052a0642a419e8763158650e48178a1b20312b0e0ba8a3b21523bc412c833d0ec62dbc9e28f5f0f6e1eecaad8b8917022e949128b749477421c0ba82590ec61a8456183db200e348c1a0c3db1d8a53341a083db026a5334596851314752b0e0ba8ac3210e408c4008a1aa04705d4aad908702ea09643508ac30c0a182c3c38b3d0f6e1eec8ec8587204629bc5d28b790c5e3caa561c175210e2b0c0ba8259210e1a8484990f98c162e7e3db87bb170217045c445878f6e161a350c77b0e2a19045cf86c50d41424e0ba90870c0a1edc3dd955b16b2182c8494c2b832617625cfc7150ef621543da46b198561acc3588b9e970f013c5c350a982ea09643c38763079a401c7c15093967a1edc5978b93174a30ac5c483390aee18bc9424ea98ef61c543628ea8a10f05d41ff50198f764064873502f8ef619043059322a0331edc39d8c2b23f5401e37b8ec09f07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac34381151256182c43a4665890211bc76c44e980ea164437a807506ae1d7c78d91d880eb1994274911b04b201d437e8ab9164639a436593388ccb0d5c03a911b04b20c9c7e144e986ae0fac03acab906ae446c12c807509d20f5c2fd948d0ed6028c49b875f26e61edc3dc9441177a2da46038abd09ae0a3c3d586b70cca3e8460c863729da1b644ca87428ccb4f5c3328e728d6f39a415444e980ea2ae488d8357291a1dac49b87870f6e1ee4a208bdd09d22ef45b48c07051e135c2ba86cb29da18b431b866f0ce230649eb84f71d9239ca321c0a326e501d61ab807522362ae405191470be252348b5818926e61edc3dc9441157a2da40b2887710be4f048e740759572446c1ab82590c86067423986cb0c2a1adc0bc94f100ea572a321c0a30ed62ae488d835704b211cc8f986cb08aa06743c386150c861edc3dc944117ba3e6c2488eb518323c3c2b9833323ad190e26f877b04be190ca5380d309620cb41424ab986ae2b0455acd5d04b121d61eb88d910ea17dc0e9818915862ad4b148b6316ba46d45b04ab5955a2ae48da8ab495870f5c2fb81d31f86066c307945695830d5c97486910bee3832129c5fb04a647a4ab543eb87ba0faa559c7b709d12a563db8abc95231edc5774a1b823a4814995879494232ce42e0860b167d281e95b969c937f0474a4295d092f31154503454f87ee3d6a1abc97906ae1bf49a48b2301660c9c2a743578262028c49b86cb15220d5c3db8491143626fc6bb839b1b421ee4ac9808f15791e261438f6d0f110d5e09880a3126e1edc54886cb152a2a4c1ab860b15810d5e1ab8a1095270204504c60b2e090d5e7408a9306ae29940478a9c86af0ccc1cd8a0906ad2a5652d8a9915de023c6d087911b692a4e0a58e8100192a4636580af16da2cb2523c7b70922286e2c8839b0d0e24acac98f4b07361e1cae88bdc94232ebc5998a7307365744504cf4d0d0d281e2a9915093f317cc8ea930493db09fc03d93fb08691e4e3dc87b70b220e6c5834699879e0a7c3c9467f8cfe013c34c49a983da034a4bcd11b04b125b6a7f9248926f1aac974807691032ec40478ab29063561c4b782a501a248e2400c64126f62002413c5db217d087e10f875a9003190438c875a8833269c15540cd8efe033420c94e28e3f1edc5d2421f843e3aca38cd11123cd1bbe38a958689c3516c27046df818a5012351d2df0c551a7e51f84d7144919e63db8bbc80cb2a5403246438e3e56822ffcf0b1e423ada2c5cb771756135c5ca45839dda43322c0c71d0e36034a165c04d05950f663bd87150f6a0f64b0d45138f6e590227bc77b26da1ed434f81f32da913a63dc8abc89bf1024aab44a5832628fa229c3b1221e111e1468429899a40da1f1c26f04b10d761ae8a0887b72acc55b85bf157d0f6638a8641094a1524509933a87a7306c3de8c2e879b1ef460b42d985b22cea1b3d37117c90b6616c8b4086c31ef4602435fa30e2daa1aec5c3140d0d0692a84f6867f17cca894301982e2a440fb8ba285b316fc5a542c5951629f42df8a8284c7139c86c42418982131c29f89a8847f2a5c3de8a8a84733e5c5df41758d563c0c03b41299cd2464a051c12925ee313c094877b01460cf41e68763273a2dbc76285131de2540c01586431ebe50b47aa40a382524bdc0ba8b9b0c16028a09fc1d9170e074a051c12925ee028a096c7292a39028e0ba8b9b0c0a028c094878306761d8c132812d189e552426f90532942162a096c801014604a43c1833b04ca1d8ca9d94f70c8a006c22940a38c0a028c1ed8719189d028e09f8129247a028c0ba8d9f047218147548139220604b43df8aab14e22cc45c58b9517562de4147819306721dc431892ec825b2d5c6028c3117de04b419c85730ee218c483642399002313a09fc1750252028c1208239016609bc09f860513da2ffc11f413f825209040ba826f2006045405980a30c0a098c8818139027e1efc5388b77172a2eac5bc8b83032618c44188725127504fe6028bef0dc615cc09f426f8e2a5894a1f829b1435098e523824182ea04a43b186a10c0a09041ed94b51b1e1c02120c0a302ea04a43508bfa847f440ca3c8b3116ee2e2c5ad8b95175628445c18771075104a676d8128845f16049b341458efe33a209fcbef12f204b209ccb5b0f7e2dc2094c17502522e6a096ca9716e20f8c5ab8937182504a6ab08edb025204b4a018129025a0cf47628ef12a06028c120811515d205d43774135a926358a096cedb025204b4801823917fe27b409a80a302ea3b7c5cd81150c161bba096cedb02ea2e6c09a812907b61d8ca5a812d2b561c02096c76302520f6ca5a8135025a0904380412d82520f6c1af85f70ea61d8c1b3813f025a573c19f89590f5608fc0ea41359db63e0c3058b7d025217dc1ed876302721814a5a86f90dea051409f812d045e04d419d877f074227e430890b91d060974137827106ba59fa117c1290bee18143b183db296a1be40a281150dea04e4117423fa9960b3c140422f82520d0405181751ac905161ed836106ce08fc1e94139a45604a676d8ac302523bc41179503047e04e4413833d2ab20f347aa8e710ec64f149b393030dbe182c2ff41399db604a41e680a302ea3554a3d80810cf104c623e86cb2a6d04a65be860b1db604a46578ee7027205d409884290472) (q (ReplayFast.packedGroup 6 0x21ac2d7417f80f61edc3dd82590c162e243bd91d90ed62a9ca0485f30d424a6cab940b580f6429403d82b5147601ec05a87bb0e3d02d6051807b0ece18bc3dd91d92aaa1edc5758333016a50245108605172615dc3a28f7310ca11544fc40b5aba247442cd407b856a01ec638836502fe0994526840704ca02d43bd909902d105fe8f0836502fe02043878bc10102186ca96945682ff01ec372836502fe01dc3598e6d2c8105fe1b2807b0d8a28dc32187b90f6e564c5de817f15790d9603d83652c2a2b24a7843658f721b9403d86432a960d925a4c79116910d963c887b7157a30645b4822706c92d263db8591157a35c460c46e5a3c21b92564c32707aa02049ac801d15911b96051807b056a1b943dc87218d66018403b86ab0e422c1c55e8b490ef63d9438a82270ed60e6c1999395049e1ed49bb885a8dcb1ee478880a300f63c2c37284df2a963c5413284072b1e1014a6784349e2b3c8454ac7b716d21cec3c98fdc8dcb01ec33c8f0b00f6028c78a9593152a101c113808f0f6e306431786e5061610d278acf151e43089c54a4f158f6e30645a4879329d53c4603d94f09e17028c03d93729cdb560c2bc90251cda042c7c44ac9864e0f54564888701513a06320905a95830994526407baaee01ea526c0812c1927b6203860b0c22563cabe95b901a61e8c4f64a07886a55f480d49ed880e1dfc0b492f30e3a098456094d882d309946a494c12e0101ee05181690d5601ec4f6955d0a860204b8382870516183493e49ed856a05a424487b7056a29324b2c069050d122603b86ab1b96122203dc169056a01ec4f68965140e5c1a4f6ca010d6627fa03dc16900ee27b403d896493db0ad44f68e3d8f6e29326e5c9b1146a3d9430284012641281e0409451140e36f24f6c1690d66052c740878d1b912506aae854323c217cc35180a314b62bbc54c808f1b4227b4504416982d22504616c5f324252cce362808118592a7659c8b3314ca2a7422d811d044e4e0c93949419526250203dd1e10ef6183c38a89b1081610049fd9457261e01eca5686a897f71cec57b8aef154e182c57e494181463b9c3db80a3029605a474086c51b9505fe113808f1b0505a68f08bfb0f2205fc2f98bfb083a1a8c7858081030a2f0495b81691faa18040d58e0d1c7a2502785c0a31dcf1edc500d5f3140105fe15a89650c1605fa4b2c0a312c92fee5fd85f30c22183ca2b9569081210d25fdcee715262fea773c0a31526052c68d8dc892cb02040c392b7030a053cb4e801d178207c42dc84c31d720c944b2843490031dec4004edfa88247c21b9c57b06e533e62f6916a94431eec5104b17803a33e2322c645162d26d63d489b49d9315f49474ec587aa4d1a1dbc3b721613aa62fb81d29d0f1afcb184e838f4e534273bc0a320b139c621e90ac9cd3101c99e4e4d8d963c426e8d4f32715367e11394f89b1f0d147e54d7781de44ec5b7801b180535c611394ea9acb022ca9a415982b241742774a458ec2359251cca450b8628e2635c29f217631aca9c854b1d0d359637c8e929ac7474493940f78ada03da4fdc9fb2451346e3db8e80856b0be4059807585f20ad4596807499ef1edc3dd94091e1e2e22674c3d127b12cb63608b2d04ca4f8c14380f1250521d61cf89ee85f321d415a80a305f22cfa48bc3dd0dfa245a657c3d129152ec63af86f52a2d21d65d88874989f1b7c4bb4bb18262182c15a8b9f2236182c03a8611056a028c49b875f0d0e24a46578bb10c0a313a657c6871252182c308860516e6313e3db92c10f761cec2c38b7915d62c965928ba4981f491c3154bffa8da3aea50cc0dd1fa527ce4f98a1897631dfc1a1841124665b04abf927696e71dfc1a1841124665b04a71816306060fe25a9c7b916e52d362b9956e967f1edc82342f980ea1dfc88d86cb0102598c14382f92712061243ac2b507fd1e2608e9242883f1d548f4911c856b01d420391a705690dfe780837e856b01d420382b508fa3e8443a911b00ea028c5d8877f25e6563c06694e325760c0c219915b0f522cfc957861e856b21d488d80750f0e0ad420f8789089e0de23c4c6bf0f11107e15a8875223601d45a68512856b446c03a80a3126e1d7c5d88b530c723e8435f87832c0247bc20f8a1705692ec688d8075169a1afc0409634969b563c979877f1a364aec1839203016a0e3caa48673068a47ca3c4c0810f124f8a43ac075080e04c443a807501462ec45a68bfb8c163a6a5d8c075165a2d4e88d807516a610d243ac13110ea0c9c03a840710ea50f488d8075014624dc5a683ef2a1a1b2c15a4b4d88621ea43158b4d0976281c0c3444f84ca113a5d4d6bf226a451c2218f5a974704dc5c38b97a996061a5c3c5fb27c92df6afe894696df17dc1eb95ee96c3531483b4b538efe4bcc17e94e2856b052c73b8e4d1b6a374415a89ce969b10c43d386730cea09d405a4b3f8a9e44c2596c6c119ed2c5e1a28b16883f1e0c1a183fb22b64e2c20f8f172412468cb154ae9a9825c041c64ac387f610ba4a3c5f7128e528a560c74f0eae101c55cc3a129c528463d3843690eb01d43a1c40708691ade1eb925889d311f43484357880e563c5a64075814601d455c879280eb04c403a859106ae13a412c875f0bee49ac03a860506ae13a412c80a3126e509c3db8b5304b22b5439d8b1d1422) (ReplayFast.packedGroup 6 0x579c03547899c46003c70f44579a3a252c69242eb85d6102ca2b85fd07ae10740d987890f9e148c42e944b004e115c30d8e9b1d3e3a2c7018e251c9209fc0ee804100d634aa42ec1b3038a186c74d8dc91d3e3a2c7128ddf007e09fc6768d2a8f9f100420585fd07ae4ad46eb81030f1f185c0d842eb8816515c298832d080217f41eb841d03661eac766931b197e31fc1da8a1704ea09fc13d8ca1193230fc645808705d600d449c8c6f00d6077463a844522c51e268258e648ed7080c1b2437d8802102c1be809b076a4fea1bec5fd07ae0df495a4679a34e0d92295d31b0f6a07b417e901f0362179c295464398d6410222ec13328e5115e4cf952686fb375c0819525216606c2105c3652d261dac1b286430e421edc3dc873b072e19e42c88abd1692510419988b7044e4eac33b877b0e2a21a4430885b0f6a23b443983e10802196c4a2837d16d2117422b95f520f203fc105476b8ed60d92390d6930e411dae6ae93728e4352cc302860f0c22515c0118fc31aee251a321c6871256190c45b87b70e42478455647218f6e1a1c49588b706ca44ccb498365156224944f246b188aa3ba2321c68712560d941eb87b726e62bbc899914115ed12462488ed889ef0d2ca25448996de2df40d843e3814629e21b2c0a306ca12243c943b58dee16049c0439da7f6281a1b2c0a306ca09643c3864d076a1acc35787bb14f22e6c5d2826f073a089ca2d43b589ee190c199815506ca096437b86cf0f0e0f8caaa87b70f762e6c2fa87210ec2537c894945b044e21645d292192c420ed4a1f43e389ee190c199876b06ca09640aa87870d621edc3dd8b9b0c0a2e4c3908a2129be15dc1ef83e3174a18bc43f8f7310ca11548e7811519e91c863c38b9b0f761edc5c090f914351ac61b295548c870d9453c44f786ca4762248c2a327f90d961b280770d560554ab084030e2a190438483d98e2a190427b4365814605541ec87610bf249fc24883650c8619e63db87b90b2251d455e464389224dca26ecd5f030112460aa91dd07b30d943c3848909222f742c8959306661dac31895d11436218442d88ed24021f221b2d1e106c9027637f85f51dee1d343a4809c86cb0d942448491288205542fc87610dee483455986f7044e1edc3dc8591152a2da41f993a51692216c320871510e61c2426e83d886cb1224248878728821edc3dc959317ba286c5a483651d6912469b98489aac2055219ec88b2085027614f911920ba02741fe41558c9a028c0aa4159867a0a7c4c281592d22091601481aa82ab09140aa83978f7219e2122c155214a091403b86ab02aa1e1c6e58bc2848b0554852824502aa0e5c244807b04422f4419987b723d62f2a1cbc24502aa0e5c244807b04421edc53989b10c0a0f842008bb71f922d721cbc24502aa0e5c244c39b17a10e5e03d822117a20ccc42c87b7178d0a4614891c6848b2a440aac7bb02aa1e3c0aa86b300f608841228397073b01dc3558b2f0d624e947b2839d13610e5e12281550d5e1acc03b86ab00f608841cb87b90b22306439093a51eca2c841cec85b049e0f84a91439782aa182cb838488848b05543598aeb02aa1acc03b86ab1622372c2484155848a4bac1228397073a1e1c5cd807b04421edc12c91d90e760ccc9d2885910ba21845d288ed109209bc4d8860b0cb62aa41f08b8908ba115c9c8837b06fa0554105439dad0e091612287930f6e2a4c5004245872e01ec1ce824504421edc3dc87870b220ccc9d2885923d6218460c944111da190438a865b08aa116c5ee91470d8a13da1f9c33507e50916122807b04421edc3218c2d15262942321c7b710b20cd419996d11639091603d82210f6e190c122878923c22a723c4c333274a47ac43088ed0cb6116c5f586c51b9509165f38b4f0f9e0912321c7b710b2455419988ef11e22ce4461886508b61e221ced3730f6e2fec4a089f4872f0e743598a6f2b2601dc3558dcb072d0e761ce8643073627e2321c39d0c86564c03d822113f20ccc1aa807b0be6088443088ed0cb611548a685a90afe0144549814693f31edc532464380f608844fc839b14be190c53149f980f60884ac989f9274a1edc43088ed0cb6116c53d49f994be190e22d865b11de182c461816114c10ea60408bc0873b1edc52d40b58be60fe203dc07b056a556c03d90a5073a02d41d485f30c860204ab9878b882e098491982fd05010fe6ab980c70dc90ea63dd83f9016a01ec3c887b70f16182c4fc96130c0a161c5c9940917120ea481192c093f3028c05a806100f61edca048ba508b618bc6b78a6b1ea11b9630885812466183caeb464387f201ec0518b3e881f116c2cc43f9814601ec3c386e50c8627e45cd80b50efe103c20892330ec20d0c30283f925a61d6c3e591a087f317cc20883430afe0fe4181957293f302d43bf807b0f0e4a6c435cb9b0e3f17ccab946e58f7602d403d87870b0e190c3db8aeb066a2e6caaa8a210be618145c981930aee520c79a811507c24b4cab982611bfd190e15a807b016a01843c38b9b21f2401a2cdc5cf1da909be95f826e816b02d41cec07b07fd0d9638a8e80816b028c03d8787259602d20bfc17f07362bd20bfcae1073a2b3205ac07b214a02d4051807b04b21eec8ec87b715d61dac4d8860b0c0a0f845c48b930aee05fc355878d1eca28d4127848d128a))) (q (ReplayFast.packedGroup 6 0x101cac787a70bbe08cc6c793c70036530485f863b1aad200e76d87cf808e526a238c471071e5a2408690808f87528413295492d111e3e726813129422db431c82312bc50e7e586839f174106a62f784e703510ee61dc863f2d6d0ee61dc8f9322f91e2659b82b48467101c1ba823303e254fcad844518686104455c4405880e1dfc20286c108a11c8631d870883a317f40e844e3879e4f6a23dd3830cb502ee75f952a816f1c543544047816e02ec4f6804688a3352463d85b902d10fe69c28df2808f3d1c0234233ab1e101c97982330c3d0e861fb8f66808f02dc02393e086eb563c30f4291828211fc88e423386ea531a0d0c7550eb254ea05dcf47008e02dc52c80471c1e02de05b9577017504d61138290817702dc05d83430c2218141d0860f01a606845138d54817702dc7a380bb0146011c32681350c0a182c9dd871908f61aacab0845107f252e4b1f84e308b608cc37144e38c5e49b409c88e711de55bc461876d2caa166223dcf470c0a193409a80a32776138c38c86ab08f6114238cc08102ce419475c85650ada105c13086e524664aec144447b8e3204e43df833515562e9c5c58403844e41ca0b5cb190d5a2c4a09ac08102ce028c3c1860b026a05ac56086c50f12229c814847b16661814b1684028e3330bc9cd8b71066a182c60285732621138e7a394b8816f138c05d80a31e8e1014b0a92912a9602dc0238bdd07a618bc38c86ad0f7a2c2455f8a8b159e2daa38ccb19180a41449cd8a9715a22dc2202c265080a4bcc203870baafa553a210cb09252a2be21a2c77f0e31059e0b38184817702ec385813b0be61e3c1a284208e174b4c3ac86110742183c38580d281775144095813b290e02ec05195b90f525bbc1a2825d1cd1138e7a38b9a890b0d0c208911888bf17e422f947682d71b14b2340bb81765a4c4888b9a817702eca434047890a011c4f6816a890b011ca78447184ca4e8a023c0a302d655dc0234145ab1e051430f4217868a1dfc10b8e6887bf014412640478f22011a05bc803080e55f46ce4047808e0f7c23880b70f0e1edc3dc937317ba564c603937d157911c630a804707be05ac05b83ef0f721edc3c3937317ba3e6cac98abd16d2089c568445da65e0612023c64d016e011c1ef816b08ba552c97984072b1e187c21a840502ce051412e826d1aae20441a3807b027611c222ec4072b1e1864503421d89c608721efd29102d502ee09b8ba3090a44d4013813707ae11742fd81d301760974202948d036105ae0518b3f1ac20f7a023d0910af23d0c3b0816b0f0a01ec0238e7687bf1c841ef478f874255ca1efc0a307be02dc03087912812429422d8a7928b633dc9a092728f130204362895f2c8e15b4453832e87bf028c1ff80b707be1e3c03d85f32de210841a2820d0f111e3e2f98137154a35621efc3ff016e4ab41ef807b0be65bc4210820d06861e223c5c28f1b3e58a2190d667249d02de0519615167e02dc09ac78304ca5524a508fd9158102de7f280b707fe02040c2816706423ae409a432184c20c8414447898efe55cc20b838e884317cc210476b84c23c9a235d61507fd0fc60189264816f028c05b9615167d02de1f8969301020fc41ee83ff0bee4adc0c381330ed61bfc052856708d63b940ea80b71fb24f3c5938e2c8ed70fc41fcc081256e17dc0d083f90c0a52cc70680d10f160e8427984b3145e3f621f8d61507e21c86ab083fe8e33104498043f187e201ec138827d2c2a028c59f80a300f61dfcaa492d9030d1a7643a8a1480af027c11d807908fe050402b4655804e0d1412e94f68947587ca0043f1ac2a0fc2210ceb31ab50fc61ff961501460fc4aa88b3e87e3128c2f980a3212211dc7ac825507e22d1c21044a380f609c403d823b045a028c308860b0efe17cc3b096ef1d663b2caa492d324f655c222bd56107b1100e12693371ced0f661ff837d8146082e1b2820b06fa1c82105c20b08ae01dc355840307b2185c762445784160df403b86ab06ca100c32083d70ef61c5451a83d91eca1ed42f8825f08023c6437687190f3e1a749258654876b029437b93490bfa0f5ca93437d86ca082c03b852b06ca082c03b82eb8dee53a4175420b86ca357410542eb8dee17f41eb954b207610c421b8ecd05f6102c1be82eb0ed6009c09384a309c6502a175c6f71d9a3d5c1da910884171e4c1b2820b0bfa0bac3b0927f08ad195644d875a88af0bac105836529d22b1422b94a50c0a18444a3445786ca0f5c21882eb041642441b2820306ca082c17594e9158a102c3c483d728ae150c32a85230f1e3aac22b478f865a373c2a6976f0d8a131222bc36504160bac562840b28ae19542a194e90f1205dc59e84568cab17f41eb92b51bae04bc3c74457958a0f5ca6f8f6b081653a42fe84f90a46146422b952b2799115e343892b120a3d2c47483d70366074c08a8655125e115c38187b728ca2a8c45b92d088af481c0208631083a4b5c996854d04ea09fc22b8e291bc633b469747898bfa0f5c09b8b8703a6148ca9592b285d70d94b4982ea8a5717f437f83d7263649fc3a686791d9a02948ac8dd702061dac29584328ed7300c3d987088cf310045e687c30f69195658a88b713562a82175c67908120d9410583d70c9a1dac19682eb1b3a02049ff44578cae1954020845715c61f44445878919da) (q (ReplayFast.packedGroup 6 0x91c103848d0a4609fc13982790cfa392c72f89cb1d45148e697867b0d0634b413a8d1c840f1484123848d019e09b40d9841d19fa227444f88251ee202c429186231a56188c1398279040d148e6948e9d04e609e472d92451c8d091e3d991a6819f011c04080cf0a42091c4118fb12b220c962d58bc0848f091c023826d036610740588f6f0c42188c0ee808109020cb41928bc1030a341476b948d1e01091e29080cf087e020435a826d0a4615446a093b104f609d468c89cb1a41033e04086b504da34cc040826d03660c9c20e85230a9a033c05886231a69033e2a680cf0102554402380a3104623440c282470b5652cc69a93b10c46172c365820b15e60e6c582452184da120429080811a621ad62a68523928a515a290c521065a0c946ce452184da12041938523008e020429081f1048d148e0408d268a4309b424081b3065a107402380811a7233cc07381df03f2208c2908d3f20fe469a290c8fb01465b8468f82750d6a34f2136c481036610744a2826d1fd21f5c41285210162269c2918e950c463a5a291c9a7090225141368fe90fae209420e81b30a4202c40fc81dd0fa61f7c3e88897135601a419385232b2216ac4da452380d2148c4dad291048d148e2dc85231d1d269e4a289ab00d20c9c1968325008e3674123452380d206cc8c186231b5253d470545218902251413689ab00d20c9c2908e23008e091ca2b85b90aa24ec47178e3704ea4fa470d4521890225141368fe90fa2225c4d580690a42148c2a894568a470c9c714804728ae091c2a685ab2b2238ca290c1b3090225141368fe90fa61f7c4da91830fa23e2c44b89ab00d20c9c19689cf13a2011c12385b909864ec44d38c83234a148c290827b04ea390c7088e192abe38aa4e8ce210a9a515a4e7cfe90fa2225c0348327087e4fa4ac891670b56091c0238e1704ea389a123c1792116006c12349b5890225141368fe90fa2225ca2b854d0aa238c471d843f136909b606f80e31c6a515c2a685511c6238ec21f89b511421f6c0388007006a2764709826d1c3926d67dd91671c3a09d471c49ab80d2061235ac67b0e4e1ae410586b4934f35ec21f93e922ce35d413a8d7c8ab71c9c2ad494587ae5baa240c3d70a925baca2b4163ac2a028c2408163046525061968d9c8933423424c8e8d0d06395249ccd992b8e19a474c84fd1b4101d61eb8074890f121c34894188d333d047e7467f8dfa18ec9ef829f0d221a64065867e925f4f7c7824911851e546c7e748ef8c721b0454782b4858b29dc16248a782023f84444413f8bf644d4a5791730afe04fa44dc1ef24f521d61be825890d3011c56f485d808e2b4a427c20f01460932321c4010c863c12141c3d5064e0a0a408c6fb2615200e11390a28fdb04dc95690ec8f9f279c1478a0e8f87129c3c089da8f8316d42dd8eec8f1f16dc2d98eec8ed71a7498e8f088ecf01346b991c105a63b4a38cc0c7018a106a34ec53309f624ca342c5b922c50eee1dd91708b4b00dc0368ae301be3872286c50d28fd11fe75985a485f3352c17c423380f227b4119424f93a20be203cc9ed08fe01e4948814a80f33d1c23f8379049e01e40238dc92c2a1dfc20392910caa2ba43e689cf04e6093473d447f849e01e43bf95b9080e4a4432a87a92dde11fc1a38101072111fe3b08079273e09740d085a2849f3d1c023877f2b724bcc20392910e062ba40b4824f08fe0de44da8dc9109e3f44908876700c21a143ca447f8efe101c57495b90f521954948958f2c2a3d1c02383690e860cb4a2b827503da07c418e8391068e5bbc23f85a71eba4f840308de11c4e34b470292891b41178668d8fd088a359244f341a18ea20682156d4c30b0507462a887ec808f028c02340758ebe0742023c0470c161142023c2ad00ea114402380b30f9d162e308860516e5011e03a80471e8e47841cfc39f2ab658ea1cfc39f18510ab603a84511db61c643af823d01661bf43198d4f1a9a562436582b50bbe1154a9496030ed618b43a782ad0bc21a7451e8a5714621c142b994bb1462295c34e8fd10b322304484858a8e333b6c03a80472c2a27a22c5c6d30f7e18142c5469da08e29622f0c9f314a511c637e875f1ded0ab659185e10559114623884510d922e6a238c451008e1f02228d61500eb1144305847108a21e3c34e86cb00ea1c6234ec69d0f1e011caad44718f1e11c459f46c7814e006c02686c68f1f1e3c30584508f1f1e3c34e875f0f861e0c1328b2d0c72090c1188ecb294200b23e1c7c308a21e3c3e7c6cb0e311f0e34e878f0d9251ea3c7c0470d3a3d1c88140ad815a279a34ed57708a1126e37a8f1a88e327b422840ad944a052c7e880ad2272277a228c47108a21e3c24d8fe50d39126e24d878f09021e14228807519d51e3e76d8b9b0466126e0238c7108a111c63dc845080eb1d7c3c194a1266a409c132863908e201d2228cedb008e1f3c60b844f1db61f3c5848047182e2fe4524878f02c62f7c60f85730936306c22888030eda18dc97d8b6a89371dfc3e1849a9007307c6108abf1836114441a8b6a8f9f200c76d87cf089f12042278edb0f0a33ac5cd44819c12446cb27846f2d1111463bf845082c71b2c3af877f1c12446c31d86f5090211e411885df1b1e42fc0b1875b1d8e4fac4d348039db6200c5cd82338d961d7c3bf95b925e6) (ReplayFast.packedGroup 6 0x188c1178e55000601bc00280112546394c3eb842303c233fa037cc990a6e14d42998e611cae39642d985b70a2a487a008c20f1b0e39740248d1d1c2e03d472d862301da3944002969b0e5e2882002c0030b5608bc72a8e170092347407a8e5b1932001401980351b8238fc0088e57110a37642dd85b5114d004600185ab1c2e012468e80d50b7237640ef870c800708bc72a8e5d009234741078d871c2e03d472d862301da394402c80d5018a32643708e570a6a081473082e90e5e03a4008969b116237640018033006a423c47292e31b8238fc72981dd02020e246fb8fe11112179403742058092347470b8feb01ea396c1078d871cba385c31180ed1ca203543eb88250f66081472946e1845e395472e80491a3a083c6c38e1701ea396c31180ed1ca212bc72f8735127e1f643ed8857117224b40748a22845f39740248d1d041e361c70b80f51cb6188c0768e5100ce16943eb87db104a22e4074869d1cc2396411780bd2796157e21186e0862314cc72c420f9c2e012468e80311cba03d472d862325461f4c3eb87db0fbe209445c88391bee0c4472a820f067b13e427e8a2e841f03d472d80d5018a390404985591b8214cc10743118092347472e803125461f6c45c87d30fbe03d472d8623018a1404826869d1c821ba20ffc9db1b81012672e80f51cb6035406280eb1b0e385c31181ff1caa140402481b3037606dc6e08df713b61f2c72c85cf0a660cf4784404981d6361c07a8e5b03fe395428080491cae397470b862301e2394406a904d0fca22e42af8735096e397a0ffc049018312c472b404981d6361c0418e1701e2394472e80f51cb6035464c8a531caa012445984f909fa396422191112ba633bc13485cf1bee06dc0ee80c11e0e065c6e080f901fe4b346ec85bb02f65c02060c53500be188c409880f101222e4060881f1f1a0c440ff48b381ea396c29a8e1701d6361c72e80c516a222d44598fb1114a1f7c7208dc1144e002424985ab0b5a37640bd927a944f03ac6c38e171c82370406a80c50126289c0d98a5f836e173c3e58df694a7385c0758d8701ea396c06a8501007a2d4445a88b31f6222443ef9599249e562c0498dd90b1a37040d992c8947737dc517ccf11cb1289e06a80c51c82024c7be86e880cf385c0768e5101d6347407a8e5b1cae14d402f80d50192031c01b90eb00da19dc3e887db0faa222c45c80670e5e39843d987231ca61b3c0f0970d1ef2393c3738e5880cf03d472d88971eee16ac70b80ed1ca214d402f80d52b92157472c8621071637dc04281dd211e019c511ce5314431ecc7304a1581da0a222adc5370ab5280625e8e5e93f3173c91c49f38faa42824f6c1b71bed27a62588d1c93cb03d472d80d50ab213f427d8d871caa03b44f28e50845f03d472d80d50ab213e476a80f51cb6326407496c51cc2397c3449217045e576a4f2d6c50f8312bc72f46e99b82083e4ed8e5883eb06ec7c294fa81eb03bc0798d871a3a42840fa8e611c2e03d40f086e081eb1f5c41287d30fbe1f4440480f31a3a385c0778d8701ea394406a80c70dd237040dd92311e6e07e41798e3f055e108c7279193041e394c1d2915f207e37da374c7d30fbe07d473080f31a3a03bc6c380311c2e03d472880d5018a1ba44ed809120620bcc15787c093b706cc0db8df702064aa24eccee31bed1f0671f8e151c9d1ba607980f51cb21ba48318e568dd31f440fa8e6101e6347402c80ef1b0e020c70b80f51ca214e484786e18f66394a0face5d01aa03d407980ef1b0e385c0fa8e551a3a00c495187c10fa61f7c3ea80591ca2031c4ec8df7036e077484d82f3012220f49058e591c9e0abc6e0853d1cc6014472b86e90dc23f8c42749d98fa61f7c3e881f51caa03d472882e901e6347402c80ef1b0e00c40418e1701aa276484788e51ca6077c6ec810913b613fc72c85e72b1a3c040d982f3077a393a4edc09501260acc0d991971c9d276629e853b1cae39642b492268f831f4c3ef8e511c7e48c487d90311b8213fc0d981b71cb2084eb0e8df683eb03d472882e901e6347402c80ef1b0e00c40418e1701aa32642568e570a7a4a8c3e887d30fb2225c84788e50fbe215c72981dd03be37dc6ec82131c7e40c415b81f4842704240798213030e4344a83878507021f048b642138212084c2d585bb0b6a124c21c88888427042407980c525c63e641c4916d1fc2084c77691650bca4cda4e8cc670f55273e19a8227238e0a3c8a188e7061621ccb08842e84b7096c4ac49cb808e3a7a4dac7bf180926ae8bd8e88934f4bfc58c494583c22392223d55310b63cbc439910f088e444a0fec575023a4c220a1c5fb028607f21e9c3d32c7d23fe1e9804701462b4a44fc3d523111ad63b08e9287a70f4c30586b52e0e294a24dc75f09351ad6abb83d288530a3421485d88cfb011c565452394ce047459d447b823a11ea240c4551e06288a0bfc04702fe2bfc5a08399171509b602189c51da6159c6b942698bce56d2123c54304d105ae0b58b0e840f021c84e4097808e025c61440cf87ae033c84a8430819f120413680cf040e011c04086b51a2634446878533087e091c68b85231a2a09ec13a8d091396342a291c72722ce19ec9d4889f06fa148647f86b8840f033c13680811a19033e13680cf040e020435a8d24840f033c290826d087e)))) (q (q (ReplayFast.packedGroup 6 0x398427e855a83cf356c64c89431781042e72f8e5d00fa396c08581e708fa07d476d815f148229243599582841f16b41c98dd883eb01f408581e708fa014c72f8e5d1cb616342d5879703ea083c72b84c90a6a028c0a38bc501f2040c6ec8df703c60414886420f800244146c385ab0962347485082058fae07fe469815f0b8d07d63cb807d0216079c23e8e5f1cba396c0fa942f1c2e188c5208a430d5e29220fac12f0f2e01f408581e708fa014c72f8e5b096212a4082855714a1079e72e8e5b1caa451c2608ed51cb213ec50f815f8c46385a085ce5f1cba01f472d85f91eb2424423b914b2bc21d4472a84cb0f36028c0398df9021638fc13c8e510e6a419c70b410b8ca60eac2284105820a592c52741058d5e127207bc00101e314fc2b7407d80fa00042a1856e80fb03c472b84771caa27ac25a8d1d006e1d442bc87590eaa13e42c68e17254601f43e9850f111e396407ac43d08c503c672e84f90b1a11dc72a89eb228e10ec2bc85610c3e076c0f981ed03e20e346fb8dd901fe16b40ad87ff100e223c46a846108ae1722075c6951bed0316b3990a080fb15842fc84f90b1a326401b92a30fa6223c92784631cae10f425994531cb22dfc9b486e72c4101ce0a58147020e1682035d64114b1019e06e96990125012628088e28023028c0a5400789fa1562002c0a30299000e0db8e168003000c07a8e5b01aa001470b810b000239540088d1d0b4a00dc3e887d30fae20243ef882500e637dc003904d00d607ec6c3862101da1b7c72885cf0846065c72980ff01ed001e0008e5501ea004468e85a50fb622e43eb88250006001470b810b1cb603540248d8701da394400386df0c4203a4100855f1cc1001e0248d871c2e01cc6fb81b51b82012c001810500023954008806701ea34742d287d11116001c72d85cf1e12396422493dd228e5a82039c0011caa03d40088d1d0b4a1f4444580070006396c062810f03563b8c03940498002395407a80111a3a16943e8888b000e385c0018e5b018a06dc0f38df71cb2043c0d5803b8b9e3c22008c0070002385c00180c501d6361c00881b7037637dc6e0810f21ae06ac0229147029d001e0008e550006001470b810b01ea396c06a81b3000e00ec6fb81b30002395400180051c2e042c07a8e5b01aa34742d280371e1a1f443eb806b1b0e202441280ed03f6394431084230dbe394c2e78f99032e03fc6ec403b8366000472a8003000a385c08587570ea61d6407a8e5b01aa031c64c803b1a3a01642d28f0d0faa361c07680670132026c7288d01244e393c72c85331d2100ee0d980118002395400180051c2e042c07a8e5b01aa001e07880eb1ca2361c280904d0fc61f9441288b91f0239843d990171ca5000672e80491a3a03ac6c380f11ca2000c0028e17021603d472d80d5018a188c01d81b3036e079c6fb8e5900225a3c2998a19074a0efc00080071086393a01dc0491a3a03ac6c38003000a385c08580f51cb641d441488b900fa00ec22084431cae396427e8b5080fb03d472d8e1700060014085907510421f7c31180491a3a03ac6c380f11ca20354844809300fa13f42218e58821707840ef8e5301ef3e646ec403b81d6361c00187530eb2326401d80391c7e3704082832a8093385c07a8e5b018a01a407b8dd903be3974311810b1cae12bc02487d70fb6209445c91ff02be39640f38a151b0d079e0dd81fe82bf03d472d853313c9042e2d6888481ef01a4002800302165c040c38003000a0314085817906763e647298e1700a64f3c72e80f7036611b4b4e40f783c203d47e08e5a80fb000c06382af056e0acc71f8e4f042201549e482a480e7173c0af401180061d5c3a98759018e326415782b300f9001600180f51cb616ac0028e5500e6347457187d10fae1f6c44b87fd104a22e47bb8e570b7239746ec80110d2a394c6fb81e7021e03dc70b415f9e12396207bc62323fe1a740d98ee31cb101ce0028e550b56000c07a8e5b01aa031407880eb00e639446c38e171cae020c28085b91cba3764311805b03be07d473a8dc11cc2011407b87e10fc63e8c46888250d2a171c4418df70b1a06cc86b92a081ef000c3a980f51cb6326482690cf036606dc15782b31bee393c1db92c680e7001472a80eb1b0e00f407a8e5b0a0216ac7bb8899114a1f7c51340058b5603d472d8005017a14d42998e571cb216e472e8dd9096201cc70b407d9a02393a039cd1d01ea396c31180490fa21f5c3fe882512321a548ff80f9218237da024cfeb1a39001672e80050092000c3a9875900e612c42de407380061d4c3ac8381021616e403e9416809300142d5800301ea396c0628d1d1c2e188c0248dd90702042c2dc90d11cae014c917882511a6171c2c6807303ba37dc91b83ba80e741d40d9806f8146053a024c0f51cb6385c31180d503be00444038fa31172208c8159250802316ac001869522ea37da002ce171ca6001468e80f1086a39740028d1d01e2394421182e703c200446c380f51cb6188c0418f7f12ea03dc49e400583c200446c380830b56000c07a8e5b01aa01640188e5d0c46001495187d10fae1ff4472882505da0fa441c91ff02be37dc0d98dd9077e4382008c0f51cb603ac0768d1d1ca2385c21181e100e63972002c6231b71000e07a8e5b01aa39740248d1d041e361c0768e511c2e) (q (ReplayFast.packedGroup 6 0xf40d980070c4203ac27c807c81d7001c01e81b30c4203ac03ec09300fa1f8a075c153007a11540d9850109fe396c72c84b51daa4dac68e8e17030a12cc8a38ced0f7e1202007c0071aba00f40d980eb113a1f8c00780931cae13e427f8e591daa173c9138df703c605ba075c1b3000e188403ec8251106385a007c43b007a1884acc84970926564472d8677017a14f472c8e611c2e42241578f691ca20acc96d8e4e800f326403e800701d6395400780f1036603dc27c85111b0e00f40e68d1d096a001472e8e571bb216b410280930fc23e8c34a8df7038e1432102c00701ee003c2888d8703ff036470b41cda142035c85740f7800e03dc007415f85aa1082078c00f000e000407885110f8903c60788d1d00fa042e040801081e3001c0788d8721421f4c3ef8069001e14fc03e8001021638fc2b784f91fae43eca268e511f3e07c405181850295042e003800f0a7e01f4000805101461b2c0a7856f004e13e412682af1fad03c66c390a10fa21ff4003800f0a7e00040788027003600a408081031bb237dc34a85ab12ca028c2b7806901d613e47eb82af049a4cd482740f180fa259405192d8801f003c6c3807d01e2057c085800700fa03c400280eb098e15040078d870a3e073464c851c82bf040405196a0801f042c72f807d01e2001407584c71a3a395472c843d000e426c85080d709fe1f447eb927111160abc32686531c7e01444278e171c9e06dc159800f1bee394473081e905fa247a085c07d01e2001468e80eb1caa396421e80070966395c29c810b1b0e428427f80c50fa216ac44584db0a8607c4955410b9cb2001c2598e570a7203ac72a800100fa03c40028d1d006e0164044810b038a385c6fb80df254607743e888e50a8607c417080d28217012c03e80f1020201ba078ce5901d639540038dd901e212cc25f8e5d1cae34742d680372b2222843ed92a31c2d03c672c80eb1caa397c72e80f1009601140288d871a3a38fc3298d3a81e3376400380f10b5616b472b84b500fa061454640f19bb239640758e55000e03c425a8e572b22226444e87df1de61a546fb810b0366071470b8d87007a036494e410b800e12d472b9591113a3bcc34a8df701d6395408584f909fe43946c3410b9fe2173c0f687ca81e3376472c80eb1caa01f468e803701e201c43e887fd0d2a37dc0c2953080e301c468e40f181d6395401b81b32136361c0e28e171bee3dec95140eb800e12ec2568e5d1a3a395c0788dd90b5a042c72c80c52b22361c44e8eff1de60714075410b9a3a395c72e8dd90b5a042c07b40f1800e00040af850b01e1057e0008007095a395c25d8d1d1cb2057c0f481ff038a361c85080c50a861f442d5861f1116173c7be84f90add07fe77f90e11b0e03142d5834522c5057e72c807d000e12e470b8101095a395c25d8d1d1cba014c6fb815f1dfe05246c380c5036e16ac16287791781057e00080071c2e37dc0ee84ad1cae396429c84bb1a3a037c0af854303e2034c17087eb0b562f0430f84170be237fc2f4415f800e12ec68e807d0972385c06f8e5d095a057c1bc877915b9057e72b8d1d0b56404cac840079cb639740af800682b713f46c3400780fa385c0038005040a376201dc8970ffa124c00a815a800f396c70b80e7007639540298d1d04220cac6c381ff214208bc0c287db03e222e44ed8e590a66001a195c0e700021f14190c4f90a2a3964299907a8423347472d8e17007639540d9822f0422361a117c0e7006242843e987d70fbe20940499183107213e451d42118366347472e8e5b038a37dc0ee8fc083ff01f4a9889ed13ad00ee70b84551cba396c03e8c990c4607fc6ec81f1000a347426184cb15c63be42dc87d10fae173c445908b104a1dac01d8e591bee1124aed85e310721a346c3804b279d0016080804502f600120ffc1ff1a3a081604081df1cba396c03e80a3029657740d980f920ea208c7d18edb02b616ac1bc41ff82a6396c72e862301ce01f40348ae3030a1f5c41288830366004201dc54d071607b472c803b0c3d07d677a8f7683cf000427c850102ab1f146c3410b8a36142c6c380c51cb103d60af8e5c80fb397403e8e5b021603d40aa8e55228e07d472b84c303ce16b4107817b1bb107d625b8d1d15c61f6c45c815f0d3a3964aed8ed50d1213e473085371265079e0aa8e550216397403e8e5b0b1a079c72b84b71a3a081457141e782aa395472e807d1cb616347bb81ff1139055607a810b1cba01f472d800108ee167423684bd095e347472b81551b0e1f1470b91210c46083c5194155a1421f5c3ed88251172385c311883916a237dc27e82691cb103d60858e5d00fa396c2c685ab01ea395c0aa81e728cd055603e810b01ea395c84885ab1cba396c2c680010f8a361c0aa8e5503cf12f468e81ff245d05567bb803d0a020c8207ad0911cb6163400084b7095e347472a914728ce00dc5718ed50f8a1f4c72c8d99111e03d2085ce5d00fa396c2c680011cbe042c09b81e721221e5c3e28d872762127c7c981f511a61f5c8508d1d0962451c8638e170f4a188c86f815483eb16ac64c85c90f1e01ea0f3c10b00fa4ec4085807d03ce257a0aad0e51daa36645df8bbb00c205520f3c10b026e397c03e8e5b000211dc2ce859f08da44142588d871a3a037485087db1172079caed97471cb2) (ReplayFast.packedGroup 6 0x460729016801f000c6e081f103da376470b8df7036a220a003cae31fe61a72001c001000e003c0018e550022395c0228dd9020201c472d81e72aba4b2468e81ff01ee361c299804b1eba5a8472c81490b72112449a8bc080e3004472b80031caa031425a8d1d006e01c2062c7d3111e004472b80031caa003c0038001096a159c2598d1d0f8a397c3ce80371b0e031421c84490942396427f8bc308c903160088e57096612d40228dd90202326406287590ea6222414340c58022395c000800f000e159c3e28d870fae20942a080451bb2188470b88391bee43842dc8685216e1e0c85a40458006395400780070c42000402281031bee031468e803701d6396c03887d7104a159c3e28e171072361a075c0c51a3a01140818df70022395c0018e55193203dc57185370fa239843fe86970b561a52062c045000e000c083914d001e042a037c4b51cad01160a980111cae003c003806f1bee031468e80450146053c25a955c818b385c0018e55001e001c310800100d200f40c287d7104a20e46c3804b1eba1f140a48257028d01be0a98003001e001c4a992c7229a03140c2804500dd03160a5814900a23bc201ec037254500460018e5d001e001c31080110b1a17cc2d08107007a37642d68d03119e225c3fe95910d2a276472c403d800e00442f980030b42041c8a38fd50b1a3954007862100024cbc70b8df72e0205ec68e803701be01b43e987d7111e2094927883909f20552008c00f000e0004008803d1b0e3d740628dd9020248f4b5040c580220004007803d1b0e3d7437f80070bea39740018e550b5a159c72d852503ea084a01ec011000e03142b38e5a8023000c72a800f00021f146c380eb1cb213fc0088dd92592347484d90a10fa2222c7be8e1703e2297a008c0eb1cb214e4000800f0f8a361c0018e5509fe00f421d8e5d000e18842d6908d1fe2226444e85cf111e3bcc469801108ca1a542e58df706ca040c3e58a7f035d03ae000800f0f8a361c72e80070c4203ac6ec85ad1c2e084c7c7883881d7003c9648d1d2b1a03c2062ce5d0006395400780070c4214d40f380dd01ee156468e88b5000a3ec4acc8dd8800703140018e5701d6177472c4003800e03142fa859f0f521e94029800f0882000c245969d095e0714a7240eb801e0004062905f1b0e001c2f5859f1cba188429c843f01d634740028dd90b5a385c24981df01b200ec44e8529036e3bcc4128df72d4e4a1c3e583e903d6394a075c539001e0004062905f1b0e001c85087db1172056c3148e5a818b397400780070c4200040e58e5700be04cc72d8eff1b0e020c0758e590a72084468e90a101ae03143e887d70b5616b410788251bb2150c0f88e17178220e46fb815101a6103417089451ca5084609982058976396a075c1331cb612ec68e84430a163d8c0078eff1b0e072c72b80531cba42843e887d70ffa209446980eb0b1a122c25c92e9038a04040818dd91bee16b434a41c5846e053a075ce5d001e001c3108d031bb2040407541338aa604ca0adc0070c42038c0e2815b0ab1072e4f481cb095a396a0e5c1cb1b0e00c40018441000e188485087db117207fc27c84fd1cb2151c76a936b040a5a6c1088e610e4e1f02108c621000212bc72f96c51ca20bf430380d2840b000429b8e610c02181c38b84aa83ff42843ed88b90fae209406b800f000e18842ac85331cb203ae77180eb1bed072e0078eff026718ac0034003801e001c31080010006361c3e28eff0266396a0e2c00f1dfe396c00087c5000e1884071816e826712c468e80e30641000e0808dd9020637dc0038621096212bc2568d1d1cbe396c00181328343326416840f7801e001c31081e715c63fcc499400f800e52cc07b8e55001e361c70b81c51bee077400381b30c42068468e803701be46a40fd41a1800e159c07b8e55001e361c70b81c51bee07740e5804b0366001c0008c99015606844e28ed283430abc3108c991ca203940fd8823105a1d9c7698e3f0592010425f8e4f1cbe082483540f7801e361c70b81c51bee07740d9800701ee06840e3c4bb1a39068631080df03f6208c3ea81a11fce38fa0d0c51b19321d9a0b7c4f90a2a0c442ac400f800e52cc0b78df71c2e003c68e800701ae06cc310800121421f4c3eb87df104a07ec0f08e530a86391484a8e4f05e639420b7ce17001e34740038621107227cc411413383c600c406b81cd214213e427e87d10fb6396440488b91bf6173c91c8edd0a623984393855c801f003c07bd4b3000d00ee0ef88830b5a00ec40f400f801e01f625d8e54801f07fc72e8455000e17dc64c800f1bb201f40788d1d000a05ec7ea8c2503421682078cdf7000e188485087d7104a03ae41c8e1680fb003c6ec810108aa06cc0038621000232640f481c71c2e01f472b843b01d613e428084ff1cb639647d380f11a3a42843e887d71da6179c44b8825036250dc0fd82a10db602f49e184990b56422a078c00502f63f54a8340eb807a07344718d1d0b1a001203ece17001e3764080803d0366001c3108001193201f427c80930fc620940fd81e11ca616e42a6868511363e641c4840d0266514c22589a51f3901f670b803d0366001c310800100fa024c3ee87e3111620940fd80bd03c2394c2a692271c8a41fc72c91ed2e7d01f627f92271cb1003e00785ad1cae))) (q (ReplayFast.packedGroup 6 0xc6e080011cb6012407386231b0e41fc730804d1a3a00cc00392a32d3639543e887db0e5e013c7e288b91ca205bc055919905960abc7278e3f04120a4a026ce5d1cb6039c0228e59000637040268e5700d2395427d80eb00e101a672e8e5b000241fc73080e7009a395c0228e59087e01a4500407189f6562a034c72722ce3ec445a8f8c809b000483f8e6103e6011472c854d01a645ec17d8e4f1ca21cbc738804c8093000c6e081bb009101362588e54808b000c6e0807d1bee03f40388d871cba01a428885151cb639540228d1d01c601343fa404580d201c46c385151caa144472d84f91cba000c6e080451cae562c44888b50265011603480711b0e000c6e08e5d0a2a39542c9803f09f201f46fb80fd008a38fc05490690ff612dc44a8e5f0ca611a2054c0031b8201360da8e16808b01a40388d87008a145c0d04045800637040388d8700d2145472a85111cb633d427c807d1bee03f4000804d008a029a026c0031b8239742c9803f003e010c0268d1d1c7e2b8c3e9888f1eea562c23481251cae089c4f18183149a4182034c0031b82152403e8df700e2361c054801f008613bc68e85cf00d102a607a8e5500e2361c00080a9008b06cc70b80031b82397403e8df701fa41a43fb81dd1082396c05881f1008903d60388d87000232648d285dd2ba6441406ec3dd298501f60388d87000201f472d85490bce07b406982e101ba06cc77181ad003600a408780a9014e38b488c84f9055e41fc17d8e611ca214dc397959c81bb01f472d8e5d00e2361c2a485e7247639540018dc10b2600fc06e8dd91c2e188c86d40dd83da179c2a480711b0e000c000958d02123c0406e90d129ea0d0c206839481bb01c46c3958d1c2e07242f38f010212152491d8e5503da0004069807d1cb6397402180dd09f2146407a8e2d0542124483f945881eb000c6e08593007e10e422484631cae03ae44888b516a103760388d870086179c78081090a9207b400094cb09e6035e2c0937e80fb01c46c380010a22179c0f6826907ea00a400f8647036202ac2c0911e80e339740018dc10002022c01c8e1701b206ec024853f00e237dc2f381ed1da23e9c72a859300fa376407d93ed20fa188427c838b0efa3f6a03ec5e72b1a01f478083d121da59e2038ce17000637040dd80491cba03f40ee804503e202c43fb906900e239544108ed11016495a058c82301d501a67c88e16802b01240e386ab0092000c6e08039000201a406b81cd2142248c27c87d10fa61f5c157889710123dd441280dd1ca200546fb80fd228a04842c6834f1e8a40a40588dfd2506076c20e81f91c2d02c633580031b8203f400080f7232a50a417b83a50dd63e9c0ed8194802b394415780031b8203d40588e6101ee12b472b91670872005495296a281ef3984ac38f631cb203dc2568e5681ef10fc8b340b180021514941919f083a18840588e1681eb394417b902c81bb0c2c144409384f6397a024c0dd1a3a01240018dc1012603f46fb8e5b00720cf40e640dd81ba000c6e0809301f6376407e8df701f2396c13e8e5f04f2394439a81e90102541c0b8879700c2296206ec0031b82024c07d8dd901fa37dc04580011c7e03d406e82af289a0adc72882f7065e02044a0950681bb03d40018dc1012603f46fb80fb1bb200540248e5b01ba00e404887e11f6212c40408e572a0e16ac93140f581ea248c68e40f581ee34740018dc1012603ec6ec80fd1bee07a472d80dd0072022c000944d1f3e01b43e987df2306152472c40938092396c0018dc10072022c0858443012634740e690a1124613e43e982af1eea048c090858d069e03d472b8535029238fca268287044e407473086cb0d9a053c3dc872b2d35053e0c38a4e829340a433484c881eb000c6e080390092042c0498d1d21421f4c7ba8121069e048c2c687d11012248c15781cd09f2110c2a3936b1daa12bc14390290cc60a2437a85cf00063704000950b01a6076cb449235034a37da049c0490962012408580031b8200e404984f901ea048c3f988090886000c6e0826919de37dc2e78f071c2d03d604984f91cb6395c29a80491cba042c22180010b1a403425e864d1cbe03d40a485ad0b8237642a488f503e21bd431d80d32a163944b6287350d7622d20a4ce5b02160124221809309f2163425e80f51cbe40340a487270e6a3984728854b09e209e497441499cb6395c29a8e5d01ba157445a88d10f1a172a049ce5b1cae397406e80031b8200e404987e5117204ce5a88e168217396c06e80031b8200e472c84fd01261f843fb81230092000c6e080391cb6397472c84fd039a347406e80930fca22e429985590b7e43fc06040499cb639540018dc11cba41343f087f701ba164c8348015009103de68e8e3f17223942078cedd106101f699796cb1e0101c60018dc1036a03f472e807120d201f468e40eb80023e9c29f80031b82203481f80eb1ca23e7c17d899881d7000c6e080fd03ba20340cb85cf00023e9c0628e6101ca07ec72e86211da239540018dc101fa14fc02290690fe6225c30f8ef90b56395c29e908c818b0bf41848e510022394a038c0031b82077483a8e5b01be20f472a8ed10b9e3e42022c1dd0006370407e80451a3a037c7ff883d101a39540cb85cf1da101160018dd91b8203f425d8e5520d21fcc3fe8d6d00dd) (q (ReplayFast.packedGroup 6 0x2ac02d412188fa17cc94c805100e5042e440808f2cb903f634f8a5681f70d0c4b640f78a462b5a001c369008e34b46d08e6f0006000207aca252bee277a075c193088d039e4aa83c881cb1e8c3a683c681c70de46e440d981465042062c28f06721dbc31b8705106a23cc3f840c1808e0a0a05ec0690f3a02c60238a4927ce028c4f740ab808e0df44ff40a98bf64aba053c047014e011c03487b913f901a6023809100d2029e3ce8a0280d3024403480a70f3a277a053c79d0122029cab08a24814f1e74053805b07aa2c84443860f27f5029e04880a70f3a279a053c0910f3a296403480a3011e024427c8a370f3a024c053822102621142053c0a3012227dc1998069011e024c02380a70c6615ac5278a3d0ee202ac05480bd0cb623c439b80b0817b1cc405440b1909a018a055c0930be627dc22a8ee9229a01cc08a85712de20d646c188650c9e1d12054c08f0a1259ec457884d0e66018a053c0690146023c048809313ee0ccc47f876f014e04541ac886111da37cc3198a4e814f028c049863325a6293c08285711f71024e7e8945e8123028c0238ee680d335743ce805b814621a2027d0d304d100ee53c89f526e6013c01d81631525013646d887708a5005638a84df0ef6005201dc7870122011c51491e100d22b6402d8b010126296c0c98091008e2b5458a804d15ee15d454c81650f7221ec58388df0075024e53c937300ee2c540348ad900b6013c3af8f1b00ea1bf415a968d15325414333828f287639ca048ca7926e601dc0348ad9009a2bdc02d8b010aea013c3058afd0b821a1c49588d90baa174c0c9968d00ea296a03ec23d0cfd01c6200892e80df3fb415a4069aa9629e202dc60526e5016622a8174809f2c34022805915fa013457b85c1009e24ac45e936f15de55849b9404f8ed2013c3ca40598f72182c583404f80c2082c53c404da6e6012653c8c2d14f201245869577041501263058e4d13e901163c38047041628a2021c47d02e900f69b180a726ca117a01dc6050baa2c0201cc0471451005631c86f50dde1aa48c98fc6802715d447e4011961605aa007c0e122d200d441f400b8b6a57e2003c37919b9000e82a90a08003385c0228e59000e14e42998e571cb600042568e548003011472c80070a66396c29d8e611cba000c6e0800b1a3a00cc95187d7104a1f4c44787d11f8a02f429880010b2610f423184f909fe13442678d871f2237dc0f6897701a637f472780c51ca206cc8b493871c7d002e0228e59000e14e472b8533009d001e0098e61000e394c0f08e5d008a396404480031b8200040058d1d0066037c95180590fa61f5c17382ed0fbe20947288977002a003c0f68d870c4637dc1618e5b036a20f47fb8e548017004c73080071ca639740228e590006370400080390016004417382ed1ca225dc13c81ed1c7e37dc07e81b5007609fc25d8e5f1caa194c21e906908ce22543fd403b800637040098e610002001c729803900160044176897703da37dc0da80fd03e237640f08e5d1cb6188c420803b01823952005ce5d008a39640018dc100b6002c02f8dd91cae00f472d84b11caa164c27d804c807b017c03740398aa239740018dc11932039c06c80e51cb6361c72880431bfa09fc4e281f11cbe09e40c084bb04da38fc33a8e55233e194c12a8593145500460098e610aa2001c72981e11cba011472c80890006370400087e90fde23943ef8857103e00546c38043002206cc0da80a71bee0abc0f680d305fa2144728401183c2011472c80890fd21f7c472881f002a361c7d98891002241d47288e5b04fe12ec72f803d1ca900560f080031b8206ec0248f37002207e41578e51083a3da2009c0071ca607840228e590112000c6e082f50026395400a8d870072036402481c700b301640344015800e394c17a81e1008a396404480031b82005468e805900663e52034cf61254500560098e55000e394c17a8e5d0962395c02f820503c2011472c80890002039c3118d3720de22e40d9816f2209004e0038e5305ea078472e80451cb202240018dc10b26005468e801300b6002c02f8dd91cae013427d804f896a396a026c0451cb210f40018dc1007e118c446889311161fe426d81230b9e06cc0da932f1bed004e0228e59011239740038e5303c20bd400a8d1d0026039c06c80e51cb6361c728827f1cbe00f444688972d5201ba01ec0451cb210f40018dc10b2600fc23384630ca613e41658e3e8027011472c808903c20bd400a8d1d087a000c6e08593007e3ecc3f4910b0fee22447d6881f08c613e427f8d8700864394a6581b3055e00448348e51002646641498e4e802b016406f8f610079001e0228e59000600040f980070a8645ec72780151caa10f40268d1d030e016406f803d0fa21f54445907f1cc2081c49381dd03be173c6fb8dd91e02042420690aa809b0004026907f1cc1013600a81f30002001c2a1917b212a12fc7288e4f05de011472c86d11caa397c394806f2d5219ec9d94015800e071c06f80031b8200cc0f98001000e150c8bd8e4f25461f4c3ef804d1b0e06ec04882f3289a394400a8092809b1f4c7ba87d11f8a1f5406f80031b8200cc02c81f30002150c8bd8e4f07c2011472c8ff71dfe41fc1239095055e06cc73091ed05c239441498207052a45a400981dd20e1001e72e80451cb2) (ReplayFast.packedGroup 6 0x95e12b83ff06fa4a44ac9425783660d943dc80a3035e089c02380610f6e1e1c12b826906b6218447691c722aa0ffc9798c190e2a3b7a134c1b306ca1ee405181af0f0e045408e94910b521ea4b5c425784ae1ee405181af044e06cc1b28061008e0abc32684552b8e21c412e834502d5095e0d983650f72028c0d78227008e018445b892b04d21edc03d825708aa11ec23b949084d3018402387950e7a1ce48e94257836601ec05181af06ca01840238257292209a408e89c084d359c45608c1884af028c0d78061008e27ac67a8579022a02ec1ad8861204623b48aa8c18849b093492e8edb06f2095cab083270159095e1e594b30bee15942b683fd24b6406c0cd84f72a210936196925c849317bc93f4245a34e18142058488845f08bc0d741f794ea2ddc0fb8bbe84734ff412283c4841f0df463841a1a3c206820b4c02b0df2192414e820e828f05a40a3423786aa072a11ad615034108ce02383691cd638044198e84841f339c37642058df2432a0f2c355035d06863bb8ffc82db06843da416982d2028c0a5847d02d21e141a3816d0b0a40940f280a30296167c3b080270052571c0de82ac83cb05b43c295a9095e12c400d802903ca27844a0828a83cb3d1c7fe416982da1e14ad484b1256d051663087aa826f05040904125817601dc3c381038d0e24ac7a5835b01e71edc0e540bb817600f408180492aba150c0928137263203cc1ce41378c2200f2092c03d01760124aae861129cd012605180bb007a040c3db804923ba1e1c12c8125074a3aec3028137022a1edc3dd8259008e4b045ba8b93032e555209bcee908aa096402380770f0e477494c8125074a3aec03d822110e2556a092c5f30d86162c09c40bb817600f43c387b70f222e7cab0807b0442028c30281cb024a2f4c5408c0117662fc44bf811d09ae2b941ad41258f0e028c0e586052ac217045d78bd717d615dc092862b0f5256e47d48b39277e236a092cbeb0f0e028c0e596070c222f9ca73863724ce2ce205dc03d1aba2e7a01ed495017621d463881032c8a040c09b81250bf23b241a084830df604ec8a3803c826f040c05d8f9b0b86083c0fa8221014606bc3db86fd046a3074ab295631832301c31b8ae6824b028c7cd85c3035e02ec10781f504424e5442d8f2f0f6e1e1cab381e9183a3ea460340bb82061e1c05d8f5922921d640a28b9a81771e1c76f80a30f7206bc02380bb022a040c09b807b04420d6c42d8f2f02d204947cd41698f0e040c3dc80a3035e011c05d8115026e07a43db8ba902d605965448197180d049603d87bb0f721d843c38165024a0fbc0f241658ec215ecab1877f1dd904960928dd11f522e3205dc1030f0e02ec0b28b9a817702ec3dc816b08d6028c3dc81af066a1edc89a878717ee2a2460e8c07157a09549af81e88177040c3c39121173617ec1eb80ba82cb52341fd938b226a4cc4997845d0ea20e3413990330b4505260fa85f30f0e08cc02d80690cce19a499382051dd10486b49814882073aac09081031c79048674d91dd0be6028c0fa96f102425aec6918149a84e0522081ca550f6e040cac141258efe0f3c9ed841127b207b462787b4820721d43088e9b0be6477409281650206348c3bf840702d10596051803a824b348c203816525e5040e43a877f0c9a3a6c3b080a30f0e0494081807700f60884b7891eb03f20cc419a846d0b063adc11b84e303f508de3bf80a30caa0932081c237228e11f408186050755040e8a39135047233e40818455022a092403b8787240e049447888650c0a028c388940d03463f3c1ae42498c0a28e211cd149046f1e1c30283788467011c55a422f9f9e05aa05cc3a1017108662938be117d104160828a511496072635983d28227044c0e442138d5a3512108c45b288d083e10787730415083e79d820b8b222d2a103cb1500ee471a102c05103f107fe8e380a3044e048a0fdc1fb14163b6c50787b90f7605ac50280a306fa182c11941fb83f6255c50741fb8f6e28320fcc0730b5107d610c82b483d70ccc96741e9872e08e209cc5870271079e02382f083cb2d4c9bc41df808e4d42055c7870155077647782f8839b009c58b41cb80762c62005c1f1001507263af8826838f1d3c32541578ee2055a0e2ce871f4106ee08e8575290506d611e8d4f056906c60238712835f4dcc76d8b08802b1c543bd92f500290696023837d0e250686208834327de43749ed419789ae064c7e7885b1e5e175a01fc2270c620cd41478fcd262e51f4430885b007e212448488731306547436a86d920f2036c0dc84ff05ea14ec0f2882e832b552c5cd4187a42a3ea20bdd1c323c654220b8c7b7007505be19383d515850306060805a817702ec0e9416ba30a3b6c5b541658bf61d84a598f1b00463a0c6fe814103da27146eb40a18f7602820adc3652ab500c601880371b4d05568e18c1082a30f54a61414f86b60d640238333140504ce4c682b4824b011c1be805a8097559c092804b0ec249aca748133025e509c1c381412bf60b3c50841498c0a52cc308913b128d04ce1eb9173027e4d84a46404b88fa04942d491470b420fdc03987550eb2007412480510096488415a86910f4e13d42ff82ab0266295c07a80fd0f9e3632099c5a10ea244fa092d14b04321bec03a84830cbe16a49108072824759b476d89f68157))))) (q (q (q (ReplayFast.packedGroup 6 0x2f450186ab0d8203141e941d18146048c038875f04421884a3c8a1d034e199c05e93a507de280a0d3d479143a028c9068f1b0be63f42038c2210146048c038885f029d01c611e8070827f51e450e83d50ebe1bf4b0c8a3f11b60134b4a86b501fa430c518407191b61d7c110804d14ae51e450e80a313ce01c40fd83cb2d2a289404e8f1b0bee19ac072808b2bf6549c0c481a31faa28fc8da8a3c81cb51e450e8847027e0afa04eca2513ce211ca3c8a1d02b2277a038c0a30246279c4838877108e013452b8a59044251e450e83a5066a547441a9509051e541418583d307c20af401186c101ea5af40a587331b8901360518123013a293c03881fb034e0134110827f1fa2274c42d8f2f2cea29240e8826d04e603941318a3e84ff013411080a3024601c40fd8335013a293c52c827f10be053c1aa8115048608c4759968b00d219a4bab427f813a293c37a8a59009a069c4ef807103f618ec46d87bd14920744302860b185628fc51e84cd09c903960d389df00e207ec0c9804d013a293c37a863b14b21ef45248c2b0c161334a588a3c809b027452784e92cea292404e8a4f0d2211540d389df0146048c03881fb066a28c47e880e5032654cc45f804c84e7069c04e8a4f014603d4983809284db07440d3809d149e1bd43af80a32d2a1eac07a93070be6024a0e8d479143a069c4ef807103f6027452786f50ebe028c09183d501822914b0c8a3101d628fa0d3c09d149e2964a3c81a7143901c604e8a4f14b251e450e8071034f126cb454071a8f2287404e8a4f14b2028c038875f0dea48340d380f5260e024c2f9968a834f2964a3c8a1d0796027452796952d150276a3c8a1d013a552c0fd415980c604fe185925c813b04fc501809d13be29640ac87150ef61ed41f087bd149218143058a3f1e6628f20acc13f14060f4c3b7864d020a028c0918333013a29640ac845107f23ee408a8fd10ae21ef49698a4882b351e48f08a1c827f2964a3c8a1d0146048c023960907de0f4c0fd8335259e58544f3409da8f228741eb95b90146048c04e81fb066a51e450e83d70c9a296450181a708a20bac51281d107a604143b783f902b2045409f8a3083a30274a3c8a1d0c821c543bd87b51b224fec0e885491425069ea3c8a1d0df2069caff8ec4834f51e450e86f9219628c4501809d03f6193452c80a307a604143b78159076a28920acc62f0146048c19a845b1ee61ef42ba8a4901cb181451f409da8f2509c50e408988020f5c321829f2a7202641e281ed0b01021e7e68995237d02165788a5d011e2a6a041d01502960294a934017802e1eec041822101c9020e04e80170112020c4dc837d014625840238085010e4c5c1f7897081cb027400b8089010626e41be80a312c2011c0ac80852c2a4a44aa5895b0aaa089c6f84083802e0394051809d12c202240d3815913421d7c0428087262e25c41e58961002e1ee418a89ad19c652d44c78083129d069e00b80a3008e02743c381a70736072a0d3c09d12d1056600b8605013a1ee44d640e58442077204ec7b7002d022600b87b712f5020e04280890106235a00bcedb002e26043df89cc80cb261414f834b078a105406b40179db609fc4a88065138e273400b895d013a264414980850106021c89288191092242497c82ba813b09fc4a8801712ba01944e3826d013a26ec3af8273010a022404180870be64c9c906896312e658a443c88491156242414182bd19f61b6200bc09d13761d7c139826d010a02241ea96191346005c46f85d6802f27341398065138e021c43d890b002e44aca0789730e060ecc200943e813b09cc03289c704da3794485809d12ba0f5415586b51321027614a829280cb0a4c13f895100ca25740428083010e0d3c18a809d079625cc4c3887910f62124455881b130644944dd899105062e14348409d80ca257404e827f12a209b4042808901061eacb0c85f31346235c4c8409d8106021c3b1879f0ec21e8c3af8963132226ec155884b1305019613f895104da020c04383d5148a1be44c882ab10f6005c4b9809d053e0194b0c876301ca31444b181a72d42047462e40659312254404280890106268c88788e1103a44944b1815900ca18b431d82211376116c9cc401787aa09fc13680850106021c1d28987075e0ec44b183e106721d8c4b596192172005cae2842f1f6a0b046b542ab84fe254413680850112020c40d88df224a443c4b189a30ec6586214ac083010e448a13fcd5d04db0214044808304da3b6c4d1827f1322443c470881d052a25cc051840112c644948d38950852b0224042826d1db6268c13f8991221e238443e89870527028c4b1427f84da3b6c4d180850112175c76d894d231e258c470887d130e552c4b9427381460c52136c0850106028c1398edb12c609fc4b9898710f221ec42488ab103609b44a8912503820c544c8811522620a0c3b085ed1dee2572141c4550112020c043898313764e4c241898884db028c4b1827f12e6261c43c890911562124041808704da26ec4c18de512ba271c295898913862732136c3d701461d7c136427f81460f2c2008d970c2a265c13f89510346462c4c98619078a1ed44bb86e71b2909fe4b1808501060c54ad98991023a3ce489242739db626ca136c31524b109a62bf857b0afa05a402b802c834b1e1c05187b90349) (q (ReplayFast.packedGroup 6 0x56b4281960125d211bc3d393cf282603d425880fd23e6099c322838f29163daa001c6bf0c724e849f186390ebe1e0c250869b1d96000c37a92c480071afc3c186390ebe4f8c34d8ecb09424cd408684b1050e591c16594290005043635f9689285503f608694c50306007a07ac6390d7e4e82078c16b0f720d7a076c60f135503264398f2f032610a488940c1823a40141ac40bd814606bc5fc94911f4a2a2a056d6210f3e2002053c0a700863b6c60940738f7224ac7a58072808702b40518b01018602f41e580c906fa2d0c60580ed056a0884060860b17e2509c542939510c62194461893115f62f5c0218ce30d0e1bd405d40edad2a0302064c3ef017b03040518b010186558405e40c3808e0e6c5a140bd817a03063dc8c06817b55dc1be8c0b056a02f43058bf0817b2d8c0518b0104423f34432893110c6230c05e8687008605d45ed8bd6817b16ac05d85c124462f5a056c7bb172501be037804b056a18f47758e06814f1edc05391e10159022620080891e0902b676d80ac814f029c76d87b7015b1efc5ca40a7814e3b6caa580ad0f6e4a4405e40af9526007a056c0ad0d961edc55d8b65150e02bc06180c110c2212448480c901cb08c436586f50c763824615917901e103263de8c0904422aec5b28c112a0a0a3ca8e8835057a0c2c399873707a6022cb038db281871b2c974886d18222ee4147808f02622f64aa98861109222ac48482bb106a1cdc1e9952f22a102be3658047015e020a060c2210462090c4e98115023a2f6423e847e815b02b43db8c0c815b02b41be80bd803e02be5498dac815b4bcc381954b008e1edc55d8b65044e0cd47e6927910c20f4c484960902a9029e76d80a30f6e2c0a052c0c31d650276b378c6080f3028c11a80788127024c73e87351d39024e39387291cf1020e053801f0736028c0914073835e2c6c0f2407187e608da026c7b72b2d012e40882b4805f16fca2280d9066a0d7a005c0a30eaa16242bd907700160602015c5431351009679790c2803706b40d5801b0471007e9f0804d01460094ab0802f0c0a03f401589e701ea007c7e8814b015a024c06380c9015e03b4279801d1b8e36fc15382b11b85007e2f99479143a007c051804a803f028c0269561005e18142f9801f005603d407e8a25004a295c52784510c624e646c0960b0d6100ae02695610c0a28fc5129479143a295c03885f314b2068451e857700e5007e27a802b0052007c2be899a80e3181451f9561144a00bc4ef804d14ae51e450e80a3024628c47e88071149e03040cb81fb027e217c04140718c0a28fc5188575005e028c7e89561144a277c310804d14ae51e450e81230c62116c2078eef00e2231435581fb10ca02f4041c16f2ba2280a017c605147e00bc5188575009a558452c9479143a17dc5128a5700e7420c90983d2805f00bc23e802f2ac200940269479143a094c20f8673229a17dc1eb87510eb25534090801d10760a9c80889a4805f51e450e956100e604dc0398115149e51e450e85f72ac228940268a571462116c017808b1bae06243028a3f2a663cc4a0f402f80e6558405193570ba2293c5128a3108b60454a3c81b30c4201340418473289257740a68d7919ca00bc6fa4083944a013451f80fd284a54ca039c04d14ae293ca3c8a1d0bee0f5cab08a252a6a074c045818900e602745188605147e03f4041409da8f228741eb85f703a60624a9a808b2ac206843588a3d0c0a013452b8a25147e03f42bb8507222e3af2041c45b226e507a039d479143a0f5c2fb81d3031254d4045804d14ae293c3189561144a028c09189e708a21e2c0fd925f01fa4e649b0917313e101c62ba94550372547a012d479143a0094038811500e6020c05295348107028ca3c8a1d004a0f5403986ff00e2338c7e8407380e20094a3c8a1d009a028c091807311ce21cc04181fb16425a4c1f089df1fa23bf461184a4810701c4a3c8a1d004a028c0418fd10d6a0b3492e408380e6239c7978a2500e204540129479143a013452b85f72a6a136492f82d3031228fc865941f146101c611080a3024601c403988f110ca053a038c09d03f651e450e802507aa013452b8071149e088405181230bea40546a38a590106052c0a7886111da159c8e3873118c9020e2fa83d50106456204ec0a3024608844e9886111da5584039c071149e013452b8221232211540129479143a028c51292d5146217cc35880512d2601ca012ca590146048c4f38071009a295c5278631044251e450e862101ca053c43088ed109207fc35580bd025a07ec04e8ac5004a182438094e9049904b60968910813b0884051812301ca053c42f956101390396051807113ce293ca3c8a1d0c42013452b8123129203944ef8fd10ec204d40fd81a72ac21c0209ac01703a204d2072c017022a18841eb953501ca07ec4e781d1807e06e635580bc81cb2b148e094b280e30884a3c8a1d0ebe2964038811503a2218442d885f109222ac43981b903f60f2c09f81a72d2a279c335823d1aca039211eca2513ce045402680a313be03d47e8806322621cdc07e850483731d7ca3c8a1d014606e41ea86fd19c652d47e841b98146048c19a83a5009a295ca3c8a1d13ce1f3ca8e96292a120af418583e10372008c4ef41d1809a295c52c82210c42028c091823d13ce07440fd8fcd008e) (ReplayFast.packedGroup 6 0x187423c81dd0d9637f47db90330fcd01c62b48022809b552c03481a9004601d40058071009a01dc039822101c501ce0518073012101360d48071009a18e431e806900461bec03a800b2d2a18440588409085a158c8808eeb0f9a441c32e8bf48163184401493f1140d01c60d480032aee01c2026c04d0351024603b80a3019501c6034800b00e101ce37d8d5102662cdc2fc824f090602e2038c0cd06e901a60d4863b009b008c025c6fb2839008e01481a90ebe002c05182b52a96013401186f50c7630ac88889fb1dda1064b6640238096008c2f9860b0052552c02681a9056a1844b408d5f0f4e01a45e0818104fa05c2034c60b017601dc15a8221029201c2011c04b0c1e012c30581a92a96013401193fb056a08840058d9101461cec03440238352012caa5804d056a0884014800b01461ed430586110e162cf495d802300d10136abb804b8162012cac784070122467c21a404b835202c402682b5048608c4025954b00521d7c00580a31d6601cc3ad80c1069a11f43d294c50b4d01ce0518793056a198c03b80a304421e1c0399373017644543dc87b71dbe07a408a816523090306058804d035211f4a0d40b1801606a415a954b025200a43af80a30dea18ec61596cd02c627ea048c00b2a9601dc0d482b50462028c02593970aaa04a43c3841d008e563c20392f31aae00042798233127207a2026c1a90d960ad4121804b2a96088405189dd0f0e0242025c00b03520ad4aa5812900521d7c05191a70816101c026804b0dea18ec61589fb2d9901360d482b504860f5caa580290016080c165827903721e9402685db024e3a840be404d840609ec3af80a30cda57940ce404b8052552c0d482b50462090c8d38407009a08843c380b100950246041804a809b1d7c05194e90bf63acc33586610b4e5314a64404b80ee028c28986870f7224ac0d791c9230900a6026802900961dfc549406981761edc01d83f300d207ec061839b01822ce2034c03b017601dc3c381031fba29a2026c1a9009a0ad4025875f00160f5c2fb94b5284e534c30881b9059e1ec401140298352012c051806900520fdc19f81230bbd01a60d4804d056a0884025877f0efa1d4400580a3041e17ccaa582372d9a184403486690b4e0454048812480d306b40bb80bb00ee0ad4110878700d2040c08a95472d1108de0d4804d056a002ca8286f5038d083e0d4804d056a012c3be800b046e01a4aa5820f01ca541211bc1a9009a0ad413d87b10869048e05181a9009a0ad4110804b0efa1d9437a866700ee02ec034879512563d2c0918d1b06b5083e15a82210f0e028cb6680770176346c081404d8096184402641fb80760e6c532404d80961ec424a8543140d012e3a781a9009a552c0fd84090f5e561c8c9804a83f7552c026874f041e06a400582b502523b1c0fd8434841f06a402681ff8dea1d3ca0e41fb8dea3c0c13d8672809b1dfc05187930146002c3be877b0efe02ec03b87650f2a24a43c387b90f6e4dcc76f8591009a3e6c7fd8c0683eb1c04a7441b983aa486c0ec41a9837255dcb0a81a883a3101c8488f5906ea07c418e41b9841e2a4c1be8e3c83531ee43db8c7104ae2af20bac60f16cd01c605187870d0e24ac3db8f4b00e105ce30883228017186430b945700161d0c1be40cf819e080a089d4570405002e005860518e1002e30a800a80e301c401d40e3814602ec0e8400b8016044c35581730d821d7c35b81b90c0a028c94080cb8176291a005c75f02e61adc071863b02ea0ad42f7927f01961c8494981630606002c0d4417582e6044c334863b2835044e30281b90f0e43c4089893702ea198c03b817301c606d4aa58c2b09da0676b448081256d05ce37a807701761bec15a86670227272c30281131d3d053e8d3820304f2092a089c0a30f25038e071929103ea1d7c07186b70cd605d40dc878706c6199c30280750dea185423983eb033a05cc0519181291a19341218231069a044c302814b029e09e43d8920282974dac12040e38c2a06e40fd80a3029618143c380e283f706e430280a30f724dcc977949083eb06e415a8787014601d40a586050c2a038c0518d1a83530a9415480270351038e07180b18f7202c20dcc1f5037217b43af8605014607ec1e58401241a19ac898948d1bd507ee0dc85ed0af6028c89a914727a211d4331866b22ca53a4af5854f0c3213ac3d88a0683731e240fd81b90cd2451a0fdc5ed0ebe4834335914683730ee43c481b917521e240dc83730f1208c47c9913483a31e4c039c0a300e61a1a0dcc57b0ebe1adc335924083571db45a641a7823a46ea0c1d4091db62e0a0b8d5431f2618fc33691650cdd05be8108a7882ab3f342c3414f9d5a350c75384cb1a7644ec6da40b5814605c201ec03d016901263c38049173500f63dc87b700c21e1c02395770d0e053c8289583007a5824b0a8abd04ae3934638414f846a2af42278257182902d60308787008e2e6c343860b00932e7c05a8048827f182c5ee401b8efa0f2c64284010c2a52345aa861d03564ebc00d41378f0236f425386c5294e571a01fc75f16c1005e00b803e826b005c7894121802e567a086c017249903f600b8fb28033005c00c40f5802e3efa04ec09d1979000e31c875f0f061afc00182651d96494c25096888007000c03086bf0c721d7c3c186bd1f42))) (q (ReplayFast.packedGroup 6 0x1844302921d0dc9000e305800300e2181402c87b7005e0394302806e805f00bc005800300be556a02cc003005e01643db805f80161e1c051803b0072568c22b87bb28b647645ba93ab236e058202cc049000601c45d880728007012401e892b11b2000c30583d127b606243db80430baa3c8c2ba8bd2808718143db80428007002c0518a790f6e002c02c8003007a24ac7a58047056a08840aa40038c16002c3c3813900b2000c302873b001600f44958f4b1252011c02480131f9e3f3408a8221090e017c3dd92c116f22c9202fc75f0dca18ec383809b279e577c0e740598016028c01e892b00c2011c0b7404980b2018402f800b0146182caaa940914f2012450d405980b20d94039405980e248fc02c405f80161e1c051805e80b3028c005878700be02d403d82210016016401e892b1e960d6c048811d28110246005955480b3182c01780a3001618143c380ae8097182c05d40138096028c3b980f300b2032c009405f8f6e00e2009c74700260164025800b00be18143bf877d01223b3c1b281df016217043dd8b8f1652069c53640b186ca59f2039c7bb0016439a02cc0590096002c03980130efe1d1c05894bd02b502c602c80918096002c051877f0ef6556c3db87bb28b647640228d7117490166025800b00e6017c009860501461dcc3bf877d0eca1d1c37a82b5044202c4a8b80b90f6e161c048897f0072165402c8fdc8173012c005877d173d02c602580130016017c30280a30ee61dfc3be80afaaaa1edc3dd8b9f23b2047401c91bb172502464628865272a476203ac071003d01ce3bf804b00e3002c12c405f805e012e3b9877f015e004a017c00b2811004e009800b00e9004e3b9874f005e01c400987bd0096305a009c09100e2017c009802f016202e43b990e30ee61dec1e986ad0efa1d943a387bd17362fe412485731e3a2afa038c77317de004c01780730ee601c4610407381621dcc3bd83d30c6e30c2038c05f002602e43b980a30efa01c460289a70ae64a9ca4040718c2e18643b981131735017e3b9877f292d00be3b9877f292e1dcc3bd83d300e61df4017949117f22efc610805f0426305a02fc74f00be1b2cb01405f8ee600bc610877d17f252442b980b90666004c3bd83d300e61d1c55f805f183e1bd45cd86b724d202f202fc63728de2e6c48388352a9605aa017c05f017201cc01780910ee60ccc3bd83d303d21ef4614862f042100be3b98bdd00e6017c0388f0f118a207446088ab002602e43b98747005e1bd403a86b723c207a49fc823f22a2189cb07402f80be01c43b9877b07a61d940ca80c3005d01c622a805f017238242b987730ef60f4c3bf874f0ea6007c3de8b9b1dbe18dc365941b1a9a0204a3781cd0ce21e9c56388471bd208849e9901106164b0a02fc77d0ee60d82009c7730efa01c43b9877f292e029c3b2877300e61dec1e980b90efa4eec02f80130c5e0ccc00f891d119216c40a980811f0e22ec0be811522a62f72009c0a700be1dcca4d877301720ccc009877d277603043b9877b07a61d9476f8637218a135c0f440c38c6e3b7a060c0130dea382423781c680bf02e419980130ee61df49dd877b07a601cc3b2949118122efc02f862f0c6e305c60f87730dea01cc3be86cb2b12382488d93c70442039405e94990cc9017e19991db08aa116c60b8e091842307c38289d480271dcc3be93bb01721dec1e9807301461dfc3b280c101960334071805f29222d2c60b8c090186004c19988bb157e165c113891b003e045405e8b9d01022672071d3bb17aa2d045f98bfd06664e9c49091db10b622ec46f84550b2e007c08a811d01022a0c2fe815d03ae05fc9d58ab680bf1dcc3bd83d30182032c06680b90efe1d4c02f8b3b168a038c19a8b1f0206454c45d8f2f1e4606244db963c82070cd458f948d0a45038e3b9877b07a6030406580cd00be1dfc59d877d277602e43b289211186454c00f81150a4602042fe80e2819b18bc31b8c2680bf02e43b980c10efa4eeca4088cd118651bc48388db0666032c3bd83d300e61d940538f230b5e16c400f80ff091a017c24781530199038e0ae8b9a819b020427c80b90ee61dec1e980730eca0334355957517de2f945f6940f20e64d4c10482290269033604084c708aa16545ee40cb8e9e012a061cbf9169630247fd8c1e81831d3c37b941d01821bdc3b9877d277602e43bd83d30efe1d943a78b571852304c199862f218a13343d686ea81831dcc5ee877301821ef477040c18ee61df49dd80b90ef60f4c039877f018207fc1e640c18c5e029c06087bd00272d2ca37948111b6230c2cb80132ca103063de8b4b157e0ccc20140b98ee60362058c74f0f5a1c22048c77317b901ce3b98b9b0ee61df4039809123c20f6a048c77d0ee60de4040905100e602441b380a302be1dfc16c83330ef60f4c113963307f102463b9877d06f201d404086cb01221dcc3be877f014601d41bc8081029e090c47c40918efe1df43a7866f0f4e4ffa03ac773173501ce3be94948037068400d407186c23b82034c1cb16e23f2454b404d8d060002014c99f07be0032005c1a9036a002a011c7b903c9002e0d4802300e2002c23c86cb212d002e03881a900460134005806900ea00a408f86fb0ebe11e4a0e86cb0eae1b1c1c140718352008c0268075001601c408f854527f6) (q (ReplayFast.packedGroup 6 0x1c3558072800f150c00380370056337464984b9096633240208c9d060a015465e4041999e252c3d98cde805700dc003802b00ca026c02e84b9008202648ab806d0fa2225c05c80df017a32dc65a90eb0a7a1ecc66040bd81321d743b180af0e1e217205ccc81190631fc9728047064a02ba036c099254643d463e405d813232c464a84c719a2038401a806d0fa21f4c44b8f8b0fbe33f4b348cd7193e3d8c05c805c813701940158007006e026425984ad1962325402080e100da1f443e98f8b0fbe59a464f80b9194e003c3678f6d013633843688cd681730c1464a809919621e8c3cf8215048e03bc64482df18b6457c81881b718ed026e04c84b319622cacb4b84f921f6316a032c03700ca12cc0384073806e01c604c828a80cb001c01b80990eba1d84032807106f20a040c281ef070a4b82038c065006e001c33b87470e9616ac0f985bd01363fe41c2801d000e1e8c3b0876300e659e4b1c80710836523447c409b81320a02039c75d000e15a49fd8b9a80cb00dc00380990ada091c18282808057001c3d98c4b096600ac25c8c43000e01cc1828c3f00ab03042b482468057312c3ae87610d8a000c1e94007805600dc00386c51929001e003802b00aa1b14668405580ca12e402a8cc680cb00ac9168007805600dc00387470d121ed2003c09918963374256965f094e0194387800680cb325401a80991962038403687d910ae1f5c4698825198e1e843d1879f0c42159c03289d10b26173403d81b321aa3222032c115006a02646588cc70f4610cc0668c8880bb329c367800e8057026402e8cb1189600dc64a80e101720104644806d0fb2215c14280991962331c21182e70e9a1e8c96e885100ca329c1578c5b05fe1dd4077802b0785017605c80990f461d74219909f006e0104259809b019602643d1843300ba035c62180bd187d035e070806d0fae1f64412885701ae323463c81e1084640d449640d781321e8c21980db01c201b43ec88570fae20940668cc3017a32ca066c0e10ebe1d743b082e703c2108c86a8201030601940d986210b8a035c18081f70b1e194477740cb992631246628ccf190e038417381e100da04843ec853d0a72215c66f8cd525ba4b6c652405d8196324c6248cc5190e0b9c211805d25ce341c0668c58819702643d1843300821d8407180cb188630d42c98c410305038e04c87a308661d846478c8d18f2164c2118182819702643d184330196036e64080bd18fd032e070806d0fb2215c3e987df2462032c06bccc318aa435442880cd83660abc96f40cb8ec202f42c98183084632ca04dc0990f4610cc655809b017a32a204dc75d213d010604d8c43008230da05cc4ad097200dc64a8cc719a201566258035013232c417387a10ebe1e8c3b0879f1912078402a853919ae5994221850b18b6174402e89d080ab312c04c8cb101c2048201bc037018602bc023875d14122e6a01bc03701321d7c3d1879f0ec630fc65a8055019609c41068cbf2b8e12b465b80b90cee19ec6608545060e57343918061019a599496d82da819b0abc61f87490eba1d843cf87630de20b1c629801f124606cc47c40b9996a12b465b809919521d7c3b080b92d46110c65c8cfd11421f6c49f40b9813232a40708cb50a1602e48d68cb8819700dc65a809909720a2201bc75d0186033401b40bb8e8e256201bc0bb01321e843af87a30eba1d843cf8763195230fc66082e9006e032c1448cbf041a1ca493282af133e0f7c0a28cbd0b2608645f18bef2c8e07641b240cb987e02ec13880010966026465480e119824fa465b40bb8176030c06b40bb8132032c14480bb0e8e1d343b08763195230fc0008cb701c200dc172843b21ea1b143e987b3071e32cc06d92db1942415c3e3837701f231bc0f881790b56027496c81b321aa31fa06dccbd187e00dc04c8ca901c232e429c8837024216ac0ed85ad25c631ba06bc75d019b427c06040cb8176115410d40c38132455a060c0990f4610dc05ec75f0eba1d843b1839f0cfa116c0f340bb81321e843af87a30f3e1d8c25982890d363db41068def0176011c6298ca9187e32fc87b8f250fa61f7c65e8593028a0f7c1578ff521de4b6c65c40bb841a1d7c3b1899f01de3db43a4879f058e08b46f786f10dca3c7a05cccb50a36314a04dc037006a323a04cc09b017202643d180bb27fe026c3d195b88177020405c409b813602e404080992cb21e845e081672ad102e63ae87610006007a003c75d0ec2001a05ac5430a9a4ec2058c36f288502be3b1875f0eba02ae055801e813f1d743b18a9b153e2aaa04dc74705f642f204cc75d0c162e6c3d1844481231d840014073987231143418c4c80e3009c00e875d0ec21d8c02d814d013901be20886110efe05b2032c0db056e0c6202fc00b07fd012e1a491b080930a7c1e886f900960b74820832904760122025c3d10132027c024c065033e066c06b4043835e41e40b5400380161e1c0018b9a80771bdc38d821c805f113412b93b880070124001805f005e012c01d8047197900ee024800301460f7402f959b007a24ac46c88bd005e012c3088061008e010c2fb860500263b3c037957316e606e464d8417060e027c1bf87b7181e354c39d803b29122d7a037c00b1a45017e024800300e2016637c85f70c0a55ccab080d10e3a0a6c309402f890a) (ReplayFast.packedGroup 6 0x11dc2fc85a104aa07e43aa9220809b007c020c02721220ea201bc00102a10086ab08020806b002c1ec93b8804300d437b8020806b009c23b93d500e900ce00087aa8063205c0e0819306bd00a63188fcf10c2212419a8227025a5182013d5611e8e2e6cab08477228e0742010d4e9173500462f780a6801f408c350400988b65b5c2074007a3fa4542002c03f001900063a5879f0ec21d743d187470f42001c00080090102001425f84b5275a003c0038005097e000404c8081015e00243ae87611cce33046548729197d00160038081001200043d087490eba1d840108005005200449b68b7a8023001c0008081015e33043b08007004200140148099010200243af875d002201ac08280268023182c0088761000e00840028029098202043b19357216d00a60038081015e002400087470eba1d843a584b70d8a09dc6608cb70b7a01345164021800e02043ae8761001200842d5845906f1009e658872f19b100860038081015e0272008c007097a000425893ad00121e843a387a30eba1d843cf874b01020044007c5ab0b7a59bc0028c6918c62744b26800e8023001c04080af097a000404c84bb00121d743b08e67012632fa004c00701020022007c67b07a50006000800f015d00060008007010232f40088cbf000e1d7c3ae87610ec61d2c1bc85ab013a577408090250209004600387470eba1d843b1874b096e32f400783790b5616f404e81012bb9003e04080068003116400387490e8e1d7425f84b5197e32dc00780010d4a1a041e980812c99003e00384bf197e32f404c8ca90eba1d841838eb90c1a02043998e66801302bc65e4007800e00240078011004e026414082890d561b1404c96831fd2455c3eb886f04421d7c3ae87630f7e00a41cf885d22aa23c4432803100420e8c199835906661d8c3ae875f073e1d840c1945d02310086023802080631d8c3ae876100062bb2014c7371975009e00787630eba02648ab803918fe10ac3ae876100062eb200ec00317dd00460038c47001e1d743b18c3f01861cdc01c400f8022003c0038099187a002464b96831fd21f443fe87610ec6009c140805125b24a840808c73210a31b2007c09918be0244008800f195202643d1875d0ec21d8c21b867c801f00743b0800f0ec61d7407b89a7000e02640048c97004e04641b58281051215cc11086c520e60f4a013c099195100763af875d0ec2596c5f24011800e0264a5982032cb1003e04c8047195100260038009001e00440138099051632ec023801c804f026465696830f461e7c1388cbb19223f9c02387d91d62215c65182d705c60ac418c841d0ebe1d743b1839f013e00861b294b30349004604c80110012003c003968300421d1c12d80990f4255cc8ab965880431d840018047191602646548021008e026439b8ca880433f9c3ed88b90fb2215c01a875f0eba1d8c0e58c29044e499418f80bf24dd00460078009000e026400e8047195209c40238cbf0122083404c96830e6a009c157802100220b1c6598c5305ce0fc2013c75d0ebe30a43d087610f3e1d8cae3899f196a14bc3714011851a1d8c3ae875f0022011c11083e108224c545b8402184e2011c65f87350eba02441e98f250ec61d7c0088261041a088465082e300420f847fc8c6f0eba1d7c614862f008e0da43d193d916e23f347de885b03c603fc79781ab180a03d430a85332186029a010c04719421d243a3874d0f461d743cf83c1072232cc5b883a718ea538c78085e70de1007610680090175003e004800701321e8c3ae8763187a311c0078c4b0e6a00741068c3f008e4f4c01c401d80e2003e0038c47013230f400487a30eba1d843cf876304e230fc61b80471d6230ec16b82b100423134183826b000600740138a9b001e027a010c75d0e5e02445634009805200243628c4a801f0d4c1018c3280131b1404c80072d06003c1578041005233640108ce10d36334426286771fd21f443e988970fbe33f448a8cd708720024b32803318b50086174872f100a0c6a007c25f008200a400387a10ebe1e8c3ae87610f3e1d8c02a800f0d1e1a6c66c8ce105d214dc3978021192a571c4cf83df197e00c46658c5b0a5e274404b92650a02019c022810a804300d43ae87630e5e072c174875f24ca43d411387db185222e43dc80e8801f026400380552d06097c02080290cee1d7c3b186c519b233449d684c50a6a1c0c22a95c721d2325401a90f50fa21f4c44b882b19fa335cb328037194e0084007913d045501560208029000e1d7c3ae87631896311c3458271189a30fc61b872f012e01149cd4041805202643628cb08053010404c80290eba1d8c65491570071010604c8029000e1cc465640378dce3c5a019c0990ebe1d843b1825f0516571cb5182af09f20252014c6ab0cee001c04c875f0ec21d8c01b968300521ca439a8cdb0d363334262825f0516571c157893f0fa21f4c44b87df19fa334c22196652d46244c62b402980520ba433b8037000e010465d8055198223dc480869b112e1f6c65b96ed00122452014c677006e001c020825f0ec60264b4186ab0ebe32ec145805511f6240442987db06365bb485082af006600a202ac6770ec2000c35c40418ebe1d743b18097127e011429087d8806f001c623873518921aac00387a10eba1d84a17862b20a100ae35681c8800f)))) (q (q (ReplayFast.packedGroup 6 0x15dc08540f381ee51c407941c9836a02fc024819b0e06028c0ba83d1039205e401982c92bf5072631881b71ffa05443df96ab021506de05280ef13aa06da0cdc1b5017e012431883d1078a0f040c4817d0ea6066c8fb81c78f6a1c0ca54815083370f441e08753078a066c9f894d68093012402841c18aea3ca4a1041b98a9606720dbc1a1013506d61e886fd00db01b4a464173831205ca0d6c5730b3106ae0c2928a83531ef408540ddaaee03720d3c04701bb2a4c06e41a580261ed20d1d70701b9066641a805082e7507c0be41038146357408181151db651442f041038c220454abb80dd239a17cc26e40dd9db6007a06dca3500a218c409a8195029e03640f482270332032c6c44007800e200a06bc115006f008c0a385a2806b072c0bb80350132036201ac03501ea05d406e805d0326036401b87a50be6035c009857502062c541ab819f0286183c1ab80db0ede05d406e833907aa05cc21983e12bea21dc487862f2b1202fa0cfc60f2516025e04b926082070f540ba80dd283e238443e860f02e610cc1f084072bea036a01bc17501ba03d40e5803708e22c5405f86310342040c7a787052426050a01ac0d9039600d40bb419d8b9e13ca0ccc5cf0359029e2f480a6830b139c05341818c32029a0bfc617014d05f60d180a682f317c405341478bda029a068c5eb014d00f6242803c80a7014c0a3401b8c16006a01dc0d1007502de3bd80b682eb072ca0a81af02ea05de3df80de82df08848dc814282db22ac81b84cd0a0905a6adc8ffc82cf1dbc0fe4165844e3f34430885b121221cc0b0c33502f501d619a833300e9057e30a80a682bb1c940a2415ba70654cc32c88c50e824e3a035c6ff00d505560c187bf0039054e5cd8605014e15d405181cb00720514070951f137e04e4208807282a303b43df80ee819713e426684d7014e57b406540038006594a05fc003017d00c6001803080d3000c034414f800608fa042c0030109053600189b481b3000c06c41498006148a0a2c003134d050e00183d2826b000c9fc413380064e6a096c00325fd04a600186e2824f000c40a412580062962091c003225d048600194b6823f000c4d7411980062722089c00312f9042e0018c04820b000c5fc410380062bfa07fc00316b503ee0018b9c81f3000c5d640f780062cd207ac00315e103ce0018bb481df000c5bb40ed80062f3a074c003177d03960018a7481c7000c54540e180062a5a06fc00315d903760018ada81b7000c56b40d780062be2052c0031661027e0018ac6813b000c55f407b80062aaa03cc003184101de0018b7080eb000c58f407380062d5a030c00314e1017e0018a9a80bb000c52e4057800629f2028c003231a2eac76f95771526007e001801e807b104491986110c0a0d0c3bf9249013e03ec75b805d29c500be6c88244804715ec053400b8686009a001c00b0046556c001863300bd008e0178023008e069403a8874804700bc3c3809d000601dc3ac80df00c200f449588e91e96015c03d82210cb6195c22a8741004601cc06e80a51d6601441aa8ee926b501ce06f8061007a24ac474809d00ae01ec11086570e823d2c05180728047028c06f8061007a24ac474809d00ae01ec11086570e823d2c001802f00f22914011407981be018401e892b11d2027402b807b0442035a039c355040d015e06f803d125623a4030800300ee027401783dd0bf609a407080570cb611540a182070d4e045403c82d303b1015e11080e301ca037c01e892b120a000c03b857b014e1d643aa875101b600bc31891bd051a015c759825d00e5039603b8003005e027413492c081c75a4c01740e1805e432c001407980ee1d640018199005e027413480df007a24ac4748061238e196c10384550d4e1eec08a93d51dd22e6406f802f0c9a01e206fc00300ee0274017887504d20d9206ed14702d101de04e802f00ee01ec06f969301b9037e017809d00ee01ec1ee800310ea0f6414886f9094605a414e86030c0e535c16b40dd8006027403b807b0bf600bc1ee8061007a24ac474809100064b0402f92fd240d01de1108077005e000c102822100060d94030803d125623a432d8455229a0d94030803d125623a432b87411e96028c0114077814601dc43a803d125623a406bcf4b01ad036e3db87bb013a002c5ba407580b20d92022c075014d00be00580450f7600ba022c0a30f6e0112017c3e328b600bc11387b716b20cd47e6885910ca2e94498803d001e21d2017cd23014600bc1b2803d12560184023864d02dd035e4548206805f035c32683d1005e1eec2fb8183131600ca06bc58d0005033636e9232819733e489840c3869e02ac060c047152502fe8818c290f7a030400f8c170c1602fa060cc290f7a55dc60b40bfa9365c1c60b40bd8aee3c8c3b68f2881771c0403640358dfe17d401a40b9844e0d6a057c61101d9027e1e78b5481373b6c04d409d8042000a04dcb890f6e2e2a04cc605014d0006000912680df00040374097800227ea04ac00101b9024e000821681230004a61407580021ada039c001043d01c6000903a80db0004a5a406b80023b02033c00124fd01960008dcc80bb000434940558002374a026c0012a2d01060009452806b000477b402780021d6a010c02123be3d62010c0a30042009c8ee80350099008637d80410042) (q (ReplayFast.packedGroup 6 0x45fc47588bf02aa0d440ae840e80b7012401e80a302ea0f3c0288033016e135c0aa857500b603dc46d88bf01b502ce059814281b754cc22a8d4d01b5016e051814500b6052207bc60b0242174a05bc0ed00b603da044c2af01461be40878175079e022408880b70c4203ec01941118df202241e78ce31735043e8f0813881b7103c05f40b781122e6a033c01100cd029e47a80a6816b01cc3df80a480f70d3c03d8123030602a6113800988b60d649c1886311860022045c011030a1492041d54b1ff9016e2fa805a80a70594028401b817e02b406c8d630269001e3cc800701ba3ff2003c01b0f02129c003847d0389001e00380530af2006c3e1813d2dd240945e281a100421b146ee8137016a2f2200dc007034200843cc80a3011611f405492af0d9604c4911960b0f4a051c12881cd044201440a59543003603d4042817109ae020c6cd401b8f32001c08a801b06b63e4c041401b800e04543cc81a10042217c5cd813503d2053c00d808f0061022e0518007022a1e640d0802100a615e405f808b0b4249040a38ffd026a03640f4814f044e023c056886110be21240ac8030815b02fc09a80d9044e02541ac87bd0666082a04ac0bf0266072c9c680728117001c22a8799028602fc08a81a1011501d60a180bf0c5e1964478886506b2552c03a408b9ffa04d406c8803044e23c4432954b13a603c2003c799034200842bc91cd225a4454a5780bf08aa022c0a1862f026a053c06c81e9011e089c00394630e6e5144092408b937a051c88a84550f3244b405f8579295e47340d08021094e409436281f101b5014e02986c900a6022c7fe84052501022e7fe816300a7028c3bb80530f5205a2029c7771ffa014c4de8141025e08d4010946708da3fbc0fa4053937a431c7f28052804b58a40284001813213e408a85f70002014401284d7255a1fb489093d503a6022c2b884550312141c88b85d8800304542fb804d000200749569121134a074a000c095000250840c484f9022a2e5c0e7400182060f7437c8000812b013403b85f711b6217c04a80a301fe072c7e682210266009e88d80be804b0454076801d0bee014426b802507a204a40ec88dd011622ac282855329650096076805109ae00742ba8103022a01dc012885b0146004c30581cb0072042c19a8fcd015a0624ae78111021e507c01388dd11c2237c316890910fa520436983ad25e201ca056c22103960cd42fb90a703a6027c09987a7051e02fc05b80ac804b03b426b8024825301341e8805102e6074a034cb9b069e03bc034863b0dea4c1c911813f002600fa034c0692a9601da034c09f017e089c07780e101da3f34430884900c60c2c3a180e1013e02fc1138fcd10c22124031830b074a0d3c00f843507c201a40bf815f00ff4fec03f8bc081ff028c01c80ef819e007a05bc76d26b9015638180ef0e060e9402a80510e0a050ca1f93e30c721dec42a934e80ab13e404c8703074a25bc37a859b016e050c27c8703074a1c14028896f2b0e03fc094877f2466444402a41298c6606940098719015d03fe38180ef8c164bcc0d140df874a026400791bf00a103463bd81428143036405080dd01bd013602686f500d901f605f84551c11016e05180cd01a2028c009833300fa02fc02d80ff00a203bc0c184d70aea054c094814282a718dc99291f88253228c09180ef00c21e94ad6863901664e5c01f817c80fb054406881550aea028c451845b0f7e01f409180512a6618c446194810c16026a07fc7bf0146228c3d480ed01c2007401c81cb028a2e6c06890090aea04e40378073137e115407f845b017d03fe3d2805b00a247940a1863702cd01be01e806e81f701f4051805b017e228c3df80e1003a01e401c809f025203440dd813902a63c1203ec0a300b602fc45187a501de03e403e80fb0be603440098123030615d422d840f118223b48e5815b0286089cb10902300f60a7c0cf407d8f7a03e202dcb9b0be6016c0ab87a5014618ec4518013007e018409180ef01fe01f4983817da27201ea0abc05b02ae01f409c4157821a1e94051863b114617cc009803f260e1efc09fc0ed01c204b489c809e821b028c066405b8146016c066c0a101bd016e3d280a30c76228c2f98013007e0334a28805a819b03442f988a3019a04343df8060821b03442f980eb02a9033607080eb003902ee381954f0b02050c8e28050815b56b40a1404d832a028c0268ac5027e02fc02483d1013202ec06e80cd015a01cc07681cb007203e409993a50666218442d88651ffa212479788670216055c2bb8771123621fc31a81430ef626c430781f325360f8406985d306f60354267810d052e0ae2056c0dd02fa05dc02683d100922b1405d80cd01ba04fc05f80c303361efc04c80a503d6050c38a860f015a479c6f39260833717dc09f83d1051a1b740d283bd03aa3aa40458115207103366748411019905f60248bff003d00b601682a328b21bc42a59260829b053404d413f8092027ca1380f38f7e01ea036c3d100d901962ba813f0241012603280f307a24f6c0be81890efe0d0c33c8411036a02fc0248631038d03ce0798401173603cc20a84130bee55a2079cddb00ca066c14c80f310d606920dbc099173503ce0cd828d036a02fc0248631014605d438186d5120e07240c4817d036e3ff4079893b0f7e) (ReplayFast.packedGroup 6 0x50f415d8d8b001a21141b6836f120636146b386d70daa09d487081010c5a19c4065969c803303a4004805100160f84a8488791092242441a81430ef6006411095ad0f4e221c6e793fb0a9a4cca00cc28f057a5474047830b0406038a00bc0ef0012005400b80510016027405181af0056050c202820b00320a3c08f80e9074a038c047802f045e1a64430885b07c20fb4424890910e600a415e82bb22261b5c1128223062e1354268818a805f028c0d781150006051c7d7402b8032002400a801700a2002c04e80a3035e0cd43828637122246cc08a81890056000c01181472a26029a015c3d702f2074a00cc009002a005c028800b013a028c0d7828f066a03a41d284d70032241c486885f10fa3f3c7e6911300860454110818903260f8407183d72522082c014802b028618dc0a989d500ca001c082402ba84656b2014c7030e0a03443da401980a2135c005828f074a20d476181430e061dec99986c1142e4dac3928e72802f002c05180510132040c00b828f003203d4014805d010a4c7c40c884912120aec3968ec28053002c1d2802e8033002c147810301320e9419a8fcf0d32218442d83e1121221cc41a83b10286064ca1f87031d8600bc07240178206026400580a300be2abc02a8fcf09ae218442d89091e5e1b4c39f85d2802b002c051800900a202fc00a80dd035e047c04e80170051005605f800900a2002c023801502860374015820b018a027200ac0a30156002402880bf00161dec0d381af01d202741478d9f02c2033c48680e3109a4e42007c0c1003d002600781a7001e011c05181b1003e002c1d291e1019e027405181af163603a400a80bf044e0064a4880030011006604080071781005605181af002a01040038e4c801f003c00c8b9a801f00640078035204609ba01ac00f00b2028c01a8143001e026400c800b066a00f402281270326562405f87bf0c5e026405e809a808b1be4157809119c603ea01ec2af000e06f407d809080334784007c00b074a028c0078019066a037404e803d017e4b3c11381431f9a1dec38a864110b61ed443983e100860a3437996210a921e9c752403d801e006406e86f5007a01149118041813a03a4071808f0006001201ec00f00320374005803d01de038a01ec0eb24465242016c10301320e94051877b0e2a183c4d886412c120f8434c828d012e1bca00cc0a301ba06ba007c0a302ee2e6c00583a5001e0064013c6f50c7602649748f031856183c4fc40198d96003e0058335074a02fc0078143259e03ca005c049001602640ca400b8092002c01680e1009a00f40418027003100b6024800b0032552c01e80830f7e01840268027995e5c1c00f4019a91a053a005c03d0092020c02d802d008e1dfc1a1841100f6006404f80ed021603e403c808f0aee48cc9f88703004e013c0c4818d03220f2414688ad030e002c02891112046010401e809f01f20c3418980ed011e028c0e581b3084a10ac03781c32072205c05f885f260e0d6c110806280df028c04481ca80c736946bf8da3044a088c0c7404f8856483a013c049005a104403d801900f218443bf81b3004e4ef46ea8953021254f40054027809200b4208807b003201e49198703007a020c08580a3039603b404f804700b60a340c380a5004e014200cc05b007a03cc024802d00fa1044919861100b602bc00c88db11ba23ac42488ab1212054404780bb018e013c39b850522a2135c22a80512046050c031957b017d018e424816d0d220a345c2404f811e01240d9806f0f4e10443bf806305760884113828d017e4ef4ad6804f206e538a057c05b0219006602d8151009200b4208807d246618441a1804700b6020c04787bf0136044c7918eaf1f5206240c68191099e134c02883c90b020a3406a8027014a0af4187884701fa217c1ad835502360cdc00c40a5811e0aec423885f01120d6a013c221044e009a03ec05b173501ee02d804b8c422e6a016c05b0146033402d80b500b62e6c01e80490106028c02d801f036605440a6857701121384047802d0072012c2f986a30c22357c0068f530256375403d814300fa183c069407d882601f42c083070372259c028407d8826039c150908300a101ee3bd860f2a9e034c20987b4809700b41cc805b014600e40a8803d0092020c04484e1011e05342bb8333036601ec05f800500a2135c0a981430c1e1b040ce8a371b5e1c9439987311b62364c7b48daa800b004c051863b0dea4c1c002402d80b6054401e80490106007c04484e1029a1dc42bb8333239e218442d886311563cbc3e488c31f523c8c3168051031200b40aa9533081e01f2016d55d12f23ba48a68107027615f4759802d0f4e012a044c1b30092045408e815525a618443a88759235e1c7c0638413015e0f2202dd54b009303c406e8138807b02240878ddb0092014402d80b7007a001c0518175079e2e6c0a8814d0132338c2bb84d70dfa02fc31880db0f7e029419987712189036e03980f90ee24c2205bc05b000e028c0ba83cf0092014408a80b71736054404c8ce309ae1bf405f8631029a15dc07b87bf01b601ca07bc0990aee0f3c67186fd017e18c408a80a302ea012405280db86661dc4989828d25a618443ac8efa816f012401ec03d1735016e0db8b9b0092014402d86fd017e054426b86310146182c07b812111b6))) (q (ReplayFast.packedGroup 5 0x15cc00580a303960cd400086210b56414400480e1025a3e948a99585044222ec461804710e601cca4086310c6e02fc0a191e12b5a027c3d391892a1100160068007003a000431080a3039600240058017025a454cac288c5008e21948f080ad002a001200bc0a30012072c8f08018801b00248f080010c42003406c80010f7a005c0d9800b066a001c076812d013e0074047801b00a2001405480be803703b400b809f011e001c00e81b3025a002c19a80a30012006c7e789d3008e08840398027012a008c0a140278ede18dc0af81930381008e30d930f2b59006e000862100160e9442f803102bd0066000862101fe01a200bc0010c42053c007c01f019e0022006c1a90001001e00080070352003400f800925225a4c492400d80021884005800d066a003c2bb801703d21ef40a78135002a55e40c9919d26be483c46d80510c4a232c0348047016201ca00bc00d001e0024000800b066a18840a7889f2339003e0058009074a051c00783d50122008c0a380370b4211b496380a6802b07a40a7808f0269003e01181470016003419a801f0012000431080a3026a035c6ad85a10126115423e80bf0036089ca5586ab00ea014412f8f64801b000431080d88013012c000c00900f2182c00480790216000406e800c8003002403c80ed0002002403c80dd0012042c03c80990016028c0e580ed00723f3c42d8f2f001e3ea4028400f802a00240858009001601e41d2800f0d96009a00ac0090216003c04f8079013215dc00580a303960cd407680bf018604cc05c808710c22194028890910fe050c01680de801f002403c80990016028c0e580ed23c200e4006805900a2003c7e7885b1e5e3ea2007c00900f2478400680ed0003000400f400d8012028c01c80f900f202642bb80ed0016072c19a83a5023203840c99009023604540928145022e4b4c2f98611209244447918f3511b6238421383e707ca217c40e887d037e3f34889808d041235a46f64009801a4784006800917361efc0078ffd0135003e028800f017e054404c86310aee45fc04c805109ae1c1439687250286183c0ce861129ae1b1473f400f82a2245c02880b30016026431b87050f7e01847a7860b02990036004800d173603cc00a8051003e003c00580a301321efc0a88335002e01849af8197029a001c09140178132002c1d28151051e182c75d814d0026059405f8055030d00560518176801b005c0d380a3002e002c1d28047002a002402881af01d2027458d820b051e006401491a701c6023c00682bd108e211442f88731206274c88986d700060624065400d811e014414783a504420d4c21a830b2a1a) (q (ReplayFast.packedGroup 4 0x3400591e1008e082c00a80032922053c009800700ca064c7ef85d507c20dbc1b888db0862281c795885f0f4e07c40f6862d015a00fc6db4007800a007c005804702be060403f8a06800b007400d8017074a00541a7800f0002004c006814f000608bc04e81bb10c2216c431801111da242443988c302be04140048455000a1e9c01180bf266a001c0cc81428047000419a957b02f6050c0d58050800b000401980710df6001200ec01500162f7402b810301320194a41401b80160f5400d8bdd00d6000200dc00b07aa0054000806700d606ec0a7401982d6005e3de800f8016552c00a80e100ee000400e800b0146072c00783d500ce064c80091891df9003e03b80a3039600540a280e1001a01e400e809f0032014400791530216057c0c990012c51003e00c8051003a003403c8077002a03840518145002e02fc04f81cb066a22ec4628873118e003c43295092aa6057c023810b20a201cc2b980b08033000400e800d00f201dc00a80e10146051400b923f017d005e0e5813313a6216c4318f2f1186454c6dd815f02150056077800a801f21cc2ba819301920092006d5610001002e00095611735002608e81ac800f06144b7863b0de20c0c0088673011614b48c9806d1f6d001602980be800300043de800f000a01440068007003a) (ReplayFast.packedGroup 2 0xedb0006008400040038006028c05040038006552c00540038006003400c4003802e00141a7800d002a000c0098001008e0cd41d2800f0016478404e800700764fc402883e12a1221dc43c885f121202b41ac883502dd001e00b8005069e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41673 : (runProg 6 (evenMask 217) (s41673,get4 s41673 0) p41673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h80 h84 h92 h100 h108 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3425,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z783 u12 12),(R (R Z4810 u12 12) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1583 127),(R Z5811 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u111 Z2428 111),(R Z7357 u92 92),(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3608,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5026 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u100 Z1754 100),(R Z6318 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,Z7725,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z415 65),Z3800,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5394 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z6770,Z1937,Z1937⟩,(R Z2821 u120 120)⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z4463,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨Z1379,(R Z5614 u120 120),Z1379,Z1379⟩,⟨(R u121 Z2121 121),Z6953,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z4854 u12 12),Z864,Z864⟩,⟨Z1612,(R Z5850 u120 120),Z1612,Z1612⟩,⟨Z2454,(R (R Z7446 u80 80) u92 92),Z2454,Z2454⟩⟩,⟨⟨Z291,Z3651,Z291,Z291⟩,⟨Z1064,Z5231,Z1064,Z1064⟩,⟨(R u100 Z1794 100),(R Z6454 u92 92),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2661,(R (R Z7765 u92 92) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R Z461 u12 12),Z3839,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1209 84),Z5432,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1968,Z6813,Z1968,Z1968⟩,(R u127 Z2869 127)⟩,⟨⟨Z632,(R Z4639 u120 120),Z632,Z632⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5640 u120 120),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R Z2183 u108 108),(R Z6999 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z4883 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z7506,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3712,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5300 u120 120),Z1103,Z1103⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z6566 u92 92),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R u84 Z2696 84)⟩,⟨⟨Z484,(R Z4025 u12 12),Z484,Z484⟩,⟨(R u121 Z1271 121),Z5479,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2010 71),Z6877,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4702,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z5738,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2245,(R Z7097 u92 92),Z2245,Z2245⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),Z4957,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1733 u36 36),(R Z6130 u92 92),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2593,(R Z7596 u92 92),Z2593,Z2593⟩⟩,⟨⟨(R u7 Z340 7),Z3741,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5343,Z1129,Z1129⟩,⟨Z1898,Z6710,Z1898,Z1898⟩,Z2755⟩,⟨⟨Z519,(R Z4303 u120 120),Z519,Z519⟩,⟨(R Z1337 u92 92),(R Z5556 u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u100 Z2057 100),Z6899,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z713 7),(R Z4768 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z5774,Z1553,Z1553⟩,⟨Z2330,(R Z7255 u92 92),Z2330,Z2330⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4819 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1588 127),Z5821,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u111 Z2432 111),Z7368,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5039 u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1758,(R Z6342 u80 80),Z1758,Z1758⟩,⟨Z2645,(R Z7743 u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5401,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6779 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2846 u63 63)⟩,⟨⟨Z599,Z4547,Z599,Z599⟩,⟨Z1386,(R Z5622 u120 120),Z1386,Z1386⟩,⟨(R u121 Z2128 121),(R Z6972 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3076 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R Z4861 u12 12),Z884,Z884⟩,⟨Z1623,(R Z5860 u120 120),Z1623,Z1623⟩,⟨(R u111 Z2482 111),(R (R Z7452 u80 80) u92 92),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R Z295 u69 69),Z3671,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),(R Z5244 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1805,(R Z6494 u92 92),Z1805,Z1805⟩,⟨Z2665,(R Z7819 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z469,Z3858,Z469,Z469⟩,⟨(R u84 Z1220 84),Z5437,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1973,(R Z6843 u92 92),Z1973,Z1973⟩,Z2885⟩,⟨⟨(R Z646 u69 69),Z4659,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1464,(R Z5647 u120 120),Z1464,Z1464⟩,⟨(R Z2188 u108 108),(R Z7018 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R Z4887 u12 12),Z909,Z909⟩,⟨(R u65 Z1698 65),(R Z6014 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R (R Z7527 u92 92) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3718,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5316,Z1112,Z1112⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z6614 u108 108),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u84 Z2707 84)⟩,⟨⟨Z488,(R Z4041 u12 12),Z488,Z488⟩,⟨(R u121 Z1279 121),(R Z5491 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6886 u80 80),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z2951 121)⟩,⟨⟨Z686,(R Z4721 u120 120),Z686,Z686⟩,⟨(R Z1499 u125 125),Z5745,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7133 u92 92) u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨Z961,(R Z4976 u120 120),Z961,Z961⟩,⟨(R Z1738 u36 36),Z6166,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2602,Z7641,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z344 7),Z3776,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z5348,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1909,Z6731,Z1909,Z1909⟩,Z2764⟩,⟨⟨Z526,(R Z4359 u120 120),Z526,Z526⟩,⟨Z1341,(R Z5569 u120 120),Z1341,Z1341⟩,⟨(R u100 Z2069 100),Z6919,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z742 71),(R Z4784 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,Z5781,Z1558,Z1558⟩,⟨(R Z2346 u125 125),(R Z7288 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3447,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4828 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1592 127),Z5833,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z7404 u80 80),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨Z268,Z3635,Z268,Z268⟩,⟨Z1044,Z5045,Z1044,Z1044⟩,⟨Z1782,Z6382,Z1782,Z1782⟩,⟨Z2651,(R (R Z7750 u92 92) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),Z3821,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,(R Z5409 u120 120),Z1191,Z1191⟩,⟨Z1954,(R Z6787 u80 80),Z1954,Z1954⟩,(R Z2850 u63 63)⟩,⟨⟨Z606,Z4583,Z606,Z606⟩,⟨(R Z1390 u92 92),Z5628,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2145,Z6980,Z2145,Z2145⟩,(R u64 Z3090 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z4866 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z5869 u120 120),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u57 Z2512 57),(R Z7469 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3689,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5274 u120 120),Z1077,Z1077⟩,⟨(R u100 Z1848 100),Z6526,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2671⟩,⟨⟨Z476,Z3864,Z476,Z476⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨Z1977,Z6863,Z1977,Z1977⟩,(R u64 Z2895 64)⟩,⟨⟨(R Z651 u69 69),Z4666,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5715,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2212 u47 47),Z7026,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R (R Z4895 u12 12) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),Z6054,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,(R Z7578 u92 92),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),Z3727,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,Z5321,Z1119,Z1119⟩,⟨Z1874,Z6646,Z1874,Z1874⟩,Z2735⟩,⟨⟨Z492,Z4115,Z492,Z492⟩,⟨Z1291,Z5501,Z1291,Z1291⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6890,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z700 u80 80),(R Z4736 u12 12),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1536 126),Z5755,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2313,(R Z7168 u108 108),Z2313,Z2313⟩,Z3351⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3586,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1000 84),Z4989,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1743,Z6226,Z1743,Z1743⟩,⟨Z2610,(R Z7674 u108 108),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z366 71),Z3783,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5371,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1920 u69 69),Z6748,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2770 u125 125)⟩,⟨⟨Z540,(R Z4411 u120 120),Z540,Z540⟩,⟨Z1348,(R Z5584 u120 120),Z1348,Z1348⟩,⟨Z2083,Z6924,Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4793 u12 12),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1575 u63 63),(R Z5793 u120 120),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u126 Z2384 126),(R Z7310 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z4833 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1598 127),(R Z5844 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z7416 u80 80),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z287,Z3644,Z287,Z287⟩,⟨Z1051,(R Z5205 u120 120),Z1051,Z1051⟩,⟨(R Z1790 u36 36),(R Z6410 u92 92),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2657,(R Z7757 u92 92),Z2657,Z2657⟩⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,⟨(R Z1203 u20 20),(R Z5415 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1960,Z6801,Z1960,Z1960⟩,Z2864⟩,⟨⟨Z625,Z4623,Z625,Z625⟩,⟨Z1395,Z5634,Z1395,Z1395⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6993 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z4872 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z7481 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3696,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5289 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u100 Z1856 100),(R Z6546 u92 92),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨(R u57 Z1248 57),(R Z5470 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1990 7),Z6869,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z657,(R Z4683 u120 120),Z657,Z657⟩,⟨Z1484,Z5730,Z1484,Z1484⟩,⟨(R u111 Z2233 111),(R Z7038 u80 80),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3551,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R Z4901 u12 12) u120 120),Z943,Z943⟩,⟨Z1720,(R Z6086 u108 108),Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7591 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3735,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,(R Z5337 u120 120),Z1125,Z1125⟩,⟨Z1885,Z6682,Z1885,Z1885⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R Z514 u12 12),Z4235,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5518 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2052 u36 36),Z6894,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z704 u80 80),(R Z4745 u12 12),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1544 126),Z5766,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7217 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3357⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3594,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1008 84),Z5014,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1750 100),(R Z6294 u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2617,(R Z7692 u92 92),Z2617,Z2617⟩⟩,⟨⟨Z387,Z3794,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5380,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,Z6765,Z1924,Z1924⟩,(R u126 Z2807 126)⟩,⟨⟨Z545,Z4451,Z545,Z545⟩,⟨Z1359,Z5608,Z1359,Z1359⟩,⟨(R u121 Z2112 121),(R Z6938 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z779 u12 12),(R Z4800 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1579 u63 63),Z5800,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2391 126),Z7337,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u12 12),(R Z4811 u12 12),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1584,Z5812,Z1584,Z1584⟩,⟨(R u111 Z2429 111),(R (R Z7358 u92 92) u108 108),(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3609,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5027,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1755,(R Z6322 u80 80),Z1755,Z1755⟩,⟨Z2632,(R Z7735 u92 92),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5395,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6772,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2825⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4531,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1381,Z5615,Z1381,Z1381⟩,⟨(R u121 Z2123 121),Z6957,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,(R (R Z4856 u12 12) u120 120),Z869,Z869⟩,⟨Z1614,(R Z5854 u120 120),Z1614,Z1614⟩,⟨Z2472,(R (R Z7447 u80 80) u92 92),Z2472,Z2472⟩⟩,⟨⟨Z292,Z3661,Z292,Z292⟩,⟨Z1067,(R Z5232 u120 120),Z1067,Z1067⟩,⟨(R u100 Z1796 100),Z6474,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2662,(R Z7768 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R Z462 u12 12),Z3840,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1210,Z5433,Z1210,Z1210⟩,⟨Z1969,(R Z6819 u92 92),Z1969,Z1969⟩,(R Z2874 u120 120)⟩,⟨⟨Z635,Z4643,Z635,Z635⟩,⟨(R (R Z1419 u12 12) u20 20),Z5641,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R Z2185 u108 108),Z7002,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z4884 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1692 65),Z5998,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7510,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3713,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5304 u120 120),Z1105,Z1105⟩,⟨(R (R u100 Z1866 100) u108 108),Z6570,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u84 Z2701 84)⟩,⟨⟨Z485,(R Z4026 u12 12),Z485,Z485⟩,⟨(R u121 Z1274 121),(R Z5485 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6879 u108 108),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4703,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),(R Z5740 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2248,Z7112,Z2248,Z2248⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z4959,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1734 u36 36),Z6142,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2596,Z7599,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z341 7),Z3756,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5345,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,Z6713,Z1900,Z1900⟩,Z2757⟩,⟨⟨Z522,Z4307,Z522,Z522⟩,⟨(R Z1338 u92 92),(R Z5563 u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2058,Z6900,Z2058,Z2058⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z716 7),(R Z4774 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z5776 u120 120),Z1554,Z1554⟩,⟨(R u111 Z2332 111),(R Z7256 u92 92),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z4820 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1589 127),(R Z5825 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z7379 u108 108),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨(R (R u84 Z1022 84) u92 92),Z5040,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1763,(R Z6362 u92 92),Z1763,Z1763⟩,⟨Z2646,(R (R Z7744 u92 92) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z427 65),Z3808,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z5403,Z1182,Z1182⟩,⟨Z1951,(R Z6780 u80 80),Z1951,Z1951⟩,(R Z2847 u63 63)⟩,⟨⟨Z602,Z4563,Z602,Z602⟩,⟨Z1387,Z5623,Z1387,Z1387⟩,⟨Z2131,Z6973,Z2131,Z2131⟩,(R u64 Z3078 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z4862 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u64 Z1626 64),(R Z5863 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z7454 u80 80),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z296 u69 69),Z3675,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),Z5245,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1817,Z6502,Z1817,Z1817⟩,⟨Z2666,(R Z7833 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z470,Z3859,Z470,Z470⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨Z1974,(R (R Z6844 u92 92) u108 108),Z1974,Z1974⟩,(R u64 Z2886 64)⟩,⟨⟨(R Z647 u69 69),(R Z4662 u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5648,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2189,Z7022,Z2189,Z2189⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R Z4889 u12 12),Z910,Z910⟩,⟨(R u65 Z1700 65),Z6022,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,(R Z7529 u92 92),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z329 71),Z3719,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z5317,Z1114,Z1114⟩,⟨(R (R u100 Z1870 100) u108 108),Z6622,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨Z489,(R Z4042 u12 12),Z489,Z489⟩,⟨(R u121 Z1280 121),Z5492,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z6887,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z695,(R Z4722 u120 120),Z695,Z695⟩,⟨(R u126 Z1530 126),(R Z5747 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7135 u92 92),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3578,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z969,Z4982,Z969,Z969⟩,⟨(R u100 Z1739 100),Z6178,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2605,(R Z7647 u92 92),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z361 71),Z3778,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5349 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,Z6732,Z1911,Z1911⟩,(R Z2766 u125 125)⟩,⟨⟨Z529,Z4363,Z529,Z529⟩,⟨Z1343,Z5570,Z1343,Z1343⟩,⟨Z2071,Z6920,Z2071,Z2071⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z745 71),(R Z4786 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,(R Z5783 u120 120),Z1559,Z1559⟩,⟨(R u126 Z2377 126),(R (R Z7297 u80 80) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4829 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1594 127),(R Z5835 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2438 111),(R Z7406 u80 80),(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z269,Z3637,Z269,Z269⟩,⟨Z1046,(R Z5048 u120 120),Z1046,Z1046⟩,⟨(R Z1787 u36 36),(R Z6386 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R Z7753 u92 92),Z2652,Z2652⟩⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,⟨Z1196,Z5410,Z1196,Z1196⟩,⟨Z1955,(R Z6788 u80 80),Z1955,Z1955⟩,(R Z2851 u63 63)⟩,⟨⟨Z609,Z4603,Z609,Z609⟩,⟨(R Z1391 u92 92),(R Z5629 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2151,Z6986,Z2151,Z2151⟩,Z3091⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R Z4869 u12 12),Z895,Z895⟩,⟨(R (R Z1656 u80 80) u128 128),Z5958,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2515 57),(R Z7473 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3690,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,Z5275,Z1079,Z1079⟩,⟨(R u100 Z1850 100),(R Z6534 u92 92),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2677⟩,⟨⟨Z477,Z3866,Z477,Z477⟩,⟨(R u57 Z1239 57),(R Z5461 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u64 Z2896 64)⟩,⟨⟨Z652,Z4667,Z652,Z652⟩,⟨(R Z1473 u61 61),(R Z5722 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u111 Z2226 111),Z7029,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z4896 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1706,(R Z6062 u92 92),Z1706,Z1706⟩,⟨Z2576,(R Z7588 u92 92),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3729,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1121,Z5322,Z1121,Z1121⟩,⟨Z1876,Z6654,Z1876,Z1876⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z493,Z4223,Z493,Z493⟩,⟨Z1302,(R Z5503 u120 120),Z1302,Z1302⟩,⟨Z2030,(R Z6891 u92 92),Z2030,Z2030⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z701 u80 80),(R Z4738 u12 12),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1539 126),(R Z5758 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7178 u92 92),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3352⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3589,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z5009 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1744,Z6250,Z1744,Z1744⟩,⟨Z2611,Z7676,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z367 71),Z3787,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5373,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1921 u69 69),Z6758,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2771 u125 125)⟩,⟨⟨Z541,Z4415,Z541,Z541⟩,⟨Z1349,Z5601,Z1349,Z1349⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4794 u12 12),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1576 u63 63),Z5794,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2386 126),Z7314,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4835 u12 12) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1600,Z5845,Z1600,Z1600⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z7417 u80 80),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z288,Z3645,Z288,Z288⟩,⟨Z1053,Z5206,Z1053,Z1053⟩,⟨Z1791,Z6430,Z1791,Z1791⟩,⟨Z2658,(R (R Z7759 u92 92) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z457,Z3833,Z457,Z457⟩,⟨(R Z1205 u20 20),Z5424,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1963,Z6807,Z1963,Z1963⟩,(R u127 Z2865 127)⟩,⟨⟨Z628,Z4627,Z628,Z628⟩,⟨Z1398,(R Z5635 u120 120),Z1398,Z1398⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6995 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R (R Z4873 u12 12) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1663 1),Z5982,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z7482 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3707,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5290,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z1857 100),(R Z6550 u92 92),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨Z481,(R Z3990 u12 12),Z481,Z481⟩,⟨(R u121 Z1265 121),Z5471,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),(R Z6870 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z663,Z4687,Z663,Z663⟩,⟨Z1485,Z5732,Z1485,Z1485⟩,⟨(R u111 Z2234 111),(R Z7058 u92 92),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),(R Z4949 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1729,Z6094,Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7592 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3737,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,Z5338,Z1126,Z1126⟩,⟨Z1893,Z6686,Z1893,Z1893⟩,Z2748⟩,⟨⟨(R Z515 u12 12),(R Z4243 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5519,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2053 u36 36),Z6895,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z705,(R Z4746 u12 12),Z705,Z705⟩,⟨(R u126 Z1545 126),Z5768,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2321 u47 47) u61 61),Z7221,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3359⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3595,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1009 84),(R Z5018 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z1751 100),(R Z6302 u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,(R (R Z7693 u92 92) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),Z3795,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,Z6767,Z1925,Z1925⟩,(R u126 Z2815 126)⟩,⟨⟨Z574,(R Z4459 u120 120),Z574,Z574⟩,⟨Z1363,Z5609,Z1363,Z1363⟩,⟨(R u121 Z2115 121),(R Z6939 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z780 u12 12),(R Z4803 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1580,(R Z5804 u120 120),Z1580,Z1580⟩,⟨(R u126 Z2393 126),(R Z7339 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z4813 u12 12),Z811,Z811⟩,⟨Z1585,(R Z5814 u120 120),Z1585,Z1585⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z7360 u92 92),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3610,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5033 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1756,(R Z6330 u80 80),Z1756,Z1756⟩,⟨Z2635,(R Z7736 u92 92),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3803,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5397,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6775 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2826⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z4535,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1384,Z5617,Z1384,Z1384⟩,⟨(R u121 Z2125 121),Z6959,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,(R Z4857 u12 12),Z881,Z881⟩,⟨(R u64 Z1615 64),(R Z5857 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 Z2473 64),(R (R (R Z7449 u80 80) u92 92) u108 108),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z293,Z3663,Z293,Z293⟩,⟨(R Z1070 u69 69),Z5240,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z1797 100),(R Z6478 u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2663,(R Z7792 u108 108),Z2663,Z2663⟩⟩,⟨⟨(R Z464 u12 12),Z3841,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1213 84),Z5434,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1971,(R Z6841 u92 92),Z1971,Z1971⟩,(R u64 Z2883 64)⟩,⟨⟨Z638,Z4651,Z638,Z638⟩,⟨Z1447,(R Z5644 u120 120),Z1447,Z1447⟩,⟨(R Z2186 u108 108),Z7003,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z4885 u12 12),Z907,Z907⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z7520,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3715,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,Z5308,Z1107,Z1107⟩,⟨(R u100 Z1867 100),(R Z6586 u108 108),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u100 (R u84 Z2702 84) 100)⟩,⟨⟨Z486,(R (R Z4037 u12 12) u120 120),Z486,Z486⟩,⟨(R u121 Z1276 121),Z5486,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2013 71),Z6884,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z683,(R Z4711 u120 120),Z683,Z683⟩,⟨(R Z1497 u125 125),Z5741,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2254,Z7116,Z2254,Z2254⟩,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z4963 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1735 u36 36),Z6150,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2598,(R Z7619 u108 108),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z342 7),Z3763,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5346,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1903,Z6723,Z1903,Z1903⟩,Z2758⟩,⟨⟨Z523,Z4350,Z523,Z523⟩,⟨Z1339,Z5564,Z1339,Z1339⟩,⟨(R u100 Z2061 100),Z6901,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3018⟩,⟨⟨(R u7 Z719 7),(R (R Z4781 u12 12) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,Z5777,Z1555,Z1555⟩,⟨(R u111 Z2334 111),Z7259,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4823 u12 12) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,Z5826,Z1590,Z1590⟩,⟨(R u111 Z2434 111),(R Z7384 u108 108),(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z262,Z3632,Z262,Z262⟩,⟨Z1023,Z5042,Z1023,Z1023⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨Z2647,(R Z7747 u92 92),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z428 65),Z3809,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R Z5405 u120 120),Z1184,Z1184⟩,⟨Z1952,(R (R Z6783 u80 80) u92 92),Z1952,Z1952⟩,Z2848⟩,⟨⟨Z603,Z4571,Z603,Z603⟩,⟨(R Z1388 u92 92),Z5625,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2136,Z6976,Z2136,Z2136⟩,(R u64 Z3088 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z891 84),(R Z4863 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1634,Z5864,Z1634,Z1634⟩,⟨Z2507,(R (R Z7464 u80 80) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R Z297 u69 69),Z3677,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1075 u69 69),(R Z5265 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z1845 100),Z6514,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2667,(R Z7838 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨(R u84 Z1225 84),Z5439,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1975,(R Z6846 u92 92),Z1975,Z1975⟩,(R u64 Z2887 64)⟩,⟨⟨(R Z649 u69 69),(R Z4663 u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5650 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2198,(R Z7023 u108 108),Z2198,Z2198⟩,(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R (R Z4891 u12 12) u120 120),Z915,Z915⟩,⟨(R u65 Z1701 65),Z6026,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z7562 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z330 71),Z3722,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1115,Z5318,Z1115,Z1115⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,(R u100 (R u84 Z2712 84) 100)⟩,⟨⟨Z490,(R Z4043 u12 12),Z490,Z490⟩,⟨Z1282,(R Z5496 u120 120),Z1282,Z1282⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6888,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u121 Z2953 121)⟩,⟨⟨Z696,(R Z4723 u120 120),Z696,Z696⟩,⟨(R u126 Z1533 126),Z5748,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2268 u12 12) u36 36),Z7158,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3583,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z997 84),Z4985,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1740 100),Z6190,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2607,(R (R Z7648 u92 92) u108 108),Z2607,Z2607⟩⟩,⟨⟨(R u71 Z363 71),Z3780,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5350,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z6741,Z1914,Z1914⟩,(R Z2767 u125 125)⟩,⟨⟨Z535,Z4399,Z535,Z535⟩,⟨Z1346,(R Z5574 u120 120),Z1346,Z1346⟩,⟨(R u100 Z2074 100),(R Z6922 u92 92),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4790 u12 12),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1564,Z5784,Z1564,Z1564⟩,⟨(R u126 Z2380 126),(R Z7301 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4831 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1595 127),(R Z5840 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R (R Z7407 u80 80) u108 108),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨Z270,Z3641,Z270,Z270⟩,⟨Z1047,(R Z5051 u120 120),Z1047,Z1047⟩,⟨(R Z1788 u36 36),Z6394,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,(R Z7754 u92 92),Z2655,Z2655⟩⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,⟨Z1197,(R Z5412 u120 120),Z1197,Z1197⟩,⟨Z1957,(R Z6791 u80 80),Z1957,Z1957⟩,(R u127 Z2862 127)⟩,⟨⟨Z620,(R Z4610 u120 120),Z620,Z620⟩,⟨(R Z1392 u92 92),Z5630,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6987,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3095 u58 58)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R Z4870 u12 12),Z897,Z897⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5970 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u57 Z2516 57),(R Z7474 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3691,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R Z5282 u120 120),Z1082,Z1082⟩,⟨(R u100 Z1851 100),(R Z6538 u92 92),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨(R u57 Z1242 57),Z5462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1984 7),(R Z6865 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2897⟩,⟨⟨Z653,Z4675,Z653,Z653⟩,⟨Z1475,Z5723,Z1475,Z1475⟩,⟨(R u111 Z2228 111),(R Z7032 u108 108),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3548,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R (R Z4898 u12 12) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7589 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3732,Z334,Z334⟩,⟨Z1123,(R Z5324 u120 120),Z1123,Z1123⟩,⟨Z1877,(R Z6658 u108 108),Z1877,Z1877⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z509,Z4227,Z509,Z509⟩,⟨(R (R Z1310 u30 30) u58 58),Z5504,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2038,Z6892,Z2038,Z2038⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z702 u80 80),(R Z4742 u12 12),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1541 126),Z5759,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7184 u108 108),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3353⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3591,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1003 84),Z5010,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1746,(R Z6254 u92 92),Z1746,Z1746⟩,⟨Z2612,Z7680,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z370 71),Z3789,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5375,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1922 u69 69),(R Z6760 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 Z2803 126)⟩,⟨⟨Z543,Z4441,Z543,Z543⟩,⟨Z1352,(R Z5605 u120 120),Z1352,Z1352⟩,⟨(R u57 Z2089 57),(R Z6933 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨Z761,(R (R Z4796 u12 12) u120 120),Z761,Z761⟩,⟨(R Z1577 u63 63),Z5796,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2388 126),(R Z7316 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4836 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1606,(R Z5847 u120 120),Z1606,Z1606⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z7418 u80 80),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨Z289,Z3647,Z289,Z289⟩,⟨Z1056,(R Z5219 u120 120),Z1056,Z1056⟩,⟨(R u100 Z1792 100),(R Z6434 u108 108),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2659,(R Z7762 u92 92),Z2659,Z2659⟩⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,⟨(R Z1207 u20 20),(R Z5428 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1965,(R Z6808 u92 92),Z1965,Z1965⟩,(R u127 Z2866 127)⟩,⟨⟨Z629,Z4631,Z629,Z629⟩,⟨Z1401,Z5636,Z1401,Z1401⟩,⟨Z2171,(R Z6996 u92 92),Z2171,Z2171⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R Z4874 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1666 1),Z5986,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R (R Z7484 u80 80) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3708,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5295 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 Z1860 100),(R (R Z6554 u92 92) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2694⟩,⟨⟨Z482,(R Z3997 u12 12),Z482,Z482⟩,⟨(R u121 Z1268 121),Z5476,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1996 7),Z6872,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4695,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1487,(R Z5735 u120 120),Z1487,Z1487⟩,⟨(R Z2239 u108 108),(R (R Z7072 u80 80) u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z4950,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1731,Z6122,Z1731,Z1731⟩,⟨Z2589,(R (R Z7593 u92 92) u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z338 7),Z3738,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1127,Z5341,Z1127,Z1127⟩,⟨Z1894,(R Z6694 u108 108),Z1894,Z1894⟩,Z2749⟩,⟨⟨(R Z517 u12 12),Z4247,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1322,(R Z5539 u120 120),Z1322,Z1322⟩,⟨(R Z2055 u36 36),Z6896,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z707 7),(R (R Z4748 u12 12) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R Z5771 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u111 Z2323 111),(R Z7251 u92 92),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3372⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3596,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1012 84),Z5019,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z1752 100),(R Z6306 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2620,(R Z7696 u92 92),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z3797,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5387 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,Z6768,Z1928,Z1928⟩,(R u126 Z2816 126)⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4461,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1364,Z5611,Z1364,Z1364⟩,⟨(R u121 Z2117 121),(R Z6944 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z781 u12 12),(R Z4806 u12 12),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1581,Z5805,Z1581,Z1581⟩,⟨(R u126 Z2394 126),(R Z7349 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4817 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1586 127),(R Z5820 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u111 Z2431 111),(R Z7366 u108 108),(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3611,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5034,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1757,(R (R Z6334 u80 80) u108 108),Z1757,Z1757⟩,⟨Z2642,(R Z7742 u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z422 65),Z3805,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5400 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6777,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2828⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),(R Z4543 u120 120),(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨Z1385,Z5619,Z1385,Z1385⟩,⟨(R u121 Z2126 121),(R Z6961 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3473,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z4859 u12 12),Z882,Z882⟩,⟨(R u64 Z1616 64),Z5858,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u64 Z2474 64),(R (R Z7451 u80 80) u92 92),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z294 u69 69),Z3670,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),Z5243,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z1799 100),Z6486,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2664,(R Z7813 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z467,Z3854,Z467,Z467⟩,⟨(R u84 Z1219 84),Z5436,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1972,(R Z6842 u92 92),Z1972,Z1972⟩,Z2884⟩,⟨⟨Z644,Z4655,Z644,Z644⟩,⟨Z1461,Z5645,Z1461,Z1461⟩,⟨Z2187,Z7014,Z2187,Z2187⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R (R Z4886 u12 12) u120 120),Z908,Z908⟩,⟨(R u65 Z1695 65),Z6010,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z7526 u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3716,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5310 u120 120),Z1108,Z1108⟩,⟨(R (R u100 Z1868 100) u108 108),Z6594,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u100 Z2706 100)⟩,⟨⟨Z487,(R (R Z4038 u12 12) u120 120),Z487,Z487⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),Z6885,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2949 121)⟩,⟨⟨Z684,Z4715,Z684,Z684⟩,⟨(R Z1498 u125 125),(R Z5744 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2264 u12 12) u36 36),Z7122,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨(R Z1736 u36 36),Z6162,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2599,(R Z7628 u108 108),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z343 7),Z3775,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5347,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1905,Z6729,Z1905,Z1905⟩,Z2761⟩,⟨⟨Z525,Z4351,Z525,Z525⟩,⟨(R Z1340 u92 92),Z5567,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u100 Z2067 100),Z6905,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z722 7),(R Z4782 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,(R Z5780 u120 120),Z1556,Z1556⟩,⟨(R u111 Z2336 111),(R Z7279 u108 108),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4824 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,(R Z5829 u120 120),Z1591,Z1591⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z7393 u108 108),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨Z267,Z3633,Z267,Z267⟩,⟨Z1032,(R Z5044 u120 120),Z1032,Z1032⟩,⟨Z1779,Z6370,Z1779,Z1779⟩,⟨Z2649,(R Z7749 u92 92),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3818,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,Z5406,Z1186,Z1186⟩,⟨Z1953,(R Z6786 u80 80),Z1953,Z1953⟩,(R Z2849 u63 63)⟩,⟨⟨Z605,(R Z4579 u120 120),Z605,Z605⟩,⟨(R Z1389 u92 92),Z5626,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2138,(R Z6978 u108 108),Z2138,Z2138⟩,(R u64 Z3089 64)⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨(R u84 Z892 84),(R (R Z4865 u12 12) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5866 u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u57 Z2509 57),(R Z7468 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z298 u69 69),Z3679,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨(R u100 Z1847 100),(R Z6518 u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2668⟩,⟨⟨Z473,Z3862,Z473,Z473⟩,⟨(R Z1232 u120 120),(R Z5440 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1976,(R Z6847 u92 92),Z1976,Z1976⟩,Z2888⟩,⟨⟨(R Z650 u69 69),Z4665,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5714 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2210 u47 47),Z7025,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z4892 u12 12),Z917,Z917⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,(R Z7568 u92 92),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z331 71),Z3725,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z5320,Z1118,Z1118⟩,⟨Z1873,(R Z6638 u108 108),Z1873,Z1873⟩,Z2719⟩,⟨⟨Z491,(R Z4111 u120 120),Z491,Z491⟩,⟨Z1288,(R Z5500 u120 120),Z1288,Z1288⟩,⟨(R u71 Z2022 71),Z6889,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z699 u80 80),(R Z4734 u12 12),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1535 126),(R Z5750 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,(R Z7163 u108 108),Z2295,Z2295⟩,Z3333⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3585,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z4988 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1741 100),(R Z6194 u92 92),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2608,(R Z7650 u92 92),Z2608,Z2608⟩⟩,⟨⟨(R u71 Z364 71),Z3782,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5370 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1919 u69 69),(R Z6744 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2769 u125 125)⟩,⟨⟨Z538,Z4403,Z538,Z538⟩,⟨Z1347,(R Z5578 u120 120),Z1347,Z1347⟩,⟨(R Z2080 u120 120),Z6923,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z748 71),(R Z4792 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5786 u120 120),Z1574,Z1574⟩,⟨(R u126 Z2382 126),Z7308,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3454,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4832 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1597 127),Z5841,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R (R Z7413 u80 80) u92 92),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨Z286,Z3642,Z286,Z286⟩,⟨Z1049,(R Z5054 u120 120),Z1049,Z1049⟩,⟨(R Z1789 u36 36),Z6406,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,(R (R Z7755 u92 92) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z446,Z3825,Z446,Z446⟩,⟨Z1198,Z5413,Z1198,Z1198⟩,⟨Z1959,(R Z6792 u80 80),Z1959,Z1959⟩,Z2863⟩,⟨⟨Z621,Z4615,Z621,Z621⟩,⟨Z1393,Z5632,Z1393,Z1393⟩,⟨(R (R Z2159 u46 46) u58 58),Z6990,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z4871 u12 12),Z899,Z899⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5974,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u57 Z2518 57),(R Z7478 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3694,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z5283,Z1088,Z1088⟩,⟨(R u100 Z1854 100),(R Z6542 u92 92),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,⟨(R u57 Z1244 57),Z5467,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1987 7),Z6867,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u64 Z2898 64)⟩,⟨⟨Z654,Z4679,Z654,Z654⟩,⟨Z1481,(R Z5729 u120 120),Z1481,Z1481⟩,⟨(R u111 Z2232 111),Z7037,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨⟨Z87,Z3550,Z87,Z87⟩,⟨(R Z942 u20 20),(R Z4899 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1718,Z6082,Z1718,Z1718⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7590 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z3733,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,Z5325,Z1124,Z1124⟩,⟨Z1879,Z6666,Z1879,Z1879⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z512,Z4231,Z512,Z512⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5506 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2044,Z6893,Z2044,Z2044⟩,(R u121 Z2962 121)⟩,⟨⟨Z703,(R Z4744 u12 12),Z703,Z703⟩,⟨(R u126 Z1542 126),(R Z5765 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7186,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3355⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3593,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1006 84),Z5012,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1749 100),Z6286,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2613,(R Z7683 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R Z386 u80 80),Z3793,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1158 71),(R Z5379 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1923 u69 69),Z6762,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2806 126)⟩,⟨⟨Z544,Z4447,Z544,Z544⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨(R u57 Z2095 57),(R (R Z6936 u80 80) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3047 121)⟩,⟨⟨Z774,(R Z4797 u12 12),Z774,Z774⟩,⟨(R Z1578 u63 63),(R Z5799 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2390 126),(R Z7322 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z4852 u12 12),Z859,Z859⟩,⟨Z1611,Z5848,Z1611,Z1611⟩,⟨(R u111 Z2449 111),(R (R Z7424 u80 80) u92 92),(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨Z290,Z3649,Z290,Z290⟩,⟨Z1058,Z5220,Z1058,Z1058⟩,⟨(R u100 Z1793 100),Z6442,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2660,(R (R Z7764 u92 92) u108 108),Z2660,Z2660⟩⟩,⟨⟨Z460,Z3837,Z460,Z460⟩,⟨(R Z1208 u20 20),Z5429,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1966,Z6812,Z1966,Z1966⟩,(R u127 Z2868 127)⟩,⟨⟨Z631,Z4635,Z631,Z631⟩,⟨Z1407,Z5638,Z1407,Z1407⟩,⟨Z2180,(R (R Z6997 u92 92) u108 108),Z2180,Z2180⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z4881 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1672 1),(R Z5990 u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z7491 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3710,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5296,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u100 Z1863 100),(R Z6562 u92 92),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u100 Z2695 100)⟩,⟨⟨Z483,(R Z3999 u12 12),Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5478 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2007 71),Z6873,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4699 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1490,Z5736,Z1490,Z1490⟩,⟨Z2243,Z7089,Z2243,Z2243⟩,(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z4956,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1732,Z6126,Z1732,Z1732⟩,⟨Z2590,(R Z7595 u92 92),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z339 7),Z3739,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,Z5342,Z1128,Z1128⟩,⟨Z1897,(R Z6698 u108 108),Z1897,Z1897⟩,Z2752⟩,⟨⟨(R Z518 u12 12),Z4295,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1336 u92 92),(R Z5548 u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2056 u36 36),(R Z6897 u108 108),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z710 7),(R Z4749 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1547,Z5772,Z1547,Z1547⟩,⟨(R u111 Z2325 111),(R (R Z7253 u92 92) u108 108),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3373⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3606,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1015 84),Z5022,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1753 100),(R (R Z6310 u80 80) u92 92),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2622,Z7721,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z398 1),Z3799,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5388,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,(R Z6769 u92 92),Z1931,Z1931⟩,(R u126 Z2818 126)⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4462,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1378,Z5613,Z1378,Z1378⟩,⟨(R u121 Z2119 121),Z6950,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z782,(R Z4807 u12 12),Z782,Z782⟩,⟨Z1582,(R Z5808 u120 120),Z1582,Z1582⟩,⟨Z2396,(R Z7353 u92 92),Z2396,Z2396⟩,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41673 ok41673)
