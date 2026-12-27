import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s36048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328481304) (lf 7674728341350577111096) (lf 90117)) (node (lf 127005875298467) (lf 7527136358968959959068) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457260597382) (lf 8855392028460266979400) (lf 126457260597382) (lf 126457260597382)) (node (lf 15906480301) (lf 855768595756695572) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 900814492802809900) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 12482953274) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 1080992560946430038) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 693636812966674454) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 10469212184) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 8855301941074556616748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 6272640657369000624136) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293467) (lf 7453277323980437848090) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635348) (lf 1117002666804314136) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624206496) (lf 8855355991966666555450) (lf 106115624206496) (lf 106115624206496)) (node (lf 1062975421309026468) (lf 7010483400919983849484) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211601) (lf 7453340379872779288612) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204359) (lf 128652189450264) (lf 7969903271426765963326) (lf 1204359)) (node (lf 129205167038635) (lf 9150485866255372320796) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745221) (lf 8634112164368642523208) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411994799) (lf 87967909806100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552868493) (lf 900822189384204346) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 116561655005256) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535523156041) (lf 630578715964833800) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023615) (lf 7453250300183650320406) (lf 2023615) (lf 2023615))) (node (node (lf 47832447049751) (lf 13690830872) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 1116987273641672748) (lf 1531963) (lf 1531963)) (node (lf 190221619183690) (lf 882780300735184904) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309863) (lf 7453223284083444187168) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 128649974693912) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 900825484630753344) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 7010555458514021908492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 7969885243834116915238) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 1053928084040663068) (lf 8781560015069509140550) (lf 2483134469)) (node (lf 130304007577771) (lf 8486529180390187106332) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013001) (lf 1117004865827717196) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507191877809) (lf 909828284765110292) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 109960491614280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 14227816532) (lf 12550824099) (lf 12550824099)) (node (lf 14027399313) (lf 909801896485748744) (lf 14027399313) (lf 14027399313)) (node (lf 3383707) (lf 855766399552307222) (lf 3383707) (lf 3383707))) (node (node (lf 31337759301641) (lf 900819985864507416) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 14832836769) (lf 765688905285664780) (lf 14832836769) (lf 14832836769)) (node (lf 3309873) (lf 828750299346173984) (lf 3309873) (lf 3309873))) (node (node (lf 105563922071696) (lf 94568469331996) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907840344261) (lf 105559156768832) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 7453367388276404027404) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441003) (lf 7969849217236121141290) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 1138774) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 1117009263874228308) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 972888576092618772) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1026937272333533268) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855638) (lf 16643981402) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522515988) (lf 8781325793804024987656) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260687) (lf 6789122479731647971354) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 918839882200645656) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327662) (lf 9150666024534118629430) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772442819) (lf 7674521151578461880332) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 909815092638990368) (lf 3309887) (lf 3309887))) (node (node (lf 10773348923200854310916) (lf 7379472334386467536924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435608825923) (lf 8855491103254022799424) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407411765419) (lf 693636807732150292) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375481) (lf 7969849220534656024624) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 109960223064088) (lf 891813888269008952) (lf 155659)) (node (lf 1035927981061849222) (lf 8486367050803601473564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 1035937872303800392) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856897103) (lf 936833390257324052) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 614411) (lf 1053936880133685292) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 1117019159478976602) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500640313) (lf 7010483406417541988374) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 900805692213133336) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 900814489246040108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 7231952413996934955016) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211553) (lf 7969849208440028119066) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 1080976068271767576) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 9150539925943575281722) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 7674566187574735667212) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 7674755351953225105444) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 10470121500) (lf 7674737355146901635140) (lf 1335435)) (node (lf 8633913991695816810634) (lf 8855355975473992138780) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852041) (lf 9150639012831959007304) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 891806189405683732) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855301943827497320592) (lf 126457259802696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396576851988690042896) (lf 7231754255613330292744) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991297) (lf 7453277321781414592534) (lf 991297) (lf 991297))) (node (node (lf 84023517546408279848181766) (lf 15435874328) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629418) (lf 9150666019036560490540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810637) (lf 891787499989942280) (lf 1810637) (lf 1810637)) (node (lf 3244331) (lf 7305676353091263610912) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 128649974726680) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150531) (lf 8855337980866691924032) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108012517094375590) (lf 7674638245168773726220) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391845) (lf 909818391173873702) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 1071965570348154950) (lf 4630814725)) (node (lf 97318390243469) (lf 9150620974244193681436) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 9150621000632472748108) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1085498367919390896) (lf 936853181466918932) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433739) (lf 1053952273296474184) (lf 1433739) (lf 1433739)) (node (lf 1507506) (lf 131955623329876) (lf 1507506) (lf 1507506)) (node (lf 1728595) (lf 5682272789415183171592) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 891795196571336726) (lf 3260681) (lf 3260681))) (node (node (lf 31338296188949) (lf 1080963973643681816) (lf 31338296188949) (lf 31338296188949)) (node (lf 11732417495893935570974) (lf 8412670160794827784246) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1859683) (lf 882782497342128140) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 7969849211738563002400) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 109961632350236) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1080969471202082880) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860044872) (lf 891789699013197836) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244399) (lf 7674737340853250474026) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13745036271621) (lf 15436144742) (lf 13745036271621) (lf 13745036271621)) (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 114356189265940) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1080980468130512980) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 136354743648356) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 7010456377123196321800) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195157) (lf 7453205266386399789082) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 1026926274868150296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 8855301948771138011194) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 6272586616372495335436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 8781587015776552484896) (lf 3195205) (lf 3195205))) (node (node (lf 15369281699) (lf 8412490002516081475612) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 918844280918343752) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458493610) (lf 828744798566531092) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3506553) (lf 7674737344151785357360) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 116557292929048) (lf 972878681561825336) (lf 548883)) (node (lf 25841543503907) (lf 7527172387765978988572) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729796874311) (lf 1026930672914874440) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503521126143398363182) (lf 792721498568917012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1663115) (lf 954863185889493046) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 12885606464) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8707854109071898083468) (lf 8855473108646722584676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712122552) (lf 7969714098252183502870) (lf 16712122552) (lf 16712122552))) (node (node (lf 10182728842672787832836) (lf 85767946993688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 8633977040986658373676) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865689) (lf 7969822176946659196936) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326241) (lf 882790196339834906) (lf 3326241) (lf 3326241))) (node (node (lf 120957017759898) (lf 1026937269984591896) (lf 120957017759898) (lf 120957017759898)) (node (lf 13624713411) (lf 9150611983537613340730) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7969732107153134878732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7453313359374526644262) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 864776899690758172) (lf 909834883848290372) (lf 1597603)) (node (lf 26941055131685) (lf 8855392004271011168284) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 8634031101774372962380) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211025) (lf 855780690384781332) (lf 7584211025) (lf 7584211025))) (node (node (lf 253969) (lf 105562445135936) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 116561923440716) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226405969936) (lf 7969624018563054534664) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3195139) (lf 7453313350578433622038) (lf 3195139) (lf 3195139))) (node (node (lf 12215050374) (lf 900814488306286616) (lf 12215050374) (lf 12215050374)) (node (lf 105015911276699) (lf 9150449851752004452406) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 7969930263337716285448) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 7453277327278972731424) (lf 3375405) (lf 3375405))) (node (node (lf 10625612834976808796184) (lf 1053967664244621336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 55531042054213) (lf 8633995066380284166208) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 7453313345080875483148) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 7305703380186586021930) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 1071971067906293840) (lf 11074117765)) (node (lf 792728653582860428) (lf 100067101294636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 50033081294923) (lf 1026937269984608340) (lf 50033081294923) (lf 50033081294923)) (node (lf 974931) (lf 936856480001851412) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 954875280248963148) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 15435874390) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107619411) (lf 6789077433839769534472) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846101) (lf 918836583665713176) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115691405495) (lf 1035927976699150390) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913024067) (lf 972854491231715340) (lf 6913024067) (lf 6913024067)) (node (lf 3440955) (lf 7674728328156437577760) (lf 3440955) (lf 3440955))) (node (node (lf 15235063971) (lf 10469720092) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1080969471202115648) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 909804097522712588) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 909820590197129258) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 15704612970) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323595) (lf 126450683035734) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798647) (lf 130849266532372) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 128652189450330) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 131957099724906) (lf 135802102669463) (lf 135802102669463)) (node (lf 118761551708356) (lf 6493974564656153624584) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227927) (lf 6493992588950267789338) (lf 3227927) (lf 3227927))) (node (node (lf 102265051635850) (lf 918844280247222296) (lf 102265051635850) (lf 102265051635850)) (node (lf 4362543153) (lf 900822185827434554) (lf 4362543153) (lf 4362543153)) (node (lf 1603338648727093284) (lf 7231817308207136849932) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260743) (lf 7453232293481722200100) (lf 3260743) (lf 3260743))) (node (node (lf 15369281669) (lf 7379517370382741323804) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8633995070778330677320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726117) (lf 909809593067159572) (lf 15906726117) (lf 15906726117)) (node (lf 3416479) (lf 909823888732012592) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 125353386082328) (lf 7453376422963449479230) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8412616103305648078876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 8486529204579442917448) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090799) (lf 891800691847462932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000833945388945089052676) (lf 1080963973643681803) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607919) (lf 128655746220096) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302214727) (lf 9150666049822886068324) (lf 5302214727) (lf 5302214727)) (node (lf 1941725) (lf 7453232285785140805654) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 11543085080) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 8855392013067104190508) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026697) (lf 7305793433487435923464) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 7969903251635556663322) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 1117009263874179096) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 9150666026733141884986) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 6494019602851450667020) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 7453367402570055188518) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 954848892238331932) (lf 972885278631592004) (lf 1409359877)) (node (lf 1351106279510458404) (lf 1116978477548617756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455614601) (lf 1035940071327055948) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454063665) (lf 936845484885409812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647179) (lf 918844284475113544) (lf 647179) (lf 647179)) (node (lf 1466515) (lf 126457528238156) (lf 1466515) (lf 1466515)) (node (lf 16174948557) (lf 720650709317615624) (lf 16174948557) (lf 16174948557)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 1026915279751708696) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466155454618) (lf 8412616117599299239990) (lf 104466155454618) (lf 104466155454618)) (node (lf 1777873) (lf 693631310173995020) (lf 1777873) (lf 1777873)) (node (lf 3178801) (lf 8781442900588476366880) (lf 3178801) (lf 3178801))) (node (node (lf 106113677893777) (lf 1117019159478976536) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 8412670166292385923136) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 7453340366678639755276) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309929) (lf 7453313361573549899818) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 13691314252) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 112161729380396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112163810721930) (lf 1117009263874195540) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023651) (lf 972886377069330452) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 2214731785) (lf 2214731785)) (node (lf 65424767508519) (lf 15301640282) (lf 65424767508519) (lf 65424767508519)) (node (lf 116562394103954) (lf 7453160220494521352200) (lf 116562394103954) (lf 116562394103954)) (node (lf 3326221) (lf 8781623039076013375510) (lf 3326221) (lf 3326221))) (node (node (lf 48932092846089) (lf 1053944574500093976) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575599) (lf 8855464076158700388406) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 5903633720499123699724) (lf 15369789603) (lf 15369789603)) (node (lf 3162431) (lf 891800694129475616) (lf 3162431) (lf 3162431))) (node (node (lf 12013887651) (lf 131951865233436) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 8855464081656258527296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407546245291) (lf 8781587004781436207116) (lf 131407546245291) (lf 131407546245291)) (node (lf 3473779) (lf 7453313364872084783152) (lf 3473779) (lf 3473779)))) (node (node (node (lf 900799099506311300) (lf 16107266160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301381) (lf 1080989262411497558) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130743) (lf 6789095455934860443670) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 1080992562758418538) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 9150404810258172526636) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419557713788998) (lf 7674566185375712411656) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162395) (lf 6494019610548032061466) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 1026930672914726936) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 8633977048683239768122) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 7969687071156861091852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 7453277329477995986980) (lf 3195211) (lf 3195211))) (node (node (lf 10846928735012479320070) (lf 8412553052910864777244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520195) (lf 954873078205808712) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177933) (lf 1071939182068416532) (lf 16175177933) (lf 16175177933)) (node (lf 85771235328024) (lf 972874283515314224) (lf 85771235328024) (lf 85771235328024)))))) (node (node (node (node (node (lf 155653) (lf 100064618266648) (lf 882806689014251576) (lf 155653)) (node (lf 127005875364007) (lf 864776896133988380) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457193447558) (lf 9150539933640156676168) (lf 126457193447558) (lf 126457193447558)) (node (lf 8855504637150434525356) (lf 882790193923571732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 106507) (lf 954857688331354156) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 1117024657037197398) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147497) (lf 6272613643467817746454) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403111059) (lf 774704900767711256) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 7453232278088559411208) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 792718203792261146) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 112156226453528) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869299194036617376) (lf 9150503897146556252218) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129757741613220) (lf 7231844329804901122060) (lf 129757741613220) (lf 129757741613220)) (node (lf 3244369) (lf 7453367401470543560740) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 131950455947288) (lf 909831585313407038) (lf 1335431)) (node (lf 129204361715875) (lf 918820091930968092) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933166948361) (lf 8855473093253559795784) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 909817289648668692) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552966797) (lf 918836587893719098) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 13422477384) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62127843434573) (lf 5682227753418909384712) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958079) (lf 7969759134248457289750) (lf 1958079) (lf 1958079))) (node (node (lf 84022336846697872777953286) (lf 14227767320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 9150611975841031946284) (lf 34638576115739) (lf 34638576115739)) (node (lf 190221619183642) (lf 7453376393276635529224) (lf 190221619183642) (lf 190221619183642)) (node (lf 3326247) (lf 7305658338692754096160) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 131948912230424) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181763) (lf 8412616123096857378880) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108016365720846534) (lf 7231916387398939181068) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3318163) (lf 891803992664358950) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1080949681804935196) (lf 7969930297422576746566) (lf 4630618117)) (node (lf 95119232770189) (lf 8634103132980131954716) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211819716) (lf 8855464088253328293964) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507057660081) (lf 936849882931986452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187979) (lf 109960491647048) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 125358553464916) (lf 12550824083) (lf 12550824083)) (node (lf 132505178546321) (lf 936823494652624904) (lf 132505178546321) (lf 132505178546321)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 954863182198259736) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 8855355989767643299894) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832771233) (lf 792710503452540940) (lf 14832771233) (lf 14832771233)) (node (lf 3326257) (lf 7305766425083811184672) (lf 3326257) (lf 3326257))) (node (node (lf 1335331) (lf 100066027552796) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 1026926274868330560) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487820872) (lf 7453376395475658784780) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457387) (lf 7453367404769078444074) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 1106010) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 8855464092651374805076) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 111057654333460) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1035944471588290644) (lf 5436219409) (lf 5436219409)) (node (lf 93696104703966975552176150) (lf 126459138850916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531270608053633044) (lf 5903651732698609958920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 7010483408616565243930) (lf 3293455) (lf 3293455))) (node (node (lf 32437673615379) (lf 954868679756480536) (lf 32437673615379) (lf 32437673615379)) (node (lf 1581121) (lf 7379562422871689527354) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 675616916899020812) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 8781559994178788212768) (lf 3350935) (lf 3350935))) (node (node (lf 1315106069256880132) (lf 7527046286976412385308) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 56629748359235) (lf 9150639008433912496192) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207851638955) (lf 720658405899026452) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408249) (lf 7453367408067613327408) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 109960491499544) (lf 7674755362948341383224) (lf 286731)) (node (lf 1035927981531652230) (lf 8633941003393546321948) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 1053952271081717832) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503521126143666995246) (lf 972862187813158932) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 109964048269376) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707800064226900869260) (lf 1080992560946430042) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13872496543862660726840) (lf 7305631311597431685142) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161240211) (lf 918820090991050776) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 900814489514475564) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 7305739390291907379208) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244321) (lf 7305793443383040573466) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682651) (lf 1117004865827602456) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 1080966172667199546) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7969714092754625363980) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 972867686445547556) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 7969885260326791331908) (lf 1597579)) (node (lf 8633913990596238000266) (lf 9150503880653881835548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 9150666034429723279432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211049) (lf 909820588183601172) (lf 7584211049) (lf 7584211049))) (node (node (lf 7527046286980976582794) (lf 900825487650652224) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564880016) (lf 128656283091016) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 101553901283135817486237712) (lf 7305541231908302716936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 925761) (lf 7674638250666331865110) (lf 925761) (lf 925761))) (node (node (lf 84023517546408279781031942) (lf 15704342552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 7379535399074901999670) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810589) (lf 7674755336560062316552) (lf 1810589) (lf 1810589)) (node (lf 3260715) (lf 7453250305681208459296) (lf 3260715) (lf 3260715))) (node (node (lf 35736342700049) (lf 131948912263192) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042021443) (lf 9150485886046581620800) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720617126) (lf 7969786150348663422988) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424613) (lf 8781559997477323096102) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 12214255627) (lf 936859780147445834) (lf 9463472261)) (node (lf 130304007577765) (lf 8855491083462813499420) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211819656) (lf 8855491109851092566092) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507124760752) (lf 972881979022753812) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433735) (lf 1080973870792310856) (lf 1433735) (lf 1433735)) (node (lf 1458340) (lf 136353669906516) (lf 1458340) (lf 1458340)) (node (lf 5839167571) (lf 5903633718300100444168) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 7674755344256643710998) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 1116992771199516696) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732417495893935505438) (lf 8855392018564662329398) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 891789696731086860) (lf 6913040483) (lf 6913040483)) (node (lf 3277113) (lf 855771897110446112) (lf 3277113) (lf 3277113))) (node (node (lf 11208532131) (lf 112160655638556) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1116998268757917760) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 8781541968785162420236) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 891806191687614506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 15435874315) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243495) (lf 105565330604086) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104516) (lf 8855491114249139077204) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147479) (lf 1071971067906097172) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 9328869462) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 128658296356966) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237829) (lf 7305604282303086018568) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227925) (lf 7674566195271317061658) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 1053947873035026456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 9150449853951027707962) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339076) (lf 6493947545257412608012) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162439) (lf 972865487422292000) (lf 3162439) (lf 3162439))) (node (node (lf 11611185285) (lf 8486276978811053899804) (lf 11611185285) (lf 11611185285)) (node (lf 47834057990211) (lf 918844281186779208) (lf 47834057990211) (lf 47834057990211)) (node (lf 1062978719843958954) (lf 855766396733407252) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3539321) (lf 891809490222497840) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 9060401176) (lf 8781623057767711047736) (lf 548899)) (node (lf 32438747504683) (lf 7822320292945868685340) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 1035937872303833160) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 828750296124751892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 100064886997046) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 12885639232) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 9150621013826612281444) (lf 5436465227) (lf 5436465227)) (node (lf 136905708208312) (lf 720658410730946582) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 83418980732527781374738436) (lf 1053928081825431576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 9150485875051465343020) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426767385) (lf 828737105206640648) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178789) (lf 7453376403172240179226) (lf 3178789) (lf 3178789))) (node (node (lf 990879889489084556) (lf 1035944469373550616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 9150620990736868098106) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 738667311682322444) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 7969822193439333613606) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 900805696441352220) (lf 8781560013969997512772) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502125765) (lf 8855392030659290234956) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856716849) (lf 882802288551657492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 1053947875249963072) (lf 385041) (lf 385041)) (node (lf 1499315) (lf 13690912844) (lf 1499315) (lf 1499315)) (node (lf 14027432137) (lf 630578721601978376) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 7674674279463350894614) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 918828887084204056) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 7527172402059630149686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810649) (lf 936823496263729160) (lf 1810649) (lf 1810649)) (node (lf 3440941) (lf 7674638256163890004000) (lf 3440941) (lf 3440941))) (node (node (lf 10625612834976808796176) (lf 1080989262411497496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 8855355995265201438784) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 828739304229896204) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 7453277332776530870314) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 1071975465952804952) (lf 13221601413)) (node (lf 1062946280693907620) (lf 102266124582956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50032947060803) (lf 1035944469373567060) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 972885277557686292) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 112159514902604) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 15704342614) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586627) (lf 7010438362724686807048) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 936831192845123606) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188937) (lf 954865381221548056) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115691405487) (lf 1080963973643943990) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 76972793430028) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 7969876233336327274528) (lf 3473723) (lf 3473723))) (node (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 1116998268757950528) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545429098538) (lf 8781559983183671934988) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 8781559999676346351658) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205143286557491204) (lf 16107044871) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 131948912263254) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986667575) (lf 5903651740395191353366) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 131950724382810) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 136355146301546) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960574963908) (lf 6789122469836043321352) (lf 120960574963908) (lf 120960574963908)) (node (lf 3277079) (lf 7453223280784909303834) (lf 3277079) (lf 3277079))) (node (node (lf 837755303000948874) (lf 954873077803057176) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362477601) (lf 900822186095870010) (lf 4362477601) (lf 4362477601)) (node (lf 130307497681093) (lf 7305604284502109274124) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293511) (lf 7453250307880231714852) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 8412535038512355262492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 8855355999663247949896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726093) (lf 936831191234035732) (lf 15906726093) (lf 15906726093)) (node (lf 3383707) (lf 8781560002974881234992) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 125353654517784) (lf 7674737351848366751806) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 8486403079600620503068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852101) (lf 8634103157169387765832) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 909815090625380372) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 1080963975456096310) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 131954281152576) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 9150639029324633423974) (lf 7449731147) (lf 7449731147)) (node (lf 1933532) (lf 7969741119849947774998) (lf 1933532) (lf 1933532))) (node (node (lf 30238650343447) (lf 12214255640) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 9150539918246993887276) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 7453367386077380771848) (lf 16711885001) (lf 16711885001)) (node (lf 3211559) (lf 909811794104107034) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 6040502296) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 7527172407557188288576) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 7453250294686092181516) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 7969876236634862157862) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 85771235803164) (lf 1071964470836527172) (lf 2483101701)) (node (lf 1351106279510409228) (lf 1026906483659063324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119310502125705) (lf 1080976068271849548) (lf 119310502125705) (lf 119310502125705)) (node (lf 7583965233) (lf 972874282441244692) (lf 7583965233) (lf 7583965233))) (node (node (lf 385055) (lf 954873081225707592) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 131955086458956) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 792708304429285384) (lf 14027432081) (lf 14027432081)) (node (lf 3350935) (lf 7453340372176197894166) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 1053936877918584856) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155389082) (lf 8486403093894271664182) (lf 104466155389082) (lf 104466155389082)) (node (lf 1777825) (lf 720652908340871180) (lf 1777825) (lf 1777825)) (node (lf 3211569) (lf 7305739403486046912544) (lf 3211569) (lf 3211569))) (node (node (lf 10805813393) (lf 1080992560946429976) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 8634031095177303195712) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 7674701295563557027852) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342697) (lf 7969822195638356869162) (lf 3342697) (lf 3342697)))) (node (node (node (lf 319495) (lf 13691347020) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 128656552321162) (lf 1026937269984641108) (lf 128656552321162) (lf 128656552321162)) (node (lf 2023635) (lf 108858631045140) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 116557292945492) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 15435874394) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 7674521149379438624776) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 1071939182069088278) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1080966172666970136) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9150611981338590085174) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 6493929530858903093260) (lf 15772475619) (lf 15772475619)) (node (lf 3211583) (lf 8781541979780278698016) (lf 3211583) (lf 3211583))) (node (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 9150611986836148224064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307900137643) (lf 972854492306014220) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506547) (lf 828759095439196208) (lf 3506547) (lf 3506547)))) (node (node (node (lf 900799099506311300) (lf 16644104312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 1117018059967332438) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023655) (lf 7010456384819777716246) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 1117021359777448042) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 9150422824656682041388) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419557713788950) (lf 7969714090555602108424) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195163) (lf 6789167515727921758234) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 1035937872303685656) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 8855337977568157040698) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757741859012) (lf 693631315408535564) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457357) (lf 7969786163542802956324) (lf 3457357) (lf 3457357))) (node (node (lf 10847144907794593103878) (lf 8855274910680699322396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 109964519030918) (lf 8412670170690432434248) (lf 109964519030918) (lf 109964519030918)) (node (lf 16175177901) (lf 747682203089190932) (lf 16175177901) (lf 16175177901)) (node (lf 1105944) (lf 7453340390867895566392) (lf 1105944) (lf 1105944)))))) (node (node (node (node (node (lf 286725) (lf 100064886702104) (lf 7453376419664914595896) (lf 286725)) (node (lf 819750800901554310) (lf 864776896402423836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 109957203279944) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 891797393312530452) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 94567328825388) (lf 221195) (lf 221195)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 1080989262411497562) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032793) (lf 6493974572352735019030) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013723795) (lf 837755296490422296) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 7527172396562072010796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 7453250292487068925960) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440925) (lf 7453313352777456877594) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 1026932871938015256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115221553312) (lf 954865381355978810) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 7305631306099873546252) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 7453376408669798318116) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597575) (lf 136348502523928) (lf 7969930293024530235454) (lf 1597575)) (node (lf 6862972516324592599178) (lf 8412634117704157593628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 9150620998433449492552) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 909818389160312852) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 102263910252602) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564880044) (lf 13422510152) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 5903588682303826657288) (lf 62127843434569) (lf 62127843434569)) (node (lf 16510730430) (lf 765694407004733462) (lf 16510730430) (lf 16510730430))) (node (node (lf 84023517438318590189256710) (lf 704536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 8855491092258906521644) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 7674737322161552801800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 7453232291282698944544) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 136347495612440) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 8486403099391829803072) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365720846502) (lf 7305703363693911605260) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 7674755353052736733222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 936857581124190278) (lf 2483200005)) (node (lf 130303739125925) (lf 8855464061865049227292) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 9150611993433217990732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507124990160) (lf 882809985133166612) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1187975) (lf 1026930675532202056) (lf 1187975) (lf 1187975)) (node (lf 12416606373) (lf 126458065109076) (lf 12416606373) (lf 12416606373)) (node (lf 16174948497) (lf 972852292208459784) (lf 16174948497) (lf 16174948497)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846103) (lf 100061329932312) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638576148511) (lf 9150503894947532996662) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564335777) (lf 828739301008375820) (lf 14564335777) (lf 14564335777)) (node (lf 3408183) (lf 7453340377673756033056) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 102265050841116) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1035933474257289280) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040712) (lf 7674737324360576057356) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506539) (lf 882798992432857130) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1630343) (lf 1138778) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 9150611997831264501844) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 1071967769371164692) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9731940489) (lf 1053958870097805396) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 128658162139236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522401300) (lf 6125012661583527231496) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326223) (lf 7231844337501482516506) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 105558888153112) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356228145) (lf 864793388808405050) (lf 35738356228145) (lf 35738356228145)) (node (lf 8634112179769926238370) (lf 6051225687487578062860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 7969930276531855818784) (lf 3547567) (lf 3547567))) (node (node (lf 11611185315) (lf 7822194192156302082076) (lf 11611185315) (lf 11611185315)) (node (lf 47834058006599) (lf 9150666030031676768320) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458690250) (lf 765694402843820052) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3449251) (lf 7969876242132420296752) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 112159246352408) (lf 7969903268128231079992) (lf 548875)) (node (lf 8486322024707295297670) (lf 8855301932278463594524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1080973869248593992) (lf 40136939708425) (lf 40136939708425)) (node (lf 110620845065368920025317422) (lf 84669374873620) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 900819990092513334) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 112163071557696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898132620) (lf 1117021358502264922) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905775325369) (lf 7453205264187376533526) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 945853788618670227) (lf 954848888546885656) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737953558553) (lf 8412616112101741101100) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426865737) (lf 7453313342881852227592) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 7453367395972985421850) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682637) (lf 116554004594712) (lf 121506840682637) (lf 121506840682637)) (node (lf 97322144410151951708749891) (lf 1116994970223034426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 720652913172807692) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 7453250308979743342630) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 819740903416971292) (lf 891820485338775620) (lf 1335443)) (node (lf 8633913991695749628042) (lf 954848888681562140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57730333745161) (lf 954875277229064268) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913489) (lf 936842186350477332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980775231620) (lf 900825487919087680) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564863632) (lf 131954818023496) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12396716465226540220432) (lf 7453115184498247565320) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3162371) (lf 792716004769005590) (lf 3162371) (lf 3162371))) (node (node (lf 100065692762246) (lf 16107044888) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414162721943142426) (lf 7379562420672666271798) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 7969903241739952013320) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7674611234566125731872) (lf 3309867) (lf 3309867))) (node (node (lf 87045020344130017658339344) (lf 136347495645208) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 918839882871832640) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 792710507210866700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 7969930279830390702118) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 12214951990) (lf 972888577166475338) (lf 11074084997)) (node (lf 130304007577741) (lf 9150638988642703196188) (lf 130304007577741) (lf 130304007577741)) (node (lf 972891882211803272) (lf 9150666036628746534988) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132506990543024) (lf 104460584468500) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 95667176423558) (lf 1117002667811340360) (lf 95667176423558) (lf 95667176423558)) (node (lf 1507492) (lf 737366) (lf 1507492) (lf 1507492)) (node (lf 6107603027) (lf 6272568599774962565128) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 7969903249436533407766) (lf 3326217) (lf 3326217))) (node (node (lf 31337759285257) (lf 864793387331960856) (lf 31337759285257) (lf 31337759285257)) (node (lf 11732417495893667069982) (lf 9150539923744552026166) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181475939) (lf 909804095509004300) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7305793446681575456800) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1026926274868363328) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 7674755338759085572108) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 7674755355251759988778) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 15436177510) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 1495237412451287052) (lf 9150639019429028773972) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 118754235842580) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 131950455947350) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 131956831289446) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 7453178234893030866952) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162391) (lf 7969714100451206758426) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 1080969471201902616) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592289) (lf 7527172404258653405242) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727339044) (lf 6789095450437302304780) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 8781623044573571514400) (lf 3211591) (lf 3211591))) (node (node (lf 15369347237) (lf 8855211860285916020764) (lf 15369347237) (lf 15369347237)) (node (lf 56630151012419) (lf 8412634141893413404744) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071985919098699946) (lf 882787994900283412) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3187075) (lf 7674755358550294872112) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328836632) (lf 7453367415764194721854) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 900805693153017884) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745223) (lf 1080973869248626760) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192090855) (lf 855771894291628052) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 42334217805837) (lf 1026920779927552054) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 8855491123045232099428) (lf 5436465223) (lf 5436465223)) (node (lf 136905708208312) (lf 7453223278585886048278) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10182981044251920580612) (lf 1080949679992307736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405158271937331224) (lf 9150503889449974857772) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14564368585) (lf 7453340364479616499720) (lf 14564368585) (lf 14564368585)) (node (lf 3195173) (lf 7674737332057157451802) (lf 3195173) (lf 3195173))) (node (node (lf 120956816408716) (lf 1053958868151468056) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235326147) (lf 8855491099955487916090) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 7453232280287582666764) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7453340380972290916390) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 900805696709787676) (lf 7969930296323065118788) (lf 1089541)) (node (lf 24741897609229) (lf 85767947468828) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 9150539935839179931724) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161873) (lf 891809487940616212) (lf 7584161873) (lf 7584161873))) (node (node (lf 647185) (lf 1080969473014235200) (lf 647185) (lf 647185)) (node (lf 1532083) (lf 13690945612) (lf 1532083) (lf 1532083)) (node (lf 132505178579145) (lf 675614712372822024) (lf 132505178579145) (lf 132505178579145)) (node (lf 3252619) (lf 7969822184643240591382) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 954857684640038936) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 7822320307239519846454) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810641) (lf 972852293282758664) (lf 1810641) (lf 1810641)) (node (lf 3457325) (lf 7969786161343779700768) (lf 3457325) (lf 3457325))) (node (node (lf 10625612834976808763408) (lf 1117018059967332376) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681079912863791333380) (lf 9150503900445091135552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 7231979437793722482700) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178857) (lf 7969786166841337839658) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 105564659515436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 58829979623499) (lf 1053958868151484500) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 909835981346619412) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1053954472319729740) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 16107044950) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916739) (lf 7231799291609604079624) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 8781587010278994346006) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233353) (lf 102260353220632) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575611) (lf 1116992771199778870) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 1071933684510261260) (lf 15772459235) (lf 15772459235)) (node (lf 3506491) (lf 7453376406470775062560) (lf 3506491) (lf 3506491))) (node (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 8486529200181396406336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630361895557480490) (lf 7969930265536739541004) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 936842187961401386) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205143287027277830) (lf 16107233392) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871749) (lf 136347495645270) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040055) (lf 6272586621870053474326) (lf 2040055) (lf 2040055))) (node (node (lf 14027071633) (lf 136348770959450) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 136355548954736) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960776315076) (lf 7305631303900850290696) (lf 120960776315076) (lf 120960776315076)) (node (lf 3293463) (lf 6272640667264605274138) (lf 3293463) (lf 3293463))) (node (node (lf 102264984453258) (lf 109956934729752) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115691389105) (lf 8412616119798322495546) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681061) (lf 7453178237092054122508) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342663) (lf 7969759141945038684196) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 8855256896282189807644) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 9150503904843137646664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726061) (lf 972859988789870612) (lf 15906726061) (lf 15906726061)) (node (lf 105562444922887) (lf 7969930285327948841008) (lf 105562444922887) (lf 105562444922887))))) (node (node (node (node (lf 1335429) (lf 126452897726488) (lf 891817186803892286) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 8633977032190565351452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 8855464086054305038408) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194287) (lf 936836688792256532) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293082253) (lf 1116992772475125814) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 2023663) (lf 6494019608349008805910) (lf 2023663) (lf 2023663))) (node (node (lf 47830836387863) (lf 12885426200) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 1080958476085805100) (lf 16711688377) (lf 16711688377)) (node (lf 136354006204616) (lf 7674728314962298044424) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 8781559990880253329434) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 125351037157400) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 7822320312737077985344) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 7969759128750899150860) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 882796793409601574) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 85771235835932) (lf 7969903275824812474438) (lf 4630585349)) (node (lf 97318390292645) (lf 1080949679992815644) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1117004865827684428) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192107217) (lf 96764002959380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 647199) (lf 954873081494143048) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 136353133035596) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 828737101985120264) (lf 132505178579089) (lf 132505178579089)) (node (lf 3449251) (lf 7674701301061115166742) (lf 3449251) (lf 3449251))) (node (node (lf 31338296188951) (lf 1080958476085461016) (lf 31338296188951) (lf 31338296188951)) (node (lf 102816283967642) (lf 8633977046484216512566) (lf 102816283967642) (lf 102816283967642)) (node (lf 1712289) (lf 738667307118788620) (lf 1712289) (lf 1712289)) (node (lf 3244337) (lf 7453313356075991760928) (lf 3244337) (lf 3244337))) (node (node (lf 12953329821) (lf 1117021358502264856) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182403) (lf 8855392024062220468288) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 7969849200743446724620) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359083) (lf 7305766430581369323562) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 11543429164) (lf 3288719403) (lf 3288719403)) (node (lf 1053954476615417994) (lf 1053958868151517268) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2023603) (lf 1071965570347876372) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 116557292978260) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 15704342618) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 7969669054559328321544) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 1116994970222805016) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 9150620988537844842550) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 7231799293808627335180) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 7674755349754201849888) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 8855473088855513284672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411962059) (lf 8781623033578455236620) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539315) (lf 7305766433879904206896) (lf 3539315) (lf 3539315)))) (node (node (node (lf 109960357789828) (lf 16644137080) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 112162668904506) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 1080990361923141718) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023607) (lf 7453178242589612261398) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 1117024658043895920) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 7379562415175108132908) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 720650714149552136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 7010528444612839030810) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 1053952271081603096) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 9150485882748046737466) (lf 106115624272048) (lf 106115624272048)) (node (lf 129757741858980) (lf 6272613637970259607564) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490125) (lf 792723701350400036) (lf 3490125) (lf 3490125))) (node (node (lf 10847144912193109417990) (lf 9150422815860589019164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035937878814244998) (lf 8486457146985404858440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 765696601867108372) (lf 15906676941) (lf 15906676941)) (node (lf 196619) (lf 7969849224932702535736) (lf 196619) (lf 196619)))))) (node (node (node (node (node (lf 548869) (lf 102263909990424) (lf 7674737348549831868472) (lf 548869)) (node (lf 1035923583015338118) (lf 8412580074508629049372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 1026930672914841672) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929895) (lf 909811792090447892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 94567328858156) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 1117018059967332442) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121032761) (lf 6789122477532624715798) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161207443) (lf 864776894657298456) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 7822320301741961707564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 7453277314084833198088) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 7453340374375221149722) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305586188) (lf 1053954470104891416) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 8855392020763685584954) (lf 1597507) (lf 1597507)) (node (lf 65428391796839) (lf 7453205258689818394636) (lf 65428391796839) (lf 65428391796839)) (node (lf 3342673) (lf 7674737337554715590692) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 136348770959384) (lf 972881980096708670) (lf 1204363)) (node (lf 8633859947400709554314) (lf 8633995046589074866204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 8855491107652069310536) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317913796782) (lf 792726996127137812) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7526974222789667537028) (lf 1053944576715079738) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 125357748158536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 6272523563778688778248) (lf 62127843418185) (lf 62127843418185)) (node (lf 991345) (lf 7305703369191469744150) (lf 991345) (lf 991345))) (node (node (lf 84023517546404981246148614) (lf 15301640216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 32439015923739) (lf 9150638997438796218412) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 7969885227341442498568) (lf 1810645) (lf 1810645)) (node (lf 3195179) (lf 6494019613846566944800) (lf 3195179) (lf 3195179))) (node (node (lf 18144022470681) (lf 125351037190168) (lf 18144022470681) (lf 18144022470681)) (node (lf 46734412128323) (lf 8633977051981774651456) (lf 46734412128323) (lf 46734412128323)) (node (lf 1071983720075411622) (lf 7453277316283856453644) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375461) (lf 7969903258232626429990) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 972886378143219782) (lf 4630683653)) (node (lf 130303739125901) (lf 9150611967044938924060) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 8855473095452583051340) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507124990128) (lf 909831583300042772) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433745) (lf 1035937874786959432) (lf 1433745) (lf 1433745)) (node (lf 12349489316) (lf 128657088397396) (lf 12349489316) (lf 12349489316)) (node (lf 1080978823225868432) (lf 74773770174472) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3227913) (lf 7674737329858134196246) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 1026920777309929496) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 954863182332723254) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120960776274080) (lf 855760899175251980) (lf 120960776274080) (lf 120960776274080)) (node (lf 3424567) (lf 7674701306558673305632) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1053947873035206720) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757368004680) (lf 7969885229540465754124) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162479) (lf 7453376411968333201450) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 131952938975276) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 8855473099850629562452) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 972891874627551252) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1053958870366240852) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 131956697071716) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237843) (lf 6789095448238279049224) (lf 121510599237843) (lf 121510599237843)) (node (lf 3178773) (lf 7305631313796454940698) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 105559156588568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356228129) (lf 8412580091001303466042) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876069) (lf 6125012663782550487052) (lf 1876069) (lf 1876069)) (node (lf 3457347) (lf 936836690403262496) (lf 3457347) (lf 3457347))) (node (node (lf 125905692565667) (lf 774704903586414620) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 7822338331533634011208) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458690218) (lf 792716001010696212) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3473785) (lf 7453376415266868084784) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 112159514787864) (lf 936849884542795832) (lf 286739)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1117002666804428872) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503521126143666798638) (lf 765699900402040852) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1400971) (lf 918834388870463542) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 116561118134336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854107422429315212) (lf 1117024657037197402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712122584) (lf 7674566193072293806102) (lf 16712122584) (lf 16712122584))) (node (node (lf 46731190542357) (lf 85767678558232) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 8486403088396713525292) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972287513) (lf 7674674271766769500168) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293473) (lf 7969876230037792391194) (lf 3293473) (lf 3293473))) (node (node (lf 87971467575436) (lf 116554273030168) (lf 87971467575436) (lf 87971467575436)) (node (lf 13356277955) (lf 8855464078357723643962) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780423) (lf 7453223273088327909388) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473749) (lf 7453277330577507614758) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 837755301926486044) (lf 7674755369545411149892) (lf 1597587)) (node (lf 1417261) (lf 954848888949997596) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 8412670172889455689804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856913457) (lf 972870983906312212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139275) (lf 918839886428602432) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 7674476113383164837896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3187075) (lf 7231952421693516349462) (lf 3187075) (lf 3187075))) (node (node (lf 10134634630) (lf 16643981336) (lf 10134634630) (lf 10134634630)) (node (lf 105015911276715) (lf 8855301946572114755638) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 8781559980984648679432) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 7305703374689027883040) (lf 3326251) (lf 3326251))) (node (node (lf 10625473221738958618640) (lf 1035953265466703896) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55530505183301) (lf 8412634137495366893632) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 8781442889593360089100) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506533) (lf 972868785957175334) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 12483387450) (lf 972891875701358672) (lf 13221568645)) (node (lf 130303739076749) (lf 9150666010240467468316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 116554273046612) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 909834881834975252) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1117002668079775816) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 15301640278) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 6493929528659879837704) (lf 5704933443) (lf 5704933443)) (node (lf 3178765) (lf 909809595080851478) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 900822184887795736) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732412989545260630046) (lf 100061598629942) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 936825693675880460) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 7453367399271520305184) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 10469687324) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1053947873035239488) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830516477995) (lf 7969903243938975268876) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342703) (lf 7969903260431649685546) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79791760533807327459983364) (lf 15704580202) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 9150666041026793046100) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 1071975465952673812) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 131950724382806) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960776315090) (lf 7674539163777948139528) (lf 120960776315090) (lf 120960776315090)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543))) (node (node (lf 85772310036618) (lf 1116998268757737496) (lf 85772310036618) (lf 85772310036618)) (node (lf 35737953509409) (lf 7822320309438543102010) (lf 35737953509409) (lf 35737953509409)) (node (lf 1603336999258325028) (lf 7010456379322219577356) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 1071944679627227168) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565637) (lf 9150359765465805717532) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 8486421118188385828936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177963) (lf 891795194289242132) (lf 16175177963) (lf 16175177963)) (node (lf 3219847) (lf 7969903263730184568880) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 9328869400) (lf 882809987549134910) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 900805693421453340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 1117002666804461640) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 882793492458504212) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 1053942377691824182) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 126456722931776) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449747535) (lf 9150639028225121796196) (lf 7449747535) (lf 7449747535)) (node (lf 16711876792) (lf 7305658333195195957270) (lf 16711876792) (lf 16711876792))) (node (node (lf 10182981046451145187332) (lf 1116978477548142616) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953526455) (lf 954857684774584364) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 7674701293364533772296) (lf 16711885013) (lf 16711885013)) (node (lf 3227941) (lf 7674755346455666966554) (lf 3227941) (lf 3227941))) (node (node (lf 120957017759884) (lf 1080980466318344216) (lf 120957017759884) (lf 120957017759884)) (node (lf 13624729795) (lf 9150639005135377612858) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 7969741114352389636108) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 7969849215037097885734) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 918820095219302428) (lf 936856481612562500) (lf 872488965)) (node (lf 26941055082509) (lf 1080949679992782876) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013063) (lf 112156226535500) (lf 119311039013063) (lf 119311039013063)) (node (lf 7584161841) (lf 909823886718533652) (lf 7584161841) (lf 7584161841))) (node (node (lf 253963) (lf 1116998270033264704) (lf 253963) (lf 253963)) (node (lf 1466531) (lf 125358016593996) (lf 1466531) (lf 1466531)) (node (lf 114912724066449) (lf 693629111150739464) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293443) (lf 828744801788035094) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 94563771711512) (lf 31337759301653) (lf 31337759301653)) (node (lf 104466155454634) (lf 900819986804178998) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810593) (lf 675616911396077580) (lf 1810593) (lf 1810593)) (node (lf 3522861) (lf 792721502327144480) (lf 3522861) (lf 3522861))) (node (node (lf 10625612834976674545680) (lf 1080990361923141656) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 97926681115941660810297348) (lf 954868679890862144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 7305766414088694906892) (lf 62129454243913) (lf 62129454243913)) (node (lf 3228009) (lf 792726999885283370) (lf 3228009) (lf 3228009)))) (node (node (node (lf 73735) (lf 13422911560) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 109962706092076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 1080980466318360660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 936857579513495572) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 1080976070084001868) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 16643981398) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 972859989864153110) (lf 3293453) (lf 3293453))) (node (node (lf 48932092911641) (lf 1026922976333217816) (lf 48932092911641) (lf 48932092911641)) (node (lf 12953575607) (lf 1116992771199811638) (lf 12953575607) (lf 12953575607)) (node (lf 15369789635) (lf 5682272791614206427148) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875))) (node (node (lf 15235080355) (lf 128653330300956) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 8634103152771341254720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407546245323) (lf 936825695286984716) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424627) (lf 972870984980430890) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79174032212100) (lf 16107044875) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 1035953265466703958) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 6493947550754970746902) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1080989264223535204) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 7379517379178834346028) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 7453205256490795139080) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 7453232287984164061210) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 109957203165208) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 8486403096093294919738) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 7674539165976971395084) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 765702103586127908) (lf 3457353) (lf 3457353))) (node (node (lf 56628540203047) (lf 9150404801462079504412) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 954873077937373256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 82470351585300) (lf 16175177957) (lf 16175177957)) (node (lf 85770966892568) (lf 936845486496284720) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1597573) (lf 126453166161944) (lf 7674755366246876266558) (lf 1597573)) (node (lf 129204361732267) (lf 8855337961075482624028) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120437257) (lf 9150611991234194735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 972865486348091412) (lf 16040943847) (lf 16040943847))) (node (node (lf 112710479126669) (lf 864793392365174842) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 112163608428616) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 9150666053121420951658) (lf 1712209) (lf 1712209)) (node (lf 16577847487) (lf 6789167513528898502678) (lf 16577847487) (lf 16577847487))) (node (node (lf 47832447000599) (lf 13422362648) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 1116987273641639980) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 7969876220142187741192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 972862188887408666) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 126450683002904) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 900825484362317888) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 765688909446594572) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 7674737338654227218470) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 1026906486276390940) (lf 909835983359918150) (lf 1409392645)) (node (lf 97318390292621) (lf 1116978477548650524) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 1080976068271882316) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107185) (lf 1071953475719790612) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647215) (lf 109960223178824) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 14227783764) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 891787497707831304) (lf 16174948553) (lf 16174948553)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 1116987273641295896) (lf 48930482233367) (lf 48930482233367)) (node (lf 855786745484361882) (lf 8855337975369133785142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832836817) (lf 747674506507747340) (lf 14832836817) (lf 14832836817)) (node (lf 3260721) (lf 7969822190140798730272) (lf 3260721) (lf 3260721))) (node (node (lf 12953329809) (lf 1117024657037197336) (lf 12953329809) (lf 12953329809)) (node (lf 117111747322053) (lf 9150539929242110165056) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 855760901994168332) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 7453340383171314171946) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 1106006) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 11543461932) (lf 3288719399) (lf 3288719399)) (node (lf 128656485138570) (lf 1080980466318393428) (lf 128656485138570) (lf 128656485138570)) (node (lf 1859795) (lf 936859778536783892) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 116557561413716) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 16107044954) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531272257522516036) (lf 675614717875765256) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244303) (lf 6272613645666841002010) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397651) (lf 900825483422728216) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292335) (lf 8855491097756464660534) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 7453160222693544607756) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7969903254934091546656) (lf 3277119) (lf 3277119))) (node (node (lf 1315075282931302404) (lf 6862963500321660567580) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 1071933684510949388) (lf 131407411962027) (lf 131407411962027)) (node (lf 3252619) (lf 7453340386469849055280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109960827576454) (lf 819749699509993516) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301325) (lf 1117019159478976598) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781943) (lf 7674539171474529533974) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1117024658312331376) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8412580083304722071596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 7453223270889304653832) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 7453250302382673575962) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1080973869248479256) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 7822338323837052616762) (lf 106115624272032) (lf 106115624272032)) (node (lf 125909249589412) (lf 6493974566855176880140) (lf 125909249589412) (lf 125909249589412)) (node (lf 3178833) (lf 7453313358275015016484) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952352403462) (lf 7379562406379015110684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 8634031099575349706824) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676909) (lf 828746997589819412) (lf 15906676909) (lf 15906676909)) (node (lf 1138712) (lf 7453367412465659838520) (lf 1138712) (lf 1138712)))))))
set_option maxRecDepth 524288 in
private def p36048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7c06651eb86f607028a4c0c1229204923b7c0c10db61b7c3f687df0d861dbc037800707dd47a631984aea3cf018c13980cca3cb12e432651df834202148ef51e381e6151a8f0c2dd2245477e08082dd22e9477610e800f02cd476e2b381f2a3b300dc04d51d7a2f21ca28e9c49300ae0e2c8e951d580ae474e20983f0a39f473c06051d18efe12aa8e7c6df22f201c28c7c0570076071c8c7821c8dcb1b9406051cd80ae04ec09251cb859e08128cec13b2339472636d80c0a21f10ac25747f1a21e07ea3eac7f10faa195a376c6ed0fda1c1c0da51c78d8e1f7c38581b4a38b015c01d806ca3870c941a351c1a2f21cf21fdc38f07f546fe3f78709035d46f609d80d904be448a8ddc7cb0e1a06ba8dcc057007a109403751b786d20a4a891c05722a61e8c39081f9001e0014891515380ae1b2c37a9152a28f451c0fe475f8f961d7a8dac22f054546ce3d1872ca363018409747758ec61dd28d7c7610f461c028b1d163018146b636e80c0a2630c94060913102cd421606084af210a1b6a8d5c2770c8946a601c805701b205e403786e98dd204428d3c6a916cd469607482a2a34745ec0d6513b839644ea8d0c1010245085e1928216a203018c880519f810e085a3a7c7f10e9d467602b80d9033606b4091919ba2961c2a8ccc7cb0e55465e3c387630db1465639687a30dad464e07482490545464604580e9049245ba8c7c72d002a46363d186b6a31709cc102510184e644023ccc7f10f3146268a58728a1471b8c060478b8fe21e2a392c72521460a328c3c1c922db45b48855185837a0e02374c6e90fde1b128a1c0e5228544460309110a3070ddc84b512f818244bc39351818fda1c928bfc363052545f63ef871ca2f71c2c8bcc7df0d8d45ce02d91728d5f030436d86af0e0e06ca8bbc13b035945d602c80c1229204aa3a6c7f30e99453e393914f051d45ce01c806c8da31fbc3685171a20e0a3a0b2c6db0e4a03040b2821ca1a3195c86887a6a2df01440525157810e016c0e4915722db086438d916b8fde1c9a8a3d1470e3945a60de8384a2cf016c8ab5165833205ec060809922c71b6c3f686cea287022c02580a48d771dd406086bb0dc91ae638c87210d5e1ae436187732285458636f80c0a287450c038515f81820fc436f915d8fbe1dba8adc71922ad456639087a30ee5455e0e481faa2ab2bc410a8a868d6b016406d814101821b6c36f86af0d6a1b0c378915380da000c0914291852203028a8c097051a1b448a7c7ef0e75453604880cca28b4514060514b8fbe1bc28a4c6f1228f1f7c36f51458dc2427409142918dc60a443a0c6b90e81450e00383f0a2831fb4376513f80b200ec06c813b227b01b4882c0c1220a1b0a89dc27f00c60ba410251398f961bfa88fd11f0e3144de0cf8122a26b1fb438c51338fde1bea3b5c7ed0ed544c637d912f8fde1b72894d1290df144b6043825d06de037c0d6912b818244143834171811a05c2894c6af224f1c1c0d7512581ca01da379c6f30f961c7a891c12300da4486376911f8fda1b0a88ec1ad2237044488cc709222f1fbc37450d18fe61f4a832d06521a21f02886c08f2219117e048845ea22b1ae43905113809601da3dfc7f10f7d4446175812ca21f1c8406086b90dc5443613d822882eb02340ba510b839207e20bac10302e94426146910781821ce4882c7ed0db5440e031827f2203072c10250ff80be01f287ec06304fe072c10350fb809e10f287cc0ed00ed43de04681748e93186c35246bf8d7e1d220eac1d503ae199228cc5190d1d06060b08180a1eb0acc16450f380a207ca878c4cd09c143be08f82e08faf1f5c32b50ed8e0a1e363f2878ca1d71e5c3f98702a1d319d435250e78cea1a42872c6750d1d1b0636087970a41438e25c8644a1c3148c19587558f3e1e943aa50df89be148486ec78921b71fcc3cb50d98d3214d432250d7837a151a35ec4f908aa1e5429086bd0f35435629190d38cae1e6c868c7e50fad433e27c90cd8f121e4e3f98792a1970ce419d82c1044d432615082990199431e016802f0ac94316298809f0376064a861c1db04fa089a860c11f09f542fe13d8224a17b09e411350bb8a5a17f41e58486a173140485bc4cb09bd42d600d802f07a942ce19c833d011e073413d8226a1630d5419c50af80be03bc03b50ad872e1162855c091072e117a854d0a91a62104469350a9a14234cc20a8d24a14f0a3c852c71921471fb439c47598fda1d62850c427081e34a284fc771213b1f2c379509b856a0b1a0e7c1cf03a2199284cc06507f501e602f80f5088201e284bc0ed03814256322864d212709dc06650918a52123234ac6770d29423e076908d80be01da845c0ed00be10fc03c44918a52124234bc51b0d2d4226300869aa10f19d434950858fda1dfa22cc09108b1420e2a1869aa10314d434d507f8a6e1a6a83dc091072241ea1fec06508620e3c1fe507d80be10e41fe443d80be03c421e8078a0f711bc22c507988720fea83bc1f103d200ca83ac5310d3541ce13e8228a0e3074c11247a98fe21ea2837c60120db14a434d506b88aa1492834c59f20b1419e0858190a0cb153432b506389820332830c10b02dd417e32f865b0b52168c1408204a0bb135426b8032a0b70ac41a18328a0b3074c13c820ca0af13442905055861e29d2217c3e9085d) (ReplayFast.packedGroup 6 0x468c8b95235831a48ce2f9869a8e6b1f4439a522f86d2067406d8147238e45ca915c14702f2477606081aca37f036c8b951a18902420a8b6c5ef0c991bfe073808b02ca05dc05386ff014901f603e813180c204c28adc1f30bfa1a6a894c0e70116029c83780a4a1f300d40268f73046e454203bc05b1b3638ac7958eff02f6037c03b8fcf02961e5e0c789008e5b0184096472781f60594381c70302f605e46a647039b0e05f470d46dd84c21b7237dcf3d02f2390236ec0df06d20a32252c2190e4e1cb43f787a30e761b5c146809706c647da21ec2330462363a0b2c08703420c9491781668183021c38687090f961fbc39586fb23b901f60b284a51f2a3f7c7838fbf1d76016c12f8085033e07243818f4501be44946dc823302f60864393872d0fde1e8c36e86d70182025c01a8043202a017c03e843d086a407c24a90188e07482c6dc87030e4348247c0470384be02140e4823304321c9c3f7873b0e521f7c38b80d50082455c14781e10b5e408a371c04b21f112962528f011f1e3ecc75486b7810a0684192826b03920b7491944a584c24494252805b0e063bfc7508d9b010a068408082dd01aa1adc7b9804d24123cac1b4817b0dc604fc38ccfcf00ef021402f807700fa03c421f843b1f9a3f0c7e38469008612548b246e383420e8c8cd81ac8d6f035402d805f038a08dc02081f90e421c643d187ed0dc61adc36b86f50e72030400a809b02560a3c1c383eb09463f1c83c8fcc8e07098404381c90e0639f46af81a1064a0354119821d0e521cb43ef87a30e2e1b5c38087971d1a05ec04b800302cd1e5e11981c924123a5402081de8e070b740e4808700b609843818d75046645b2381c2dd034607240438261064a48ca252c2611f1a3bdc74c8d95010e068419281010466086c39687a30e02059c201c17d1c490e8e0d0805b05ba46820b2c3a3094a3e547ef8f071f7e345475d81650276050c37c8f4482cb100c0b28e468dff180483f46f1a37e1c9a0b2c10101b60724042825f00b600e48b986c30fda1ab438c8165002a07ec1c383ed203201941fd440381b61bc47a286ff02f2391a1fdc05b07f6100c36185850fda456a1fdc06d00ea00f420283fb20291bfe09d8101033e021489481688de31bc40a186f98a764082378c101033e036c0e4808504be1bc410c87290fbe1b1c8b98e468de3039c06d8085011608bc1188f811c8e01448b980a50d8605dc3f686f902d112961d184a51f1e3e346818ef71d32021c19281a102021bfc0b581670de248ec79246f182ee036c02b826101260694073916f0e521f7c36386f12456049426885210a7614f43cb8fa71f4a1fcc214870300de00e40c3516f810e022c10e821b038e08bc8b78f708dff04040d080db064a021c13086fd0df61bfc3ef87ef0f961bac384872b043a086c00281c7045e3dc491a8f2502760da40d6923b82f2389291ac0510116039c0528e2502ee04d4088522b8286461e29d8fa68eb71d841a744a584d6129416e8e7d1d523364750808503420c940e4821d0e521c9c3ef87ef0d8e1d6c8c38e8d06d20d2a90fc08502ee059c07f8df0a30f036c29d8df11d9a053c8b944a584d612946768f011cfa036c0d191230e3b04d470344a584d602140d09235034209ac2528fb287470e8c38e91871f1e3e346818ef71d3236541308087064a015c06d80370466086c394872d0fbe1e8c36386d7012e05ec792853b0a7a3e9c7d28143085201ba8c3c2dd243e39f238ec3a3230e0e8c04281a10e3a3e3c7c68d9504c20c94119923104351c760d0808500b609ac9158d071f663aa46d38325039204040688037043a1ca439387df0fde1acc38e86dd002a07fc0609239870e0fb42c28fe7246f0194201522b84d60684042922b246b0c940e49233843a48c639387ef0eb60d3a915c26b034212967508d05237a48aa1d1cf951fbe3c1c7df8d151d7636e402d825f010a072406d819f020200dc119821922ae1ca4393872d0b0a1f7c3f787a30d661b1c36e873b0dae005403880c1051e026c1d183e1094a405480c83fd203d461e77b8f011aea3bfc02d826b010608cc8c3522fa3320872916c2930b6e3f42915cf2b01b6448c914c143244f14ec7e75199a3321bfa90fc1a1010a016c13582dd1d5233647508d5f01b60c940e480370466087439487270e5a1f7c3f787a30d8e1b7439d86d700da01c4060828f051a025c04d81a9080a18a425284611d1a3b2c07a84c6a387454c3b0c7a30ec1442e135805b0342470c90f910aa44b067c911c2d72245488613581a1064a442c1a7921f8e3a1f7c3ae521d85ba0b4c758521b8fda1be290cd20704ad463600a918d0e41485e07e81330245485601783daa4270234901521180c60bb4096520f839607ca889c0ef2225457e208915ea25f44bc10e5073811e41ca906c05f009a01ea370c6e10181482e025908ea24b012c02f9124a41301348475207809a42ba902c04b215d480e07b80cca397008c00e8076a2c7458c04d412f80c204bc00d90f88dbf015c06080570dbe1f7c37891cb0245480625f864ca3ff115455251fd810e45d28fdc76b0d8547e602b80890d76474a8fbc1770381451e8a380c0a3eb099488551f381ee47c23bcc7ef0ef147c604782710199116e048845aa3df03a406646db80ae030436d87ed0d8601c400287f0a3db)) (q (ReplayFast.packedGroup 6 0x3654119818f13ae27042fa82549fbf021c11881c70e491cee03b8fdf1b2a0354119873b1ee238940be803f012e1b4c8bc92091a0601b40a681351f223a64926c2eb026148c614786ab05191cee06a823304ba021c0e382190e4a45ac39d86ab051d24ee02880e7225224ec8e6c18d0d353f7e7ef91cd00ed48be915869aa45b0e541c98664a45701441279227890a02a290bc24f0d35473690b8f911c4a0dac7b88051225205dc89291cd1a05488634d893b80a2093c91080a90be624ec144896aa443014412780a90bf217cc4dd5217859e0bac74c8e252416340c06d8135007243e60369121226d3f7e8928d031fbe43e47128f711f2201448948177239b00e40a680db00da1b1488b91b781fe044287cc36b1c493f7e8928d0301b601dc712837701ce07040bb8fdf02623a627efc03901fe04d41f0c6e900d90dae12e8231008a086e0e3821900fb077c38b872880ef01f4167821b00ee3f7a183c17d060d01de1f0821b06d647347df8f2b06d23bfc03b91c91a0901de6cd8f2b06d23bfc0bd80d5010a097c87c8076a20b097c06a8041046e45421b5c07d0436473477f83e11b360b3c8ec8fbf1b360dac6824759a20a46fa1b5c03701aa0dac88a86cb00e214ec7e7842d1fa10dae12f82cf03fa0dac167803701aa0684042825f00b61d648b090a322f21d0491680708eb300dc06a825f034246dc3618759069946de8db8070a3b303b48ec8f7323f3013484651d981aa097c02081c5046e07e438d91350da21ce404b828d02ee0d8c84b51cd8436097c1f0807d059e07248ec8d750466473410c51d98392097c8e691d8a3bf45f48fa51d9843a086419282331b710f8610d807d059e0f847efcfdf1e023ecc13383250392475610e91cd8e5245f40fc471d827644da1f0d125043601f438e8eff1f7e34141f08f2b06d247269248e2a87c33efc0d08085059e38ac07f83e1038a3dcc028912902ee46a48dec14f244d46de2c2840507ce10047e351a9807203fc8b2c6e9237d456e8d084c687c338ac01c80db04be016c0fc871b222a1b2c85180710d6210141c383e121323f1a8acd1bf1c551c7610d912500fa1c748ac8d151e0e3d148b98e46a2b3072412f82cf23ea1c6c8b5821d064a33b4774922f1c0d1c760e4825f059e039c38e8d1523ea1c6c88a916b0d96086411782311f02391c02891bf0152029409a853122b23aea38ec2cf0e3a039c0e4825f23ea1c6c8b5821d04320c9411782311de6014405480a50a6245668d8802d22b51c760e4825f23ea1c6c88a916b043a0c946768e7d01b6068c38e9152860f03fc0b242ff85fe1974183475ba2b20fc210dc07d059e3bdc7ca8f8d1f1e0c9413381a10eb63654119923104351d6e77b8f951f1a099c1928f8f00fa0b3c8928d0301b61d6c792836922ca38923adce251dee0c940d0875b01ce099c0e0916f06c6463e395875f068d1d6e77b80ff0342099c192817702ce1d6c38046df80c61b7a8b2c19924551c9612e8724a2a3020c8a851638106458a3f8c05b0fe1451e02d9146a2af034c8b2513f810e463a850c49923f11ae602e86b88fe7066c89f416584ce05923f7c05b2441085e04382168fdb09848db47e584d6477a3efc0ff23511f760cd92168fb7019490147d9833647323ebc19b23791f4624a91d48f9f020c8ec47cd84ca455a3e5c429214101c602b807080db015c036407380ae01ca037c05700dd01d602b807482cf02140b341f980b607e204dc08301350866043821882d302140b4416b810a05aa1f9c05d07e50fc602e83f0812f020c04b44578112115a1f7c05d07dd0fde02e83f687eb01741fa41ff80b607fa0fdc05b03f507f602d81fc82570164095412580b20492093c059024d04a602c81288247016409140998106026210ec0870439086e043821a8f8f1f943eb47958fca1e523a3c7e50e8d1eae3f287aa802b1f7c00a47b78fbe1eda38bc7df0e2d1bae3ef86ea8f4b1fb48e446ad8fda1ab23b2c7ed0f8d1d5e3b287568e6f1d9439b479f8f4a1e7a3c8c7a50f211df63d2877c871b1f441c647c38fa21f0a3d9c7d10f651dee3e8877a8eef1f443bb47ad8fa21eb2359c7f30d651ef63f987bc8ec71d8c3e747bb8ec61eea3c3c7630f0d1e8e3d187cc8f731e8c3dc474b8f961d2a386c7cb0e191ac63f786b08ed31fbc3b447158fde1c5232bc7dd0cad1f4e3ed86568ecf1f6432b46b38fa6195a1c6c7670719005635980148d631ac400a46ad8d5a00528d1c0d900ae468a925c3250342099c1a3524980ae066406d8147007205e48d151f580b647d289bc10100b244da8c5c0632315430e04790c2a17b023c85e50bf811e42fa83cc06520f102b604580ac8153022c054506980c641a2102c06304091176048845c841b018c106420980c60822103c063040d082e031820a845b023c1164225811e0892113c08f044d08a60478228a0e3023c838422b811e08aa03fc05f00fd029e04580a6814b022c05240ab811602aa03dc05f00f54186046906082df02340b74173811a05ca1ffc06507fd10060328400a48f19dc3475245872e4262845c04f211541660319058a487120434d524185060332392c72504311b1e36387df0e1606ba8b9c19906e645ca371c0610dc5468e8d1806ca47f33040be8cac825b0184096801b01f61bfa91ec561006545ce06d814702f2) (q (ReplayFast.packedGroup 6 0xac4052832b02ee1d44088874701fa0b82374d165258201dc94c92690036014488886e9028e04ec6f852c780e24b1600383ee8dd3496c37481791c4549a693491731cc549a60d29269255b051c09d924d1be149a6934822f25594596960912500ee01f46768ee906ee07040bb8e07249a00e473e813501fa4592853c25f0b1618bc85381fa8b8f450437343b783f61c6c39187690eea1eec1db83f30a06171a961c58d0f994b0639d8ef6a57f125c95d52bd8b164aee9208ff2a3a31e948e852b9892e03341418fd2a0b7416c95bc7570cad4a6603e873b253201da959c49725654ad630492b2a563125424b8d231a5e019492046f183321bc294fce5f092e490473252998332072412e929f01ca03ac6608d2b02f203fc8cc83212532031c06f819925620d841b181ad255e18cc959c6a31a5d4ac616782eb24de3362957c0c704ba1c3c383917f8e8245fc953529fa53e4494660929982664a6294fc1c904ba4a7c10c8231045e06948928cff00a24ab605292a9815214c40c8529f81be0664395870d224a33040bc81aea53b17a44955289871e48da1b5c22f015101f639d81c9010e01f406d836b25120dac03e873b00ee4a7406380f5253e072412e92ad254608cc954918104314ab60e4825d06ee4a9c9548d4d026a4aae9268d5ea5531b0c36780db046600dc3e78097229e01c40be84a71cbd4a7e95481c904ba4a943619135254e07e4167929ea553036c12e8377254e1b0c0368075006e37342158dd0a54f072489a918103f20874167832106c14a9606d91bf00da00dc6a6526981b6072412e87cd0432453c39485b724d14a862c2838707da48dc6e1529d80ee0dac03e873b039212946a6929d059e47d488a86cb237e4a8c09a82eb1abd4a7639d81c900fa01dc252836b25424a7495144a581b609740438233006e1292951cd4d029a36c2950c0770e764a7491a929f81b6072404383630e4a08cc9339284a53b0ddc91ad28303810dae03e807706d648d470d8135029a3a349268f3ca5370e247aa52878b0a48da8ccc16723320872940c52d0d3548d61b5807d24b63c8402880db0e76072402d825d010e01dc70d80ff237e00e436186c52302445c10c821d045e04440bb815d014a1e94075922f9eba125c3518f6286d701f439d807706d648d4917814d029e14ec806522f9c8205649175235a49a48d409a814f0a763b3293dd17900e148d66f88143245f14ec73051a9a49a3a5249dc38f07fd0dae073927b06d601448d4893b045e02940c69235222a1b2c917927ca46b0144073893b045e02940bb927b246949f606d91bf00da00f47275235839209740fc82cf24e248d4362911724ce37c4939c0ff0072044231dc63b0525499e939872ca46b46fc0988df09277036c9338363127546a602891291c8205dc8d4436ba4f6496c07381c904ba3dfc495928106d6388c11791bf0d8644d40fc82cf0e5a006c89492350151496e06d825d0462496a93dc0e706ee07040bb893b0dd147e6295869a8dd30dac11891a91c4510f68df80390dd10dae06d81c904ba496c10c8e230e5245e48df407d8e760724043836b00fa361c11980d524f901f68fc80e301aa32b46e690fb1b82072412e9209087a363c10c804900f949de38b81dea3f3072404391f9250e32b21b5c36b24ed490e1c4858d0eb6459a8d0d1df0e510dae1b580e3224a14f4695436b81ce01dc045836b0e764494660927b19fe0144894818d234208bc05492971a1a04dc66c924300c211846958131059e47d43918787248234bc319849709594a5e94b9299a49a336294bc139252b14ec69651a180a2039c0e4825d010e0864392914f0e520d8c8be81f9059e0c3468692951a56420c8d0824f01514a563198d2f05060d84162833ca4f70724118927b1fbd49b68c6916686e3163424a87f086d70dc406a926d1b0e32b4904836aa5271634948c38907e10dae06a8d8f06d6353293ad283230549b693b873b224a49d4936528f8c1e34ba946d1a1014d49d60289129031a1a6c1279274a4db0724660825d19fe08c49368218a51712040545281a4e23a541b58df086e31cec0e4808706e24a04944cd87250f08cc93e527f9b0e1c0c93f8e1aa503072412e91f9195a08cc3a5c21923661b5c656923f24fe330218ac71f0e960c528fcc0ed23f24a02942cdb124e2357a941c52b03294a060e4843d229e072435580871fbe1c941198d8ea4ff00fc04b527d8e4a49ee355914ea4f33cf49388e8c86e30dc493bd12519ed488625a864ca29f09748a7821886e31cec03b912524423304686836b19fe0dc4117927580a2039c052818d01521a6c2f9892a86e3072404383710e49488666080e706ee49d4117823119fe0144052818d01ce488293ac3770392097410c80e70382063493a922119fd49d60e4926d8e521c5c9365273820a0b22938c2d724df47d43799136a4db01140ef526ba28244da92bc49522c5493e190836306c146ee04b91bb0da91cee39d8f25249e495c6815269a2f201d2933c25d010e0a34392873d000a49968bc806ca4c706640bc80392345495e92b8e24a4c303ac92fc47d015149762158fa8a4b7071c01d821924b3475c0365257833205e40a3803924ab0dcc8d1524f8e763c948928d9502f6493a8a8c23304ba021c8a880050e49494e02081c724a3025c8ca8218a49f) (ReplayFast.packedGroup 6 0x97c2c5862f0c191f3e1c687668e4b34141d5915922521b147158177222e49ca304c5550bd50eae042805b006a0144029806d1c563dcc7e186c501fe071488b87150d6204541d581e2894b01e477f920b1b36423c01a804d1c563dcc07f817d046e0f8604b81110dd61b4a03ed117022501e6251825f0082021c0e480790466035410c872922fa129403e8f050e4a0c348fa407d8946072412f8079046608648d980d5010e016c020807d033205ec3e790a307c200d4021860906de1c92304cd0d1ffe43ec8058495200a10d487f44a58946072412f807904660864394917901aa024c04380410c123c14392836306de3ba470392a5007e33b42528177212d182625181c904be01e411982190e561c3406a807d03320b860bd81ae80f3128c02082e11aea3c14304807925920524703407984be039c703814d02a233b478c804b00f6422c03c843b080a3c3478b8f1b1e2612549214609894601041708f051aea072403b8609034a037c1b7912d19da072406f808706de1c941178fdf1de6097c70391bf0d921b2c3868741052645cc0758f170d4618cc78e517380a202940bb81b6a25b021c392822f22863f7c779805101ca4aa2304c2e11aea3ba425180411e0a482c6768e07237e1b0c89a91f5059e0b5c9338e7c85c3128c020807700fa0b846d8860902923532304c199034a1c0c6d880df06de069412f805b225a06b4385870f0e0e45f43a09167052618246e98283070a4a9a170c07d0946010403b912505c245cc0a391c782a639028b9d25b0332037c0e4808700b645cc1b7927124921c946f88e23045e0184028925101d6397c8e3927ca4a30dbc04580a5015205dc89691a3253e00f423e8e4ea2e745cc72042e19a1a0b840a48cc085c30664170915782f2330239dc31523e90b861b780df04be016c89681ad0e161c3c8be874122ce4ad4149404180ee0b840208f011f66369c39d8f3122ae341c71b92c706e1455e6d38f8f04ca3c04798817b01a645447bc804d010a016c71b803f24a2052c84690ff1fde03c421f843b1fda3f8c7f38469092a455a928cf8f04ca06640e480ff010a016c89391410d5a1e949289253024a04c47545253870e0fac7f390791fda1a8c24b8ff2a4a30b3c17581231d51454611a92528e773c046d392751a0e38dc1b88135249a3aa22e3c5c702210f8601b80d124a10dc60be80ff006e03441f0404185c201dc251804106e2097c77f8d750392381c06f817f007e12921b8c3710e76366c8a89183828e38aa8a8c03702f6066492a473b84be072439d80370f9d1cee8b98d4c8e33101420c92691b850dc606f825f00b60dc46cd8d050e76454475091111c56006c0a58718a2a304cc715473b86e2366c0bd81a50f2d0dc639d9277006a460c8a88371029635328a8c17b01be0dcc8a843719b9e07240cc808501be097c84690ff1ba203c421d8dcd06e2370a93bc1c904be1f3c955825f03921f3c0998d4ca45314b42775183995a00fc66047cf81be05ec252473b834a1c0c3cb44a584664942020c4a304be0b8403b80411dfe35d477481c90466035410c8729236645e436b873b19da00dc03887cf229e129c25280f51e2d1cee90491831de605dc929404189460b8403b807d1b363cac0208d050e7648a49268ea08e770104682803701aa097c03686c5222e1cec75082eb24731cb471580fb0eb305f4088473b806e01b4361808500b6067c3d287592531010606a920923063dcc0bb81c5046e010404b92770da5128e77b873b1f190b8603b912509463e3c7808fb31a0e4ae479892c7257e3fb496380d90332021413281c900b60c2c1a092cb00da1b0c362921b226a460488b91f522ce0874158867124720b843a28e370f3203fc0bc81130d5a05a42678520a47302140809238a59703ac13281c900b600d401e8fe308fa02a411782190f9a1ca48b5858522f246b41fe807507ce3f9a91cc2650392016c03686c3226a1e94356923922cd4b1e0a38e36a57f022c374ce37007203640cc808504ca498c03683630d861ba406392a6a5733c047d9924d1d5238dc09a8039010a067c95c8377257e3fc2960c0e703814afe073826501164afc03986c3226a4a9c8b380cb25794afe21685451fdd456e073915aa5730ddc073808b0dd23fb2957d2bf092a01947f346e981ba099402d806d0d864a9c3d280cb257d128e892807709463e346828e2b01b63bfc3748f2b033205e40a386c7237d1ba637492998a7a3f32374c0db1dfe021412f805b0dd23cac0cc8147237e1b0c3d28759892e1a8c7e946e981b63bfc042825f00b6022c07386e9249a3a840cf81350eb11ba695c849500ca3f1a251c4a301d61ba231dc61d0199128e37480e72582449403b92c9094633b478b8e07019e031c12e8147237e1b0c36592a70e820d8c31d44a38dd2039c96492c100ee128c94c52ada54e1b0a93ec0cf00ea49f420284131caa49a61c79098a2ff00c41eb44a3a4d24ab42514e638f4a1b943618775258d128e0cc80cf22fe398c480809f124206bc067805b04ba021c38392af09461e92731c1791cc545fe06780c704ba10ac31c80750d8645fc36552c980fa3ba2934d1731cbd45960e781f28dd34b04892830b00ee0d048b286e919da381c0e4825d028e00e48df925b0d861b1477991352302445c02881f922ce086410e8671045e)))) (q (q (ReplayFast.packedGroup 6 0x336437ec0610199150602f920b1b720c94066833b100d100e0d0819f1d750e960bb8079008209dc20183a51a2a32b41928dd3049a0cec4ac43a5874a1c0c0bb86fc874b09dc13281c900b615041d28dcc8a8305dc13281c90a823e927d5c1a103323d127d2cf5d02f2397a6e9c17722861cbe8ab8cf68807010420181c08dfb012c03d84b3014d150613b9143009608bc126807b014e086420284610a521cbc2438787086a12a424b84952081100e13281c906c60a541bd84031b7236c419281a105a6463c10e4403a286345468682d322150e960438db91ba60c940d08497225d01e60208ef700f2340c1d28d950806150479281990dfa034401b8fab01ee3e9492e86c700dd3eae0208ef700f2340c1d28d95080615047928fab03321bf413a80d1006e0a8c11791ba9f57066437e80371f4f0d8c8d1454180823bdc7c680791a060e946ca84030dfa09d4068803701e60de42a080bf04d23eac7d386c50d9a1b443c38097045e0aa431486411f4a4974257454180823e3403c83a51b2a15042014fa98c861a6a7d3c06f055619047d4842b1f49150677b8d0306f203cc37e827501a200dc7d386fd01a245447b8837904ea00dc2a04fa78d8a1b448da80968a8303cc03782a30496420c34d8fa50a8210a47d346fd82ee05ec79280f31f1d100e03c8d03074a36540688f8d1dee3e5413383250342100c06086fd035e3c9237ec0791a063e347ca83a51b2a034420180371dee1bf4361806f0d9e026492e8fa5080a118402080f3098e190c84144039dee0e942018d948dc71b8c15149598bd225621d2c0791a063bdc1d28f2524763fbc01c8e249fdf03640cc86e89fb31bf4361806d000600140b246fd864a099c90d91811f32003c10e43a5808203a403c8d031f1a3bdc1d286fd1f2a09d41bc8fed1ee200ec7ec80b3236a086a7f6c37904ea03a48c880510492063405482d105513f6603686c5222e46dc71246fd9a06389407f80391f321bf437581109f330c940d08166874b010407480791f1a3bdc0bb83a51f2a3e3e1bc81c0874b340c8c88f71007603a4133832522de1ca48bc80731c4a45bc39487170076071c07f821b227e078c11783a5014a014c7cc4ea985460aac2fd82569a0f09d490149198bf241d2371c24d0d3512960cc91dc85b300fc8b942d18bf21a6a03cc0411dee01e4792920523b2365203cc05f1f1a48247b891131256365411a891900ef17d412b404180ee010403c8f011fb20b4416c8d07029a38da16ccfd91f1e129475480b5019e3ecc13282d922b112967c78fb31fb212946d386e31d533cc40a48e368dc73e3c13286e2894b017c7d981c9010a099404580e5009601ec16c8f310332494c7f3925524a23fc216cc0e5009601ec045805f1f660724042826500b638dc07f81511fde422c21d8fe31fe23f9c1c48047257a49b2168c0791e023ecc7c780411fb201dc2528d0724e23aa41688f310332036416c8da71ef300dc0bd86e98d8e01b216cc08b1ef2022c06c819900c20214132805b05b23f9c92a87a50d8601b403a92cb08263fb216cc2d9011603640cc808504ca016c3748fed259601b4361925b0f493fce167872c85b3022c06c819900c20214132805b080a01d436187a505b23de607586e91fd90b6695792551fda0b647f342d19f6649c4754826505a23de406780b501ba03447f68da7011648e47f992731fce49d62c891670e461d8c3095273811648e47f98fb304ca10042c291670e461d8c306862922b53de60e4808504ca016c9398da7006e01b436186c523021b4488b8219046a3de471b80ff02fa1ab40898099070e136c23083a71fc601541ea527380c2022c07392730b0a49042008ff30b223f9a939c26522ce44543658e37007201b292dc265017a4b2c03684010d86161489a916685a349c4754806104ca101416880cf01ba03447f68da701160b647f392391fe616448b391150d9638dc01c8072a473018492042d9880a09942188ff11fc64af401e9167223e01ca168c40524e23aa403081c9010a099402d80750d861b1489a86d1222e47d48b382d905a238dc07f80390d5a154491c8da702fa044c04c84cf074e1d9c1c6858d1fe148e604580e7257a3fc2252c079094a48e292ac49d2575494e072808b00be10e47f68ff1255e494695e87f0a473449491c5243a36200bc84c52399e023cc46d391d982f61e5a8e4c1af01323ffe3688708894b03b403c8fb31f1e09947ff80b5094a45666d380d71fda43ec7f1804322b201ec0268f7922e708d410d515984ca101421c8ff124863f9a7ffc0791f663e3c7808265094a369c371d08f009a38dc7bc817d22a1129603c8fb300823f647c78f0124e21b8c75444a3808a044203cc041094601e47dc84a51ffe34140a68e2aa25348b41ec4fff9f723ffc79581491c553ffe8928d9b1f723bfc8ec830d1c5605f488292091ee5129602080791f723bfc2528f2b1ffe44a4682512d806e05ec8d1512986de47221b5c47d06d53ffe3ac8eff1e5605ec04987968eb344946cd472585ae44da252c079094a035406d8d9b24163412252c4a3008201e477f84a50e4a1d646cd4fdf83f6004c1f847599f72341401b806d0d8a445c361913504be48947508fdf03f2003c7158d05006e1d627efcd05006e01b43629117059e48e2392c07909463bfc25287249e1b) (ReplayFast.packedGroup 6 0xab20aeceff1c5648146cd817d06f61e5a060c079008203040ae815f02c635d401b826500da1b0c89a91f522ce0b3c2c282e11e0a0b5c73e86a31e3a1644789872d068b00bc91b42e184ca09d41ba92a682c7057c0b18f05074a03a40458275226a47d416b86fd1cf9058e13a837523263bcc13a8265255a47120afc15f033209940e4808700b60d141708d87006e01b436191352302459c10e858502c61ab435183871ec6164491b8f5485c30d1417083a6868b0b840af8275011603a41f383450dfa133e7f6917287db3fb47c4434581d2022c13a834487cf03a4045827504ca471436192a706f20d1637e904085c3057c0cf827504ca0dd495386c3238a01b401b80391a9a0dd413a91932351057e1a28275099e0b8407b815f006e00e46a6415f839209941f3821d010e016c03686c30d9244d43d292a70e1a459c1b1922f225a06b40af92a10d590b861f6827509a61b0c89a91f5059e0b8437e838d804e1cb2170c26509a61b24386928505c20e32269c06d00ea00f401b8dc10e323742267c34507da0e9e13a826501e60de495386c300da0e9c01b928523ee1bf21f6c1c904ca0f9c10e832104ea0dd48b792a706c21b0c167806d24de00dc6af43a7a38a01b401b8d8e871b3a349128f3c868b03a404582750ff603320aec0c102ba01e4783838d068a0e9636183a4868b09940e49135230247d41a2821c874b01b401c8e06871b3c1c13291e11cfa381c01c806d0d8644d48fa8371859e04c20aec0c100f201040ae80e901e60dc47d5826503920c941f3821c84771e1c25741699b1e0c1c711415d818201e413281c9010e016c0208169034208ec6dc803700da1b0c362913523021b4488b91f522ce0874338832702ba058c04c86ad1c8e154408984cf074e1d9c1c6858d204508ee0d082650392021c02d82870126391c07f803900da1b0c362913523021ab488b91f522ce087410c85510ce20c9c0ae8113099e1acc39884a3047505a603c80c104ca0724043805b074a0f9c10e8325064e36e401b806d0d861b1489a87a50da2445c8fa91670ce2391c90d816887cf0994043805b0e5245ac8bc917d235a01b403a9167007a00dc20283e70b0a370449d8dc2874b010403c80c109a60fb41d246c78be617aa1fdc6c723890fb603082650392021c02d8e4701fe00e403686c3226a1e943569167070e0fb41fd901889a709940e4808700b60c947ec821d02ee1ca48b5919122f245f48d691c500da01d48b3803d080a0f9c2c28f8312763e120b4c0ff02fa1ab40b48099022615441f684d3074e1f3a201c1c922160b4c1f5cdb1060e39021d2c26503920e9475d83251fb208740bb872922f247140368e95006e374a1d2c40304ca448c16e91271e8a0e947bc8db8874b0994201912305ba04041f58f81074a464c124805104ee0ab405485f92539449e132840322460b7408083eb1f020e9489383719b720dc47235127a3220924028818d055a0b4405443eb84ca448c16e81c9010e016c01d91c50d86450489a87a50d5a04948b3838707d6161491b9018874b0d8c13281c9074a3aec1928fd9221608740bb921d0e520dec8bc8e8d238a44b474a8dd3a322357a1d2c36304ca489489182dd1ff60dec7a292631c8d030603c804101820e9467680ef236d12968fa8dd30e350e9613a83a501de03a407980f7195a33dc695817b09491d2e8b78cc1064203fc8cc44a5833209942528363254e449a252c19904ca021c02d81ad0e0e4acc3d243a5a36e1d2c67b8199094a33640308275074a32b40bd91588e9746dc0e48265094a3364030827506f24774151822f0e9547de1bc827503822084295869b049617bc15451dd84ea0e92378c37923ed129625292711a19129613a826503920dd43788cad23ba33dc0bd84a4a3bb0dd47d2d1f71f491bc61ba827504ca07248ee8cf72476129637884a4a4770dd439791dd833e09d413281c9010e016c7d2817723ba374c8d644a5894a0a8a8eec08b04ea4ac40668d2b002e4a328ecd1112377006c84651b780be46dc00c908ca36f09d4066518f8aaa15ea8b9ce9524e23dfa754c37904ea4824754516f84ea0dd41758360a2b30334013827504ca07243968821059e47d438d871f22d61c3410c81ad045e0d8c15491578bde44fe30b85e8a08306640cf8e8c9fe31ffc0664fefa416357a7d2c37904ea09940e4819f020246641908361059e44dc3778dd3854645ac252c22f04310e9604580cc818301e41328041074a03bc07480f319da345467b8cad1f560c940bd80c0874b01e41328041074a3c1c67684a50e433ba49028d750e4205fc703404580b61f7402280fd0b8d129613284a502ee482c6ba8721a2a2481c77944a584ca07249058d75212e481c1bd8ef31e0a08d410c82d323410e9603c826500820e943908fa51ba6345467b832506da12926e9c26522a2374c9038f809ba709948a88dd29f4b024c3814721839215043908d15060e3302390c26522a21c846e9c1c9060e481c7114541812605dc0be923f1c8e09940e4832503420874395875f212e0d8c1bd834705a63902060c0c1035d0e961d28079039215044accd1502ca03fc6604541874a01e40e491251b72059407f8d4c874b010403c826503920e942a08959240a1c0a2a0c3a500f209940e4854112b33454656832501160874394914b0746)) (q (ReplayFast.packedGroup 6 0x25c0998d5e87db34343a58cd887c704e4696439b8a8a3c62173c2650f2d0aa60208077008a0aa41738cc11a1a054494a42e7808201dc132920705ce381c16ccef305b244946ba42e78082011403b82a905ce0dae892928285cf481c07991251f1e09941d542a984ca0aa4676920724160f9c7798d7502ee4542154c37b01e609940e482a9198207040bb929712b10aa6079920724163aa41f3817702d2086e6dc91511f0105a60b2816901fe45446a64115839234ac78b81151cbd078e2fc82a8822b03cc9058ea91b9a0c1c80f4077808a01dc68181151e4a051c71241b185ce0bc40b1c39b0732199208ac0771a060114712814f230d03060438267226102be0438267064a44ba03bc041008a481c7b881c701de3bdc71280ff00ee3c940a4813302f23e4474c816523b23e5203bc041240e3dc47128ef7038e03bc8928d95060e3e541bc9234808b030402280771a0a036406e92991e5501e688f81fa80ef0114060804100ee3cac06992051b3501de06080cf2416010475480451dfe482c6cd8e2b02fa030405980cf00f20104057920700ed02be7df817d06f63ee416992071ee607140b181f9226a1b9a022c0c1016a02cc06780790082011406c80dd01a202bc7748f171aea381c0458039022a09d41bc87db254e3c4c361807308323c6a08acf07007207243788f0505a647d438d8723222a45ac3b186cb043201cc1178405022a07040c681b11f520aa20d8c27722b63c743148f1b0b16183208ac3630e7502be060804501a2036405880b3019e01e402080af1b0e353407f81151b720de413a81c91f1e05dc8cc832106c20b3c2524115839205940bb91eb074502be060804500f201040d882750116037406c81c9015e02cc067805b022a386c7ae80ff0072078c93c92390fb63d8c7aa859122ce1f3438d822f0d620e247a7805324bd078e01c827506ea3d840f1808b08321f6c7aa41e3a55a01ca08ac275011603740e480b3019e0de495386c30dce1c4c1f1836b007201cc08a81e3099e018468341e384ea02cc1bc92a701fe1b9c0f181770945078e1bc80cf0381045607f83ed02c6086c0bb811503c608bc1d880a500a640ba1b5c2750116397c7208fed0fb649c47118e551be200ec91c80731cca10342c88e4f0f9a014c1b543e3811615041f146ada45a0f522a0c27506f20aac32086430bd221bc06643e3a49a0de47d28eca8363030402280d900f2072405780b300b606c47a28e1b064a03fc01c821d0e5245e48be8015070e01cc8b3840507c616141ff8f548363030402280dd015e02cc06780790082150438c87cf01fe00e449581b100a20b320d8c0b3019e06c48e69191014a1ab47c0492b8392016c192821d0e5245e48be801500e647d48b38387080a0f8c169858507fe40123e7c1c91c8e1cd47204719819e02cc06e85410de30dec841824d0c860ab2096c1c9064a04b410e82cf234115060e4901f1cbe0c9407f821d02ca1ca40bb917d23ea0b4c8f5900a808b030403c8041008a33b406792051aea035c0698f171dd204be904807f1de610e411a8f1325863c6a022c0c100f20104022812e83630934945404584ea072405880b3008a06c4660923f195a03fc06b80d3233234ac67b832106f20d8416791df0de106c613a80b10166150438183eb240e1c640698d8f02c61b9c88b92a70e120d8c0d847199b0e0b6479046fb8df6034c0708dcc8df7361c06b8f5c8a830de49419096808b09d405a80b3019e022c8928cc10a821cbc67b80e11a560114686927119b248e43ed8d2f24ea348a022c0cf016602c42a08cf701fe07248cc832104ea0dd4926919319b233fc02282cf06c11bc605a80b3019e1ca43e48219045e0aa43148641251d150613a83791fda33fc95386e70de2058a0aec7c70f361482097c0790392030405980cf008205744ac812f240a100e1f580ff02ca36e40698f4487d7386c0698d4c825f01e40e480410182033c059815d12b204bc905920707570e8c7238db905b23e021d1c1c9064a1c641f5412f80f2072402080c1019e02cc0ae8959025e0dec05980cf0746482c904807682bf12fc155407782be24ac03b82a28747072468a8cd9064a0e8c8c4821c82bb057420181c907560c9410e872922fa47d416986fa880705743cb81770a82425c1b19125080636e23cbc1c91a2a343439ac3250e330b4c8ea46ad845e086a0aec15d0e06481439743ab9c8e05e47a2415d82ee47aa088c73504710306060804100f205747158eff01fe00e403686c5222e044401c806d0d8a1c540bb817d1b3603a41d59191014a3dcc1178551838a077a269c0f303810f9e07991ea874b07148e28315a23e07e20aec0c10082057413a8d0501de0e9418a82a3055617ec90c43a782fa38aa18aceff1b360d8c1bc8f2b033205ec0d6870b0dd6481c71581631ee50b8615982c682bb03040208d05074a0574077805f1fe105760608d9b1f7e01e4020815d1f720b4c77f82771fa60b8418a8f7324123cac0bd8367031e271a18ac1a104d6021402d81c503f21c7c88a909d21460e8c24b849d1d423f347e3843924850b867df8fb906c60b84169826b038a0c540fc43a5a24a34120b1c0ff094505760778eff1c5648146cd817d02ba057c15182ab0bf6058c170d2071ee5058e0ee825682bf03bc13b9235031e275c2f485f50bde) (q (ReplayFast.packedGroup 6 0xf1427a475981e642523a5c4bf0a8d1cd632f857d0af601541c983d48e5f0f2c2c0472b8f1a1d42394c5550bc91c9e0de837e8e43156401947198f361e3427047178ab2155c0194713852e47b20ddc1bb01991bfe14e83808df715542be46f9853a1922373c2b506aa1a9419b827d0c4d1b8e26280cc8daf15342ea46cf8bf61a6a358c4cd0a49182602d877322ba44548b0800b03f51506044849b0f49133e04580e7019911061c784332131100e02980a687db0c941a743eb88b6117c1c8849087c70e2c20c83ab87e247ec03843a984c609bc6d043a7837641821d1c0f501990e6e01f805901a60d1c3ee836ba2821b3a1a3c17f012d0c1e1308369068d0b9e01e80db084a01c216cc55b0bc9086e130836921461d841a341e38a56065a0efc03d081a0fc40d8d1fb00dd06ae6c384691e9d0636294816f0036029a0b4c04b014d0596010816e82bf042415a8172825f068c16e8122825b07cc15b82c880ef109c34485c880d317c430440458462071c8a74041808201140348f8d00ee341409691831e5504b603b8d05237a38aa08ac053244d01de03b8f2b01de38ac8468133003646c47504077822a3f3403b80d70eb1045677f92071ee643ec7e1804901de0714042805b24163aa4715807f1f7e03fc21c826b1fa23f1c2c68389231a07ea03bceff1f9a03bc02f808500b6482c8478d9b1d52006401a804f074e3efc7e1826b034211a404c86cf0f4a125c8498fd280d30114020807702be033c08a80d901ba01a4068812d1dd23d746c3808b025e3cf40a084cf1d1a06347a2412f84ca072402d8ee90dae386c0a78f5f025e1be47a2412f81fe021c1928165043a05dc39491910e2e005479081df045e029400d805303624a6c7a7412d825e04b40b48f05029a381a0b4c12d03c64a8c1d1854502d1063613a86fc82d3099435887cf099e053c806412d825a381c0a7839a825b05a42a2812d1a9a053c6e7412d84ca49340968e47029e40820b4c545055104be6e68541025e3b2c09a8e5e825f3c5c132924d025a407a08ac15f008204540978ced1dd2017c06991131ae904be08a815f00ee0114020812f04ca072402d83ed240e06340d58439088205a489283eb0292086a0d5c0cf00fd063687d920700be033c04391130e060fac0c7908d00fe100c07f803504ea0dd415182ab045e190432184b5043217a42c187291486289c5058015075206ac7a7412f822a057c03b804500821bec13281c9224a0fb208ac07704ca010408a8ced1c0e481c16c41158a7a057c06780770082045406b812f04ea0de40e0852b031a1b8c656418d819e0de41b581c0825f010403b812f04ca0b9c90383ab00ee04bc89282e6825f057c03b818d019e33b49058d7501ae04bc78b418d8082057c0678077039206348f581770a5649344ac920b032906360c6815f019e01dc0e4804500820c1c2a283e287cf110403f430799b237c437f920b1d520c1c75d43e382020f8c1f381650dce3aa4696813919810f9e0bb83e68dcf391c09c902087c7024c90583e30dcd06360af8041031a069407086fb240a34aa0c6c71302be010429d818c8e27057c03b80450082063408a80d70dce1bfc09c8d2d2416373a37fcfef19b11b9e660920b1a99063667b92050df5057e022815f031a1b9c77481471c0d06c621b872d03624262373c18d0082011403b86e702bd158e2b1923c8de316542cd86648dcf1b9c3788147029e14e47af46f19c36055429c8e608dcf016c0e482650de21b5c37386f9a22245bc082833c8dcf3eac37380af0dae018437c8147060e3d746c38497011603a48498f628df31b5c0308e5f092e39948d88277004e47bc39346f18de205340a38f3c8de3471c70d46e79c8e051c7a246d78dae3a340a38df08daf04d409d8e1a831b057c022818d1c0e053c29d8f188d633fec0ac9020831b01040228077031a057a252c5650cc9063629e818c85530aa409a814f1d990aa66f881431cc10636079818d05520de40e0852b094a06522a0ce5f029a402a252c1e3074709d404586fc83c7078c758814d1be10aa60c6826505520e8c0c682a9094a072413280f3038205dc0b280ff0f9d12960e48265064a0874395875f03420d8c1a382cf05a64874720872d01fe006c37f42a99ff6053472341e3828204d4720418d81e60dec0e0852b032a03cc1bd818d04ea070429586e2831b03cc0c6928323d506361bd80f3031a006c01a805303c6407c7239015026a107c75d80710e5a1b0c167913523e9078e13281c9064a068410e87290e5607048be9139094a04b490f418d86f603cc13281c900b60aa48f5818d0d3609340f180a8894b0b748fa42a984ee0aa4723814f0df10aa60d080af0dfe03fc72f84971cc9057e03b82650392011402082a902be0fb467644a38a5e1a6a1f6ccf703323304397814902660fb44ac415f80ee099402280410946057c390421b9b0e3c847b08f55046a4b0a0afd20704ca07240af84a482d3390479e814b2019057e90380ef00be444c03f870302d2086c13a837502bd128e020807709460112267c26503921cd2251c2650e42481c13281c900b6128c252d1250e0612948a88e231e4205247bf44a59a9a36c40a48d868947481c077805f010e444c8468703003200d40b4821b04ea0dd48ec82a3208208bc10c916b236646b436b929f24fe) (ReplayFast.packedGroup 6 0x225c294853f11d6234c40b811f10fd225e47b838d011623ac46f88d3102e0254087811f1a6d22561a0867506fe14ec349489385620ca43a8878d0cea1a4c475851711be205c438c10f1fdd17a6778882d0bd235941c6888b108a21c447a888b1de22114064808f005202340b0888f11f6085477d8e7505ae081477a488f8a5248ca438c38d01920244045808f0052023446c8095111e085447d88f502c221c410688918ab6187c2f6488f8116023c0468fed1ad11d2633d87488fd7023404588711dba1fac16b8dfd1bc121fe43f8d6108c6357243fc46508ce3b12432c0c900520812416c5e9113a35941c68893105a210e28b9086905b3bc4416816110fe0244045802b0032023c0468891108614a444780951ad2085444b8069112a0f6c896484391223bc4416816110fe030c00c808d108619d4349851b100a01ec0878cb7028237822f4d0971de217a4416889302c2022c047808d0d4e226c4748897042a35a404a888f10b714a481148438116023c0468efb1ada085404a88972466223a2f4c38d1aca425c2f48ef110523bc46c7901f0bde17e442d45e9a12e3bc442188291aca0e342f486a7204621e22f4c6a701920244045802b011e00a4046886511ae23cc04a81611ad221c410a820d11f2187c2ad8f3d0bd12196474885b90b6359c770821510c9359e064808b0052023404a820510e123de048808f00d2022c01580190be64332474c5ef1c29210e84b8ef10a52210c414821510b62196048808b011e02546cd845510c9210e84b8ef10a521a6442148719ada355c16b8d6690870244045802b0032023c04686a710e2210c47c88e911e6235c0348161012a0f6c47b912d876635c2438ce1510e1449e04a8d6ea22f0ecc3e9c7d322271e4426f510b8f221f4a877c5f70d35425e43f8d65071a221c046880106223bc441581611cf2047c4424d65863a21f46b29096a04717e481150cd891e123425983d8a12f425c4234fd99afa38041928fd8a12f3f4c80f50418a2a13b27e9c08b011e0a747e94d659aca213a80cc49b1dfb18443d190a29acb0e347788d65105235f44148377219a3bf26b7cd571ace0b746b74fd9811602347ec8e009bfb05fc7394d659aca3bc410a8699045e37f480c8ee09bfb1a64117808b011a406442088210a4e14a447388d5021e025469c4d65871a0c7443e822f1bfa0dec1bb90ef1dfa085482090971ac93bf60648029040a023c0468e751dea3bf416e884ca1df3bc441490cd82c2219284bc69b01220064047802903e601a42fb86a711f14106045808d046a08c46b550238122022c25c848c9bfb3bc434d8dfd105235f410a8871045e032406180910032023c01480690bde17cc0f982a72046216a707c54d0ad937f67788dfd107a23c410a8d7c9bfb0c7443e8ef10d3608bc06480c301220064047802900d217bc2f981f3054e41044694d7d811e37f46be817b02fa383a6becdfd0116023c6a081791af9410643290230d4e210a811c08b011e02340b080951aca35ac1188d68a03f1a9c43c4ee19dc2210280cc0910032023c01480690bd607cc80ac6610595402e22a85d0a00b11542904ffb9bc234dc0bd8de29fe319cc8774fef899614142704fed82c223d27dfc673023e141408784fb219a13827c6c21508aa3e347df4ef18a563bc27c6cea105ba3e32778c08b011a064e0de81929ddf153410a84550ba93596045808f011a359477782331de13f6676e82dd1bc239cc0bf8d569dbb022c0468edd1bf605fc6b34fd38bf609527dcc215065a174c7d5c7c30ea53b7e3d6856a9bfb022c047808d1ad23b7c0bf8dfc87c712641f14ee182c223c270ac091011e44fa700c08b011a36067008fab1c2a05f46c047458e9e1d12700ce011dc51fae045808d1dc235b40bf8dfe8d7f1afc3f54d7782fe05e46bb4e019c0205fc6b74fab82f205ec6a34fa582fa362a7cac27903a6081a7c9d12102453e460e590f523153e3e1398f829f13014c054465395862ac41d78aa089f3193c32984f883b307640ed86649f0b021c12e90a29f07072c1034f8189360e2c2c883f69b73118c2348db89eff0ccc0b94f798a5211d434d4f7381e603327b8c271047a3d8e0e682249db316fc2dd8c229d4716d42dc85b1183939be2a6856e9c5f01548944df988ca118c6a442a98f1a1f020d8c1b107dd053e1548df9026a053c76c85cd1d4537e671781431bca17346fc4e2f9c5e17347374f4f9aa2050c69b4f3d8bda17cc22c4f2581ea039c6a74f2188ca026278ec233012e46548cf4f1788aa35d2783c59f04193c160cf810102cd183e2e6860e9dff023c13d80cc9def42ac85685f30bcd3bce07e81011a713aa608490f69d3701648a44e99a3ae467a74ac2331ccb07248cf4e4780aa00ca720c55d1c4b19fc33240a1853618040508254843309740e382310431388e24e858907e1374e31982929ba3040c3964dcf866609ec1b04dcd866642fa156c24d01d202a2152c2ad018e0a926e0c35105760cda051c5310146065a6d8c3851a0e151a16acf9305aa3a6a6cac54b0ad9363e293869a9a5f149c2764185a1da0612696c5ef0d35340e2ff869a8f5715ac3d587c099ff17dc32643dd8ab2079c2be43d387a6007c1ee4cf781d602a2676c39107a93306330858092b30ad419e492b8f161ea42b5865309bd1f3e0f682ca8f2f))))) (q (q (q (ReplayFast.packedGroup 6 0x349c8b78cf50266066c092914b0e160634692853f2392034c65551c98a7e017c032806119ae066c09981af02fe32ae9138caa831b017c032806119ae066c07e8133024a452c38580c5002e03840d7817702fe05e46558ceb014e02940c69088a36f05fc0698098a2df017c0328ce30a76349a671c05f00ca018466b81391025206602f80651032349467187cb1a4d348e01280170a4e477a671c05f00ca45440308cd719c604cc29d8cf499c720648db85270a2e017c03288191a4a101434d91c9101a129c411916f19c634642318d22a39320942fc9222a36f101491e8529245e46dc34d481d82fe472240cc05f00ca018466b91510a7a33d4099923b00be01946948d0b103a20943468517247a12e441185b70b7a206291ec811080a019402f8025002e20341ea83ad1a312076032805f1a5216e42e0881d1f7e208a91dc05f00ca349c2838501104a204429a868f0cb613ba91cc65f09e548be032805f246a48bc68c5235a30634842038d32a45f349420e8d28a44f1a6c8ecc0c50902476426351838822460a3ebc2dd0fad1ba609d86e8a37b46f481452258bee2252911c6a71045487e2088cc6a43b0284345521b81b6097c3d28e9b0d86000c0365219882a108468c5193a32633128f5c419082e39b28d0c06500be47dc8f5442da34240ac216902ca343108c8d05215881a106420b9038a41745bc34d520583921fc28fbc4170832104c827516784ca459a8f7c0c508f645bc26351ed834647828f5d0a91a6a019402f90a9081e34ca8efc52907a9477669484091a41476600b86cf19ed475e8d48d26a3ab11ec84051cd827e471e0cd81b49a57187c3524caf9a56119c65751bd885640b28dbc025002e0f642fe83d4a36717f483a51a99a3e102c69a51a1884a411a8ccc2dd203546568ca84290856411a8cad043085a41128a8d15100ca465472b806500be32fc2158e5aa32b454402f8065197e396c21685391cb145468a884130832105c73685391cd1454602f915123271054663515180be331429c91511985463634586b30fc1462627b8812a30f1dc48ae909d22c20024092518388163472773c5530af916ae13591e08b4f16ac32c85a69ae735cc773817d1b0935ce0bf81791ae545ce03280611d1604d470c516f804a005c2fc85f707ad3efe33d8fbe99c700948ad4ca5994632e4650817b196d328e6518ca502fa338a651c17f02f2328a8adc5f90bde11728acc06500be342c2088d12a2a3019402f8cc7082232fa1d5c013000a0eaa8a7c6a306114526032806100be337c2088cd6a27f019402f8cfd082233d2898c5f70af544be2a5856aa25b0a741c2509780c2017c84b431b8cf20c6c34841f7a38a1b0c0fb87a49dbb19e418c8edc83bf0e240ef50d59996051467950979c26425c86a8cbd21d704f465a50d580c2017c0a490cd8266334284bc0611c26017c6658cb9026e33ca709ce1302a604ec0a38de89c27425c70981411bc5425e09a814d1d0d421e0ff86f30255408e0a681351d653fb609d81471be53efe03280630c3616aa78ec4191da53b1676283d89033207476288189df70d541c04ef5903a20241f488129dc317fc0f68cc1058d3b76031806105660c12762c06500c63abe2a985a89d3f018c030835705fd3856846801d040937f6364877108260fbc003806e9bdb17842f185a2860f06741834de584be1fc26e0c14124451ae635c81fa91ef23dc1164d6d871210241f74d67838a357613681fa99db49ec3c147cd80961f3266ac55b0bd933361c884588e0319f435246d583aa081210bc3250466085c0b38003001e333210bc701227246cc36a8217000a025a666c25d1e3932060cf8101025531f61bb833697930e7c3324b8b84ca07fa47cc1070e5923be0d1812a8f9b039403d428b811217340e487f103f61f34391828b0ec61832476c5dd073e11723cfc7c30f3919461f590908c9f46c418440a18cd219ac33686670ca2193c35386a901421f143cf8b53179223b44778c7d06ae1a9463986250c3e148c29080cd1902056c22a8c3b218a28dc0b08b8b11ef0aec19c40a196a62f2447688ef18fa0d5c3528c730c0a189430f80cd190217442e98455041e30ec0508b1d042a37045c548f380c246c401380cc91d7018c10380290199237e158816121a9060e875818290cb025443248d7a46e1122469c4d507ad226e1d888978a9a15aa44ac5530af52216235877d0f5d220e2be857b00aa33b23d5c54d0f56174243cc2b9059521b61dc83c9006521960c390ed09c5215e00d9214907f014c056483b9aca20ec3488675107701047e988790d4e21f241cc0411fa621e441c883b0b6a21b241dc8391aca21f443685b70d2e215a41cc67b00823f4c43c86a71aca1a4443e482d8116023c2ff81ed04ad01e603c80708083010442748018c3619122f4c10f1ff501066b2882d1de217a40208885210e20ac28b888310021fae2658fbe80833594778838d008220ec3f58841042a421c0618019011e146c3fc807b023e379474f814d19991fae41d80c3012200ac00c808f00d219d441f86930a2e146c41c87f9106a01ec1ec811f076237b466a814d1d5d01066b28865071a01040b090870a761faa449c215023e39d2020cd6510ca0244047808d112a224c10a804111e219d434985170a3602440478069071a022c015801907b2) (ReplayFast.packedGroup 6 0x117a8fbc3c1112947be18191ed820605ba785c5531e15477e07b82aa9e1719dc2d147cb9e161f2a86ec4cd0d62437426f51d181c647422c9c3e90b2547663e387c10ba947261d890b8a217152c88541ef83de16028dfc4b50782111a8dec7c70f8146de3ab832ca36b074c13c822ca35310dc2d3421784c2085a060c1a1018102be0d080ae9bfb03746fe4dd381c6374a1f6c26707d9428606e90a09e53127c7944e1584e638528c1c419230510b690a842c8aa300ec2a84ed98b623b628d0c2751ee50d1e01f8346a33317e491047ed81be1fb23efc1470fbd41062939040a32b00fc8db5189820646c28b9c5af1b293c1e1408f068df717dc37d47dd80b21f728b7c2b5066d1ca62f88728a187177c861507184f241c28acc5910755454613e80cca2930ccc1c0513f8a2a151a88dc1cb040942f628d90e486030aec18050a986ae1c0284bc27304151dbe3b78001001a06c2842c1cb0411408e22c80689f9319842d44fb18aaa17c42be4f3d9e7a179a7d2c0db07553e8e33183049f3f0dec6e24f87856a0ce21f9c38907e53bb607580aa8dbb08c436e46b984fa178431343ab87561ae25c5c1c9171539be1d98e6e887b10f47d28eec9e9b149c277415182a232d27a1c9b313120ecc4cb4ec78b7a3b1a79dc5bd0b6e17046494f29882601f2791c67f0aa6168a78ecaaf0b6a2aa2785cf0b21513c5607782aa8f973c2c69987cb1a693c2e8fb91949deb2a9c763c5c115d13b161d983b1153d3a8e2d785bd0b76309274ccc1f1d46306274bc10b21ed05a6072816893c7278c4f483b313c93a560e681f29ccb19949168de58abe00ca1dac1d321790126024841d0ad20ed26e2c0f303820a8c1558d798a561b3a6aec5a70b460bf43964d2384e6081a67cc26101c633d631c90849957014c0524823998a05046fa481da1fe063600f909882cb16446ae403980c200e40b2818d103a105c20c8ed6903b018402f8cdd082a337a406c531032d063629c806100be05940c6914919b5063601c816500c2104c78e41658072203420684130832063481b853902c906260c480a6901b06340b2803900be14e491a4803899a137a0c6c80302ca454402f881d031a04d429d853919f106360b2880d0a2e06340b2880d0d1a101401c8025002e208a40ed151026605940c68039080a009400b881d0d1a145c411cec51de920768a88133101b209401c84051dea3efc9114803880a454440181331a46207440684a72416208a40ec40522a2200c0998d2301c2066c01c84110826017c230881d195632ca40ec03f1039338e0e28de4900700e40b284130a7644fa3fbc53f0d351ba60cd80df1d351b4e1678dce8a6b103481b437389b219920b2c03923420dcc01c8419081a105c81c840502c910f60bf81791af10dce8a88373007204e48c4437380be0dcc01c8405087a017c01c84051a62101c68f8d230a8d0dce1b98038887b05948d443738a7a46820c6d15100be1fec0c68373026a04e46884373831a00e4030805f19a2105c75a418da2a21fec84b805f007201840c68cd108261514811418d80be1fec8a88135212e15148ac8d0e82cb47bc691869a8073059401c818d00ca14f48ca41658a7600e2068c25f23d901f68de841f084a411201cc18d22a2019403e8f3b02ca3cbc01c80d1049a0dcc062801723f2029a1b9c0d1049a019434d847f090614d2068c065018a005c05483731eb100e6032917300723614068843d0dd21b4c04b822f00ca018474580631e46032c06282a3062e0dd440182dd1e851ba60328d8501a245cc01c92648a6b3d3420f8f56887b01946c280d100c23a2c0318f2322e600e40bb8d73087a3d0c0d185aa887b00840b983210196031403283751efe3ca48da806300ca3c8c0e4826501a249648cf4165a2a20194030807d1d1603f40318f23031a45cc01091bf04be1b0c8c09141025e3d0c0b28177087a36146b98f7f02e63ca41908e94887b45440c6807d00ca05940bb917300c63c8c8df86cb0e82097c06d80c5002e0294117923086e710ac2128f5708fa3d320b2c06500c23a2c07e917300c610f4791407da2a20634032806300c203640a3853502ca01f4374819b1d2e3a9c8df86c90e1a0dcc0db46e9831a454406c803900ca01843fb86e91d8d1fde0c69151028e03640328063085606bc38591790fee46fc7d147f780ca3faa03ec07d031a10ac0b29151028e036401c87f701fa066c88d81ae8fef01940308ec880fb1fdc0b28535031a4544032806300c2401c7cf8ec701fa01f41b183752332467203ec06100ca3b1c07e814701b200e420280cb018a009400b82a301464114212902900da0f5436284db00f91fde0b2818d22a2051c3fb41658a6a06348a8814701b20314032806300c2008400b817702fe05e40b28f9f1d8e371478a819b014a05cc117832119c6464411f8f871f9247140e282651d31338e0108173064201840328ec700c63e7c7f48cf5237e4784361901b23023dfc7328fc882cb45440bb818d083e05946714cf580ca008412f826b04ca3f747bf8fb099c705e40bb8065018a005c6b98f0b014e120c655c4850d35206687b818e8a6b06348a88147080a420429a881923b2065c3fb481982ee00840329151103205bc6b9481982ee031400b80a70a521014913418d80ca017c8a8840500c2335c07e881919c6)) (q (ReplayFast.packedGroup 6 0x42f685e90dd013e4c4c95f8501930214044d250bda17a4d244b786ab137d4d2e58d8b1f0a0a24fa9a4c09f21ba42f495fd3130a0a320c3558bca804b4afc9648024a5e34bc43d353478f0e12aa9a2cb9f165a047c4af53418a560efc27a533f8cb613b299bd3370a564c9c999409f8a560ad4165809f037a065c02881f3039a4c6e1aa83368a3316cc64e409f813e14649a052f9897e112a28cc919056a0b2499f8f4d0cb64be428c931aa68716fc2dd8aaca683027c86ec2b505960b24964852b0d36180c99f84f5079a11ec2a390dd26354cfe15a82c90a2e4c6a86ed0dd03e6008c0dd533d8fc61a2a04fc2b5013e0d5419b81bd070209c411381cd05954cee2688c56a67313342658c72a66f008c113409f856a027a19ec11f1d69027e99b809f0d522a3c54c8a93067a24645465337a66a027a580c6a90d4e2c0299ac6a7265b1aa454d5315899a132c5e0526d876649b204fc2b5013d4c2e32e868ea5e3134435945938c0e164a958c6030d35232e26593072615193e268930a8adf0ec42de928e813f4b24295856f037a0d541c0833704e2089c011809f0d364324301409f837a033404f880c8adf15bc33a864f11964cbc9588af30cea0cf461e931502b619f433a932ca56319d456548cb8cea2b82455d0d122e5193e33a846111964cbc33e88ab0d56193a455c67512322bd2327cbcb16624c540ad930b12dd15be455856f15c24cbc32792f102b64cdc9589334a66f0ecc9985335987a4cb65a2930b131549b61d88bf48c9f2b849978c5925624bc45a6815b261626622b7c56f0c9e13342688abe8c9f49b4978815b265a193c93d933189be4b9697287888c9f49b4978815b067a193c55985230f361e3440183b116664c2c4b8532d8c9e248c55f930b14dd15be2b78ac12607132c566456fa4da2b049948add09be1e3c3d6854d260615ba994c3b3266122ae4559328a6570d7430e86a4a6534b2495f802526520d6c9765313977e1aac63748cb97a61aac98948aba57e4b24012852b05a222ac35592b30046005c02f806526564cb418588ca91574acc011801700be0194995932d11560c2c01c53338376151a998c3b117d54cbe26684d118b14cb60f982c6a657146c259844aa653430c35252b3a592437416581cf03e6007c02a845f2651009632d84d9004a48b41ce932906ba4acc19b53298a564c9c244809f01994c9e25d80cc8f3f1e7c83550f3839a43ca992d0c907094c8e31c91709bcb15746f2529da53a00ca990c3bb09e54c7e02a83d7263b00c40f9531ba5620c7a98cc44f0a414c5e30d86471a0e191298ac2b521660b2a989cc8f12323102988c7990a454c3e071863304c645c2986c7a92606383a985c673023e444a984c3b307622fca94cd0e50f5e13fc3c88802a2274a8c29146c18d821e9a737c3b30996444c737430185764a6418052bf805a4afa983c15b032119e633c930586321a42981c1dd05954c062a685d2a5474a8c27d52ff9792117a97ec79f0ba14bee03280cca4eb00c426c50dd86ba43a413e916e867b11541d9880321ba1e3c0ad87c324ea0cf297cc52f09ea0b2c02a92f7a45a0f5a5a4cb491322047c62852f1a52e0cf401692f0a5eb19349038446a5e7058c91b52f1806213640ec52efa5de3982910c3b3100648842b852ef9d9a04cc7af52ed863e0b22975c2810da94ba633d86a4a5cf0c7487348cb8072232a972d0db0a454b8e0f882caa5c34b540298194a5bf0f242bf464f86b6193a96ec1cb0b51432e1aa90caa1730eb485c50d3a1a641aa96dc1cd25694b662a9857ea5af17dc2c1446b88d61dee3bd878ea5ab06440ca80e701514b4e22a90dca5a3133483552cf803a00c41ea4e258aa63892966cac50b722a82404c03910114b2e2e0892ca59302340149296a58f153c30385d2a58709c407482a686770234047833aa57f05b494b52b1a55605b48d892b085830b041618032a57b02340458194a1970cec19c808f0cba432a95dc35506fd4ae622f848ea56b09c411350cb86aa432c19d92b384fa1a92958c2bb06b619f494c8308a1870cdc8618664a55f06e41c0420184024ab684c85a8a3ef17f48fb464f8cf20aec19b8339076a05b432752ab85760d6c19c52a985760d6c19b52a78cf63992952c39108b94a8e3ca879aa5434a842dd85c118354a8664a85bf184d4a7e1398646a53b19fc94dc55f0cc94a661da8336a52f0cf419c827b044d4a562fc92808843109c210841520511f163e2877d012a11b41d084f28df317ec37c528f912e444e88987aea51b133463ac4cb18e94a2e33890d2a50b0ecc86e52838cba1a4293fc7a30ee549f610285aca4f70ecc1d88bf092570ecc49552798972116a93bc4bf0c9538560778e14a4eb083c36b52738f721dca92ad2550f5d1c8627f90e4879f160c2be83cf0e4122ee01c88baa35746ac3265271896a1912937c30b21cd49b628d868ea4cb01440564bc9873a2f22931c09508d9497e25f8644a4bb0aec1a88338a4b70144053525981d6029a92ac79109c9494e1d990b6a4a30e5c22e4dd9873a117a6d7cdd91b5e18e46ef52438cee16b291fc5b915c548f62dd85bd185148ee29683cd09e548d63aa832ca4631f0c36b44b7896e0332917c39f08bd489e3898648a447138c910c7910f5d482e13e920aa42b19ec2d646b182c21ac2905c22d0062) (q (ReplayFast.packedGroup 6 0x17e4589809517e9069e0bb81a5256a069a412d3d702f605fc0d285270a8e110487585150a2e15cc34d817701263fb441292b49fdb05ec0bf90eb231237ec6ffccbf243e330a6fdc13b1fda1a1e2098dee8ae7149c34d81a50a4e151c274851509fe11040bf817b02ee4f5c04986872226069c0b780212569069e6ff81a7088206947028e09196e4f9c8d88131005a00bc08293f306ae19f41768665245e36046fd85730aca381c135858521414fae00d93e2a22720240bf817b02ee034c04981a506c64ad465b90eb006e25d403789770cd61b2426891130e1a471a95ac17102de0d549f6802d05860cdc9f9808d256a4faa9f9c02f003617cc2f883d6a1d738147048413196d1a1e0bf817b02ee069434390eb02e238329f8c2b1065543ae18592ba9bff4fc487591891bfd4fc6185815321d6462465b53efa3e245ba9f6c5ff0c024fb41eb802f02dd4fb600d816ea7d703e41a98380a75305248754cbba752333c65d53e98e821fb29f3cde1027632da875c1a51c2643ac65e438385f20bb41c153d7834a149c02793d701e2151c28a90fea7cb021c0428d68a20f098c8838dd2822703f40894e2d9c5a119471553e3805e0f5a9f0c13327bd1ade6a38d371a7234fc35b8d40a7bf245c35389148227066c099817f007e044c0da46ed83361bb409153dd826604f46a253d7834a149c9eb53dba1f6151a9ecc25d05254f5e02790fb00f610fc2a343e781e20f9a9eac0e1035d4f4e0e9827904094f4688d93cf809a4f36063908c855703bc13982aaa7970e5c91b47bb8b16359c39187bb0b894f2600680130fe14f1e20784a8a74f17c49d353c58bf6094a9e1c28104154f0630d85a2a697124c2554801897e200249ac93526954efe18b90f4a77b0c5c17053bb80aa36723aac7550a453e9612f8fa4a39f015c8e753b9a6de42fa024c46300914ede16b91f49adb125427b8d6ca76b03c49d9c05f01994ec61cb90ab1dee156c91b53af811e09e406653ad89320e2c1f753ab886249a20edc229044a076c2f2436ba32a0dac3ee53a9828e04ec6f353a78aaa179a9d2c6170c8d4e8e30b85e69ffb0b747fe53a181b601c28bdc0d9035a45ec0375361826a04cc67e5279855e1aca905c5fb053a191a8c3c06500c6018433f93610cc20c221f5c45b0bf249e41f551458b3e4d326e9c2631ba50fb60d083ec824b04cc0924f758bde3dd280cc5e124151cbe2fe872e868f034c1a343dd8bfe0f720fbc05b03ed37f604490188fb301648a2421b833a086a1fdc0d907f5122e02c91868913122c34c84888eb716443ad8164824b066c092429b883e00f403741b1827637f4209909d0fb2004400181b0852b0a6c14a80cca73f169c2d2855d21314e760d48180a73719ec31286a4a73317dc9cbd3170e914e562318f64a1db06fc9c64181899a043c27090ed03014e4e352837f27230df49c7c2771ee54e361ac80cca7170d64352827723094e260df838084af096412b829504594db69b682a6891f022c048848ea3af10b48eb53878cb6197408640e581ca02a29c2c557077a15ea9c1c0d5042d333e0a38133199d2306285851311814e062ce8664a6ff06f40f153618cfe16a29a8c3d126a1492626b90f6a23307c49b050dd86222472866c2b31c810bc617886649f6b085411c4cf3a1ba140c2868b9e997b384c67990cd1979044e88c81129ef70ef426a84f29eeb18542f34d9d812249226c8cd911f6a36ac11a8f7a9b23364411882371b3936466c882331ee94df606180c905454dee1388228a6db09c413b85e68df74db437d537984e208929bbc21506514dd602790fea6e717dc2be5371839a08aa9b7c2b50591208e1bb8f86829b208c0a6813719b94db62fb855511061ca2924c39100653c3e7878e1f198a04ec6fa412581fa04927f2c29d04b13c3e7878cdd028e3a42787c133026a33ea729cf531a3e3f9472992491e1d4dae14e825307024da613d822c8e6b17dc39a5367873a11629b2d1b106094d8e25c8cf6a35f09fc1034f9981fe3e648d783ec8e5315542fb87290bd607349aa4c75a65e31d46305361a6a60b229afc67f269e19929aec7bd0ba54d6e1829359820e1992685c4110856342a9abc57d0cc20b1a9aac5eb0c3208929a9c2b7057200ca9a8c3bd25914d3e15e934ea4c3014c930534f857e00ca42ac03910a94d361408206a66f3f5c81383251e3d0a2e136828aa437016c90d5313859a0b2c159831ea59321e416582b7006525962878964885f129c217476f80ba1dba959ca9d1e3b29dc186892e92370c4c187891a989f3c7455640af839202ba4cdc1bb019a02740f1435386a603324b2d2c9177d143e28785030a1e14444b245018a02140c288899a802f027c27f8017037a3bc41aa838122de09c499b4bb78cea0c743494017802e2edc04f49a1a626140c28889a0976f13fc959498f8a16265a287cbb70a16258a280c98f0a16313a012c0250a02143c2828c0ea69331bc4df850519054b265e5850512dd4ace15d92c925520d6c380827d266d005e48c92b3002d26362868513131924de9a48b090a2624da9a4c5070a1624c258bc6a9173d24d649a85030a2224da49acb170a1624d2989cc550a162652959c681217943765ce8507176d42f615a92ec804b31644cc85091805005e15a90dd004a42f433a92b30046005c95fc1f30595) (ReplayFast.packedGroup 6 0x214a381c2150e051286250880f8bee363a381c0910116023c04680951b3635a422a8161114d1286716913312b220b4250883d110e22946be44a1a266216c00c89590186024404784a10ff220bc41b88411056115410a8e2b1e56051c8468d0489432564899808b011a35f4381880f0942239c46a88a71112043c04a81611a7112864ac88a308aa296221ec43d0941203e18d808f102e203c22a88211c5a206a381c091011602343818e071dd205fc6ba481f8a2a1d2a40dc81b198a16c440f4e078122022c04687031c0d123e29683cb091d1e5e29385150f2d452628a8f4ca267030c89988f1038122d635486a7116944ce9df8838a03f407c18d483992b220e2883c45525fa1482875c5f924e1434613387d89c0300ac30d8645097e42626b9c60120e93356048808f19a9213e32e86610b451cc67da821526ba1cc203ec41900f920a629d90e4863721f433c831b12b2213a18dc31b11e220a4426885301920c841a183611c02030c0e048f18a564af218dc31b1ae52296452821511e1228e10a88a508aa228a06bc4990716035a6b9c9591075084e6b98212a19f032402083609f9319747e450059a7a15a46a440d780ba035c8af4fffa2ba0fc210bc17b042d3e9e45b86ab11fd2566047808d12b13dd635185a699cf19ec2ad8ce6879f17f41e74f058bfa15ea397c52d079648e43974ee58cf64a6a72cd14904a938b6047809100d107be2ff83d103dd029e07480a683cf15640f3872e9c530ecc44b4e1f86be0332706cfd30081382e07e81269c0b1aa45e14dff837a06426fdc54b1beb43442b54def8d8601b26f0cc010d4e300a23ec47d0805360e0e693ba933b14444ce4d718986193268bc0e3220d34562fa855b0bcd34469e190970c8d343618e83551a1a43a219ac33520c2430a686d3912575340630f85e699ef16b467782f30cc933be13f86d499d70c149ad91b099d30f7c6674ce183aa3382673c61f0b45339600e917e99c309fc179820499bb17fc0f68ee699b717fc2be4cd98cf6187c2d245938b6e164a66bc3db0a2a0f5a146c28d2389334e295816e81cb1a6412a404b80960392668c05119ed090612082a48d8313342a683b30ad611543604ccfa16e132c8674cc989a24012662c55b1ee932fe2fe8582996f14bc2794cb58c2a0b62488cc7f13721414634475b84d607f2344c3690d12055c4b7470f83960be4375c27f04091b6624e9158824b13dc09246af84fa08b2343c52d09e915ce28b868e89b7136c0be81791b05136e6b8817f1dc9084e1098d4a895b007c03d44a19aa2382c0bd8e1e87cb380c0bd8e16842738640bd8e048423352469f8d4b093a07141c484090eb5059e0b38ae915ea16bc57741b78d4e2b9a0b3c16715ce16d457141b38d4e29d20d3c6a7150d059e2d885bb15d90526069817f232a3ffc0db4117807601ba089c113022e04fc09e8d10822f044c668815719b9044e0aa815302763ad204cc02b07ad025e35389ec806f07641124015a7ae06942938015006e052c04b8547196e3c3a04bc015006e052406993d7034e00fc26d83630226045c04185390882059c8c48131236249740168211033206cc384870f0da21d8404c809708c208bc66682131a1e11946864213859e0bac17683e50426345a1f2c4651a2a084e925834d04b609ac1128d00842333ac6738cef00ba125417582ed19d233940ce826b0d5d059e0a480d3012606941b18cdb19ae32f424a8167033a06646698cc906ea023407c8ccf0422336423291950db21e1c25484ad007218cc9208ce084233de46664167807e034c0d987090da202642308465199a336201bc0d3034e005401f84db06c600da08bc4db06c6034c00a803f034e051c01bc1b70e161bac08b4015834a034c9eb81a706c6149c00a85470a2a11041088573006e084c0d987090da202640d285470882024c9bf80370426034c1b181b30e121b4404b81670942395c1f289ce842706640cd90eb23121a1c6f94167845e118401b8057034a151c22080d301060d8c0d987090e0e44cc3d2825b1f4e37ec8c48131236243ac92e802d01f6059c1128213199a38b22b9c52727ae069c0d280150a8e145410884411bfd0846049937f139100569eb809326fe069c00a8211006e0d8c2b98539196e487c6fa8de102aa06648bd4573833604ec8bd42118a7232dc66291eb196a04fc65f843112110056049937f256a0052080c13b1bed0056202926901a64f5c049937f034e020c1b18573033206cc38587090e0e44cc3688e0d197e00dc04c8097045e118402b81990a4e14e465b84ef1cb237bc9b381551e0a040472a89110642114c22880150f4a070c108825b044a38a2706d3d71c1947ae6628cb5232704fc889c4f7121d383629c91eb232532de293853909de135c8d84573880a49a470641a782ee05ec0bf8573080a49a40d39113243e382c20b8e04834f069c9eb817702f605fc65b92b58a72487e293921ea383076485f428da3820a3290fd06109dd444e29c81a69c1b32dc70284191c1939ee0ce8e7aa14303dc2634ffb871612641f84573834e15cc29c8f4c904b19b43358b368ae7069406993d702fe05ec0bb809306c613a426b9061196e382c01b815500de1b2438691cd23623fea0d3c17f02f64f5c04981a50a4e151c28a851709d215cc34d8825130223340d34fed8bf6)))) (q (q (ReplayFast.packedGroup 6 0x401431c83911a9e11bc22e53f381ee353c9f98495092e352c2cf8d54a7e703cc69d80cf010e4fd413393f2a7f70be43969359820a4d629fac0570fe61e9469b8199033a34e46a382f91ba122c62208d50822f03dc6a793f9019e03bc65080f71a9e03cc69d93f51a7e031c08b8d4b1162081a08bc0f31a7603bc650813b0336021c02b80f71a9e033c20981170d8645e43d2927327e709a49f953f9892612549fbcd4d2796352a9fac0870276066c13287f30b56125c9f9cd311a8d4fb609d924f8e5a34da8cfc25d04620a34927919e82531dac8a093ed059e0be41748d371a8a050409453eda0d241646a58585261e0fd29f3c2cf05f2320469b53919aa618e4143849f034a03e49d4843b1a6e35449268d4502ae4e429ebc405019e353c79280f1086e34ec6508d5102ab055403a475ba0c61d6c9e0c4971a9d1d6e131840520c6353c31984af0eb618329d9cd45227634f29d4c0ed1a7603c46a780ef1a8610ec6a98d510c7204fc9c8c92d0c9a1a643a5535d8b16354a9adc05f01de03329a5c2cf05d20be469b93dd226d0d26167832106b6351c1b38348a3db078c8f6530f8826105c6a792fd8a72354295ac321254b05dc0b9529b833a09843d251fb88320fc48fd8074a4e7021c1339160a4e302d405e84950926125c6a58d4d1aaa02449e5938f0c42350a8f9c25f04ca350c8f98d40a4bb02d405e8f2501e6125424984971a86352c6a68d550c424f2a928c39720f1391e9168e46a4730ba46a2521f8c72354a902c19b033234dc8c48d38a3d70be469f51e18b1a354a8e5c0ed1e4a3284899803b22fd465601d83e2a2f7125c6aa50a7839634f40eb91caa117350469e8d4304a208c453041d783ae074c6a081dd01de350c1288231211610d46a9857f200a2982845c031213115a61c49133092a022c845917b0ad2350c31c90a70b1a34fc14080ed276545fe06e8070a14f429c1f8517ba116017c8bbc08b271d422e8af8d51211635241c48d550b9218b46a192071c45457e07683df093e13fc8af844300fd457e027908ea2b3038c31c84aea267104c20784071942447e6a8908b1a914356118828ea1a30d949ec4e238b123524802840b1c46429e93985c4a03f021c902500b9a82373c69c4f3f81e23cfc202920c9e7f354c317826d093a164479f87c90c213cfe2c8849d22ba45f41f8801302c93cae071826d08261b62786cd491dd311bc9524e91a4823a1e0458d529c5b14f469d47639d0e35048b387230ec638b43064e8780be3bfc19980ed1a76066c0ba8d368c17162c8b387230ec6182c716c5cb0b9a38ae8558d4c9c2718bc045825f00b6070c0058013000a07246a0827b044e08b41178333051e34e439e915d22f2388c0388d4b1942019413d93b51dfe353c0768497261e066469d460b8c5e162c12f860a9c0f18bc2c5825f1c02021c042800b1a8234e485381fb066609ec117872304521d8c2e5860c9c03097c02d87f1214645c40e181c90f4608bc6a0860d1b9a42fc2e5832f252d366605e8d4f0b92352c1cb862f215a117c23085cb09563c343adc7a30f0916566a7858504be01e40458067050e1b6c24a84971a96355403286211a7603e49208d470fae34dc2ca924480f3000400580788c431614032859f1a7e354c12f808b0c420e8c0668d4f01da328421588f91a9a1d6c92248f98112124c36d475b9aa6353c0768ca10856167c69f85850d46351c2ca8d371b320b746a4875b223e0b9a2cac3f9011616542c2806511f20b3c3ad91350d8601c401a91b11bf3041c9af46219aa6167c69f825f0b0a09f43108d41010e07248b387f10e461e1c6fc853d1a9e124c9228d4c9bf3101429e8d4f0c72124c2588d4d08c249426e9c1a3231234da6cccd37215a167c69f80651aa6022c9c78d4304be11bc6a780e30d46351c0d1809100ca167c69f84410722351c856845f1b3218846be80cd01da32826ccd2690b2a01941c8809107860efc47c935f020e136247cc72d11f204143784d7d9a6e3d3c8f04d75a7a635026b4c5c91aa51ede7ca8d408b9335a46e9863301c6104424a85c90f0612ba2e4c6330b1210443db86a90b9135a6208863301c6125411d87429a631a8c6aa4d21811618b43178d4f1a8609d43ed4d058b220e2424e83f6813b02740cb43018cfa0d6c3528617060133ee67d8d1f082640d267dc407081a34c20a1c14319f63cfc0a08e90828743540a181591d0d33b606c9176999737e47284cbd997a397c2338d4e997b11a42318d4c997336641338da091cf0374676889e91ab0e2471148b3a28a167c458c031246d22be0cd84f70251229e24a840f095d229600f83fe8f03021c868477980aa0f6a22bc463113e17343c0877908ad228e2e5845e913f118c9a548898d522a5a443cba310a71aa460f460f84d2183a423ce9b091600441f74719899a1c642904841821205ca09bce13197a4ea465c813719950dae230836a907b104c2038d2090731074821483781de01fa418c88307a520be2f790e50c2e14e4322482b8a9e402a410c5f70aa6186c33d8e010b45206e29792bc902f197c32d93c08943132c28184e08117022c80f448f8bfa123a18dc4cd021e1382045c31b2266022c0f1431b8636216c250895911d21aa440b88471042206c4184821803200a441c81f32779206e45988b1115e1c0c44f48179fa6) (ReplayFast.packedGroup 6 0x454c082810705fa19940168599040d0d462cc85a10cc902ce6a78f2501e234ec650813b083201d2003c0b31aaa001c30f8ef304b6090601682068167001c779825b005a1814137826904c6351c6a08d430166081410382d90bde17d41208351044902ce779825b005a081400382691a82178c1378d470c0a02cc779825b005a0bec2d1820681673bcc9e38d5504de351c12d8ef3005a0814013825b04c6350c3ed8d4f23d6353401091a128363bcc05f80bb016603ec01782cf05f20ba469b81372132048c20290ad0dee1eec2309346a3d7001c779825b005a113c9c08d4723d64f1c6aa82691a8242fc2fa82d9040d4f1e01792a4a7033bcc017826f1aaa4a962cf9236a3d747ac77982e926dd47ae779825b22a700b410240079de6096c01682051de6001c6aa82691a8246d4137835b1a8d0b06095909f2759078615f810305f20ce2003cef3017e02cc12d802f00360084013802d019a0b041168d4104ba099c6a18d4726b603cc6508d3b040e16142cb859f03c2354c6a58d3d227644046a282cf26be0be48fd8153021634dc00390f91a710b06013825b00423bcc017801b005a0b048a991c3840e468e2cb9380a2a700bc013802100360b0408586a306713bce69f826b1a8e09b469847d1a36234da3dbc05900b647ac69b4349892e127424d8d4f1a96353404887da80cf34ec0cd82cf019e030c6a18067027603e41a48d4505d2351c9f991c2869304ec0cd82cf06de454c3b083490f6e048c84e86c900ea50346a947b78276066c07d80031de64a948d140118346016406e813b278e50a436191790ed64504091800900223ffc6aa88b31a9612543e892730b0a1edaa14c0dd284f505403753c78346016406e8001000e000c01d81231a7a1bdc8a58f8f0eea16143e88d4b0b3e35547ffc49704de45826b6c59107e11ae66a48d4b0712125402e8091080a037435c8d551ada34ec9e3805f01de4d6c8f391f104ea34fc6a08d470b2206747ff9272a78f127c2234d6d893e0edc29d84448d73127c13b82f1a6b6111a0abc7751a92101406e84b11a96017424a88a7071235b49e386290c660fc469b84611aaa161447686b90d4635046a38087033a0da494d8707036a055c8d881311a8a0afc08382f0a84b45646a944b1880a03746a986390962508e23090aca843037424f8d4d197a124c254476984ee3a1c9ad404984be07140fd871b0ed2491422090991a9a35241c3804889171c8c89a87750d860fc4003807287df122c1f7541f81e201faa0ecd5321320e5c1c78d49283a353c2448cbd083a25c2a05d40b0a8d507684c80f10959506e12d826326b6350aa0cc6a31a8d505e88a8b8aa82b10ac6a95413827e3542a08c7870951037606e80e128114a4e202843f1aa64a4c6a441d983b208b2a07c55b0bc21692a06c425083235246a5859f07f9502e34c864c81b7037c06d94099a760edc65053ff84c64ffaa03c6f70eea0fd2a02c52709e50f8e24e84970936352c6a78d4d086e4912146cca11a8e0da413080d9223634f401d828d045e08c46a081d320d241641138d4b0b0a17841f18d4ca8074f4c0438d40a38703641b491c30699500611e82a6a7ff18bc14953fd859e0812305c0650116033477f827f04ea350469f860b1a85008e0e98d41039634f4014802304d2355492093f584d2355412e8d4303c2045a8cad1950b0a4f0a8cac0b327ea350c88091951a794fd612e8d74a3f70be41748d371a8a05048fd53f384c2350c07b91e6a40b038445788a70f0e1bda8bbc0ef04e6388a8afcded08b9388e6a9808b00c6033237ec0f30df9385603182f70cca48b4083905d09b11eee3168d52809301246a9456987160fc21dbc7bb1a960edc6a9808b00be15a46a8915f1a9e43ec6a483892412423c00e8e1522ee081c9a682731aaa388c6a1517784060e8a70ad08f003a354c3dd8d4b0ad235448af8d4f21f6482480283b727a6385410492d9211541f68f38d428f77354c1db805f01da022c06682811aaa479c6a1862f275e3504904807f1a7a094421c82310c96299a20ac439095a41f21f9c2dd23ea1c8c3ba84f707e50ede69f8d5301da10546aa83b71a86481c03f908d1a7a101402790050ad21eec6a8862d0422447e21c8d4e876f0edc6a58d530c5e03b403f9209080a10d4843cd3d200a1eea20acd3f1aa603b488f8d43076e352c8438d4100fe482421a84391a7a40141288d4f0462422c31c85830bee299a1dbcd530ad235448af8d4f21f635241c484150b1a097c076908d241200d469e9005038a0eda2b4cd5301da0f9c03f92091a9e10ec69e85691a95447e02f91771aa515a62b4915f223d388e3178e22a2a3101421283ff071e3522843c0ed00be023c8a84efd8b0a09e46a082731a860a046aa805904b63e143d18611190318bc6a941ff84f2350404382731a860a046aa805904b6038c24b86331df9003e0d1805905ba32048b0917522fa003c0ff4c818012002c84346f384b609cc13a8d3f1a8e072416e81ff0de632028e8c63323a10a2e24d828a88df066c0ce82199a6e0be46a341e1810e167c6a5805d1aa6033c06380c303c2328407880ed26b6353c69d8d43092a18e412e8231240a45c20f0c1c703ba167c6a58d530b0a033c01d841900e20f8c36186c50d9635348c093f30e2a1d046a1825d046208640f0828f0b96)) (q (ReplayFast.packedGroup 6 0x353c6a991a1007a03749388d4306da18e469f91cf0b3e0ba432588988b3310140578d37000e03ec01780210346048c91b8585051632847a7813b088210dc69d8d491a9e354c938803d01ba04bc1b68d431a7e18e42cf91cf0c9621da1b6c079228d0a2e1db843b282634ea097c0af1a6e016400380fb005e0db413b827304ea09c46aa8d3f1a8e35040d180870516458406e8d4f213210dc6a9858b1716445421c86f519423d3c097436d815e34dc00380fb0042009c06687db26b6033c0798d4f194234ec09d819b02461f6484e80010d92509a1a5c027004203340578d37005a066c0cf8d3b1a720e9c0848351040d087604380af1a6e001c07d8027005a068c10e8d43069634fc13991e726b603cc6508d3b02760db43ec84b7869235542cf820686db09cc1b2c02d27f9087610e8d3902160424017834b06ca34fa1a5c0af1a6e068c003802f05ba0a2c3ae834e851745f49438b8a843b02bc1a0820f02b608741458d4d2156172c35b428b815e34dc0d1821d1a7e0b7401792370b0a0a2c5c58d550e3e18843af83071a75087600380af1a6e068c02c820f043a3e143d1802f254a35541a285850b323bdc6a98d4d0c5e173430642dba2ea0a3e1678208843b00bc9528d5509364ec46a641879942040e1738d52815f00bc0c380af246e352a057c0af051e35541408d3f020609f46a081c9000e47840fd4103815e0a3c6aa82811a7e016c0818d390506351c13e8d41064a072413b8d4301b60b6c0428007005e1c6c8be916b22c2087424c85cb1c55061e057828f1aaa0a0469f827d1a8209dc6a180db0506351c0818d39020e04142c286f1030e352a147c0af051e350c13882731a8234fc1a5871b06da16148b3436d86961c6c057828f1a8609cc69f82711a8207241a281651a950d2e0818d39015e0a3c6a182751a8e09c46a0832504e634fc0e48007005e45ac10e85cb22a50a3e0838105005e0a3c69f834b1a960d961a892368697040c69c80af051e34fc13f8d4704f2350419282db01b60214003836d1942015c24e86e10ebe12dc6a28365069512de176813086db02bc06391ba85bf036c2c88ce31a7a35a479f8d4e851f036c003802f003600b416f8497093a126c8f58d4f1a9635342c29099275649442028d491942354c31782e7210e1b2c3a087b9051e171411791da85bf016c06d82db020634e4042800721461d041b68d4705be32841db8d3b19021fb216fc2db020634e40428007005e12dc6a5859105bd12de91b90990b0a0dc620286da86db036c7038d5285b702bc06381031a72001c0108027016206640d08d3b1a8e49041db827f1aaa328469f81e11a964c3c36c41e18c16354a057c02f0042009c0f08d3f019a033c16d8d5506e235341b68d4b096e34ec07a86fd1a8602bc84c84051b32354a057c0270042033425b8d3b1e4a0b6c6aa86fd1a8618cc24b80cf015e351c0f08d3f020634e404285dd1c0112de1b68d4b06e2353416d8d55004e008406680cf005e17743828349096e350c2e5875b21311c160818d39033217741b88d4d05b635540138021019a033c0f08d3f00b60214003802f21461e8c45186128bbb0b6c6aa81e126ba34fa1b6c2db1aaa009c01080cd019e078469f81031a72001c2c8849d06d90dc616d8d55004e008406680cf03c234fc0818d39000e126c1b88d4b0b220db62ee8d3b03320db22eec0cf076e3c9489986d919410dc616d8d550936009c01080cd019e02bc6a381e11a7e016c0818d39020e0414003802f246e42642c2867b080a19942ad8d531a4237f430881990f9234ec8be86fd03f6384c6a1436d810a0b7e1b8914685b702bca0c416b88e61a6a057c7bb1de6040c69c834103c234fc0838105005a02bc2c286f11a96061c0b58d40830f0684003802f03920c9480f916709321c6c6a6916b08be172c10e416b8b42177c92540af804e008406687bb1de6040c69c81e11a7e041c082802f0bba02bc6a68dc508bd02be01787bb1de6040c69c80070342078469f805b020a041c0138021019a177439f875f22720d0407d802d015e16846a0869d064a03041f6866502d60d2c16f82db0a92147c3e3870506da061a057c05b0b961a7433285df015d371602d85cb0bc202be0578d408bbb48dc6a584951a9e177424c8d4c8bbb13142ee473f8f763bcc0818d390342078469f805b010a041c08280070dc21cfc24a84931a96353437893ca8e7f00bc08281070f761b240818d390342021400381e11a7e016c77986e1004e0084066873f0e3e0d040168d4f1e4a480c69d8d4306d20a4c3148dc51a9612646a685dd0b0a459c6a085e10b41177631385dd24971a743324dc58de24f5c1ff47bb8042009c3dd8d551b8a47ac01792371a9604c40f08d3f0b22040c69c8085000e06841679146a3d7127424d93f6a35b4f2c6a64dc59b8a19fc0984dc59aaa040c69c81a10682078469f805b020e0414003802f005a19942ad85a11a8207241928dc5043a454e2e68e2b88be353225bc02f0042009c24b849d08ba353c6a584b721313716042800722d646b424e849b1c56352a2d0c339045907860818d39010a041c082800722a60b3c17e82f905da19946a38d45034216846a5805d0482468c2ad8d5503c246d424e8d411de6428c3b0924b06c60d941b38d431b8a34ea779c021004e1eee06780cc8b43) (q (ReplayFast.packedGroup 6 0x354430686db1aaa1adc650813b06891b6e0098d390216042401691c28c1b182477980131a72042c08480af1a6e001c07d802d0c1a32841db8d3b03361adc6aa91a30516083416787d88d6f04bc6a58d5322ee17246a1460d825e352c0578d3709ee35443048ef3000e03ec016860d0dbe18460cd83448c1b04bc6a58413005e02240008d4d00de1164366846128211826779812f1a9602bc69b8021004e353c1d18d3b019a066c0788ca10276182427b92fc8c1304bc6a580af1a6e001c07d8e9b0ede022420684b79a9a41ec6a443f78b0a081a145c02f010e02246a0828b1a990d966a8929321fd0b7e2c880b2851f4784059428b8bc2117a059c60927920fda009c28b002635540598d3f015e34dc0cf8085025e352c00380fb0042009c13b8ef3019a4d6c07980f7194234ec6a7813b092a1adc3ec428b815e34dc0598d3f05160b74147428b9a860a2c147cd47002634c2145c28b01b602cc69f80af1a6e067c042812f1a960164003828f21461f943b084f71aa214ec1a683691a750a3e0978d4b015e34dc0108027092a03346a780f11e4a32843eb8d3a8517036c0098d55016634fc0578d37025e352c017828304fa351c6a082dd06ca12646a6862308bd004e0598d3f015e34dc0cf812f1a96001c2c8849d00260a3c6a180db05160b743788d46851f004c0978d4b016634fc2c880af1a6e09c413a8d411a8e1bcc16e84f7051635440b2c0dd0a72353a009cef3025e352c24e80b31a7e16440578d37033e021402c800721461b9488a877505160a3c6a182df02ca3284009800507ee047c89e428f815e34dc0598d3f05160b5c6a282dd1a8e04bc6a5849d033e001c04280590dca1dd485187a30b2200bc1ba86110c2618a42e58f151942477c6a7845f23a63532145c12f1a9612740578d37033e001c04280b31a7e16448a340b3805a02cc14580db1a46350a145c0b3051600b425b827904fe09cc6a08d471a860a3c1b244b781660902145c12f1a9602bc69b8021004e00b424e84951aaa353c14083a32406083406680f100ce3282059c12f1a9600b4059827f1de60a2c6a18205059e0ba425b849d1a6112de6a280af1a6e067c042800701f61f6435a93dd28110a2e016918b010a02bc69b819f000e02cc13f8ef300b204bc6a5828b1a9e1254370909d27ce4d2c27b8d3b06e314ec6a8428b82b604bc0578021004e03dc849828a816702cc6a94365825e352c0578d37010a067c07d800722ea13dc6a88059064a086c1a2c53b1a7502ce6a3815b025e352c0578d370042009c14582811de60d1424a80cd1a9e3c9405980f701e234ec3618d431942450438e813b059e0a321a2c0af025e056c14582811de6161469b819f010a352c02c80070042009c85186e50f4a1d843ba86c306ca0334059841107e20e2c6a683ed069e350419085e123690a2e9c3884f0b46197c086421d8212042c1a8412f896e32841a28585025e0b3c0578d37000e00bc10e8d3f05ba0b5c6a38d45051602c40cd819f023634ec69c83771b9e35040e481fb226a1b0c306428b843a34fc0178027015e34dc09782dd1a8e001c1a28585051612dc65086f1059e0b5c6a286db1a860dd43ed8d4f01ba407c1b88d408db712dc650828b068a1614003802f01b6426420280790db50dc66e78d39213202141b846f184ea09ec6a18d4101b6407a10ec28b068a04bc16780af1a6e0164016859f23164f4c1028d551aa6350c6a0827f0c5e036c6a381a3043a3e141a1874127b112de1a28585025e0b3c0578d37005a0edc69d819b0de2351c16e8d3f096e081421c81ff1a9d1bc625b80af1a6e0edc69d819b0516008401384392752353c6a980cd01ba0a0c13a827f1aaa350c7038d3e896f006c87f428b815e34dc00d84b719421bf46a3828b0de11bf625b8ca1017a0d142c2812f059e02bc69b802f005a0b7469f820503fe41e46a746f1896e32840578d37005e008401386f1019a0a0c6aa907927811bc69d4941c85170a2c87f44b7825e0b3c0578d370042009c01684b71e9e04ec1f18d3b1aaa3c1c69f82dd1a8e0a0c92e80cc896f12dc05a802f0c1b01d42029098896f04bc0578d370c1a353c24b8d55096e34fc35bc2dd283118360179099025e354c2ee8d4309821b2c3a086c3226a02d41a2812f0042009c066860d1a7e167c13f93af1aaa351c6a093ff06860872306c3450b0a04bc0578d3700420b748b38d471dfe35022eec0af1a6e00840138d0701ee351c8f382dd1a7d08ee01e80dd11ce12aca118d4c83fb151469d412f805e04bc84c4157876e507409f8d3a825f02bc20281fd213a1b240ab8ca1047634fc0978d430bba3d3c2198103820635222eec0db00e9166621b84311e9e354c8dc8d48896f125c9e38d54825f00b40978273096d08ee0ab8ca103fa427436486f5222a1014003834b0476350c05a812e82af07f437b8787080a0edc21c8435087634ec6a78d491aa250840ab8d43025e1da48bd423b880a001c11d807086974e8411dc00503f107f620280af1a6e00bc2cc8d470bba02c405e819b033e34ec69c810902160d2c69f923703fa1bc479281e11aa907f60978d43000e00bc91b85850de207f46aa87230c6608ea1a5c27f069517762cc8d47080a02bc69b800701f600bc010802702460a2c91b8ca10b0a3d3c09d8141088210dc69d8d451a92) (ReplayFast.packedGroup 6 0xd3e44f8d4c82af354c04581571a7e0d3c6a180ef23cd0d3e0ab8d3f214e0edc69d834f1a8e06741b483a51a9e125c1d143a581e210e403f43a39aa618bc14386051a9e192c43b88731a2d0d3e6a9862f050e181404583b71a7609fc9da82051a9e192c23782e90f6e125c6a2887706de345a0abcd530116506c1db8d3b02ae02f40ce81991a8e34e4690876282af354c045941b076e34ec1a78d4301b618bc1d187ed02ca351c69b8e07092e0f8c6a78d510872055a1d1c05b1aa6022c02f80070e7a1ce48be854103f6359c6a681c31a7a0e5c0268032869f354c045941b00be03bc8f8935b1a8209d46a3834f05ba02c469b434fa2ce1c7c3af80070fde0d3c69c832121ed086610c817282cb036c1db8d3b000e0a4c3f6836f02ca351a1b2c25f092a10442c691590f0645748be8fde817302e41db8d3b0336354c31c80db0116017c213815727520d9424b84931aaa353492084b11a8e4fa43c2436584be016c67a40b984be354c04480b9001635341cb83651aa2109c8ac878322fa4a1c0fd43658112353421d9244868b12540cd813f081e13dc1a2800d108d0d1609f840f06890d3669d819923da34e21a2c19b09ee0fba16dc04d21fd0a3624a840725210a2e1458273022e23aa145cd43246e0a2c6a8842901ba00c41c3838f072e35246a684931f2a4d346a08d550c66115a145c441282a352491b93cb007a00ac6a68d530482350c31c88e68483045c8f3421986420c1a08bc00701ee03cc6a78d3b022e4fb40a982411a89045e84b8f8f1a7a00ec0798d3b01ee353c02b80cf08de01b48bc8f9527f2350493981170431090616782ed05d234dc0088d468363001c27b8d3705f21cb20b2d1111a8904be12f80db000e45e48be807506963fcc7a7412b893e097c06d858511f235342ca8d52821334dc0d18d7c81b315542c040cb9a8202d67bf8d38816714a426340af81ba353c06c8e2c80e7328406c8d3b01b6350c06e8d4f016a001c13b827304e2355469f8d410b16459c0398d4b0832122c8d880ae80e7328403980b1800e46c2039c0d91a7603746a78d3700e602be2a28f4e80e7036c6a182731a7e09d46a382dd04ee35542c582711a82459c89a86c30e3e42740588123000601cc03bc405084a49a46a4403584e6081417c8d3705d235140a080351a96081c2c28389081a00f403b8d5506920fc43ba86cd00e501de2c280631aa601dc04580211a9d01de06e849523f500d6139820505f234dc1748d4505e6081c33f858500c6001c8a2816306a235546a991770692022c6908ca10fb600cc0a08d4f006a037421594290d961b343dc878700ee17142558d510ace11840578d4908b232f2057c43309d20f4a033c5f504b1004e03193af1a821b0c3b2808b019a479c1408d431aaa18bc24d860e801f34ec650813b001e004c6a18641283202d405f80631a7e032c06282dd074a34f4153824b2101003e743800f004309dc901401380c6004c69f400f9a7632846a1800f019a004c69f86a300ce3284007813b051a354a009c7d72831003e14082831a7e1f5c6a34007804e008401780af1a6e04bc6a58007093a126424a8d551a9a353c22c853d1a764c9c259828104ee0a0c69f8d431a8e507c3eb8ca0800f004c69c80af1a6e001c07d8021004e059400780b31aaa0a2c06681091a9e3c9490980f11a76350c650813b0dd10426084812b1a7504260978d4b021234fc8998027004202cc6aa938f1a860edc65091e11f4904ae00780b31aaa0a2c7798165021234fc0978d4b015e34dc02c800701f6006c0cd81b11d364584650813f22ba0d92059c00f1de605940098d39025e352c0578d37003600840598d432426353c0958d3b036242bc650412b801e00840598d43004e3dca059c12f1a96042469f8591001e3bcc0b280af1a6e001c01080270166066c69d83b7074632847958d4e801f05940848d3f025e352c0578d37000e04ac1208d550b22003c6a3827504f6350c6a08d6922ce353c39187751f02341425b412b82ca042469f812f1a9602bc69b80fb0162037406d8d4f1a86177413b8271025635546a086f50b22505a120c165021234fc0578d37000e03ec141827d1a8e35040d182dd23f905960978d4b015e34dc27b8d5102ca04bc6a580af1a6e13dc6a8861105b60a2c1208d5485b7042469f82db059e0d146a3812f1a9647840848d3f002634e40578d3700b2001c016901f0fe235040e283331b9a373c69e8f71045e0d8c8848d4285b704bc6a5810905b634fa1a2c12f1a9602bc69b81091a7e0b7416dc2db1aaa0a2c8f080070212451c69f42db821234fc0978d4b000e16448a38241825e352c0848d3f0b2218140178087011221ac6a08d4d08be178c90a4109821209041398d4301b602bc69b827f1a8e068c77e4241821209e46a08087000e09cc6a180db015e34dc02c827f1a8e068c3d2870721461d8407d802d048234ec1b482db034606d408f834c848302bc69b812f1a96090427b8370848304241398d4301b602bc69b827f1a8e068c13c8d41010e001c07d802d05b504260098d39021604240578d37000e03ec0168ef3068a09046aa91a305160834167917503465062120c3450c1204bc6a580af1a6e03ec01686b71942104c120858507ea1dc484e8205059e23bc0938d47028248e21a2c609025e352c0578d3709ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127416f886b0fe2451c3d28005023e37ba0e4cd3700c6353c01180131a7e00346508d530b1a10647d281578a7a003a031c023002634fc12f800d1942036c209849523c20eaa022c0570f4a45848e78e630d8645f40028075023e07e2009ce230502355401180131a9e09fc6a3800d1942001c6b48d4b05161614101872d1a6e068c0ff40139c46008c00982811aaa320413c8d4104fe351c20280db001a3284003804500c61b0c39c807521a21fb46a28d3b0a8a48447a74063810e036c0068ca100ae4a6c71640458502355413f8d47001a328424e8d4b0862055c6a940139c4609e46a082811aaa008c06d800d1942354c31780131a7a011406e85cb0b9a1cf46a691791dd20b9c6a440138046388c1408d551aa618bc0068ca104fe351c03180070396004c9dd81579a920b9c36587410fda38b2009c1cb004600346508e2304f235041408d550192018c0038d4d0b9a004c1738d4900aa00cc1c783951a9617b420c8aaa81bb097486a40239a86008c6a940b39a8e0b7492740af898e02cc844407b84e2500203bc41322fd01ce9f68d3a80470034650808b0046161406e80230116162c2c68d551a9609dc97d4023804621a4011807300ca018c7ba4073801a32840318d3f00ca352c03080af1a6e001c6a3918704d604240d180490b5612549f681fd1a9d008e0118d5501160034650807b02ae34fc2d3826d23e203346a0807304ea459c6a391350d8601dc03a80b11a6e3d3c0d182dd07c60db203bc00d00ee32820b2c8b11a91055e04591e680f7022c0068ca100f603761208d3e80f7008c6aa808b001a328413691f1019a35040399167226a1b0c03d8d4b093a012203dc00d194245440068ca100ea01c401e80b11a923d3c1c7805b88660ffa024c4190755008e0459092801b003406e8d42801b003402d85850092352c03d8d551aa6022c02f80070046353c87d80cd1a920a0413e82830816055c69f4023801a01ec6aa8d530116017c31c81c905020332006c05b00f635540b28d3f0b3a165c6a980ef1a8603c46a786390092352c2088495076e34ec0068d3722b21e143a087ed27f6351a006c1651a7e354c0778d4301e2353c31c80491a96104424a80cf00b6161402e83b71a76017c003819b22b21e0c3c2877f22ba1d041f8828d0fda00341c58d491a8e1e946a6804f004636720b2c0491a96075c6a9405b8092352c6a9805b1a7e05940ebc0ef01e2350c1b28d4e82cb354c02d807b1aaa022c02f81650392424c6a141c99a7e354c045805f019a354c0248d4b0b1a01ec6aa83b71a7609f41418d411a8e459c85287ec82cb01246a58d5300b634fc2c6807b1aaa022c02f800701ba350c31c8d4f21f603346a4827d0506102c0abcd411a8e0f9c6a883f30fa1037603d87691aa9016e03d8d55076e34ec14093c31f2a4d347c1846f1a82007469e908d010e01246a5805d1aa6033c07780f11a86353c12e8231092a4c8a024cd5300f635543b48d4300b603c46a78639076e34ec06e87850e821fb46a380492722100206ec0491aa601ec6aa87691a86016c0788d4f0c72036c05c92368093354c03d8d550ed2350c02d80f11a9e18e406d808b00be001c2c2859f1a7e097c024873d0e8645f43c381fb0386071469e804d006602e61c783971a92353420e889e809303746a0807b1aaa1da46a18d530b3e34fc12f859b0b0a016c0788d4f0c72036c04583b71a76001c3f6829302ca351c1b78d37272235140ab8d3d009202e46a8415780be01340e68033058a058a06ec07b1aaa1da46a18d530b3e34fc12f858500b603c46a7863901b6459c8be873d21aa059469e8d37009a4ea487f405b80f635543b48d431aa6022c1db8d3b00be033412d828104fa0a0c69f8d411a8e072402d858503f645f439e86dd0fda34f431c911f2419016e1db8d3b00f635541418d47033a09f46a080870ed2350c6a982811a7e016c12d80db0422353c31c87ed0e721e9424991ac80f7354c045805f000e055c2c2858b0b1234fc6a58f951a8208446a780dd092e18b40eb8d3d009a072c7c18033018e0e1c1c7839700f635246a6840508ad075e6a981570b12352c2c58d3f0b0a0d3406381d7040d0d366a981570b0a16246a582111a9e18b424b80dd0b1634fc7ca8d4104d2022c03d8405095e1e143a091e721aa350a03dc8a500f50846078841482af055c1a68d4f21f60f9c6a8834f0712084469e4389869a353c0ab8d4b093a354c87d8d4908160e241f88773222a0d3c69f80f100be3cfc6a191f122ce35021a7c34f10d6055c6a5849d1aa60d346a790fb1a92102c1c483f10eea03c402e808b076e34ec7ca8d4104d20e8c23786e501b641f21d1cf951a82425c8428d4304a234f41188a62869f055c6a5849d1aa60d346a790fb1a92102c1c483f122ba0174302808b076e34ec02f80070b4e0d3c02681cb006615742d18d5d0cfe34dc88093d32206066c6a18d411a8e036c939434f8c0a055c2d3834d1a9e43ec078805f25b24ebc6a9834d1a9e43ec80280f10116479c845434d82ae352c6a985c91a8620dc1a68d5102ae352c6a985c91a86104431680dd087e3524146915d0f061ae41a7434d874621ac0ab8d4b1aa6104431680dd093a017404583b7114e1e0c3c3915d07ea13dc69b834d28361b921d1c1571a96354c2e48d4301de181404591e70b4d) (ReplayFast.packedGroup 6 0x350469c86d303f1000600480b11a6e004c067806f06c6000436186c900f21c348e38d3a8003004c067800d194201b4011800100d501e689a9141016234dc009800706ee06e46a293b70e4a032a037c0451a8600240588d3700260034650806300d6066c69d8f2500461b0c36691350f0e01bc6a58f2b1a6101be00980b11a6e066c69d8f25018a030c0068ca1000e01bc03c8d49243e08ea03cc055071e00cc0e181fb0b0a4a22037c013016234dc0cd8d3b1e4a0034650841f08520592011c013016234dc0cd8d3b1e4a033c0068ca1053601d46a491330852008a035c0451a8602c469b8013019e003465080570f4a458489e921b0d8645f4002807503f610141f485850802352a031c0b11a6e004c067800d1942021c04280b71a8234e43699122808b00240588d370026033c0068ca101e634ec0cd8dc1224635141678375007a021c042900a807b02c469b801301e634ec0cd80f71a9e033c0068ca100ae1e9489e86c3007a01d40318d490826008e6a884411a9500260588d370026033c0068ca11a8e068c0048d4301e634ec09d806f0b5634fa004c013019e00346508057016234dc6a381a3004645848be914b0f4a1c1c3618009008a35240378d3f05ba16ac8a3834b0212161403580772512352a037c009001a3284037803b1a7a01ce0e58013018e0812037c009016234dc6a381a3001a328402b8013019e008c3d286c3000e44f49f68d3b02423c92022c00d194200f400980cf001a3284003815700da3c940394023801202c469b8d47004634fc16e884a8047500c004c0b11a6e351c0d18013019e03140068ca1000e0b3c0228d3f00f2021c04480091a8235340e9806f1a924eec69e80231e4a34ec09d81028047001c0438d4103a602246a68013018a4eec69e8009059e02c469b81a3019e0034650849f01b603e40118102824300346508013019e50540384103824644848e240db816234dc009800d194203cc69d813b0ff901be03c800900020b3c0588d370346004c067800d1942036c6a180f701e6353c69d841f02763e4c03740db80f2021469c8009059e02c469b81a300260034650800701b63c9469d813b06d2048c8ce86f502ee1d8410c40db801a328420f80db0d9a1e1ca1240db801a061a03cc2cf016234dc0d18013019e003465080570f4a458436187072296042403c80db0206350a084c0b11a6e068c00980cf001a328402b80071a9e3c9407b8d3b1a861c741b4821b1a724ad467640db816234dc0d1800d1942004c06782cf018a030c00380791a861ad46a282e505de02cc69e803b282a473a059c1cb1c8d01e6009800d194202c469b82cf002303cc0088d3a808b02c469b8d470346004c067800d194216ac16780b11a6e351c0d18013019e00346508f4f027634ec79280f31a8601e46a484411a96104c022800100160c549d04079807a055c20f91cf0d86002c89a81f880c710a40aa40498026033c147401380c6003465080b11a6e066c69d8013004714ec7a740138092352c0098d3f00c602c469b81a31a8e019477f8d4100461b0c89a91f502422492011c1091a9e01246a5800d1942008c06d815700ea3524202926880c704246a780630092352c0328023002634fc12f800d1942036c00381c91a8201e46a4803d083e055c8e786c3001644d40fc82cf1dfe02ca03cc1c91a82023c03180491a96019401180131a7e097c0068ca101b6015c1c7812f22c202246a680cd04fa35540eb858500f2101492241d7802634fc9ae886a825f01246a5812f213107260848d4f00c601246a58023002634fc12f800d1942036c02b8087203e45842c2917902ae35241c783ff025f00346508023002634fc0848d4f22f2055c6a480491a961014219812e82af00f420f917e8213018c0248d4b00ca008c0098d3f04be003465080db00ae04246a9808b019a09f46a0808702ae458480f91790b0a0b9c1fe8d4882af04240248d4b00ca354c04580cd0506351c0d08dd31a7104ae0cd8d3a8213354c0848d4d1aaa01246a58023002634fc12f800d1942036c02b862f0b16182c6fe8d47033a38b2084c0491a964f2c00980491a9601948a68023050e355409582851a8e34fc12f800d1942036c003815723520424396867f281e42aa0abc049248a352a095c04903c2352a031c0491a96019401180131a7e097c0068ca101b602c403181091e9e351c77f8d410392353c09581571aaa0ff46a4803d00da1b0c6a991350b16459a0e4c023002634fc12f80db001a328405880630212351c0248d4b00ca125c2498d551a9a024492041578092352c032812b1aaa126c6a68023002634fc12f80db001a328405880630212351c77f8d410b0a459c92291350d861662095c023002634fc12f80db001a328405880630212351c0248d4b00ca3a42031c3e31aaa02c469b80bd0092352c01180db001a11046a480631a9e10dc00786210801018e0068ca1017a01246a58023002634fc249841f1a9a04ac9e54049800e012405e806282370b3c003811b249d01260068ca10046036c0098d3f04be47840248d52823b001c08e87d080c746c40318d4f0046004c69f825f001a328406d8d37039216140eb8d551aa6055c02441d7801a328401180131a7e018c6a7825f01b61b6420b92fc839334dc01180131a7e097c0068ca101b6015c0e48d550b22)) (q (ReplayFast.packedGroup 6 0xaf4436913082b30f0465f41579a3a119468d414590fe3b0a0a1c143028a2ada0aac1632131054613f8360829b00b401892cf079e0f620a2c65302860eb455341439d8a194a097c495018102ae07380aa8257117c24441298c2e42a2090c051032904762e98fab0651046e2fa869a822f0acc866929c82271c5c0f6804482133d742338d888207058c1ff40dd83da1a649a88cc10595036e34882c50cc9032e9a98664818b03142d785b7154d031655485bd15c502fe2d98ae6800b001479d80bf0b7e16e464840bf9e7632642b38f3b0a3102f646a849d0d7502ee016801b03e502e62fc906c816f07c400540b58c2e1a92058c5fb053a1932042c619019901e680a857e80ef0ecc2b540758aa64b7a039c0730cd619b433386a5169e0d5c3548bc080e701cc30d80a080e719ac3348c70801300246d68d930462367a038c4b3092101be32d8663060501b614e837c80d733ec20f8d2680c7020c12e823322e1016e2fd8601098d015e089814280930efc34340458bfe160201ec50324a500ee10a8fd6806b17d411085ea804707ac165401383520a247988f390b9a3c9a008c6070a9e1cc2007c14d028a05640a8400d81d201440549075232100260048fb7046a3df2004c23704663dda003c27322024efc15140059d323b647518c2a800711dc7c4400180060b3c0118d3f016234dc0008013000a440469e93f51ae9001600182cf004634fc0588d37001a32840078d3b0276000405f8013019e350c07c826304ba00246aa8d411a96354c82c91950b0a16746a681df1bda3c32001c0b11a6e0034650800f1a7604ec0008013019e001c0018d4304ba09840048d411a8e352c6a9841900ea0014361926b1a71000e0118d3f000202c469b8013018a030c0068ca1000e045c0088d47006a35049fa82691a7a355488081cb0b3a0bcc00140358022351c0118d3f016234dc0068ca1001e34ec09d8013019e001c0e980051a7243e401d8d3d227608f49dc4011802603dc6a780231a7e02c469b800d00223282011c0b11a6e0034650800f1a7604ec00080bb000e097c13582651a86351c6a080231a720ccc7bf8f7102ee0fec69e4023816234dc0118d450002004c06291f31a9e0034650800f1a7604ec0678725213a1b24a0a8074804700d40588d37001a32840078d3b0276004c06780231a7a47143628715000209ac6a3825f1a860dd4152822f0aa100d60588d37001a32840078d3b0276004c06780231a7a47143668787000203148f98d4f017e18a48878d52804700041358d4704be350c1ba82651a8209b46aa8013018e08f40e682a50c2e089a007c001002603cc6a182611a8e09746a082631aaa097c69f80bf0176003465080091a96003c361812903620dc2007c0131e4a003465080f31a8600246a58413000209846a3825f1a7e02c469b80cf00ea472c0a093b2801300041308d4704ba35041318d5504be34fc2cf906905e60bec979400180260314000800924e23c92004c001001a008c00980f9001235340078d4b09824912004c0b11a6e003424d80088047000405e80b11a6e004c06780c7001a328407b80f30692353c69d8d55004604ec69f86a30b56351a011c00f1a96003465084971aaa167c145400f816234dc009800d092a12746a78f250013003c6aa4003816600d46a44001800234fc00480b11a6e004c063800d1942000c0a0813b1a8a34ec174913b06ee0d84005c2b50595000e0588d37000604ac00180230d961d04361876b016234dc0cf8d390012000469f800b007a350c0098f25008a0bcc17d80491a96015c69e805b1a82074c1998dcd00ce46d202dc013019e03743198d3080af004c79280c7018a030c00381cb016635241fb828c8093004c79280b11a6e067c69c800d19420a2c1d38350808b004c00180230d8646040588d37033e34e400480011a7e002c01e8d43019e031c0068ca1000e01246a08045220634f2024cf7f0372373a022c1c7233d000e00480011a7e002c0588d370026033c0068ca100ae44f4001803b0fb234f416780728017001c04380851a8234e4002c33321ed000600480b11a6e004c06780c7001a328400380011a7a071400286c30d92460489a870d03f20b3c16b8d45001601146a1919f1a8201241b183771a76066c67687f302ee021405a4049801a32840008d3d038a004c06780c700120014361913503f20b3c0059181008a350c8cf8d4103f602c469b80631b9e07dc0cf8d38801702c469b80011a7a071400286c3226a07e416b8d450012004c067800d1942015c09d811b1a761e941bb800a800b000469e800d194200ec0588d370026033c0368071027634eca0a8f24800302c469b8013018a00346508007000204ec69d8f2500d61b0c0ab8d49000a1c8c8be87750092021c0448d411b063532024c00d1942004c0588d37027634ec79281571a923d3c067805722c204742208d4b08264b1403b4005802602c469b800d1942000409d8d3b1e4a01ac36181571a920154002877f01e6350c7a780cf03f607e42c2811b023e01246a98d4b0c7202e402d4005801a32840ab8d49002603140618007038600140198077071e352a035c009001a32840588d37000205046a2813b1a760ddc00980cf00ae001c89a800b0f4a046c0cf81f923ea34e40e18d411efe37340c582450d35002e04380850016) (q (ReplayFast.packedGroup 6 0x37c047808d1c2a37dc7678ead1d0215a4071876d0da203846b182430095038601f817d1e41037e06f804d0186423206fc3b9010e0a0488d81cb269a165c9038091080a10d421f8003000e013402f886d1bf24d342cb8585092a01742028ecf1d5a3a9404680890ad2038c12e8e8122ba45840d086a31d81021e02681cb010e4f42048c04d0722020406f93d3210a02449078d1508ba11dc23a825481230e4404840df83960134043c087046502461e093a708b902061c8804d00be072c0488435269a0a042ce911b269e333497f83c11bda04949074007a1f6013402f9045208e396c764908f0e1e0bb47ac901d201203840a5819d06ce06d438487110e1a1b443c3808101de001c124822f068e3722040cf5901c2096c17e82f7033a072c1c18feb04c2037c824934d2346041c9dd80b3207e02043fa84930dc1096e0e59101040a3fac140904901bf125c8f44003a7a2000c87d80df24123d9a06fc1cb009a037c119d3cd040d049e0d1878081bf000c21f840500be161410180df092a049c37b877504660fd427b8f6b01da4532093c2cf000610fc9048e211ed603f409c84f7024d037e001843524123d62046c3b9011a21b4085935e800710fc21a90fb080a013402f819b01be000c167825b1f2a16140438597068a1f7437b914b0eea1c2c1d4904702ca05dc0bf8dc90486450a1d4c585011e08cc1c885e11bb24d7a1a2ce6d1cb612541db829189ee501a12dd207279e3e0c20290fb086a10fc06f8003010e19fc2c282cf009a072c02f8291072a0f04159908d0186391c07d8ccd0d4603840cd858102661f7484f825a8523101487d8435087e037c00193cf1f06021c66e812484b708cc7e5901d207e124c3c04233892a159a092cf830cfe01340e5805f0566423489280c304aa48b48d1860120ba0f6a043c67f087e10d40268f230752168c90786990c02197c2ae84ef07b5000e070819b00b2072c9e99101040a440c84280c704b60a042c2855f024a411c7eb902720a6125404383690c663ffc148915d045e08cc2b380031bb50496070819b00b20d147e5901d2092021c1b484972256473206fc19b087e10d487d81cb1cd2413c822813301fa13dc09293d3220208147ea8ff704b60a0404380df1d3612748284125a1f6101421a9045087e413c27b8e69024a1bdc3ba93ad209601341679207211a44940638dd71f060e6c33f822f08fa37b41da456787ea15a427b904c8abf3fac7fb83451ff10ea62af8435087e159c33f85a30aba156c32f90fb009a0acc907822f080a0b3c02f920921ea481c846912522760bb406182551cca46d407d832108be0ea47a58f591ed63a4c7b081a30b1313dc16043a987523b4c7648ec11d5a358c24b805d0106086a1d4c5810736376c6eb8dc907520d122c0ce4d1cda39a472d8e3d04c20d122b3c04d241e08bc1678e71241243d47b7912505da377c1cd8eda8abf3c8c21a889485db0bb49e845518906100a2a0d0610cc914662628648896f0ba438044b18962067c0cd81a31dc512c6258819903423a22258ce7b1ce512be281898e89574f4c7ca867f22bd0cc61988840894716c4947449ba0763f142e69030891b02546b1448b891612344a5850312891236282851116a9122e4a18b470a162d32243c49723a111f67ea8dd704663fda237c03f01aa08cc1f0c0ff02fa0f82230c0fd0b8e44da22bc08704ba458221cc357062e4e4a214c5290972193424680e9085110de1d9925500ed10c632e86610b4910a62468cab090d109e1af939a884705542d644178c3e0b6204cc0190131105654a85bf15150a6e3aa93f080df01bc13f829a87fb1194249916287f704346f243f786864fc21f9ce2126c23a4a1f8c3691b760e6c75e430586a20c121f7d3eb09e5076632e866303b10416082872c87c7187c79e43cf89a21af2108c55b04210efe07a9240817f16dc05f434581c20d121dbc13f115d0eae208883c874f256468640178ace005a04fc567013d0e9628a934083f307e43a443a383424e0a11fc23f25850e5e12190f2872b0134907438b8a5a4c821c4c55b19b10e1e14e93c486e317bc9d1436d8bf63f921b2c5f1231d0d3e2f78cb4869b020c9f2434b81d611f21a4c50511950cf62fd936a866717bc9aa421b81be086a18ac1a11f3107e67df9316804b07e401242fb92363c72173c5bf247d06261c7839909e5039e073818885bf14a42a342bf80b2068c85142bd80a60e4423b83d68537196c7d1406b80d633ec20b840f08123472035c06b0536108c20d8d24853740a42148d1880d701ac81542938cb21984081428f84fe082a110c54b0b62140c110428b82a21d22142c5fb094509de2fb8d7084e7186c8544221844242da136c44d2512112a132c2af0fa9097e1588ff0848308848e4423b8a5636c439342378cfa4aac15d835b23dd08d629590d6846313349838522844f142c19e42219dbe1e3a10cc3b30996043c432406b80d6410a108c61f05b217b42fa907083ff156c2af822c83fb12fc28e41fb878244c20fcc1f70a0e26320fbc1f70a1614445fb41f792e6140c4ba41e18eb219320efc27f0419075e22a879f0ba1074e0b093f0839317cc83a41c786aa4e4a06cc5f101b1071615887d4838743241c041b1a61230041d78c328317257c355897e830f18fc34d416582964f520b1c661057e) (ReplayFast.packedGroup 6 0x2a32059c1cb016619fc0658123018247dc907860104a9032e1ce90cc818300cc22e810b0ab61992059c3f9043a00ca046c003009a423407880c71f0602342cf80c30396017c9e8806305ca468c82e9125241244ec18b867f031e339c3a492ff0912017405980c1186a17a451540c18d521a9c5d940b393121a9c4c5408d809a42340638f8327a2018c89d867f0d49021e32f83fa810300bc08580ca80bb21fc0a2805d1abd018e87a93d080bb11a476540078c0201c2001d3d105660b24001808b009a42340638f8301be001c03193d10cfe017c0e582b3086a481c05980fb0b0a033c1679125241210fc87d84052276023404080e12346042c673874921ca151c47b85290702034c0438d591bc63a2c7398e8300ba12540be80c0810f021c31c836912da2f845d9896517a2115497740879ab6021c7538e771bce3a740bf812e81a737ac7448eb91d7e36040a580d281c33c8c07180ff241d0206001808b009a42340638f8327a219fc02f82b3086a481c9169125087e020409180e2811b017c026843f0006022c0e5905d1e99018e9e8804d211a031c7c1867f0006022c02f82b3086a481c059922d224a10fc87d80630cbe154c2cb920f01c6048c1228f4d2122215a031c04d211a031c7c1843527a20acc33f81190b46018c351830280c7101421f80032412481c9e89125009a4234063805f01160acc7c1867f086a02cc07085a3010219940858007023203ec2c282cf227612c407e81250c72481c9e882cf009a42340638f830b0a44ec08c9209096204948928059019e072c30f88f7024e02346db80631f79049e7a48f091b7a392c7e0813308dd023609c808c824b3f847ee81391c6103fe42b82452121038602f804d039610d4001808b211a031c7c193d10cfe0acc1a0922d01c2048c05980fb087e033c89292072412101400380ff024a197c08585a30c3e23da046c08d09ee04fc0cc412580b21614167808b26be468c71281ff241e0c841178125024e020c0b2839b043638fc71d862d027e48120b2c1a300b2059427b813903330b0470d416581063db479a8f5f04de11942434127834600040938d8b027304e40464127834604cc3ee808d0dea36ac3b08306824b01640928d851b4a370c044821a824b068c02c81251e5e38647aa8261007e0ff2092c08300b2086c1cd8e34824737b422f40ff809a42340638f83000e03849e8867f056648b40d182cf224a481c904843f086a125c24a80fd010212ac7ad8dcb06d6397207ec493092a39546e1903d1eaa05fc0b2919b0fb903869e8804d211a031c7c1867f0006022c02f82b30166068c0679125240e482421f843501c6468c08580070102038424a84931e26370c7f38fc7042e3d52070d3d1009a42340638f830cfe000c045805f056602cc21a843f240e449407191a30216020400380fb059e482420280e1224a0d34026908d03460164067920719f203f413382bf0f4a1d843bf83ed09523c042328d6a81fb3c9c0998e2681c3017c0268435087e000c045920727a2449484680c71f060d0407182cf0346048c37786d1019e049c33f91a30166042c003834d0fb2098465c8ef91f66038471340e38cfe213c79185a30166483c32f80e509de0954300885681a712c402e849501c6034c8ae8ffb1cfa37c475d83151d41034e38593d501a5038e091808d0dee1dd47fd8fcf20423c6418a8e6081a73a1474180e308ad02361488122810f016402e8ea6800f001c001843f086a43ec0269209240e4f448469125059e033c0c7808d01be021c07e84b101fe1f740998d7722961c2c0d6890f01a640941b48ff481a7034c27b83691fd103fe7758f651eae36240be8139222503f62028435087e000c003808d009a43ec9049207224a022c06f808701fa423406793d10cfe0b3c02f82f30166043432f85a3010203fc7758f651eae3d740cf858881ff066c3ee813322961c2c6bb81ae810f39fc7688eab1ac23a3c0cc814b010e0da41b78ebd22763aca06fd3d105da43d2046d209224a063c9e8920721f638247338e1d1c7200040bd808d1be61c3c17683831c92390c34a8688811b395c8c98e66800f10fc21a90fb080a001c0468df31cce395c27b80df0b0a482490393d11c3a0b3c1db86f70eea4eb41fa8e5f093a020473540df8396013411940d39d7a13dc80d408d811a001c001808b087e10d487d804d00be482490393d1211a44947478f651eae362479982cf056643d406380cf00b204e427b808322760bbc7c18e0b1e8e02cc8a581a304c2042c8b091a3093a3da2048caf514d20a2454e408d811a0e540e5805f0006022c436810b077215dc02693d1211a031c9af8f82811b001c001808b21f6013402f822f27a2481c069908d224a031c7c1867f011a165c1598090811b0b3c117864b011a18bc6d7839b1da9034e16790fb224a3aac1cd8da88123199408580b2811b0b3c11793bf224a43d489d83f11535001e21a81cb0119000e21a90fb0396000c0038ed3011b0bb487a82c9040a4214140884e810f05e407f80d3007e4472003c003087e01340e5805f240e021c9a682810b3a446c003920f045e049412182b32412423404790f51c8e468c06782ed021637dc76b8e811ac63a4c01f814b07c1001e04382812236072c9a685970b0a16749038091080a10d421f8003000e1254026805f0782)))) (q (q (ReplayFast.packedGroup 6 0x3fea160c3b316fa2ddc1108b7084d70b0413590e905e7176434d426b857e0b0408d82ab04d619ec695426b87a600141378de120e2172c1d9901720623e74228845304d61a6c2ec903b080240b42c88d6d05df49fc30942ed96f630ac61183230cd237ea172c6a716f90b8e5f986ab17350b66337854b256d0b0613d869b0bea1a8401b42bf97ea1a9c5f942ab982a0a463538c1684f31a9c600426f983e1a9c60e42678d461792131c6a913fd0986601926d183d097604a897084b700e42b1424986ba090e31186a48483158422c4233818a2ab2117c5ef274908762fc84908437086c4c0830d1681086e18783131281085e9ac91b082af055c65442038a9e164a0a9ccdf02a63a4a09ec141027a33f20ffc1ed0bfe4d5a0fac05b054d06b62fe906c8347132c0e2419b83360b2a0cec2cb0cc632da0ccc2cb0cc613ba0b2c1ad05950196288810f086d00e601c830b03323a7c873887b10920c443fd4061899615ba02fc3b10a96090201cc855007221ec3538875007221ec030885f02ca06740d188631f7e21a425f805f00ca111c1d085b110ba219c85b91bf0bee1e3c42c86450f86181430b882b10dd068e01c887b097e017c032844707423efc030885f0cd605940ce868b0fc61ea43c587bf216e238c46e912f11c246fc2fb88d10c8a181430b882b11c906760d188130a062042030c4bf00ca017c29d844a807307fc34b880903ea22ec01c88bf03fe3b74446811f00720664030819d1bd206f4087883283ff0c740cc41f58332071e28b8bb6836b0ad498d41af8a0a42da0d6c6631e9906ae2b985170cb63d320ccc8510d5221ec0d6851b0331066e33184f2833343940cc819b061600e446688510d5606ac47e41ad83360c2c42a41ab80ca017c97c41a38a22142c46d41a1996e067e33182c8833b018402f81371011066e42886a921ce21ea0ccc6a910a105f61d9822082f3140c85b41698a9616bc2b541658a4e207a0a5c3550676071a09fc673181d04e65578ae90b662bba093c1271a6614d482241338cc2197433185a925d6213a097c27b03b1049e79483ab1a5104960fa82e28247042c96a40e18a5e13d206fc10f0941035e06b817d02f6387206bc00102f23622067d2a1192e48f464f40cb8a4e136205ec7371f69026e04d93431dea2b9a04dcaf51d8e2aba046c3d907aa17f47734089881620e2041d039208e101c827408181022ea43538baa81031aa43558c2a80e3000c16d4063916a3e9a003cf371b5a05ec7814003839601341198003277e4f42001c0cb058a44ec904800322de0ce49e9867f224a001c3524059992a31e46428cc91885011e64a8c8518c64b44621403f88aa4a12003d1a303c64182001d3d1009a19fc0658003008e0b140388665099242340619209224a0c6405e849f0886080c02c81e309fe001c01f896f177e2dac5e98a0f00870c6c0b092e4807f013433f80cb0006011c16280710cca017c84680c3010248248928319017a127c221820300b2078c27f80cf059e001c01f8395244a1aac4df8c6f1732323c9ce8a4e807f032c89d8063023248242588003240e02f424f8585080a08bc02180df26ce00fa038c0cb2412018c08c9125009a423406181e3058a017c0b8808680b3032c0e58003240e0b14026805f20ba038c33281ff01c1011e21d807080871804001920727a2449412a867f091237b48da403f807e000402380591c6638dc021809a80b3020c1b482611c32388406b8e1a808f063c24f8d811c9a02347188639145100fe0c78119096200fc0238d811b7e36846da86391b7228a2023c0590246022424980471afe33e46c6404786d204cc6d18d6b008e05e423041239b0e0da46d3403f80b200fc1cd809b02463d1204dc49308ca12a48cb809a82473cc47aa81ab04c2495a003c6a9000d042614489c0800f000c90480fb00e213fc89281e3000e0e548fb8365244a1a9c07fc96d177a2f845e88bb3141a043c22a8718800f01c421d92070196000c89280fb061607740f6800701be13fc67380ff021216ec54d410981fa2ec45dd9221179d03fe3538bd881fb383c3d687e7243901c605e849f0196072c00182c522760134221914507f20d4474b80fd0d3214ac29488950c8a05a490782ab00e103f605e849f2412151a038c25500e209e42d0845905b103ee28a80e58a4e13d2071d05d09e50386001869901ca22541ca40bd8006013490380bd244a483c06fc5fb240102f6026908d01e2033c06180cb0396000c9e883190cfe449490382c522764824031805f01be10ec9df811900b2078c05e91a320c23e1c25880e11ea238746c48f471eae3ccc775804702fa0e8c1308f2d203241c40848f5d045e12648b140e181c235dc9f040e19c723924704800106d205ec4e340bd8cfe0b3c02c84050b463c8c6f2920f01f608bc071819b01c238e47348e511c92395c735800104c2020c05e40e380b23d9c7a88d891ed23d1c7ab8f330106098c0d180bc81c304cc1cd86ed1b760da46d440df888645143524081810243da069c6a71535032e0e5804d00be0b24159820501920a0442783f926a503065388ae9061e2a52059cb6117ca0d0c5cc408d800239242348e4480c7037c9e8804d211a031c7c1867f260a000c892804d211a03c402f920727a2030c0638f8300c60b9404680b300ba122418b8abd0d52) (ReplayFast.packedGroup 6 0x4a65fa8bef0cd22fb42a584cd0bde04a459988df23f22842114c6a917e906be3a4861b0cf6156c0eb834e82d308bc08d864481271f1c0ae8751089e0ca41079156807b00841e9809302d22a9c01e867b0c361d248548359035e116c552861b215208a45ff8c03166a11542a682b10cda0a440ae42298c3613341148c2908aa14843ce920b0f860b02114c4cd07661d241ac861b2152482c1148aab08aa15342908fc30f36085457b82bf856219b43e341af8ab60d3c85681af08b100f6553803d17f2305c9948c130442301201ecaa7007a0afc5ff8c0317fa16c433482e521522cd415882910a9a11543e387670f821eb42ea8eef1b2a083c58381dd070d0b965ff854d0c0a0a4488342bf899a0afc6148c250a9a1b0417286050b0e42a49058b4116260ac48de8eee85cb153488342bf84221b041d98c210442302a01ecaa102520ecc266803d184a2d042a582b10ce204e46fa403d825217bc30b803d042316c4554403d899a0ecc1088b3b056219b46fa85490bca113c604803d0f12436c82b42118766152c33482211bea0ac459b41af806249f20b4c169182e1aa45d04169812600844438169042213340d782bf174e22b422a85210f3a07e43e185fb1dde2bf215fc4cd057e11543548521119e1e740fc87c30bf60b067778b12835f13341d981af17562e9c5d28cf3094506be0d782c0807f153422a84cd076600fc92987d30f1e0c9c91842c18d820afe3548c28855711543d5416982d2084660186a9173905a6010861702d219ec2ad834f0e92075e856936719ed05a644383b302d22eac5d28221173d05a60b481af8d5204e20c9c0390bde185c322822f11d217946838659016905a61d986a9184a44bc3d78791004a200a08dc0391a0e1c02049c02116ea2dbc5b98b7d076613340498b7908aa084486f409396de133410888030f12436c5b8822116ee4c641a740438d522d8a010c093004205a45f588b916da2f9c08d8b9b035e25c4508804309fe2eda021c4cd008505a655281930126008453d81690a9a09ac45e8c010d562e740d78a1302c2075c148c4d117ed075e0eb906b0c0a1e8487490a90eae0d049f88b3484d7115413541698326024c0108a7b11922ffc613927b099a1aac5d3897d02d206bc50e810f25ca138a0d7c0390cea47e4301938b133505a60ad816102d228720c9c093004229ec6088bfb18360c845d1819325a21e843ab81af0c0a43a4854834127e22ce20d7c03925a21e843ab8675099a23140eb865506560d0418e93928327056c0b081691431008601082be819f00e433e843880433784049826f00423054613809b0d810086148803901260f4c13783b30326022c067845508b618d431b862b205e3f8c010903283270ecc0c98455112e1eac318888483271a9c61441698a5637fa049c1af060e06bc04982fd0326024e04981af05560b041d982e5182a304c0b487af0f22439427f925318090b9616083b3012606bc0ad84cd21ca13fc99842c185de06ba155c6750ab60aaa0d7c093035e156c33d82ab9d2e3aa433241af857e3784049800502b609bc15583b3182a308c0d7912e85570c541d9815b02d20a440d7c7a721b613342914093835e024c183411b8d562fca049c1af0672024c0d7936705ee046c17990e9217e09a60169274835f06c40d7423385ca2dea108cb6f0a062dc20d8cce7071242b410841af857e378404980050cbe13241e981af0d3209bc1d98f1126ce06c42f282ed0d46405a0d7c093000a06bc26483d304de0ecc7888081046630ac61182ed0cd2152c80b8df506ae0ac459f42339e221a9c60b81611bfe28820d7cb7505822dba049c0930d3209a40d7855b082e42b415541af84d20c1c134830304d20c8c1d981af046630520d7c32307660c940d78c12864b0314049826906460c941d983d321ca3c4427f816110061e3c3d681690a56286a19cc53321c90c961d98b7316f62ddc94c816886470bbc13443218d563072134c0930d3209a433d855b0c3e105c35290ad19ed09a615f80931bc200141e9826f07663c440d88c1516f605842958a1e83630a441d98f1105820584353852b1441024e134844f215a06c433a8459073e199415782ab01262fac5f98be717da2fbc266854b0d562e6c34d85d721522ccc187d28b0a410aae33a86650c3e490c67090e88127024c18141938d563002049c44f0556304460a8c13265205a43d7877d08da024c08d8b0b012a285c355819317410aae227826b05dd08ce61190e509fe200c3c787ad046644ba135c3b3099a439427f90de83630afc13490ad19ce09a485682ab1bc209ac00283d3099a0c3c5bd8c2b184630740d886690a963c447e283271be90c3e266826b000a0f4c13783b31e2240b47e282c1064e0c3c18ac6a718490c3e2a58df50b1e1a6c2eb903a84d7176c34d426984d609a417b830797e61aac9738b9a85ef224417b8c1117f230546099329035f05a43d7879112ee06bc60242f791220bbc17b830398021aac17ed2e717390bde1d98aad099a0bdc87284ff10061e3c3c487ad0f2605a401c8c0912f6231c33a8439167619cc86042f7818a1aac5d29299225d0bbe60e86ab25ce2e8a134c26b057e22441e982ab000a09bc6f085cb099a0ecc7e28f11206211441608325064e405c35185ed207615242b082691bea0ffc816858f05de)) (q (ReplayFast.packedGroup 6 0x303c4c08b41023e026c09881711d0106d61fb8021002e0ad485881b507c110160b08c16873f189c35241b5836a149c34d824500150e563548b4085130584835426f858a0e7a019c4f30336135c26a81eb03ca00ca003c289000d09369f5839e847f2c5c607401787ee10140108017037a3bec1aa852f047e151c25d8394802f008428b8405004214bc11f801704dd08fe1fb8405004214bc34d824d0c0608fc0de8196847f06f411f8efa88a34e6c066443f9ea64e547af44238c46180a0abc157195e118c2348cac880b0fdc0108423080910ee1ab90cf06d5108e29784230d3510e687b8194884714bc0de937f0322121474b84f2828334d40a08ed6880b0fdc010824d0809102e9bf8cb71f12031c0dd4405a6fe101432d865d196e0b2c672805303e510169c581ba849b0fdc0108ef1037a14bc34d937f013a09341b5838087fb0d340e443fb8a5e06640708f4d00aa234a1fbc0810cea15cc01043f586860fdc3a2825e800b001480843f1842e0c2216ec65f0cc6108a0ddc52f0d364af416e81bb07db49240c843dba45a335a16ec52f09de13cc29d81e30322121402993e321ed045640d852f022a0d7c0dd83452626064405d90f6822b14bc34d8361018e0b7408a83ab8cc64bb208ac52f09de13cc29d811503c50b76297831f26260b2490b8ea9032904fe181938906cd008616e813f06de008216ec021027e0eac6f08021027e0b741d5c3ab06aa3e1c1ed83e182de02ec00543db8bf60efe37f908301610eae1aa833b037a0e0414c83aa876f1a9c59f42c3837e151a124d06102de0b0c861423f847e03a498d82a70cba09221d5c51d060e072216ec021027e0d5419d80cf036a3e1c28e80251ba20eac294906d211217cc1da809b1f5e409c76b82dd167e1a9c5a043ab827e00841aa833b019e14740128f871ba20eac0da83d301364f4c81c8faf204e3b5c1d982dd16650eae6038b3912f2047c04d8ed6839314ac0e4413f827e2a82071c5fb0646193201cc03901c5021e01c8086829700e40a543a980720efa11dc03904750e9e01c939283c300e40f040dd807203720b1c03902c5044e01c8112829b00e40a643a38072379208bc039022d021601c8084873f00e4723439d80724d7a1cdc0390e2d0e5601c93ee870700e49cc436f80720e9a14ac03905290dae01c938c86d300e48764367807218ea1aec03922310d4e01c835286a300e49a9434f80724d421a6c039264d0d1e01c92c8868b00e44cd433980724c92195c039254d0c9e01c886c864b00e48d0432380721c4a190c039099d06ee01c81ba862b00e4371430f8072484a183c03924050c0e01c90c8860300e484a42f3807241da066c0390199098601c9062806700e401942378072417210cc03920bd04fe010813f0432098455189c905e60c6411b42f3923e1fac536426184c21c8404f4261980e35e433a932b12f20bcc59c83190601086609f802104322e8c5d5830313fe02e44af8b9b07662e7c1108ba50e920d6c3f58b2c813f14ac6bc8d2d013d0866429813f004202e41e983030d5226045fa8261144206a44c08c0f0a3a009410c8f53162614dc36743038a5635e46968025013d0bf69b7800b048a4aa418f42f7a3fe2aaa179c039118a14ac60881bb0691072601c9332802f42240e4801685df2bf43548b1285db152c33788aa85cb24ac99e42c18a960ac43388291a56e0fda146c1cd06e10a2e32e8661056e02d485f83708387216c01c85f9097206f486481c30d461922049c22d0d5e09ec3524021812602e401041858636043c0c2426b897217e430b864484c7098c510424189fe151a021c04316f908ce2f98d0082bb058418d872b27e1024e04992e7027f2ab43558a8a817b02f4707411d8562153410a832d0ea21f1c3398b9e8127378404d8081004209bc119803d182e233c0678b4120de2c4c15884cd0a521a6c2f98c290a9a085404983411302303c012851d0ce604743598a210f120c6a08ed18526f63f5a049c2b106521d4409f87c6807b1a9c5564021807a4b9c01e802101262fac5f38bed099a09045f8854d0cf2047205ec0bd0f6104765cd8b6d0cea2ccc08e8bef0c360a2c9cf411d86860ac408e867102ba173482d411d856219c432b811d0eae08541fb8b051af205845084241917219d430b85ef016a04a413d81db045300e4371922683b709ec0ed93672381024e0498aa082bb0ac41874093807a00841e98093105e2a941358aaa812700e4340862918222dd446284cd0126161492393970e9206bc27f85fb08b6306c586910d08aa08542908fd11f861e6c3ce85c30a721e543e187b5180e3f342ea876b051a13e2049c03916ea304426688c51832024c60d84550a9e08a487485210f3a1f0c2ea8c07042a19bc586815d0bf61c4c15885191c3e2ce2114c605220d024e60c8c11012619bc60340938cea02d42668679012504a68ab824106e1024e1a08b7516720d84158827b012615241b8403d804200f45f58bf516da2f9c5f684cd04522e6c16081290c361d240d790a906822fc4599854d0cda1f1c3a8920b26ee2c12094c2c1099a2fb45fa8bef0a9616c4334812917e21f1c35982910ea21f8430282e50d4a0d040ae85cd06510b9632e8be90a061a2c18582c8858322e415880cf16650a463e386b30f821e9c9808e0f041e08540ee83871609) (q (ReplayFast.packedGroup 6 0x1a9c5b48bbd12da06045e843ab85660eaa001c67d0d4a000c18443ed801a022c067811885e319f41ad92a91f2a0fb2001c8b3000507de15982ca8393112401240ff8d4e1aa407f416380a2065a08dc5531d5e0e3c95641198d522a6c2e08a8a801b08ec2fb811b0566046400686a301160e0c33e92f3092605a40b188f307ea0bc413b400d811608ec1c181190d0207dc28e823b0bee046c351823b011619f42fb83830566102c1d4811b25e6033c2498169042e15dc877800d23ae23b454f8a8b062a072429b843f0352272208cc23b0bee046c351811887d7271c53c816115250466045823b0bee4b5c1f593730706156422b83a10566033c249867d0612046447983f504ee4d6c13684ff092e1aa454744978d524c5426f86830f121e4c27d8a9082c719f42bb808b02c61994249838302d2041c8d841699f060c2208dc08b0c8a046c323400d892605a42fb91310aae00321f5c23b01164b5c2fb9373092605a406684c50c9a03a41f59091216a46c4249808b0cfa0334262823b0bee19141c1855908ae19848a74463819e118a24ac67d073e1a94140830888c71aa4231400d81161014071864d001a04aa249c35f0c3a1c02243c3cb1e0911f623b85c114ae2aac10a8a7a88ef45545334475958a16d4564446fa596247a231ca9b0b6a2a5a1cec39d0d02313a1cec5c10b722bb2001c0030afd08062a9867f01164b641e883bd04020e72230c213083210446518cc283ef07dc2dc850715a10e6e0458327073615ea22bc207269a4a7a21ac43500e23aba229c4e90cc9105692d825488170b6c9ba85828753247c2dc892880db482c05883a900d9101625e80cc853719f495483b50535098e131899d18a10fee41f804b089909ce1398c530a16264a139c5110a06267a0b4c08b0bde185c0b441798f1605e2071c08b01c508ee11d83fb04e608ec2d8888887f71aa454a43f78062007c0f943579f2a3e0c129423b86ae08ec045813f21510b9e173821184220b9c5534325846e1992139c23b04e60c921cec2370739000e001844687eb130c06643ef81761362192c23b0c360c921f6c2b300860c22192c23b05660c943a483ab85d20b22192c33f0476497c34c84bf21d617bc19284ff0b4e0f7c3548395872a19ac548439595222a3454983cf15310bae15982eb05910c96325867f0116151c19286a4867f1aa420a433b8a0e144c492431381160c5406691e30c950c36603850317f50bbe2fc821b01d21942167c6990a7e1912161c5f921c50b0634c86468577098416180cc847708ec04580ce847708ec2dd932c85370aec1ad8309231246c419f802d11ed098e2858503132108fe35386a917b108ee04586a70d52033c5ec421b8bf247920edc16109a20a6a0dac4b905bd04a61d58f4c823b06f4778823a813f0ac410a81ba808746247c340218c2e17bc0944017804206ac00b8021008606d404f41158dfe185c29e86f8813f027c5be88cf0086005c0108527023a1b3c5a08b13056204545108c0f0a4e02e46968bf5185208540dd8c16813f010c04f8017004206d60da929506aa0cec2938d2d21960c0c8c2906107de05ba0dac021002e05de2fd8d8e813f076c08a809f047d04768548357027d027e01080170086149c05c8d2d154a1b3c9df882504c606d404f8a1517d2302c0b08eef023a115426487c4813f0ac4268821b02c205dc160854d042a027a160c97d1842142c188854b0b62463210dca110436287215fc21523b106d60da8b3716662cf4135c16109a20472131c9e116122c145888af702c21344835854d057e1e6a11fc0430042005c2938b71277e02e4696894f16562db45bc8b73023e142c33584d108aa4a8c29041158042005c08a80428437419477741db80862dd41fb82b1002e008429380b91a5a1b3c6038bed18362c3410a8115143230440ddc45509a2058491a8524822b149c36780b9037a0fb42054043808604544c041af80aa08da0c1c3e1216505de0b087490682438208ac0430d52257a021c0210a4e010c00b86cf022a02e46c78d2d035e2eac7f681a918522fd46078177182e134422a818302b64aac0dd811f1681060e0c1852483770ad494b8131006211746af80ab1d1906be0d78313151506be29386cf02ee02e469686a9035e19f41ad92ab04921c020d7cba717422e6c22a934502620c7c22d8eb0822b221c08a804316fa10146078b13002e305c26881af1852047405c8bf4835f303c60b84d116fa2eac00b826b03b606bc33e8c2505822d0208ac8870086005c1778115062206ec189867d173e2d8c0ed8ba717420584268811d01722e6a08ac0170086221c3548b9f0cd6142c5b188ad05de2e840b084d1022a2e9c08e8b9b0bf24c443f1868b0b6207e45d2411d8f3e3bba08acb9f174213445b180170c2e17bc13581db035e196433e8ba50bce2cb42a5820f0562027e8db86568087045413180170042149c367811d059e34b41d58887017232dc7a692e109fe056c04f8042823b0c441868baa808708fc021888705de0fd45d3811d09a22e820e4c3150391076e30b85ef04d604a605a81db025106ee10d8b2c822b098c00b802101720fec27f8887013e0e5433e81150d4a18740dd4395872a2cb200bc0210356005a1fbc8c5019e2ce20dac835019e27c200bcaad0d4e233c1fb80cf036a005c5108b7d080a) (ReplayFast.packedGroup 6 0x38e0718ac9020e038c496852b06d61aa454d81bd0289086653a8311125905b601883990431051656a834915bd041e046808b04fe041c1e2843500f1041e34286a904fe038c0468003011605b448a89f51496105450681ad0aa6337403a8453054619ec51480ad049227b4165866513f64dc40f48219042a28f49b383f908aa28dc26c8fcf1b363f3408f8107086611a40a2416d81c60dac1ee816d01c6115c23a416d84fe0f74341868501c6023400191f719ba01d405683df02da31ac592844b18950f7e05686a9177a2ecc2258b0082db01d466e8453059607a48fb80ad0aa619ec1248665099208641ef816d18662c645c38c5f013e315a0b6c10f000213843c4879302da025458e811f09f90f76071892c84ff038c046808b0d020fec0b386a9153609fc28a852707b911b65ec85b117b9089e188822688c71cb426b8f4c87f7038c1b583fb159224b422bc7eb15a90fee1fd8a4488a7022c20c407583e201d2228d0551535106609983f906a110564ec85b513a90fee2dd89d887d706fc22843dd8a8e06fc1b48450878312bc62b851113450dae0018a74854713041b5939b04c109fe293808b04c218949cd827f0546169c32f93ab20810ede99c84de86cf19ac3368b5285871aa44b242a38b4e46a42d293ab267d068e2a781a281c7046404682a30986038a151c1190bf6022c19183670c8d04ae2a78fb882330b0c2fb91f900061a041db831f26de000c04682c30bee48041db84bf023204c409591ab054603a4688836102e21aa44e383eb14aa2a348938a6a876f023416185f7076d07ee04a81611e2d05662a78455057d04ae25a8159078207ec8cc91910aae04aa161c1190586023425f808b060604fc32542c38d520b0a1dbc4bf01160c0c326413f8d4604fa1d4c3a706d20ce21cec669076d0e5633082b705720c9c89842f78d46192a177ca830b622a12161ca950b622a5a13cc031003e4afa10dc61b0b49084630d874906b20fd40f7c3030c9506ee15b82ca830b4b7410c41198006046435486850cf6186c3a4821b072a0f7c40b8cef0b4d049677683fa811b02341ce808d037607bc04683dd04f208442fb89c9024a2a7c555866d0586153c52b80950d521a145458d8f259a2a9417b84cd057e29ec86583a902b6061215fc2b1057d0b0e0f78279011a2a7c4e483dd042217dc58780950d521a145d28d8f259a304c1d4818502b605848658b7684f308442fb906c84370b0c30e821b09720bbc1514211842207be04683dd04f207ba1eec2e703da0e4e66d86610f9d07be1c9852703dd0ede335866d16a10e4e05c85b9011a4b3453189d515721a1457583ad012a2b6c22a88030ef611b2108c08d042106ee29581ba8657105412942798a5607be877808d05cd06ee87782e6824b000c536408d824a09e40018553011a0f7404581ef046e17fc9c2867b0cca42640994125824a1a0419581bb01010cfe0f482368377049400b808d011606ec297869b067e07c40f4857900710cfe045834f25b10c562978f7b033213bc26b82f283770234092832b002e0c5419f86a7184e2fcc50f8249181a11f45bd8c15056206ea19fc12500060edc195c08b070609e600b8125824a02342938d0304f107e6300928082db30ec61f811f09a213ea092c12503f217049964125811a149c0fc808b0656049434d8603067e06f415a82cb1ef606440b682f2867f0924092c32b000617040fc80a1011a149c19f81bd2562154c53a847d150e24b456a8f7b03220ac4188811f02b60cb433d8751255a1d1c092433f83f20cac2e0800314ea2bc455d847d150e27641588ad503762b7a195c1f90b8216fc046831515cd092633d83552196092435243158aa6121a13cc1f90b8216fc573407d80fa460c68c841d1a4908066858d0f0832401a0fcc20103f108ee57f8bd7042a2d9a0fcc33f0233022c30d874902230d6418183150c9502360fc8cdd0476023413c808d04761704564408d8d4e023411d8aac811b023411d8118811b07e411d85c10a1a154c001808b08a606f4295808d03ba07a40f88a75065619ec34d81110bfa0b1433292d520ce43da195caf1056a46cc94b8abb02b60eb49698ade811b000c04592d91dce17f485a808d003e0e4c1c781330655114e0fc823b0b82154c001808b08a607740f48a750cf60444162866502aa0862088ca67074e052c1a08369150e11dc1c282b106520a1c088875288a707e411d85c125b23b9c2fe883f13b2299c55d846f089702540878000811b0234029937e887f08d4930937e847707e4100c08b070507e611d808b03f217e400b843f0b7e000c1008ac30cda1d2433d861b273e09fc56781430daa33a440b443f8b7e102e283850d18a108ee340809a840329c4001c23b0006080420583c5011610d60f481f1046e4102205c3c500f1080610080030cfa08ec04582b303d207c411b86650aee0fb62938038840308ec0018201073a069680a937281f315dc229400d8d522da2001c00d0006022c2314003811608ec21385530cfa07dc1f68261042e000c2bc8435087e0d6c11d81f707da022c21382610cfa3374066800d019e0a940f891f7000615e421a869b0a5602b407c81a50d0a102a21fc2b30cfa1a9418488b308960eae299869a800708ec2a9867d084e022c1f68261042e0acc00183ab0d461692205c6a9138e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b46ed81491cda0114498825d1211011609a804483b3413c3e5846512e1052681c8d3523ae107c922904f209a119c26380f51cda3dac7878148815f003c340851d004a023400b81d9277a04c476b80af001e1a04012808d0a3a06ec69a91d7248a4134200867b02aa0abc15a83b9059a39b47eb830b026a173c90e86a70fc6028412b41d983b2005c81c91d7213200c400f81f320de050a057c3d320da11ec05742578faa4ce44cb41d980aa0f4c1ec906f2639029e12b80530906154405386ad018e07621d6c43d1ca6242448683ad121512a6353892c80c30184808441d8d4e2d0a1ccc7f7069a180a030ced71f5e0b5c1cc400f883a0184185851d094e1264007892e894f43d4933449d80fa005a212d09900d51076937806088074284093c545070902f64a88985017a24ca03ec07d024d071e02a82cc802b01840e3824700290eee21691dc854f24fc2848b1e848f24bc2848ad6815f49a43e5401580c2071c0578015048e0a9a0cdc52703350a9e293853909e90a5618b89591ac9061632f865b0309091e1238295077a0f441a34295862e21e439693ab0a4e026c34d847b0c0600e4099867b07f500e64978ad714ee00e408f8ec8848f149c12385790d35091e02a85270d3611ec6728099046e14e4277403995ae0fa4577401580c2071c29380af03ea005401c81270313062484c40398116026c03c81e903e200e200ad2690a4e1a6c00a83bd07a215e41a340158a4e1a6c18b809b002a0b2c00582b7026635941c58603052a100c12380c70c4e2b5c57783e9057a0eea14ac3b9052a094200ac2c50136149c0fa869b002a41bc12583fb054e1a841c0401580aa1f2c27485270d36180c0f98e95090a3de40e782a70d3a0eec20e84131bae00547b3441d99fa005465943bba09240fc2e68fca854f14ec3e541f585b64dd40cd40af8a4e1a6c1dd80af21324eac26a84ed0a8a0e141bf80f704ea07d2057c499083a475c2a2838506fe03dc13a80af054d1076293869b0696107404d90111b66151400a8f40883b15e41de83d1058e0b8484d883b06a10eee24c820124d210941dd842b083a34221ddcd13083e400a094c3bb02510d1e18b83470016359224cc2db059908061008d13201e104c804406180c213fc5db802480c34b9c0308aae88d7047c5ad414b98b2047c5a64061893a4b9c28e814b062e04c45658061035a116c2358499093f29dc08f8ad68933128c76640619d8e018476b8499023e127a24cc9f709322d6a251cabd08aa2b82235c9a5131626b425383ad21721154235449f9472126463d4061934a01844da414b893a4b9c28e849f0cf6128c9df814a89473b1c808414b8296041c0ff81ad0456010422d8fbb074e40342e686a32025127e80885b715dd12769738af48933043c1d892551135123e2478af287d70a8c2a3837707d5125e33d82a3074e0da42a3448f863a1a5a243ca9925ce2bca212d00f1a1e10948004437821e16bc2a5843688d3134c3a543cb91822054283880a83cf1cbc24783cb0a5a17f47bd92b900a200e40f380a501d6117c85d41b5836a4b04234447d975a142c4b0446f92ce142c5e044698972194222bca4502c2321221dc6690cd62f12205c2810d490f261e580e284cb1a2c3f1854d04ca4c321dcc65d0d5e04bc35243839ef6066c1e8834686bb2dbc2838b84861b102c186427f83da20b477082c707720f241a840dd8a9a37d2011c0dd105a07b401187cf1ef60f441a840fb81f609fc0f2816482530e0c16440c18d5204a428780c08253030427f86810251030635480c115310ca617d825281831aa40608a6a85f7068440d83bd06b9030635480c081a7248c17289208183030406941a3977a0b945d940c18d52030417d808d0cda068c34589c70bee1f8c3c5891d1b1e2a3c18d8a9285f7030411dc5f723f1068e34082fb21b903063368681063e023421d80c10d161f8c3a781a306524dbc3548a0716ce08ec158832d02c22f32194c1a3011a10ec354832888a7440c9e9916e865317ec336868101821a2c3f1878b140e25a46c78bb906362f320d1c6a9011a19b4340843b01821a2c3f1874f063e35e41298bb926de2d9c11d82b106520d043a48bc303462f52129c2cd034204b602a812c83b30764129443b8d5219b4340831f011a437434587e30f52383c0ee82cc878b1aa43538b2e822726ec0878a4a808b04c476b402390f2044c022866100450e0e33183c485cf0d5421d413985ce04e20a6c02902990d3e1a780e39036038a18ac81b0629087625c821c865f14bc0cc42f590420e0a097c32f025d041617a8104829b00740a6427384e6244206ec82d01b9044e4168112840719bc101435d86ba0b32228c54d08a10d3e40d834e88a3132c93c930c886b10d4281851112a910d64a9850b17090b7632d82dc882b1a9c1e043258cf60c921fdc02325ed0f7e353845087bb09fc82043af87620ebc5bf43a389960ac48c6432587460c921c5c66307160f121e3c31101f90f1691d835087333f5c808873b1f5d0dae78f8e6d1ed61f7c69a43358cf645bc7c383350d490cfe62a811f132909fe1e382372291092653385b514c5048e34c81230cc9051609982c8811b1a9c046410783d206ea071c19d196e07c419f408d8d02000c046810701c6027628a852f0252066407d81bd26fe10fc34d809d2455) (ReplayFast.packedGroup 6 0x3e00780350f9a00ec16d807f03760db4165800b018e19841128370807700d43e6800f06c60b6c24c9375103a01fc9de81bb063a0b2c06c80c701da03bc078851d004a005c04d820502be3e2c01d8ddb1ff210f4882403b9f423e6c2038fac806b003c01a822f006a00ec1668295045a003c7d893bd0bde0a741508045010a1912022c1bb2316009428e80568077003c01a8d2d0bde011401d837b0a86193201dc045001e00d42f7806d0076193407a837c807701149b7803500da003c69685ef1ee2439c662803b0a3a100432087cb01a1011600780351a5a17bc02280a5070a0b041c0864d0a3a00941628615249a100434f8f0f00f6475c48f407b80aa0b52022c00f006a0a741508299008a0c5c18e829506ea021403d40d1802e0d9437d84730e5101ee88d85ef0c8a01ec1878f8680f7009428e8f63274e015e1638016808b00d40078617006a003c2f7803b25763dc201dc5e70cc20b2201ac03b0a3a00d4012800f1f62026c9de80f2807708b401ac057006a4dbc00793bf06de114c28e802500860ad463e837706f600ec2f8869b10460d94669888f216900ee04d83971f5e34d476b8e6d1bb63fe4813804501aa034201ac057056a003c1b7851d004a04640218f0f007601ec922803524d20d9201ac0250a3a026c9ef8f6b1cda05fc6ed8051072e07643638035015901ee02b82b506de046428e802500863c3c77d851d06ea0cdc03d80f70f9600ea08cd2bb00ad010e926804280af003c02b81e903da15542f88153044a09f42f2888f1105015e9738057004a0c5c28e809b01e734d4736804502d5015e02b800f04ae07fc0f485550be203cc08c815281e703cc9b64257a5ce009428e809b04ae05ae254892e80af4b9c0078057062e0b140b581e903da054c9bc90bf0701054e1b285f10aaa054a0b5c0250a3a026c00b8d351ed639b402293df02fe376c028839702d607642f586c70bea02b20ecc6590ab644a4053416ba48a0af48eb405780ae0e1400783650be215547b8815380d205ac418405783b2129c02b92e7004a026c1c283631ee243d48808060823342fc1be40a5863a0e1201dc97f0d4e2602007c00f007602943e6836d03764ef424c807f06160c74165800b054203b428e802502be08ac1c0843d1b220d0448189ef13ba279c4ef81190cda1a2c35f825e814b00ec0058153001e029414185f7210633fa141c00f007608b405280250a3a005c1418017001e0b5c1e985f908f21a6a16bc153001e00ec9de81bb045a0634173851d004a0b5c31e9082814b003c01d93bd0376054c0c682e706f602942fb935685cf08243758748831b0e1c357920a82a700ec005800f00764ef40dd8279045a009428e833d031a005c0528153050719342fc83d3034b050c1734153801e00ec116851d004a0a0c9de81bb04f20cf40c680a5070249341158153001e00ec116851d004a4ef40dd8279067a063400b91d705ae186c20040a5807608b400782a10149063601d81a5001d0296012851d002e0b1c3e592690f96491417381430912063405242e7a07240d42158d1e858f19047d482c705af475c200843105cd0a0e0dd833d04564ef413c822d06c6129c02b8061023224ba116c31d045909e68c586eb070104be0978a650a9e298a0a9c34b1b220b2c7878331087a240a097ca6914ba294c5288a5b073a0e8a01dc2db001e00ec09781d902a60b141bd828319fe09e484c87cb002d0a0e01d800f050600ec09781d9176e0094007815305ae0b1417391d7002d0b9e84c8401244a09e216bc055015e0a0e2fb908281eb03d41734153825e0764007828302a617dc16b41538506129c01d812f03b22edc012800f0c9a0de416b8f9105fe054c18087cb1682250408c825686034264200838f24490b5e16482b703e6005c00f90990f950a0e0ec8bb7004a003c14185f70bf218f432182c907a60df4331865d056633bc00b8431014d0a0e841803a825f00ec00780b10bf6420a01dc00f00760c7428e82d72816003c01d8295063a147401282d707024934787812f098a0b9a097c381016207b40f281eb0bf61b3c9058283025e4da412a847f24b104be2fd836306a61014075812e85af00ec00782a1063a147414a82d70a8e1a6418042d7801e190c840412f9cb20f4c1d6403b801e129c8968137070a0dfc9b782c9232204bc198865d0d221474012843d122e244c4828903023200ea036cfd300d90b5623c86ac85a7190c3fb42c788f20f4a149c8c91172228444088350e06230a0a9c15305263ff475a429385ae0b4c75f415385aa3e5a09ec13d02a509764dd8a4b16be31ac5ca815d1915003e0078363012e121a12bc4a702824042128c6a7137508b694182c683b34b9c28e4149932a26c44d49221130d02be98e83d8812f1a9c578403da202440c1be400f807a1f340078681004a147416d90ff00fe002c0dd801b018e03b4077822d02e610f41288d91012d029e20091d6807b003c34080250a3a02bc083803d0292076466e8cdb0bfe340c32c86e7014d0766046800b04563f5c3538476829300f4057800f0d020094046851d1a6a07c40f685770af24efc0d6813107aa02b44188ed71cda0e3c6ed904d026a42040ec403d815e003c34080250a3a05242bf92d90526475c01e4149815e003c3408025011a147469a836303e207b49df81ad0262)) (q (ReplayFast.packedGroup 6 0x26fa054c0a901ca331a0a2cb91042a2c8a044c3d30145020e0418421028a40dc207902c8107020c0449035082240aa0a2c41b081241120a0c6590281050e25985f3092101ee0a1807a823f2d8408f8c82828717042df89b2828317bc19985e4827b383c8b98c9a827702346358b4b078e318a096c9bd122e26944d6895d136a262c135893e825728cc5c48b1b186a31840a5809502c2355a094c1290d4e04ac6338c571696318c5c38c5f0a96365415892f082574ce4270878f0f221eb43f4921d02560c445ac412b8ae236541d98c4682531a9c08ecf43134626dc4cb82211365045e63789bf149e323c0c08b98821b45cc4da4101827a344c7a0813b1d6d03de303812a81eb1a9c53340eb85e64e1434c8f7a81c33aa40c740d9959629a42258abc81a728845fa8c031302112c58940d189462bca054c3f3028e0402051d1d7085a48641dd4099924e034c49740538426329420684db0002014c0bd8e02810b32f46658e4e80a7385c2068e18801f00bc1ec4005801e001416d90ff00fe1f34005801b03722062007d2e7001e001402981bd1de214ac8b4851d0342065c0e391f902520ab2029c00f000a147404283c9000a003c28e80850a5e4dfc8fc84850902014a042c005001e147429782950132038c042838281330014007851d0a5e06f40c8937f052a02640519217263d028e165800b1d510266297819d00663344029c1890939003e5db8005001e014c0de8235101a028c9304053801e001400a8053010b15e48fc4053800a003c00a8393087d005602b83d30132339419781af09dd003e00a8005236600140078235098e03ac9bf4015800a005483a823509024dfa00ac00501c20094007809b028640e2007c00504760054002800f00a602140e183d2810b015c18e881b059a04a407a4053800a147494a852f21de014c6bc931e80a714bc877937f00a606f46728d2d00160cf46c79363010a3e2202bc52f0a620f4a007c015000a003c87780a9065e015c27740a9a1de005416883d2802b0054007800501520c740de8ef1067102a6002851d103606740de937f0066058c9b192950d3602a4042c2ad05ee4aba00ac005023a00140078bb721de005407080250d9e0fdc06c4015862e00140078bb721de0674012869b0bf2005c8eb82cb0cc6197433080151f52100431e918519de169200ac0250349003e2958005801e001429381f4800b003c00a80d1010a13ac8778004816349340864005801e0344002801501ee02c494a931e81ef003c068808509d6001400a84b901eb1b3c98f408581a2001402a8015001e021427784d5252a43bc1eb400581a200540028295063a0c5c00785271a5a03d4165800b0706197415b838b031a08ac29c8119027220fc2938d2d074203dc1ba81870d4903de32580090c0a296452f8a610556299207ac165001d034600a800f0a4e13cc27a84d521de034400b40e5a6c2337a068c53901a1036606c8016810b149c007405789aa015494a83d68073127c49740158072005404281e9002d00560078039006202140f481d10396015c672852d002a13bc32d92ad127647543e54015801e00e404281e900ae33941d08005063a026c15b830b09fe13a444781cf002a199c345809b1dca045a02bc00f01ca003c293818900ad036684c91d6810b001401c801d00620d1a01cc03901ee005a01cc00f000a021414a803900aa08dc7a680f7010a00e402a800503e60b1418e809b07420c2c27f80f50c0217d41fd80150cce1a2c08b800f0072001414a808500aa03dc07a82c503e618049f583248073003c06c8f4d001e001418b88790e5a021418e80f701360e8414a830b09fe0b2c1c58119127600e208cc441026500e601c8119073a1a2a08cc7e70eee1f8c3d48119225e049e3538aec82332b8c5738ab7085e2b3a08bc7e70f661f8c3d48117225e225c575411795c62b9c567820315c903de042800f000a0ef41e88295068e15e411b8f4d01eb003c275869a81e7151403e4085810a066c00740d98cc60b2a042c005052a003c1f6801b003e021427880cb09e90216002800f052a0fb40f8800f0a4e0624030c01700af14e403e4015800a0c2c1b18015090d001624c80048077131c03e4005859a0014007803b0bde363a002c03b001e4efc0308055000a021402b80d880c3003c9df803b06ca03cc06a83f7111e426407b80f500c103de2938365030a13b407ac403093903ce421800e81b3223c98f40d58bea363a01dc03b0599029602e8a2b17062c54620803d842a058473a403b800a4efc042800f0076015402b812c80774efc01e803b001e149c0528d2f0cb6197c26a869321de4ab4030c01700c2029a052c03b000a003c052880f002d029629380a521de0fda052c0a501a3426403e40a585a6049a01dc005001e00ec02a8527277e0b24042835102521a6c1de8602810b2564020407b937e16f44da4057877a015a002c0050599011629c8035880201f2002c045001e00d40f68363108604e46c7906f048a092c1be90fd002e018403d800505d6118a03dc385001e00ec9f591b100f5018619d8246800b00140a0806080f724ec42181390a8a4efc00b8201007201b6353821880af0d44164404580da44b201ac1eb03ca07b4007803b006a180404c93eb07ae08dc08b838f028900ee00780350d32067c27940359b1e) (q (ReplayFast.packedGroup 6 0x7ec5404109807229a454482151d4903f690e87e30fc21a9c5738af11592114456a40f7948e321c5c881c7023d029601c8abd14d212344ed4085810a29a2008c01115e9027e4ec8109138d02165708af313b62b5c53b8a89013e2af203bc6ab03a500465798aef14d22a24048801080bb28fc5268cc914710086010801901860e3441d81c1211a0c7c09b87fe80430b24165831f000a0a3403b805d01fa02ec0b9872d07ee02e425f926500421de49b8845d15e600e4052405d863e001418580fd01760fdc396839d03ba02e425f92650042023422e877900ba24d4245826304e6140421a89a1056215346ca82150f4e1d343de86b3065a147c36b405d811a0e7434587e30f521e2c042805d099a03dc18d81491c1e26144d78947127205644ab40f7899a023434587e30f16200c3d489e301ee383c4fc8a25148205644f940f7811a290c1728a2680bb03dc7078b4900ba30ba07bca7318620cfc02e4085811a1a2c3f187a9025202140a489a71c52260a042c08d0d161f8c3c587a9025203dc08784e50742021207bca3b05ca288a042c08501ed04a662e8e0f18b503f618f80050bee0c0c90040f7985a128461b4077851a0b2418f800506c60b2c0ee830b031202ec0b3872d02e601dc4478529096603f424380e501ee13fc120920904d903965cc8c8f149e039408fc1611d0103de0b380f715c24cbc08f89db0636043c3c781af0f5a04f208fcb89169a31a462c825718c903f6128839d0d161f8c353878b023e04a44d980fd137504a609d831b01bd047e52580fd148901de1658189017605cc3968167051a0774164830b24ca047c094848b00f609cc03b899912ba26944da928d04ad01de570812b265e141463d8a39187a152c087807682530b2418582cb03ba0a340c48167017605cc932811f025208344da4129a4ca0af208fc251073a1a2c35381290fc60474121811f0f16037c0878161186606c458c4189851a0b2418f836305960c2c0d692650312059424381b9057a03de48b89b912ba252c4d680f7127d05960b282518d4e01ea0b2c08d073a1a2c3f1878b0f321a9c0b282ab04a226ac22a89888557037c155831b1496115451442ab98d611546194189851a0b24185831f035a0b2c93281f103d2001484285f10556188c7b1902300d200bc2278bc90e5a05cc1cd869f055a01ec35381890256141456b42ada4ca421415682bd0313262c48b895d129626b40c4893e857b03644ed42ad873a1a2c3f1878b0f321a9c0b2c165132e26ac4ad86b11229059606f816518ae0c6c51b416589a20594292816113b1037e6398c5f01be28f2155c5f1274e3dc485f82a9a0fe0e02146c2c9063e001409fc5271b1e1e5c8a485150092196c15d83590d4a04fc21140218042050432c828c8543072c355811685331aac54e429581223f6a141c34d0911057633d8131034605c408b815d050607620aec93502b90a0e3558a0f12de2cc45e58bd317c60584449403f8ce600fa13ec67b25d205442d2417b82f60e2212fc53b21ee0642110c34d212106be64c8145035d080e2fc845f0851077e15b838b03be08820eccb6b0d562e620e9cc9d19062e646378c9916c2074c265820283a7293c5cc80b316c2074c64740f78562058407b41a9a51a138a086c147022e0764100810d1b2a2e4c5ef8a4918d23224139939c822f2f945279349137e06a408b42018f5e1e44355820083b3051c0ec85af17262f7c6348c8904e64e744dc420192de097c100426b97c629345cb8c8d18da4e744de425f941e25bc0878bbe82bb2be457d89ef16362c0c49f8b210686057205ac3610169095e15882ec828b051464b424b91f62114454888b11b21c0c47a4247a0460e440344243947a28c451492211489051e63d89b5028e14146324235900a1fe47ec8806845b25745c98b8317122e444fe8437173104364df810d1371072e0e5896e84430e34867884511523f6444e400189b60f94000420d9296257415881fe84070ac416c420197963fbc5df41ff9296262c4dc89a5133219c42a584cb222d07d620080a283bf08340ef840a82d7064c010816b0cb20dc2079c52701e613d20ecca490b5e291a0e5cb03141e2ed42258bbe838f11ac63d41c38d562f7a0dccc9f189a2d846418b29149e323c04f8b98836302546bd41af936a319463d8c970a0a31946438c9321e20aa496341a584c209020d1d073221a1a920d0c361073d004e0648845104e22dc44588fb11fe189c009406b80d6034a0cfc225217e090a0cdc6ab141e25bc5ef8bb5086e2efa0ccc6ab1769062604a8188832f1aa44b441359976384467881351d0906366ee8dab196237546e38f2b1b2d06260b08d6e830f48b41b941818d3a11642f240738cd619a40398c531872488463b4141804211640a041638d4e1aa405081a3047d055e3548157047d057e0af83df02c505fe35486a7078a2ecc5e88bbd17ba0ac426683b31bf50036353800c82c703040b1823e82f7187c33d81510d4905ae1179379006211620b2cb87023e13820b1c6a701421aa40d181b108d9055e353815682bf1aa4353896d0a222ef20abc46d034501de1d9922300ed054e34c8198829702140ab813500b901ee1e093488067149c019400780f6245c4df896f000e24fa0a3c9b518ca321c5c88a47273a2f6a08fc9fb170e043c4ad40e5823e) (ReplayFast.packedGroup 6 0x8401e906f010e001428a806590fa0192043c2b10332283c5e58be317a619cc2a6816109a2434a03bc5271152076403b8004808f325c5c88a47190e31140b084551e3500e601c8415004241bc006803d19ba00e40234059813228b42688a2e808f02343538367043248743f187a90f161e6402380f7022a01642a68897038a3d0c99c933b01bd01666358c8b022643c201ed06f0cf6156c2fa861f082e075c9744039804200342938d8f0bea0304002851500ca35946c785f50182001428a81310a4e019442687ff044e2182010c00d016a00140208211004100c603a84188043003433d8031034604c40b8802114d22bcc54489db007200f45704021801a19ec07280590d4a0d04018808d00421a9c0508219078209745648ae70212099202cc03101ca02d400680210d460162023cb8f08ae011a02cc6250cf605c402080050546068c1d38131061603340df838101d24d6c353836700b20b7c07e84470786021c90781bb04f1021e7e480870b5103f68558433091101661e0808d0d161f8c3cc860300b21a6c07b8533266d0396018800d016a010407e86a301c903f602080e50c4a06b422d808d0cf6068c0988107040a03340df838126b602a435389ab1312256c49e89491f1a26ea072c5530cf61a942d28369020e09e2018c0b500420034016c67b0c3e1a942ad8041000a0da4016803107f209e490a40b5801a02d43a4836104ea19ec0a8861b24ee4e7a016c55b0cf60f8c0cf8223006e00b426c40b5804200340bd80c102b9008600680210e92186c867811102e202d418f92b302622a244ed8ae10072058473c4097a3461a92010c00d0a4e025c01040dd8a2a0122010c0b50042003433d81a302e202461528a6915e62a244ed809115c208540b08ef88043008400640b5801a149c01080c1012f001402080778a2a01961f584968043156c30f827d0c3e33549748527000a0a8c1b4913e801b008400680e5053a17ec9008004801b02d4006806500ee2bcc5778a7715122b5c56589db0a9e0ac426586b30f1221c4497406583660084072906f001a02d404b808d073a001408f80fd036e153407d80dd13aa2ae4032892881bb037426586a715a9037615880dd02020ecc188892081fb03f4541411f812e023413f830b034e03ec0848101024d042626693028203153c0e286a70fc60f0490e40fb8d4e2b22072c0b5001a030403b8c7501822bcc5778a771512276c54e8ae10a9e0ac40b0829081ab030409b40b5804205dc01080b5026e008400680c1016b20ec05a40858bf602141df40b5800a02b628a80fa810b02140024099899a132c51a400d815a008444780d5001a02d4002883b0132059c0728ae902022d345ae89f716c22d1424584371295040603b8c7505620404139854b0d6637d43c48acb07661374094898a82030ac403b8c75041a2b2c0808c4114563124885831a82030ac41d98df50a9629243f58c7e81cb2e345c4895d0a0a08b205ac00d01aa223c0568101016a059c08440b5804202d4072410995962ba403b8c7503a604243558b3082130ac40cc83b31bea152c0e141019512003606a8021111e02b40068005107602640848100822b0454172841c822b1a9c5a541098212043e3538aba82131a9c082cac915aa05f457641019076001404c81b681fb29fc5428a8102fa29f207bc68b0d4e1f8c5c3892b1701003606a8021111e02b400680f7016a059c082823e81ef0394080800d111e02b408280fc81cb035401085f50d36223c056861701ca005c1e98401032608bc16780f7014504161ce817e82030354010816701ca04e207ec0d5004217d434d888f015a08fc30b80e5002e0f4c1868193045e0b3c05380f7853e12b422c400d804203dc00680b58cc2197405a821f06e103de06a82ef004217d434d888f015a469c006861701ca005c1e983af059e40e4286835c81cb185c2fa84bf0c920a5c05a865906e208f416540d5804207b47d840ad81aa0082052c6a715bd026608a8617010b0d641fa86f880ef01dc5aa866f16b901de338867318fd008603b81650042021444780b901320ae43968167056e08ac0028109091d026604280b900da059403b80850172059c44780050082008415b866307ba09441ce80fc810b0264042809900ee01040028021056e198c1ee81650516059c15c8173000a0abc39680f701ca02b427f8125014902b60ff8abd15de2b2c21b89da8133008403b8041000a059432e8101020a12fc22d83a9056e0104002866307ba0ae40b9830b013213fc49a810f009620fc0568445003e48da04cc08d073a0264345812f0fc61e2c3df812b023e0b9455a831b1395047e563811f156104ae5618ad90636274a082c10100ee01040028021056e198c1ee813a82030e7403b8041000a008415b866307ba059432e828b02ce04ac1d38359020a0da41c2935b020212a2095c16706161a9c55d807b15920b945734077825602e409e816501822a7403b8021027a0304095865d0cc63d3429d81de82cb06b40c4808502ca010401080050cc60ae415b8327208206241ca813a831300840b280410572001415b832706c905960d6812b825604f6010828b266a04da09dc06d02c904de14c8af48257030404240f781ee26d2094cfef03520ecc61e410f821e142c2818922823f29fc7778ac0821f2b344e78ad31566)))) (q (q (ReplayFast.packedGroup 6 0x13446b803080430034159867d0102147401080a10132075404680970d4a01c429c82f905d246bc18284468143008400680810a3a0044159867d0cca41bc25980a10ab63b9416581f300a248bc24440a1a0de003433e82b30596223c1fb80388133008404084ff00220034159867d0cca152401b93bf008207740e780990ab6390422e80a121ea0c2c03b85330d9d01de0518003800601da051c163022e051c100856c8143109c0ee851d09fe19f493280bb03e64d948d88019009a0c2c13080910c3614ec32582870142000c09681cb02962ac45158c41273a2e0a050c0a9025a0524354849b017a25a41d989628133003433e8041039e020415986650042147427f8011277e026405085fb03fa4bcc97a40a1810200349df801109fe010487a830b03ba01ce0b3810d00e6055a04ed20704a90266006867d05660fdc05d856526ca05041858098812305c404e8003012102760b88163012102660b38163022e066c0a3402181021474008800d0cfa008483783c322ca0102010c081001a19f4159922d0022008204bc00d096e0b82040c011001a19f41599405245a0204020408da3464d32040c1cf00aa07cc0fc8cd68023004400682b30cfa19947128f4d0aaa003433e8171277e0acc3e78557008215dc2ba81f1011e235c08180250146020424981b524ca0a4c06980cd011a13140f0836a811f0b6c84684c125e6110a043d37d1f3e0c1c2a3408581563bb42a3404f809e423c9ed407b92ca1aac03d406d83ce1472008c00d056619f433285571c4a01042bb8575280a147400881fd246e4bd2008c00d05661f3c9df80410cfa19940ee85551c4a4cd4008404b9406282c50289ff1412280421d83e9079d011e3548a54808703fc1504037801a00dc9559061001a0acc01b835b0cfa43d40218309012e0bc201bc00d05660b2c0e6867d012600dc01e800d056600dc16581cd043e081c023865f048a19f4837821726ce099c1844047811e00dc00682b3059607ac33e866504b6177c00690f50cfa0acc3528171016100de006867d056600dc178835b2556462418483b50ab6150201bc037001a19f40d14037a0e2003433e82b3006e197c02081cd217e0fc2020c00d277e4c4a01bc67d238200dc31187008063005c1ff80a2801b003415a80472162012c1aa815b263600144ac852b037a46141818271034a00c456f892d14ea193c56a40318096011c02081bd0a561a9c018404b801a011c025906f00160ad498d81cd035a223c036404b801a0ad4023931b06aa012c0428245047a0aa2025c00d008e0214043804b056a4c6c13892db216200144ac82bb07c205bc83086990aaa00bc0c086648097003404284ff013214cc0254099808e00140068959027e0ad498d8085010e4b6c903936f06f60a1c1858355066a42c46e8820f07c20d9493281dd074202644ed80d9125d026604c824904721ccc3c686a7076e11d204cc0a9243a1a9c3f189a302f2265a043c00d010a011c1aa838124120d5419a80050a7614f413640858016003203bcaf3157a2ba45658e6f15ad01d61fa826c806300c453b406d856a0f8494b40658bf61a8c114404b856a43bc6968182808f42f40064039839e1292011c12125a90036006802314ed00360068023007206f4295804100632b2c4978ae106922b5a011c00d004600c448c806c806300e400680230a6248cc0468919000a12cc0de80dd048248743f1879901f608c4052402da5aa4b84028819c804700c401c8005001a47e47788041008e008c1518345005a180c30d81ee808f003401c804100621a9c0258d79008d012e018804b02ce05ac046404b801a00e40188041000a3bc41ce852b037a012c25f8d2d04820ce4185868b0fc61ea43cc806504622b7455a8e2915b1012e006803900620104353852b037a4dfc0c8804b02ea02a408e404795ce041455d4041813a0012018c039000a0034023867b19ba154c03a8041006219940b68665007e47e409184d880cb2afc5638ab119922b02023c00d0072001404e91f90be217dc2ff81a7024e043c1ce8047036604241ce80f50d4e2bc40ac8ade808f2b1c52d8a6f15822afc2a7845509a20afa01fc34f05f60c5407182c501f100e603b800d063e011c03289190072030401f4077801a08ec0234065850a0ca201fca8915ae2b2c4978ae90a0a00fa023c0d50073003401c852b1a5900e60bd831f001a47e444785f10bea094c0b382a502be4acc14a402386b24e6a010c77905950036006802100461d2430d86cf00720d847068084807317ec063829704f60cac12a847f0c91008e023802300722b5c5658505125d011e006802120de00f401180391512011c01fcaf314ee2b5c5658ae1007e2af2023c00d02e2008401e906f08b6337401c8c97148e321c622816108aa04c44da81c71cf9008e0068021007241bc01e80230142026427f804700ee01940438c8f16c2293c64180b303b5021e010906f001a00f4355808680cb003429380650009021e0438b30808f05c422d8046813300e4010906f001a00f4011845b014205c4023809900ee323c5b08a4f1906327c626816109a20ac4339854d21a5028604580ad0135026601c802120de00340b8803d08b6008c0238077001a05c4010803d20de116c355809914e627dc5ab8b451662058422a80050a2a3c6204cc527001a) (ReplayFast.packedGroup 6 0x42010c00d05e2000c02091f9111e17d42f88013817614ac008d0f70045001e05d852b087243dc0164003801a00dc954800320de000c05c80030026004432f8037001a0acc0038233084e3764010802504d20b2c1fb8030804b00440098003001a4efc01b865f000e08cc2138dd9004219f410b8171054a0acc26a868700920f349ba801702aa1f2c956834b0a7a0d349078043007900862fe81e70042009c01584d880430d34110832105bd001e0018011000e06b40344007801a19f49df801300060acc97980110cbe085c0b882a5006e1a1c024803b079a04e400b90ff0f960d2c83d847b0a7a1b1c0548495000e0d7c11083cb0079000e008865f001a19f401090f500061d24174821a8007003415980250596077487a830b0f9e00dc00880210066004c32f93bf0cfa085c023807b0005011e16581e503d6135c1928527008d0096012804b00d20042025c00d0042012c30d8493004a004c9df852709ea013487a931f010e49da026c00d0c36124c0098011277e0b8404b808724ee0b72025c04b004a0044032803700220084019800d009600949df82e106160202025c03700220084019802500b5010e00b809b001224dc153403d887a3c3c3fc4025801a4efc01082f50079008600682b300860b2c0ee90f506161f3c00980110cbe00dc9df867d0096008402685fb25e601c401284bf0889013603d80728097003433e80110cbe085c15982cb03ca07ac00993bf0a4e08dc023c4f50186022c02781c101521ffa021c011001a0acc023804300ca0b2a012c025002e012ca0f80a680970f4c04180168087010c006867d0022197c10b937303d201340068051008e4efc161804a80a30034159867d0022197c0098043008e4dcc0f8926525e6124c01b821700a2092c06684c500a609dc903807480a7003433e82b30d5a43fc035404b801a19f4008865f042e010c249801326e6499401b805102e24efc029937d240e3e7c3548075087a012a029c04300a617dc90040538086004439a804780260034008867d00864d9c15992f3092600dc32f821700a24efc26484d70a4e021427a83a100a601040ee8f83263e4d941848469097e0c2c02786a30626011c037812d00ee2af42b887a70f5e436c3be805d00da034493140779646325c6228a47028a053c04a8ca680df01bc2b887a721b602343548076811b142c354846f08fa25ac4838289129901de237847d16ca2f1c1448a0280df38142858196808f06340238ae9157a15c43d390db00ba0254036cb271642332458f4047808e1aa421d868b0fc61ea42b88baf012a281a029c52721de010e008804300a601a6020806587ee0fba028c65f0cfa0acc9b385ed0c46014416540538086003433e80110cbe085c009803726ce014c02dc6031b1d014e33e82b30bd617b40a9862300a31a8c0b44043801a4efc01ec011002600dc01d804124ca00f403d8042807b4d9c034403b8cbe149c27a803b0af2363a01dc1530af900ce9b388908027004c02081dd09fe00349df82b3006643d43e7803d20de0c2c01d851d000617ec40040038006058c08b814704d60804707403b801a19f4019817105661f3c008865f042e010427384e90a2a1b3c90b82db02aa00ec00b403380260104008803307ee02ec02884d907ee0034213865f0cfa0acc274851505b6055400b92ad00fa483c00c834c80a3010401980bb07ee004426c804124ca003401980bb02e619f4008865f042e004c15984e90a2a0b6c0aa8017102e00ee04d80648067004c01b8033007647dc036403b806e004c019800d277e0bd4008804109fe499402184d509d2135c28a80eb21320b6c061803b052500ce30f93a6802701040ee84ff002200349df867d0566014400990f503d641bc18580330a3a01cc2fd81fd25e60f6c97a403389d200cc28a8d8f25e6030c16d801700b601f2009c05300de010402880bb07ee003433e80110cbe085c01b93bf0566136410184e90a2a0a9424a810305b6005c836835f01e601f42388399116a004a029c00d0082014405d817307ee19f4008865f042e0acc93284d909d2145409c810305b6005c079805301522402037c01100a201041fb80bb019648cc020926500a2004432f803706e2059c00680bb02e60fdc33e821709b213a428a923705b6005c032c0f300a602a49ef405180a217dc1d54051806e0044020800d05661f3c0f481ad00a249949df81f109fe019411b804280cb22d41254051848e0d92026c65f056633ac03782068043215c0c34011801a19f4159866500220194010855b1dca39040208031884e41bc22f81f30032014402a8282804300840328011001a0acc33e86650082073c83783f703e61594026805100aa050c0184065801a0acc0328011008200847a681dd0cfa19942ad8549277e023487a830b00ee1b3c30d90d880ef01ec03b408d80ca003421382b31c82004402080211e9a1de477281f300320134066808d098a11342128016811b0034008802100ca0acc01b8f4d21ea0c2c33e86650ab64efc040c07b012101c6892809c80cb0084008800d056619f43328549277e3d3402081cf00e243d40f5830b0102431c01c92f3236200ac916808d092617ec191835700ca0c22046c1dd001a19f41598077011e0722040c1eb0ac21de491b800d0cfa0acc0478449006101c61fb81f30ef2)) (q (ReplayFast.packedGroup 5 0x541fb80af03e60744004868f0cb6004200ac2c503ca00543468d73049900566b980148073001c0108033000a0c7c16582b90016015c34d805703560f4c24284388067001c0108005063e00cc16d82c5001a07d4346810300fa00de8fc8545006e093c0f14037a3f215140f1848119a100ce002831f001e0b2c32e80390d1d003e892807f00160b2c07680e080131a3427480da800f0084006803300124dd4002831f005e003c39688290152001a007c01b001d001e49189251252249c003892c801b008400b40098042001418f802d0d1a002416d82c5006d0026016802f000a0c7c34684ff0042002c01d883707ce449403f881d21fe031c076801d00360d840b9801700020e7c0338225001a00cc004400d93d2279c4f5800d13c900ee010802d00731004030403782060182019c0bf018a2bb2017c005063e145c016c00521ca0c7a012d30b05950086002831f004a00848724025851e4f0c8744021804a14e4010402585b64dd403c4021800a0c7c0108517000a100403e8365026201e40f881ed035a00948fc852b25aa17dc22d82e3031614ac0a580e715422a94536834915450096932845b123e052c54f4021800a0c7c33a81310802145c012853b035a4b3c85a90f704de3ec41c9809308b600b42fb8cff235647e48d28361004229b448f8aa3005e2a82010c031194a008420982128063275c4e289d11382272c7c689c2805b001418f8517035a14ec0168005063e19d401292cf216a43dc1378fb1072606840638f8914da247c5518aa1031e00be3f589c8805b06b4002831f0cea145c012853b0262100496790b521ee09bc7d88393054a00ac09a80a90342031c7c4818f08c2027a015c91d0d5624b2012c0b7056a06b43564023952a249c4e98a83273a2b62000c0010426101c010c0d71dd6035c6bb8e0880274e74543400d87620032008d22907ae13c2006c3e90cde333a003c5bd00bd000e009800d000647e4213800712b20d6c06792e90c3e0bf414d40078006001c6bc8013001a109c1a28ef100c5001e0088013001a109c0018007008202ec87b852b024243140f980290199001e295867d03ee0fdc05d800709b243dc09091648023004c00191f90a56003433e82b325c6154c2ff81ad024600440204013801a0bc4020800d0cfa008c1598021002641bc1fb80390176000c29892bd123246c424a835f069a0ff426c906f07ee00e41d284e905b6040c24e4023802646cc001401380060104011852b1af243bc009402380460084020800d000619f4159852b23f2180c90b852b032a43dc017810b0071008e02081ed0006003433e82b325c614ac8fc85750246) (q (ReplayFast.packedGroup 4 0xb2c15c800b000a0004007852b04bd003e923831e800f001418f8001000e004c2a981ab001d004e162867701b605540c2400f800e0b14002831f000219dc7178007058a001418f80010cee0554016800f000f00bc0008007103a04cc165400780160b2c15c802d0002001418f872d001a005c27f853b003205ec003801b005602a42de80128037008c561401395be2a6c0098ac88033002c00287490c360544218401182aa01f2006c67700f2046c0a682050502110478540098cca05b4956400780b227644e689d30ade275a000c00111e200044ac800501920d84013872d003243fc01482090116030c0e080a90469000600082c5000e0084002831f001a1a34008805500110046081800f85b60182006c001000e0084006800f252a05dc98f400f81720f4a006c00105b600840fa8016800300bc0004009a45a02e41eb40018042001c000891907a6003c006803303e900060068007000a002c004801100fe03c4076881d224a4dd487f801b02e600040638361003a0894105801f01de04c410e864d22da456c0184011801a001c0108011017200ce1e980448023003400380210802004425c87ca802310040444009801a001c00480070d9e008483783d303ea14fc01a40098bf6449403f829f04b1001e0108005063e001c019803900aa) (ReplayFast.packedGroup 2 0x190e521ce146c18c8005063e000433b8007001200fc2a98013001a0092004c005063e001c000800b001e23c433b82c50022015400a81f3241e07440044011996e197c009400f8596067408c832e8017001418f8007000219dc00582db058a38bc33b868f006e004400b400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36048 : (runProg 6 (evenMask 217) (s36048,get4 s36048 0) p36048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h74 h76 h84 h90 h94 h111 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3984 u76 76),Z7743,(R u1 Z4 1)⟩,⟨Z958,Z4980,Z958,Z958⟩,⟨(R (R Z1816 u103 103) u107 107),Z5669,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u126 Z2818 126),(R Z7059 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨(R u71 Z1174 71),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1966,(R Z5811 u107 107),Z1966,Z1966⟩,⟨Z3071,(R Z7186 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5244,Z1389,Z1389⟩,⟨Z2244,Z6806,Z2244,Z2244⟩,⟨Z3447,Z7347,Z3447,Z3447⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4847 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5539,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2611 u122 122),Z6937,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3690,Z7533,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4036 u76 76),Z7783,(R u65 Z25 65)⟩,⟨Z1058,Z5000,Z1058,Z1058⟩,⟨Z1832,Z5698,Z1832,Z1832⟩,⟨Z2864,(R (R Z7080 u74 74) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z289,Z4376,Z289,Z289⟩,⟨Z1228,(R (R Z5128 u20 20) u84 84),Z1228,Z1228⟩,⟨Z2031,(R Z6713 u74 74),Z2031,Z2031⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7232,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z512,(R (R (R Z4757 u20 20) u76 76) u84 84),Z512,Z512⟩,⟨Z1447,(R Z5290 u109 109),Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6861 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3505,Z7405,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4872 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5590 u109 109),Z1712,Z1712⟩,⟨Z2659,Z6983,Z2659,Z2659⟩,⟨Z3741,Z7614,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,Z7822,(R u1 Z41 1)⟩,⟨Z1106,Z5042,Z1106,Z1106⟩,⟨Z1862,(R Z5730 u109 109),Z1862,Z1862⟩,⟨Z2914,(R Z7131 u74 74),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),(R Z4480 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2074 112),(R Z6742 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3341,(R Z7263 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z554,(R Z4801 u76 76),Z554,Z554⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R u112 Z2493 112),(R Z6889 u74 74),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3550,(R Z7451 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4904 u20 20) u84 84),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1750,(R (R Z5617 u107 107) u109 109),Z1750,Z1750⟩,⟨Z2683,Z7010,Z2683,Z2683⟩,⟨Z3805,Z7656,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z5766 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z7159 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4566,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1364,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1364,Z1364⟩,⟨(R (R Z2159 u46 46) u58 58),Z6763,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3386,Z7297,Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4827 u76 76),Z609,Z609⟩,⟨(R Z1600 u79 79),Z5506,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2550 121),Z6912,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,(R Z7477 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R Z887 u20 20),Z4925,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1766,Z5647,Z1766,Z1766⟩,⟨Z2761,(R Z7037 u74 74),Z2761,Z2761⟩,⟨Z3858,Z7701,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4002 u76 76),(R Z7752 u116 116),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z4986,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,(R Z5675 u107 107),Z1820,Z1820⟩,⟨Z2831,(R Z7063 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R (R Z5113 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1972,(R Z5830 u109 109),Z1972,Z1972⟩,⟨Z3091,Z7193,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z430 65),(R Z4739 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5249 u107 107),Z1393,Z1393⟩,⟨Z2251,Z6840,Z2251,Z2251⟩,⟨Z3470,Z7366,Z3470,Z3470⟩⟩,⟨⟨Z680,(R Z4856 u76 76),Z680,Z680⟩,⟨(R u1 Z1663 1),Z5549,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6941,Z2619,Z2619⟩,⟨Z3707,Z7552,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4052 u20 20) u84 84),Z7798,(R u65 Z29 65)⟩,⟨Z1073,Z5009,Z1073,Z1073⟩,⟨Z1836,Z5703,Z1836,Z1836⟩,⟨Z2878,(R Z7111 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z296,Z4416,Z296,Z296⟩,⟨Z1232,(R (R Z5133 u20 20) u84 84),Z1232,Z1232⟩,⟨(R Z2052 u48 48),Z6723,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7242,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z518,(R (R (R Z4763 u20 20) u76 76) u84 84),Z518,Z518⟩,⟨(R (R Z1469 u30 30) u61 61),Z5310,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6867 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3521,Z7427,Z3521,Z3521⟩⟩,⟨⟨Z770,(R (R Z4879 u76 76) u109 109),Z770,Z770⟩,⟨Z1718,Z5595,Z1718,Z1718⟩,⟨(R Z2663 u116 116),Z6987,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3776,(R Z7621 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4130 u20 20) u84 84),(R Z7832 u116 116),(R u1 Z45 1)⟩,⟨Z1114,Z5049,Z1114,Z1114⟩,⟨(R Z1868 u116 116),Z5745,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2928 u128 128),(R Z7140 u74 74),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4500,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5154 u20 20) u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,Z6748,Z2083,Z2083⟩,⟨Z3355,(R Z7276 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z558,(R Z4810 u76 76),Z558,Z558⟩,⟨(R Z1576 u63 63),Z5467,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2507,(R Z6893 u74 74),Z2507,Z2507⟩,⟨Z3579,Z7457,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4909 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z5622 u107 107),Z1754,Z1754⟩,⟨(R Z2691 u20 20),(R Z7020 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3821,Z7668,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4170 u20 20) u84 84),Z152,Z152⟩,⟨(R u7 Z1145 7),(R (R Z5071 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R u57 Z3020 57),(R (R Z7165 u74 74) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4580,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R (R Z5181 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2164,Z6770,Z2164,Z2164⟩,⟨Z3413,Z7301,Z3413,Z3413⟩⟩,⟨⟨Z621,(R Z4832 u76 76),Z621,Z621⟩,⟨Z1614,Z5518,Z1614,Z1614⟩,⟨Z2576,Z6920,Z2576,Z2576⟩,⟨Z3633,Z7482,Z3633,Z3633⟩⟩,⟨⟨(R u90 Z899 90),Z4931,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1773,(R Z5654 u107 107),Z1773,Z1773⟩,⟨(R Z2769 u125 125),(R Z7043 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3863,Z7713,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4010 u76 76),(R Z7764 u116 116),(R u1 Z16 1)⟩,⟨Z1024,Z4991,Z1024,Z1024⟩,⟨Z1824,(R Z5681 u109 109),Z1824,Z1824⟩,⟨(R Z2850 u63 63),(R Z7071 u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4332,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1206,Z1206⟩,⟨Z1976,Z5854,Z1976,Z1976⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7198,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4743 u76 76) u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1404,Z5254,Z1404,Z1404⟩,⟨Z2258,Z6844,Z2258,Z2258⟩,⟨Z3475,(R Z7375 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4862 u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1692 65),Z5575,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6955,Z2632,Z2632⟩,⟨Z3713,Z7591,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4072,(R Z7806 u116 116),(R u65 Z33 65)⟩,⟨Z1077,Z5018,Z1077,Z1077⟩,⟨Z1845,Z5713,Z1845,Z1845⟩,⟨(R u64 Z2886 64),(R Z7119 u74 74),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R Z5138 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2056 u48 48),Z6727,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3319,Z7251,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4772 u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1485,Z5441,Z1485,Z1485⟩,⟨(R u126 Z2394 126),Z6874,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z7438,Z3527,Z3527⟩⟩,⟨⟨(R Z781 u48 48),(R Z4890 u76 76),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1726,Z5604,Z1726,Z1726⟩,⟨Z2668,Z6995,Z2668,Z2668⟩,⟨Z3783,Z7636,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4138 u20 20) u84 84),(R Z7848 u116 116),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5058 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1873,(R Z5755 u107 107),Z1873,Z1873⟩,⟨(R u57 Z2940 57),(R Z7147 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4514,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1343,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1343,Z1343⟩,⟨(R u57 Z2095 57),Z6754,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7283,Z3373,Z3373⟩⟩,⟨⟨Z562,(R Z4815 u76 76),Z562,Z562⟩,⟨Z1580,(R Z5476 u107 107),Z1580,Z1580⟩,⟨(R u57 Z2521 57),(R Z6897 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3593,Z7463,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5629 u109 109),Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7025 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,(R Z7676 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4176 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1953,(R (R Z5791 u107 107) u109 109),Z1953,Z1953⟩,⟨(R u57 Z3033 57),(R (R Z7172 u74 74) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4636 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,(R (R Z5187 u20 20) u84 84),Z1377,Z1377⟩,⟨(R (R Z2186 u74 74) u122 122),Z6782,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3425,Z7309,Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4838 u76 76),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u64 Z1624 64),(R Z5523 u107 107),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6924,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3647,Z7495,Z3647,Z3647⟩⟩,⟨⟨(R u90 Z910 90),Z4954,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1788,Z5659,Z1788,Z1788⟩,⟨(R u126 Z2803 126),(R Z7047 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3875,(R Z7721 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u76 76),Z7776,(R u65 Z20 65)⟩,⟨Z1046,Z4996,Z1046,Z1046⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨Z2855,(R Z7075 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z269,Z4359,Z269,Z269⟩,⟨Z1217,(R (R Z5123 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u7 Z1990 7),Z5860,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3207 126),Z7221,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R (R (R Z4751 u20 20) u76 76) u84 84),Z493,Z493⟩,⟨(R u90 Z1424 90),Z5274,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2282,Z6856,Z2282,Z2282⟩,⟨Z3498,Z7384,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R Z4866 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5584,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6971,Z2655,Z2655⟩,⟨Z3735,Z7606,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4084,(R Z7813 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5027 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1851,(R Z5720 u107 107),Z1851,Z1851⟩,⟨Z2897,(R Z7123 u74 74),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z310 7),Z4472,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5143 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 Z2070 112),(R Z6733 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3326,Z7258,Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z4778 u76 76),Z550,Z550⟩,⟨(R (R Z1496 u94 94) u125 125),Z5448,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6885 u74 74),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3545,Z7443,Z3545,Z3545⟩⟩,⟨⟨Z798,(R Z4896 u76 76),Z798,Z798⟩,⟨Z1741,Z5611,Z1741,Z1741⟩,⟨Z2674,Z7003,Z2674,Z2674⟩,⟨Z3799,Z7646,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4146 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5062 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5759 u107 107),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2955 121),(R Z7154 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4548,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1350,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1350,Z1350⟩,⟨(R (R Z2131 u107 107) u109 109),Z6758,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3380,Z7289,Z3380,Z3380⟩⟩,⟨⟨Z566,(R Z4822 u76 76),Z566,Z566⟩,⟨(R u127 Z1588 127),Z5496,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2542 121),Z6902,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3606,(R Z7472 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4918 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z5640,Z1762,Z1762⟩,⟨Z2749,Z7030,Z2749,Z2749⟩,⟨Z3839,Z7691,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4180 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),(R (R Z5102 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1961,(R Z5804 u107 107),Z1961,Z1961⟩,⟨(R u121 Z3048 121),Z7178,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z386,Z4712,Z386,Z386⟩,⟨Z1384,Z5220,Z1384,Z1384⟩,⟨(R Z2210 u47 47),Z6788,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3441,Z7332,Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z4843 u76 76),Z653,Z653⟩,⟨Z1640,Z5528,Z1640,Z1640⟩,⟨Z2605,Z6928,Z2605,Z2605⟩,⟨Z3663,Z7516,Z3663,Z3663⟩⟩,⟨⟨(R Z938 u20 20),Z4973,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1794,(R Z5664 u109 109),Z1794,Z1794⟩,⟨(R u126 Z2812 126),(R Z7052 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3976 u76 76),(R Z7728 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3990 u76 76),(R Z7746 u116 116),(R u1 Z5 1)⟩,⟨Z961,(R Z4982 u107 107),Z961,Z961⟩,⟨(R (R Z1817 u103 103) u107 107),Z5670,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2821,(R Z7060 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4216,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5109 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1968,(R Z5814 u107 107),Z1968,Z1968⟩,⟨(R u64 Z3076 64),Z7190,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4734 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨Z2245,Z6812,Z2245,Z2245⟩,⟨Z3451,(R Z7351 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4851 u76 76) u109 109),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),Z5540,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6938,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3691,Z7540,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4038 u76 76),(R Z7785 u116 116),(R u65 Z26 65)⟩,⟨Z1062,(R Z5004 u109 109),Z1062,Z1062⟩,⟨Z1833,Z5699,Z1833,Z1833⟩,⟨(R u127 Z2866 127),(R Z7089 u74 74),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z293,Z4380,Z293,Z293⟩,⟨(R Z1229 u84 84),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2033,Z6715,Z2033,Z2033⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7234,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z514,(R (R (R Z4758 u20 20) u76 76) u84 84),Z514,Z514⟩,⟨Z1459,Z5301,Z1459,Z1459⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6863,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3506,Z7416,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4873 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1713,Z5592,Z1713,Z1713⟩,⟨(R Z2660 u116 116),Z6984,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3756,(R Z7616 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4112,Z7823,(R u1 Z42 1)⟩,⟨Z1108,Z5043,Z1108,Z1108⟩,⟨(R Z1865 u116 116),Z5740,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2920,(R Z7132 u74 74),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z318 71),(R Z4484 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R (R Z5151 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2075,(R Z6743 u74 74),Z2075,Z2075⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩,⟨⟨Z555,(R Z4803 u76 76),Z555,Z555⟩,⟨Z1554,Z5461,Z1554,Z1554⟩,⟨(R u112 Z2495 112),(R Z6890 u74 74),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3551,Z7454,Z3551,Z3551⟩⟩,⟨⟨Z811,(R (R Z4906 u20 20) u84 84),Z811,Z811⟩,⟨Z1751,(R Z5619 u107 107),Z1751,Z1751⟩,⟨Z2687,Z7016,Z2687,Z2687⟩,⟨Z3806,Z7661,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4158 u20 20) u84 84) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5068 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z5776,Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R (R Z7161 u74 74) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4570,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1365,(R (R Z5178 u20 20) u84 84),Z1365,Z1365⟩,⟨(R (R Z2161 u46 46) u58 58),Z6764,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,Z7298,Z3388,Z3388⟩⟩,⟨⟨Z611,(R Z4828 u76 76),Z611,Z611⟩,⟨Z1606,Z5509,Z1606,Z1606⟩,⟨(R u121 Z2551 121),(R Z6915 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,Z7478,Z3613,Z3613⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4926,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1768,Z5648,Z1768,Z1768⟩,⟨Z2764,(R Z7038 u74 74),Z2764,Z2764⟩,⟨Z3859,Z7706,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4004 u76 76),Z7754,(R u1 Z13 1)⟩,⟨(R Z968 u84 84),Z4987,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1821,(R Z5676 u107 107),Z1821,Z1821⟩,⟨(R Z2847 u63 63),(R Z7064 u74 74),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,(R (R Z5115 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1973,(R Z5832 u109 109),Z1973,Z1973⟩,⟨(R Z3095 u58 58),Z7195,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4740 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5250 u109 109),Z1394,Z1394⟩,⟨Z2252,Z6841,Z2252,Z2252⟩,⟨Z3471,Z7370,Z3471,Z3471⟩⟩,⟨⟨Z682,(R Z4857 u76 76),Z682,Z682⟩,⟨(R u1 Z1672 1),(R Z5556 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6942,Z2620,Z2620⟩,⟨Z3708,(R Z7562 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,Z7799,(R u65 Z30 65)⟩,⟨Z1074,Z5010,Z1074,Z1074⟩,⟨Z1837,Z5705,Z1837,Z1837⟩,⟨(R u64 Z2883 64),(R Z7112 u74 74),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z297,Z4422,Z297,Z297⟩,⟨(R Z1233 u84 84),(R (R Z5134 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2053,Z6724,Z2053,Z2053⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7243,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z519,(R (R (R Z4764 u20 20) u76 76) u84 84),Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z5419,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6869,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3522,Z7428,Z3522,Z3522⟩⟩,⟨⟨Z775,(R (R Z4880 u76 76) u109 109),Z775,Z775⟩,⟨Z1720,Z5596,Z1720,Z1720⟩,⟨(R Z2664 u116 116),Z6988,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3778,Z7622,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4131 u20 20) u84 84),(R Z7835 u116 116),(R u65 Z62 65)⟩,⟨Z1115,Z5051,Z1115,Z1115⟩,⟨(R Z1869 u116 116),Z5747,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7141 u74 74),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4502,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5155 u20 20) u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),Z6749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩,⟨⟨Z559,(R Z4811 u76 76),Z559,Z559⟩,⟨(R Z1577 u63 63),Z5470,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2509 57),(R Z6894 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3585,(R Z7459 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4910 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5623 u107 107),Z1755,Z1755⟩,⟨Z2719,Z7021,Z2719,Z2719⟩,⟨Z3823,(R Z7671 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4171 u20 20) u84 84),Z156,Z156⟩,⟨(R u7 Z1146 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5783,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z7166 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4592 u107 107) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R (R Z5183 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2173,Z6772,Z2173,Z2173⟩,⟨Z3415,Z7302,Z3415,Z3415⟩⟩,⟨⟨Z625,(R Z4834 u76 76),Z625,Z625⟩,⟨(R u64 Z1615 64),Z5519,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6921,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3642,(R Z7484 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u90 Z907 90),Z4932,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1776,(R Z5655 u109 109),Z1776,Z1776⟩,⟨(R Z2770 u125 125),(R Z7044 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3864,(R Z7716 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4014 u76 76) u107 107),Z7765,(R u1 Z17 1)⟩,⟨Z1025,Z4992,Z1025,Z1025⟩,⟨Z1825,(R Z5682 u109 109),Z1825,Z1825⟩,⟨(R Z2851 u63 63),(R Z7072 u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z247,(R Z4340 u109 109),Z247,Z247⟩,⟨(R Z1207 u20 20),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),Z5855,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7200 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z462,(R Z4747 u76 76),Z462,Z462⟩,⟨Z1413,Z5256,Z1413,Z1413⟩,⟨Z2262,(R Z6846 u116 116),Z2262,Z2262⟩,⟨Z3488,Z7377,Z3488,Z3488⟩⟩,⟨⟨(R Z702 u94 94),(R Z4863 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5579,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6957 u116 116),Z2634,Z2634⟩,⟨Z3716,Z7593,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,Z7807,(R u65 Z34 65)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨Z1846,Z5714,Z1846,Z1846⟩,⟨Z2888,(R Z7120 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),Z4456,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u112 Z2067 112),(R Z6729 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3321,Z7252,Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4773 u76 76),Z547,Z547⟩,⟨Z1487,Z5443,Z1487,Z1487⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6876 u116 116),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3530,Z7439,Z3530,Z3530⟩⟩,⟨⟨(R Z782 u48 48),(R Z4891 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1729,Z5605,Z1729,Z1729⟩,⟨Z2669,(R Z6999 u116 116),Z2669,Z2669⟩,⟨Z3789,Z7637,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4140 u20 20) u84 84),(R Z7851 u116 116),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R (R Z5059 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1876,(R Z5756 u107 107),Z1876,Z1876⟩,⟨(R u57 Z2945 57),(R Z7148 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4524 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1346,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1346,Z1346⟩,⟨(R u57 Z2100 57),Z6755,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,(R Z7285 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z563,(R Z4816 u76 76),Z563,Z563⟩,⟨Z1581,(R Z5478 u107 107),Z1581,Z1581⟩,⟨(R u121 Z2535 121),(R (R Z6899 u74 74) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z7464,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4915 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5630 u109 109),Z1759,Z1759⟩,⟨(R (R Z2741 u54 54) u61 61),Z7026,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,Z7677,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4177 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z5098 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1955,(R (R Z5793 u107 107) u109 109),Z1955,Z1955⟩,⟨(R u57 Z3034 57),Z7173,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4640 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R (R Z5188 u20 20) u84 84),Z1378,Z1378⟩,⟨(R (R Z2187 u74 74) u122 122),Z6783,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3427,Z7314,Z3427,Z3427⟩⟩,⟨⟨(R Z650 u109 109),(R Z4839 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u64 Z1626 64),(R Z5524 u109 109),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2592,Z6925,Z2592,Z2592⟩,⟨Z3649,Z7506,Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),Z4960,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1789,Z5660,Z1789,Z1789⟩,⟨(R u126 Z2806 126),(R Z7048 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3881,Z7722,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u76 76),Z7777,(R u65 Z21 65)⟩,⟨Z1047,Z4997,Z1047,Z1047⟩,⟨Z1829,Z5694,Z1829,Z1829⟩,⟨(R u127 Z2856 127),(R Z7076 u74 74),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z270,Z4360,Z270,Z270⟩,⟨Z1222,(R (R Z5124 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z5864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7223,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z499,(R (R (R Z4753 u20 20) u76 76) u84 84),Z499,Z499⟩,⟨Z1427,Z5275,Z1427,Z1427⟩,⟨(R u112 Z2285 112),Z6857,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3500,(R Z7386 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5587,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6976,Z2656,Z2656⟩,⟨Z3737,Z7608,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u107 107),(R Z7817 u116 116),(R u1 Z38 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5030 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1853,(R Z5722 u107 107),Z1853,Z1853⟩,⟨(R u64 Z2898 64),(R Z7124 u74 74),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4474,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R (R Z5145 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2071 112),(R Z6737 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3328,Z7259,Z3328,Z3328⟩⟩,⟨⟨Z551,(R Z4780 u76 76),Z551,Z551⟩,⟨(R (R Z1497 u94 94) u125 125),Z5449,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z6886 u74 74),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3546,Z7446,Z3546,Z3546⟩⟩,⟨⟨(R u112 Z799 112),(R Z4898 u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1743,Z5613,Z1743,Z1743⟩,⟨Z2677,Z7004,Z2677,Z2677⟩,⟨Z3800,Z7648,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4148 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5063 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5762 u109 109),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u121 Z2956 121),(R (R Z7156 u74 74) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4554 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1352,Z1352⟩,⟨Z2136,Z6759,Z2136,Z2136⟩,⟨Z3382,(R Z7292 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4823 u76 76),Z599,Z599⟩,⟨(R u127 Z1592 127),Z5497,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2544 121),Z6906,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3608,Z7473,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4919 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5641,Z1763,Z1763⟩,⟨Z2755,(R Z7032 u116 116),Z2755,Z2755⟩,⟨Z3840,(R Z7695 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4182 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5103 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,(R Z5805 u107 107),Z1962,Z1962⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7179,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z387,Z4716,Z387,Z387⟩,⟨Z1385,Z5233,Z1385,Z1385⟩,⟨(R Z2212 u47 47),Z6789,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3443,Z7333,Z3443,Z3443⟩⟩,⟨⟨Z654,(R Z4844 u76 76),Z654,Z654⟩,⟨Z1649,Z5529,Z1649,Z1649⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6930 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3675,Z7518,Z3675,Z3675⟩⟩,⟨⟨(R Z940 u20 20),Z4976,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5666,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u126 Z2813 126),(R Z7055 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),Z7735,(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3992 u76 76),Z7748,(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z4983 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,(R (R Z5672 u107 107) u109 109),Z1818,Z1818⟩,⟨Z2825,(R Z7061 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,(R (R Z5110 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1969,(R Z5825 u109 109),Z1969,Z1969⟩,⟨(R u64 Z3088 64),Z7191,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4737 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5247,Z1391,Z1391⟩,⟨Z2246,Z6823,Z2246,Z2246⟩,⟨Z3454,Z7356,Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4853 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5542 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2613,Z6939,Z2613,Z2613⟩,⟨Z3694,Z7546,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4042 u76 76),Z7787,(R u65 Z27 65)⟩,⟨Z1070,Z5006,Z1070,Z1070⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u127 Z2869 127),(R Z7101 u74 74),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z294,(R Z4392 u109 109),Z294,Z294⟩,⟨(R Z1230 u84 84),(R (R (R Z5130 u20 20) u84 84) u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2036,Z6716,Z2036,Z2036⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7236 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z515,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z515,Z515⟩,⟨Z1461,Z5307,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6864,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,Z7417,Z3517,Z3517⟩⟩,⟨⟨Z758,(R (R Z4874 u76 76) u107 107),Z758,Z758⟩,⟨Z1715,Z5593,Z1715,Z1715⟩,⟨(R Z2661 u116 116),Z6985,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,Z7618,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R Z7825 u116 116),(R u1 Z43 1)⟩,⟨Z1109,Z5044,Z1109,Z1109⟩,⟨Z1866,Z5741,Z1866,Z1866⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7137 u74 74),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4492,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1316 90),(R (R Z5152 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 Z2076 112),(R Z6744 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨Z556,(R (R Z4804 u76 76) u107 107),Z556,Z556⟩,⟨Z1565,Z5462,Z1565,Z1565⟩,⟨(R u112 Z2498 112),(R Z6891 u74 74),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3574,Z7455,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4907 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5620 u107 107),Z1752,Z1752⟩,⟨(R Z2689 u20 20),Z7017,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3808,(R Z7665 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5069 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z5777,Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7162 u74 74),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4574,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5179 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R Z2162 u46 46) u58 58),Z6766,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3390,Z7299,Z3390,Z3390⟩⟩,⟨⟨Z615,(R (R Z4829 u76 76) u107 107),Z615,Z615⟩,⟨Z1611,(R Z5512 u107 107),Z1611,Z1611⟩,⟨Z2556,Z6918,Z2556,Z2556⟩,⟨Z3620,Z7479,Z3620,Z3620⟩⟩,⟨⟨(R u90 Z895 90),Z4927,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1770,Z5650,Z1770,Z1770⟩,⟨(R Z2766 u125 125),(R Z7041 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3861,Z7708,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4006 u76 76),Z7755,(R u1 Z14 1)⟩,⟨Z969,Z4988,Z969,Z969⟩,⟨Z1822,(R Z5677 u107 107),Z1822,Z1822⟩,⟨Z2848,(R (R Z7066 u74 74) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4322,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5116 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1974,(R Z5833 u109 109),Z1974,Z1974⟩,⟨Z3107,Z7196,Z3107,Z3107⟩⟩,⟨⟨(R Z436 u74 74),(R Z4741 u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1400,Z5252,Z1400,Z1400⟩,⟨Z2256,Z6842,Z2256,Z2256⟩,⟨Z3472,Z7371,Z3472,Z3472⟩⟩,⟨⟨Z693,(R (R Z4859 u76 76) u107 107),Z693,Z693⟩,⟨Z1680,(R Z5557 u107 107),Z1680,Z1680⟩,⟨Z2623,(R Z6944 u116 116),Z2623,Z2623⟩,⟨Z3710,Z7572,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R Z7801 u116 116),(R u65 Z31 65)⟩,⟨Z1075,(R Z5012 u107 107),Z1075,Z1075⟩,⟨Z1838,(R Z5709 u109 109),Z1838,Z1838⟩,⟨Z2884,(R Z7113 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z298,Z4424,Z298,Z298⟩,⟨(R Z1234 u84 84),(R (R Z5135 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2054 u48 48),Z6725,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3317,(R Z7246 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4765 u20 20) u76 76) u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5431,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6870,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z7429,Z3524,Z3524⟩⟩,⟨⟨Z779,(R (R Z4881 u76 76) u109 109),Z779,Z779⟩,⟨Z1723,(R Z5599 u107 107),Z1723,Z1723⟩,⟨Z2665,(R Z6990 u116 116),Z2665,Z2665⟩,⟨Z3780,Z7623,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4132 u20 20) u84 84),(R Z7838 u116 116),(R u65 Z64 65)⟩,⟨Z1118,Z5052,Z1118,Z1118⟩,⟨(R Z1870 u116 116),Z5750,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7143 u74 74) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4506,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),Z6752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z7279,Z3359,Z3359⟩⟩,⟨⟨Z560,(R Z4813 u76 76),Z560,Z560⟩,⟨(R Z1578 u63 63),Z5471,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2512 57),(R Z6895 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z7461,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4911 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5626 u109 109),Z1756,Z1756⟩,⟨Z2735,Z7022,Z2735,Z2735⟩,⟨Z3824,Z7673,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4172 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5090 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5784,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R (R Z7168 u74 74) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4610 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,(R (R Z5184 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2183 u122 122),Z6773,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3422,Z7303,Z3422,Z3422⟩⟩,⟨⟨Z631,(R Z4835 u76 76),Z631,Z631⟩,⟨(R u64 Z1616 64),Z5521,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6922,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,Z7485,Z3644,Z3644⟩⟩,⟨⟨(R u90 Z908 90),Z4934,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1777,Z5657,Z1777,Z1777⟩,⟨(R Z2771 u125 125),(R Z7045 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3866,Z7718,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4016 u76 76) u107 107),Z7770,(R u1 Z18 1)⟩,⟨Z1032,(R Z4993 u107 107),Z1032,Z1032⟩,⟨Z1826,(R Z5684 u109 109),Z1826,Z1826⟩,⟨Z2852,(R Z7073 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z267,Z4348,Z267,Z267⟩,⟨Z1210,(R (R Z5121 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u7 Z1984 7),Z5857,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7209,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4748 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5266,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u112 Z2279 112),Z6850,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3489,Z7378,Z3489,Z3489⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4864 u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1695 65),Z5581,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6965,Z2651,Z2651⟩,⟨Z3719,Z7599,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4076,Z7808,Z35⟩,⟨Z1082,(R (R Z5021 u107 107) u109 109),Z1082,Z1082⟩,⟨Z1848,Z5715,Z1848,Z1848⟩,⟨(R u64 Z2895 64),(R Z7121 u74 74),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4460,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2068,(R Z6731 u74 74),Z2068,Z2068⟩,⟨Z3322,Z7253,Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4774 u76 76),Z548,Z548⟩,⟨Z1490,Z5444,Z1490,Z1490⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z6879 u116 116),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3531,Z7440,Z3531,Z3531⟩⟩,⟨⟨(R Z783 u48 48),(R Z4892 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1735,Z5606,Z1735,Z1735⟩,⟨Z2671,Z7001,Z2671,Z2671⟩,⟨Z3793,Z7639,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4142 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R (R Z5060 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1879,(R Z5757 u107 107),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7152 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4540,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1347,(R (R (R Z5162 u20 20) u84 84) u107 107),Z1347,Z1347⟩,⟨(R u121 Z2117 121),Z6756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7286,Z3376,Z3376⟩⟩,⟨⟨Z564,(R (R Z4817 u76 76) u107 107),Z564,Z564⟩,⟨(R u127 Z1583 127),(R Z5479 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2538 121),(R Z6900 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3595,Z7468,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4916 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,Z5638,Z1760,Z1760⟩,⟨(R (R Z2744 u54 54) u61 61),Z7027,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,(R Z7680 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4178 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1163 71),(R (R Z5099 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1956,(R (R Z5794 u107 107) u109 109),Z1956,Z1956⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7176,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4644 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R (R Z5190 u20 20) u84 84),Z1379,Z1379⟩,⟨(R (R Z2188 u74 74) u122 122),Z6786,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3428,Z7320,Z3428,Z3428⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4840 u76 76) u107 107),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1637,Z5526,Z1637,Z1637⟩,⟨Z2593,Z6926,Z2593,Z2593⟩,⟨Z3651,Z7508,Z3651,Z3651⟩⟩,⟨⟨Z917,Z4963,Z917,Z917⟩,⟨Z1790,Z5661,Z1790,Z1790⟩,⟨(R u126 Z2807 126),(R Z7049 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3922,Z7723,Z3922,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4030 u76 76),(R Z7780 u116 116),(R u65 Z22 65)⟩,⟨Z1049,Z4998,Z1049,Z1049⟩,⟨Z1830,Z5695,Z1830,Z1830⟩,⟨(R u127 Z2860 127),(R Z7077 u74 74),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z287,Z4364,Z287,Z287⟩,⟨Z1223,(R (R Z5125 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7227,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z500,(R (R (R Z4755 u20 20) u76 76) u84 84),Z500,Z500⟩,⟨(R u90 Z1433 90),(R Z5282 u107 107),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6858,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3501,Z7387,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4870 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5588,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6978,Z2657,Z2657⟩,⟨Z3738,(R Z7610 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u109 109),Z7819,(R u1 Z39 1)⟩,⟨Z1103,(R Z5033 u109 109),Z1103,Z1103⟩,⟨Z1857,(R Z5723 u107 107),Z1857,Z1857⟩,⟨Z2907,(R (R Z7126 u74 74) u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z315 7),Z4476,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5146 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,(R Z6738 u74 74),Z2072,Z2072⟩,⟨Z3333,Z7260,Z3333,Z3333⟩⟩,⟨⟨Z552,(R Z4781 u76 76),Z552,Z552⟩,⟨(R (R Z1498 u94 94) u125 125),Z5450,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z6887 u74 74),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3547,Z7447,Z3547,Z3547⟩⟩,⟨⟨(R u112 Z800 112),(R Z4899 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1746,Z5614,Z1746,Z1746⟩,⟨Z2678,Z7005,Z2678,Z2678⟩,⟨Z3801,Z7653,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1922 u109 109),(R Z5764 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2957 121),(R Z7157 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4558 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1358,Z1358⟩,⟨Z2151,Z6760,Z2151,Z2151⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩,⟨⟨Z602,(R Z4824 u76 76),Z602,Z602⟩,⟨(R u127 Z1594 127),Z5501,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),Z6909,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7474,Z3609,Z3609⟩⟩,⟨⟨Z864,Z4922,Z864,Z864⟩,⟨Z1764,Z5644,Z1764,Z1764⟩,⟨Z2757,Z7033,Z2757,Z2757⟩,⟨Z3841,Z7698,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4184 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5104 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R Z5808 u107 107),Z1963,Z1963⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7182,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4722,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5235,Z1387,Z1387⟩,⟨Z2213,(R Z6791 u116 116),Z2213,Z2213⟩,⟨Z3445,Z7334,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4845 u76 76),Z657,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),Z5530,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6934,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3677,(R Z7520 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z942 u20 20),Z4977,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1814 u103 103),Z5667,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u126 Z2815 126),(R Z7056 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),Z7737,(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3996 u76 76),Z7749,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),Z4985,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,(R Z5674 u107 107),Z1819,Z1819⟩,⟨Z2826,(R Z7062 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4224 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z5112 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1971,(R Z5826 u109 109),Z1971,Z1971⟩,⟨(R u64 Z3089 64),Z7192,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4738 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5248,Z1392,Z1392⟩,⟨Z2250,Z6833,Z2250,Z2250⟩,⟨Z3469,Z7364,Z3469,Z3469⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4855 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5548,Z1659,Z1659⟩,⟨Z2618,Z6940,Z2618,Z2618⟩,⟨Z3696,Z7547,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4044 u76 76),(R Z7792 u116 116),(R u65 Z28 65)⟩,⟨Z1072,Z5008,Z1072,Z1072⟩,⟨Z1835,Z5702,Z1835,Z1835⟩,⟨(R Z2874 u103 103),(R Z7107 u74 74),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z295,Z4408,Z295,Z295⟩,⟨(R Z1231 u84 84),(R (R Z5132 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2042,Z6719,Z2042,Z2042⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7241,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z517,(R (R (R Z4762 u20 20) u76 76) u84 84),Z517,Z517⟩,⟨Z1464,Z5308,Z1464,Z1464⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6865,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3519,Z7423,Z3519,Z3519⟩⟩,⟨⟨Z759,(R (R Z4877 u76 76) u109 109),Z759,Z759⟩,⟨Z1717,Z5594,Z1717,Z1717⟩,⟨(R Z2662 u116 116),Z6986,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3775,Z7619,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4124 u20 20) u84 84),(R Z7828 u116 116),(R u1 Z44 1)⟩,⟨Z1112,Z5045,Z1112,Z1112⟩,⟨(R Z1867 u116 116),Z5744,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7139 u74 74),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4496,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5153 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2079 u103 103),(R (R Z6746 u74 74) u116 116),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩,⟨⟨Z557,(R Z4807 u76 76),Z557,Z557⟩,⟨Z1574,(R Z5464 u107 107),Z1574,Z1574⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6892 u74 74),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3575,Z7456,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4908 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5621 u107 107),Z1753,Z1753⟩,⟨(R Z2690 u20 20),Z7018,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3818,Z7667,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u20 20) u84 84),Z141,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5070 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z5780,Z1931,Z1931⟩,⟨Z3018,(R Z7163 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4576,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,(R (R Z5180 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2163,Z6769,Z2163,Z2163⟩,⟨Z3412,Z7300,Z3412,Z3412⟩⟩,⟨⟨Z620,(R (R Z4830 u76 76) u109 109),Z620,Z620⟩,⟨Z1612,Z5515,Z1612,Z1612⟩,⟨Z2560,Z6919,Z2560,Z2560⟩,⟨Z3627,(R Z7481 u116 116),Z3627,Z3627⟩⟩,⟨⟨Z897,(R Z4928 u107 107),Z897,Z897⟩,⟨Z1771,Z5653,Z1771,Z1771⟩,⟨(R Z2767 u125 125),(R Z7042 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3862,Z7712,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4008 u76 76),(R Z7761 u116 116),(R u1 Z15 1)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨Z1823,(R Z5678 u107 107),Z1823,Z1823⟩,⟨(R Z2849 u63 63),(R Z7070 u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4328,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5117 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1975,(R Z5835 u109 109),Z1975,Z1975⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7197,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z453,(R (R Z4742 u76 76) u107 107),Z453,Z453⟩,⟨Z1401,Z5253,Z1401,Z1401⟩,⟨Z2257,Z6843,Z2257,Z2257⟩,⟨Z3473,Z7373,Z3473,Z3473⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4860 u76 76) u109 109),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1689 65),Z5574,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2630,Z6953,Z2630,Z2630⟩,⟨Z3712,Z7582,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,Z7803,(R u65 Z32 65)⟩,⟨Z1076,(R Z5013 u109 109),Z1076,Z1076⟩,⟨Z1839,Z5711,Z1839,Z1839⟩,⟨Z2885,(R Z7114 u74 74),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z302 7),Z4428,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5136 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2055 u48 48),Z6726,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3318,Z7249,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1484,Z5440,Z1484,Z1484⟩,⟨(R u126 Z2393 126),Z6873,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,Z7437,Z3525,Z3525⟩⟩,⟨⟨(R Z780 u48 48),(R Z4889 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1724,Z5602,Z1724,Z1724⟩,⟨Z2667,Z6991,Z2667,Z2667⟩,⟨Z3782,(R Z7628 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4136 u20 20) u84 84),(R Z7844 u116 116),(R u65 Z65 65)⟩,⟨Z1121,Z5054,Z1121,Z1121⟩,⟨Z1871,(R (R Z5753 u107 107) u109 109),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7146 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4508,Z334,Z334⟩,⟨Z1341,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1341,Z1341⟩,⟨(R u57 Z2091 57),Z6753,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3372,(R Z7281 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z4814 u76 76),Z561,Z561⟩,⟨(R Z1579 u63 63),(R (R Z5473 u107 107) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2518 57),(R Z6896 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z7462,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5628 u109 109),Z1757,Z1757⟩,⟨Z2738,Z7023,Z2738,Z2738⟩,⟨Z3825,Z7674,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4174 u20 20) u84 84),Z163,Z163⟩,⟨(R u7 Z1149 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,Z5786,Z1951,Z1951⟩,⟨(R u57 Z3032 57),(R Z7169 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4612 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5185 u20 20) u84 84),Z1376,Z1376⟩,⟨(R (R Z2185 u74 74) u122 122),Z6774,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4836 u76 76),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1623,Z5522,Z1623,Z1623⟩,⟨(R (R Z2585 u54 54) u58 58),Z6923,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,(R Z7488 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z909,Z4935,Z909,Z909⟩,⟨Z1787,Z5658,Z1787,Z1787⟩,⟨(R u126 Z2800 126),(R Z7046 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3868,Z7719,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4020 u76 76) u109 109),(R Z7774 u116 116),(R u65 Z19 65)⟩,⟨Z1044,(R Z4994 u109 109),Z1044,Z1044⟩,⟨Z1827,(R Z5685 u109 109),Z1827,Z1827⟩,⟨(R u127 Z2853 127),(R Z7074 u74 74),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z268,Z4356,Z268,Z268⟩,⟨Z1212,(R (R Z5122 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u7 Z1987 7),Z5858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7220,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4749 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u90 Z1421 90),(R Z5268 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2280 112),Z6851,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3491,Z7383,Z3491,Z3491⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4865 u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),Z5582,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6967,Z2652,Z2652⟩,⟨Z3733,Z7601,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4080,(R Z7810 u116 116),(R u1 Z36 1)⟩,⟨Z1088,(R Z5026 u107 107),Z1088,Z1088⟩,⟨Z1849,(R (R Z5717 u107 107) u109 109),Z1849,Z1849⟩,⟨(R u64 Z2896 64),(R Z7122 u74 74),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4464,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5142 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2069,(R Z6732 u74 74),Z2069,Z2069⟩,⟨Z3325,(R Z7255 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z549,(R (R Z4775 u76 76) u107 107),Z549,Z549⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5445 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6884 u74 74),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3534,(R Z7442 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z784 u48 48),(R Z4895 u76 76),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1736,(R Z5608 u107 107),Z1736,Z1736⟩,⟨Z2672,Z7002,Z2672,Z2672⟩,⟨Z3795,(R Z7641 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5061 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1894,(R Z5758 u107 107),Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7153 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4544,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1349,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1349,Z1349⟩,⟨(R u121 Z2119 121),Z6757,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R Z7288 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z565,(R Z4820 u76 76),Z565,Z565⟩,⟨(R u127 Z1586 127),(R Z5486 u109 109),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2541 121),Z6901,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z7469,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4917 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,Z5639,Z1761,Z1761⟩,⟨Z2748,(R Z7029 u116 116),Z2748,Z2748⟩,⟨Z3837,(R Z7683 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4179 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1957,(R Z5802 u107 107),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7177,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4684,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,Z5210,Z1381,Z1381⟩,⟨Z2198,Z6787,Z2198,Z2198⟩,⟨Z3430,Z7326,Z3430,Z3430⟩⟩,⟨⟨Z652,(R (R Z4841 u76 76) u109 109),Z652,Z652⟩,⟨Z1638,Z5527,Z1638,Z1638⟩,⟨Z2596,Z6927,Z2596,Z2596⟩,⟨Z3656,(R Z7510 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z935,Z4964,Z935,Z935⟩,⟨Z1791,(R Z5663 u107 107),Z1791,Z1791⟩,⟨(R u126 Z2809 126),(R (R Z7051 u74 74) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3974 u76 76),(R Z7725 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u76 76),Z7782,(R u65 Z23 65)⟩,⟨Z1053,Z4999,Z1053,Z1053⟩,⟨Z1831,Z5696,Z1831,Z1831⟩,⟨(R u127 Z2862 127),(R Z7078 u74 74),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z288,Z4372,Z288,Z288⟩,⟨Z1224,(R (R Z5127 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2030,Z5869,Z2030,Z2030⟩,⟨(R u127 Z3255 127),Z7228,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z503,(R (R (R Z4756 u20 20) u76 76) u84 84),Z503,Z503⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5283 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2313,Z6859,Z2313,Z2313⟩,⟨Z3503,(R Z7393 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4871 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5589 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z6980 u116 116),Z2658,Z2658⟩,⟨Z3739,Z7613,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R Z7821 u116 116),(R u1 Z40 1)⟩,⟨Z1105,(R Z5034 u109 109),Z1105,Z1105⟩,⟨Z1859,(R Z5729 u109 109),Z1859,Z1859⟩,⟨Z2908,(R Z7127 u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z316 7),(R Z4478 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2073 112),(R Z6741 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3339,Z7261,Z3339,Z3339⟩⟩,⟨⟨Z553,(R Z4782 u76 76),Z553,Z553⟩,⟨(R Z1499 u125 125),Z5451,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2491 112),(R Z6888 u74 74),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3548,Z7449,Z3548,Z3548⟩⟩,⟨⟨(R u112 Z804 112),(R Z4901 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1749,Z5615,Z1749,Z1749⟩,⟨Z2680,(R Z7007 u116 116),Z2680,Z2680⟩,⟨Z3803,Z7654,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5765 u109 109),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u121 Z2961 121),(R Z7158 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4560 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1359,Z1359⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6762 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3385,Z7295,Z3385,Z3385⟩⟩,⟨⟨Z605,(R Z4826 u76 76),Z605,Z605⟩,⟨(R u127 Z1597 127),Z5503,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2548 121),Z6911,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7475,Z3610,Z3610⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4923,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨Z2758,(R Z7036 u116 116),Z2758,Z2758⟩,⟨Z3854,Z7699,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4196,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5105 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1965,(R Z5809 u107 107),Z1965,Z1965⟩,⟨(R u121 Z3059 121),Z7183,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4724,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5241,Z1388,Z1388⟩,⟨Z2242,Z6800,Z2242,Z2242⟩,⟨Z3446,Z7337,Z3446,Z3446⟩⟩,⟨⟨Z663,(R Z4846 u76 76),Z663,Z663⟩,⟨(R (R Z1655 u94 94) u128 128),Z5532,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6935,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3689,Z7525,Z3689,Z3689⟩⟩,⟨⟨Z943,Z4979,Z943,Z943⟩,⟨(R Z1815 u107 107),Z5668,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2816 126),(R Z7058 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),Z7742,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36048 ok36048)
