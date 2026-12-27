import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s37740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7453232285785140805654) (lf 57349)) (node (lf 102816082665643) (lf 6862999537914772619308) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 119861129461846) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411765419) (lf 1130534361507938372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13490004101) (lf 1026919680415924276) (lf 7231871364596804927524) (lf 13490004101)) (node (lf 11879702701) (lf 9150422829054728552500) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 1103475376321282056) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 6493947543058389352456) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 1117004867103031372) (lf 7305793449980110340134) (lf 14295408787)) (node (lf 136901614297269) (lf 954863183406465078) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881943) (lf 1103478675795738646) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 8191246156226359771144) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 1138790) (lf 7453340390867895566392) (lf 6375858207)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 121510666338508) (lf 137999850012710) (lf 121510666338508) (lf 121510666338508)) (node (lf 3342661) (lf 7010591487311040937996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204357) (lf 3416479) (lf 7969822184643240591382) (lf 1204357)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 1026940568519573594) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 134704670638160) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 100064618610742) (lf 7453277329477995986980) (lf 42334217805837)) (node (lf 12550824099) (lf 954862083492184116) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1103500665089097736) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147481) (lf 8191093033839028895752) (lf 8121147481) (lf 8121147481))) (node (node (lf 118209782145171) (lf 1117009264881107028) (lf 999890383050244134) (lf 118209782145171)) (node (lf 105015911276699) (lf 12214599734) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603593) (lf 1103472078994309146) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 6789068428839538032652) (lf 3277083) (lf 3277083))) (node (node (lf 3557138469) (lf 810742494416699420) (lf 909828285167910968) (lf 3557138469)) (node (lf 125908377215173) (lf 128656283091016) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 1103483075587145776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440973) (lf 7453178241490100633620) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 9328918556) (lf 6493992588950267789338) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 116559775957036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 136347495743584) (lf 1679437) (lf 1679437)) (node (lf 131407344681134) (lf 7305541231908302716936) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433739) (lf 1080966174479351866) (lf 8781532974780047196196) (lf 1433739)) (node (lf 9002857885867424645268) (lf 125356405981236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 1130507969470382092) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 765686708812726280) (lf 1941725) (lf 1941725))) (node (node (lf 14563844233) (lf 14362435670) (lf 7969849217236121141290) (lf 14563844233)) (node (lf 1432179320012783646) (lf 112162668904506) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136903762043081) (lf 1103475378200330276) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260715) (lf 6493947545257412608012) (lf 3260715) (lf 3260715))) (node (node (lf 1026919682631049348) (lf 12482723868) (lf 972885277557784644) (lf 1026919682631049348)) (node (lf 56630687899719) (lf 13691043916) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542276) (lf 1130534360165761072) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490135) (lf 8781442893991406600212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 7231952423892539605018) (lf 11074183301)) (node (lf 7449600047) (lf 1080958476085936172) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097464516) (lf 16643981414) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 8191020976244990836744) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1053952271081603083) (lf 7969786164642314584102) (lf 10134659219)) (node (lf 135802505322663) (lf 7527172402059630149686) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 1103483073708097556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 7969822176946659196936) (lf 3383707) (lf 3383707))) (node (node (lf 102264984453258) (lf 131948912312331) (lf 7969822198936891752496) (lf 102264984453258)) (node (lf 1515697) (lf 12483084346) (lf 1515697) (lf 1515697)) (node (lf 122610379350171) (lf 1130525563267301412) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408183) (lf 7010510422517748121612) (lf 3408183) (lf 3408183))) (node (node (lf 3825606693) (lf 14630469660) (lf 3825606693) (lf 3825606693)) (node (lf 1646665) (lf 1053958868151566420) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 1130512370872401982) (lf 16711983305) (lf 16711983305)) (node (lf 3375461) (lf 6125012669280108625942) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548869) (lf 3391859) (lf 8781397859094644441110) (lf 548869)) (node (lf 129205167038635) (lf 810742497369554988) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270277) (lf 1117010363385905238) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234301610) (lf 138001997496390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 221195) (lf 1116991672963498036) (lf 7969741127546529169444) (lf 221195)) (node (lf 1466419) (lf 900818887963639860) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 1103483072902791176) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 693629114774667272) (lf 2023543) (lf 2023543))) (node (node (lf 14295670933) (lf 963886874261880843) (lf 8191237165519779430438) (lf 14295670933)) (node (lf 1515701) (lf 8043744286519220420662) (lf 1515701) (lf 1515701)) (node (lf 135804653068487) (lf 1130507970141470742) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227925) (lf 972852292208951304) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 1117021359777448042) (lf 8781505964177399201848) (lf 2886000675)) (node (lf 55531042086981) (lf 9150548940839411433544) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938767) (lf 1103512761730449446) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 828739302619283468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 112159246352395) (lf 7453340372176197894166) (lf 1204359)) (node (lf 1351106279510409228) (lf 102266124582956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 125358956118106) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833871) (lf 1130525566756962392) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017453136398098442) (lf 1080963975187660854) (lf 7010591500505180471332) (lf 81000834017453136398098442)) (node (lf 31339638464533) (lf 963869282746941492) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 16712130745) (lf 7010510420318724866056) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416376981) (lf 14228217940) (lf 8781650069469870669862) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 1053942375477198902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426882121) (lf 1130500273828397082) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473693) (lf 7453151215494289850380) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499043) (lf 11543085084) (lf 999900278654894136) (lf 99517413499043)) (node (lf 117111747289221) (lf 954875278034370636) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 8191093040436098662420) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 229387) (lf 6494001596149522546714) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 15704342624) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 8781280757807751200776) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 918844284206678088) (lf 8191327236412815376420) (lf 1695919)) (node (lf 34638441930775) (lf 131953475846196) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 134699570298892) (lf 48933972254741) (lf 48933972254741)) (node (lf 991345) (lf 7231916385199915925512) (lf 991345) (lf 991345))) (node (node (lf 1777849) (lf 1080983766665396314) (lf 7453376411968333201450) (lf 1777849)) (node (lf 12819325103) (lf 8855401027962940342330) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 1103483074781839396) (lf 14564368585) (lf 14564368585)) (node (lf 3440941) (lf 6272631652368769122316) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120685952352403462) (lf 981896874993221660) (lf 8191327255104513048646) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 131955086458956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848296484) (lf 1130512370469748792) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342681) (lf 7453313349478921994260) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1105927) (lf 1080958477897957420) (lf 7969822186842263846938) (lf 1105927)) (node (lf 16040468655) (lf 131952938975276) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 1103458883646619656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 6272568599774962565128) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 1080973871060746312) (lf 7231952430489609371686) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 900819987475267638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 7453340364479616499720) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 1106016) (lf 7305793455477668479024) (lf 981886983751221386)) (node (lf 5033730115) (lf 131953878499386) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 1130500274633703462) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 7969741114352389636108) (lf 3359035) (lf 3359035))) (node (node (lf 1333096279248781348) (lf 786460) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 48933703852103) (lf 1026937270118940756) (lf 48933703852103) (lf 48933703852103)) (node (lf 16107995336) (lf 138001460625470) (lf 16107995336) (lf 16107995336)) (node (lf 3506533) (lf 7453178242589612261398) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 7305703369191469744150) (lf 286731)) (node (lf 8633859947400709554314) (lf 7379517379178834346028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 125358687682646) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 1103512763877933126) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269899) (lf 837769590141796359) (lf 7010528450110397169700) (lf 1269899)) (node (lf 3959873587) (lf 109963242962996) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 1103489669972656136) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 6272631650169745866760) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632915856606773254) (lf 116554675683339) (lf 7969885243834116915238) (lf 10256632915856606773254)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 1103492969447112726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 8781623031379431981064) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 1117024657037197323) (lf 7969876246530466807864) (lf 15235063971)) (node (lf 112713432342723) (lf 109958008668232) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913153249393488019486) (lf 1130507971483648042) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457353) (lf 7453340366678639755276) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 100064618266652) (lf 7305793441184017317910) (lf 1335435)) (node (lf 130303739125925) (lf 900814490319781932) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206509461699) (lf 128657491050586) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503516619794991923246) (lf 5460866824533992112136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828891447050372) (lf 12214951990) (lf 828752496758816804) (lf 918828891447050372)) (node (lf 1387137825643986964) (lf 9150548929844295155764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586579) (lf 1130485979237498892) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 747672310303211528) (lf 2056411) (lf 2056411))) (node (node (lf 1777815) (lf 117657073090646) (lf 7010591503803715354666) (lf 1777815)) (node (lf 1548475) (lf 131953610063926) (lf 1548475) (lf 1548475)) (node (lf 66526963769417) (lf 1130512368456482842) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711))) (node (node (lf 125906229502117) (lf 837769590141796380) (lf 8781650079365475319864) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 9150548943038434689100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024035) (lf 1103492971191943216) (lf 6913024035) (lf 6913024035)) (node (lf 3375445) (lf 7453232284685629177876) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 918828887084204043) (lf 7969741122048971030554) (lf 4630814725)) (node (lf 3288719399) (lf 94564845879340) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920055308) (lf 15301656676) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177905) (lf 6272559592575707807752) (lf 16175177905) (lf 16175177905))) (node (node (lf 5435957261) (lf 963880280480464968) (lf 7453250308979743342630) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 7822257256844736544822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522401300) (lf 1130534357749841932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 7969786148149640167432) (lf 3187075) (lf 3187075))) (node (node (lf 32437673631771) (lf 14630871130) (lf 8191264189316566958122) (lf 32437673631771)) (node (lf 12819341497) (lf 8855419042361449857082) (lf 12819341497) (lf 12819341497)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 7305649320498383061004) (lf 3309873) (lf 3309873))) (node (node (lf 100067236438150) (lf 1117009263874179100) (lf 100067236438150) (lf 100067236438150)) (node (lf 118210990497987) (lf 8634040113371674230868) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676901) (lf 138001057972280) (lf 15906676901) (lf 15906676901)) (node (lf 3490139) (lf 8781478922788425629716) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 819754097556504628) (lf 8191210137324945391642) (lf 581639)) (node (lf 12819226791) (lf 7822239241346715402292) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 1103464381204840456) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 963882476215304203) (lf 7969822193439333613606) (lf 14161240211)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 1103503964429336596) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 156132597514252) (lf 1080989262411497483) (lf 7453376415266868084784) (lf 156132597514252)) (node (lf 14161584323) (lf 918844281589432392) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029675210) (lf 1130507971215212582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162431) (lf 7231889365801174908940) (lf 3162431) (lf 3162431))) (node (node (lf 32438747504683) (lf 131948912361500) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120437257) (lf 14227914836) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1130534361105285182) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 7010501420816051503126) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 7231952421693516349462) (lf 548899)) (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 128657222615126) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177933) (lf 1103500669518282826) (lf 16175177933) (lf 16175177933))) (node (node (lf 24740152582149) (lf 954863185621057590) (lf 6789194542823244169252) (lf 24740152582149)) (node (lf 12148170899) (lf 8855355988668131672116) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1103492968507588616) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 7305649318299359805448) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1053958868151468043) (lf 7969903258232626429990) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 119858981978166) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798002144061472918) (lf 1103500666028621846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 6051198665889813790732) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 16107266160) (lf 891813886658396216) (lf 12013887651)) (node (lf 125907840311491) (lf 13422559304) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967062742) (lf 138000118448170) (lf 14967062742) (lf 14967062742)) (node (lf 3244363) (lf 8191327223218675843084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 116557561364508) (lf 909809593470238742) (lf 1597603)) (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 1117018059967332448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957436268718) (lf 6272523563778688778248) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 253969) (lf 981886982677020730) (lf 7453340379872779288612) (lf 253969)) (node (lf 99517816152213) (lf 1026919677798645812) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 6494019600652427411464) (lf 2056381) (lf 2056381))) (node (node (lf 1220745) (lf 1080981567373705302) (lf 828755795293700138) (lf 1220745)) (node (lf 1548461) (lf 109963645616186) (lf 1548461) (lf 1548461)) (node (lf 12691900407449987481672) (lf 1130525562596212762) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3522857) (lf 7453160222693544607756) (lf 3522857) (lf 3522857))) (node (node (lf 1026919682631049378) (lf 1053942375476805660) (lf 972881979022901310) (lf 1026919682631049378)) (node (lf 8412670172896167501956) (lf 13690994764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442819) (lf 1103500667773452336) (lf 15772442819) (lf 15772442819)) (node (lf 3490133) (lf 7453250299084138692628) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 981879286095626284) (lf 7305703371390492999706) (lf 13221568645)) (node (lf 4228243499) (lf 1026915279886385196) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849485) (lf 136354743648356) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 109960491696200) (lf 7231916401692590342182) (lf 1204243)) (node (lf 101717107859607) (lf 8633913996089433210934) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 1103473178103300116) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260675) (lf 7231952413996934955016) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 9328967776) (lf 7231952435987167510576) (lf 85231410240267290920763402)) (node (lf 1564849) (lf 9150611983537613340730) (lf 1564849) (lf 1564849)) (node (lf 1558297154224209946) (lf 134701180911652) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 8191093036038052151308) (lf 3473717) (lf 3473717))) (node (node (lf 2617548809) (lf 1080981565829988380) (lf 2617548809) (lf 2617548809)) (node (lf 927851487757353094) (lf 9150566961834990714964) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13208400242012121219110) (lf 1130534360702631992) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277151) (lf 7969885233938512265236) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1630343) (lf 954862082686615563) (lf 6272640672762163413028) (lf 1630343)) (node (lf 3288702993) (lf 8412535051706494795828) (lf 3288702993) (lf 3288702993)) (node (lf 6375989323) (lf 1103472077786349576) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7969669054559328321544) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 1026932874287022156) (lf 7453340380972290916390) (lf 10182836931262867980292)) (node (lf 8120639541) (lf 8633995060882726027318) (lf 8120639541) (lf 8120639541)) (node (lf 122610110882003) (lf 1130493676490096662) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162383) (lf 8191237149027105013768) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 131950724382822) (lf 972874282441506864) (lf 4228112411)) (node (lf 15235342531) (lf 954873078608461896) (lf 15235342531) (lf 15235342531)) (node (lf 9224371956382669815962) (lf 1130512369261789222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))) (node (node (lf 90067113590792198824411146) (lf 1117024657037197340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101460469257547055112) (lf 131955623329876) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1630363545428901930) (lf 134703328395332) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441003) (lf 6789149499130388987926) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 747680006884605974) (lf 90117)) (node (lf 129204361732267) (lf 7379508371979579588652) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564270279) (lf 1026938369496318038) (lf 14564270279) (lf 14564270279)) (node (lf 129207851638955) (lf 1103492972668338246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 109960357789828) (lf 1053941277911760948) (lf 7305658340891777351716) (lf 109960357789828)) (node (lf 16174686383) (lf 102266661453876) (lf 16174686383) (lf 16174686383)) (node (lf 13893198023) (lf 1130496974085505032) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 6789095448238279049224) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 13690830859) (lf 7453367402570055188518) (lf 117110136283283)) (node (lf 1515703) (lf 8855392018564662329398) (lf 1515703) (lf 1515703)) (node (lf 135804250415303) (lf 1130500273559961622) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 8781541966586139164680) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 1080992560946429963) (lf 855785089639366712) (lf 1335331)) (node (lf 46734412161093) (lf 963880277863219272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1103500667102363686) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 7231952416195958210572) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335429) (lf 3383707) (lf 8191183113528157863958) (lf 1335429)) (node (lf 1351106279510458404) (lf 8412553061706957799468) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113813212455107) (lf 1080983764853325914) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 134705073340496) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 100064887046198) (lf 792723699739787300) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 8412670159695316156468) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 1103503963624030216) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8120901689) (lf 6272640657369000624136) (lf 8120901689) (lf 8120901689))) (node (node (lf 963870385950048390) (lf 1117009265149542484) (lf 1071947978161913894) (lf 963870385950048390)) (node (lf 105015911211163) (lf 8634103147273783115830) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1130493676758532122) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 7010429357724455305228) (lf 3293467) (lf 3293467))) (node (node (lf 6778363941) (lf 94564442800156) (lf 7969903268128231079992) (lf 6778363941)) (node (lf 117111478853765) (lf 131954818023496) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338137) (lf 1130504673351368752) (lf 6510338137) (lf 6510338137)) (node (lf 3457357) (lf 6272631656766815633428) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 131948911755275) (lf 6789140494130157486106) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 8412679162496524402732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 835680) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 1116994971498381370) (lf 891802891542118436) (lf 1695883)) (node (lf 1499191) (lf 1080962874132447284) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1103490769752735756) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 7969759126551875895304) (lf 1941693) (lf 1941693))) (node (node (lf 14564139157) (lf 119853210615819) (lf 8781505956480817807402) (lf 14564139157)) (node (lf 1432179319744348190) (lf 9150539925943575281722) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14564384969) (lf 1130496975964553252) (lf 14564384969) (lf 14564384969)) (node (lf 3309867) (lf 6789095450437302304780) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 109957605818396) (lf 999906875724660804) (lf 1368103)) (node (lf 56630151012419) (lf 9150639015030982262860) (lf 56630151012419) (lf 56630151012419)) (node (lf 195719848542244) (lf 1130507972423172152) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178841) (lf 7010591491709087449108) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 94567328956460) (lf 7305739400187512029210) (lf 13221666949)) (node (lf 11879702699) (lf 11543560236) (lf 11879702699) (lf 11879702699)) (node (lf 990904631520952460) (lf 131957099724906) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056437) (lf 8781316786604770230280) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 1053952273296474184) (lf 8191147093527231856678) (lf 10403094675)) (node (lf 135802505322647) (lf 7822320307239519846454) (lf 135802505322647) (lf 135802505322647)) (node (lf 9002984002601856041108) (lf 1130504671472320532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 8191183105831576469512) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 131950724382816) (lf 8191183127821809025072) (lf 119857170497674)) (node (lf 104466222612656) (lf 8855491099955487916090) (lf 104466222612656) (lf 104466222612656)) (node (lf 121510733439179) (lf 1130534359360454692) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424567) (lf 7231871351402665394188) (lf 3424567) (lf 3424567))) (node (node (lf 3288637449) (lf 125351037239324) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453701) (lf 1080980466318442580) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081609) (lf 1103492972131467326) (lf 16712081609) (lf 16712081609)) (node (lf 3391845) (lf 6493947550754970746902) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155655) (lf 3424627) (lf 6494019608349008805910) (lf 155655)) (node (lf 129205167055019) (lf 8412526040109193527340) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490495625) (lf 14362083414) (lf 13490495625) (lf 13490495625)) (node (lf 9224435015574619766954) (lf 1103500669249847366) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 352267) (lf 12080701492) (lf 8191102056431446442020) (lf 352267)) (node (lf 3691421747) (lf 8412616116499787612212) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 1130504670667014152) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7969687068957837836296) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 963886877818667092) (lf 8781532975879558823974) (lf 117110136283269)) (node (lf 16711622837) (lf 963870382258569270) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 1103489670912180246) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277077) (lf 999873890375827464) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 15704580202) (lf 7305793459875714990136) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 117661166649416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393756520526) (lf 1130534359494672422) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3342663) (lf 7969822179145682452492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 117656804573195) (lf 7969849206241004863510) (lf 1335431)) (node (lf 97318390292645) (lf 7527172396562072010796) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206375243971) (lf 1053962166686498906) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833839) (lf 1103512765085892696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552835717) (lf 1080963975456096310) (lf 7231952429390097743908) (lf 112711552835717)) (node (lf 1387139475112869924) (lf 8412679166894570913844) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107603027) (lf 1103463281961631756) (lf 6107603027) (lf 6107603027)) (node (lf 16711884985) (lf 7231871349203642138632) (lf 16711884985) (lf 16711884985))) (node (node (lf 14563860629) (lf 981902375571374166) (lf 6789194546121779052586) (lf 14563860629)) (node (lf 9224227824150619963546) (lf 1080963973644075062) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287332425) (lf 1130504671874973722) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 666609716033650700) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565667) (lf 1026919677798285340) (lf 1071957873766563896) (lf 125905692565667)) (node (lf 125907840311429) (lf 116561923440716) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1130511270421233712) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 6272640663966070390804) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 1138716) (lf 6789149501329412243482) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 981879283209945132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920104516) (lf 16107044960) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7583965233) (lf 5534689829625983565832) (lf 7583965233) (lf 7583965233))) (node (node (lf 113261375733894) (lf 918844284475113544) (lf 6494019617145101828134) (lf 113261375733894)) (node (lf 65425170178103) (lf 136351522422836) (lf 65425170178103) (lf 65425170178103)) (node (lf 1531272257522516036) (lf 137998105182220) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991329) (lf 7305703361494888349704) (lf 991329) (lf 991329))) (node (node (lf 14564139145) (lf 1117012563684425818) (lf 891806190077001770) (lf 14564139145)) (node (lf 12819292335) (lf 9150548933142830039098) (lf 12819292335) (lf 12819292335)) (node (lf 16711885013) (lf 1130504672546062372) (lf 16711885013) (lf 16711885013)) (node (lf 3457325) (lf 6789140486433576091660) (lf 3457325) (lf 3457325))) (node (node (lf 819750800901554310) (lf 13690830876) (lf 1071967769371213898) (lf 819750800901554310)) (node (lf 98531217821735768226848774) (lf 136353133035596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789637) (lf 1103492971728814136) (lf 15369789637) (lf 15369789637)) (node (lf 3359067) (lf 828743700665794580) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 8191183115727181119514) (lf 73735)) (node (lf 11745452199) (lf 136350985551916) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097415308) (lf 1130480481410842632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056439) (lf 6493929528659879837704) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 13422878792) (lf 7305739406784581795878) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8412616117599299239990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587207) (lf 1103490770289606676) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326217) (lf 855758701360300040) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 786443) (lf 7453367408067613327408) (lf 15944730714125)) (node (lf 5033746499) (lf 136351925076026) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 1103483074916057126) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440955) (lf 8191102043237306908684) (lf 3440955) (lf 3440955))) (node (node (lf 1333096278577676296) (lf 125351171489820) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535120453641) (lf 9150611997831264501844) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644866248) (lf 1130522266477199422) (lf 16644866248) (lf 16644866248)) (node (lf 3539301) (lf 8191048005539336503318) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 7453277321781414592534) (lf 548875)) (node (lf 8633913991695816810634) (lf 819749696624312364) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 1080981565830119510) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726093) (lf 1130534361642156102) (lf 15906726093) (lf 15906726093))) (node (node (lf 1400971) (lf 837769595577647158) (lf 7453250307880231714852) (lf 1400971)) (node (lf 12282405043) (lf 7822338320538517733428) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130511267736879112) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 6493992579054663139336) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777031044682629126) (lf 116557561462868) (lf 8191246172719034187814) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 1130514567211335702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 8781650052977196253192) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 1117024658312331376) (lf 8191237175415384080440) (lf 11476983971)) (node (lf 117111478853827) (lf 1053952271081799752) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913148743045081579550) (lf 1130511270018580522) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490121) (lf 882782498147827724) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597579) (lf 109960223064092) (lf 7453367393773962166294) (lf 1597579)) (node (lf 103915460059277) (lf 9150485875051465343020) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314800843) (lf 131956025983066) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 5534653800828964536328) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112161729912970) (lf 918836587893719098) (lf 7969822192339821985828) (lf 112161729912970)) (node (lf 1387139475112755220) (lf 117659824472116) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430150867) (lf 1130488178260787212) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 7969741112153366380552) (lf 2056379) (lf 2056379))) (node (node (lf 12416376969) (lf 117656804704342) (lf 7231952432688632627242) (lf 12416376969)) (node (lf 12685107381) (lf 136351656640566) (lf 12685107381) (lf 12685107381)) (node (lf 12691792317210438565960) (lf 1130514567479771162) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3309863) (lf 6124994649384040972300) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 963870381587218460) (lf 7969876249829001691198) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 117661435084876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772459235) (lf 1130514568956166192) (lf 15772459235) (lf 15772459235)) (node (lf 3391829) (lf 8191102047635353419796) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 918828891312324652) (lf 8191102050933888303130) (lf 9463472261)) (node (lf 4228259887) (lf 1080958476085887020) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 9150639028225121796196) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990128) (lf 6493920521460625080328) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473609) (lf 963880280748900424) (lf 8191120071929467584550) (lf 3288473609)) (node (lf 93696104703966975552176150) (lf 7896044233139708969014) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510599237843) (lf 1103464382010146836) (lf 121510599237843) (lf 121510599237843)) (node (lf 3195139) (lf 8191147077034557440008) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 125351037239307) (lf 8781559999676346351658) (lf 50029725442067)) (node (lf 1564861) (lf 119859250413626) (lf 1564861) (lf 1564861)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 7453223273088327909388) (lf 3375413) (lf 3375413))) (node (node (lf 819750800901554310) (lf 14227767324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211393167559) (lf 8855401042256591503444) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369543845) (lf 1103500668310323256) (lf 15369543845) (lf 15369543845)) (node (lf 3539291) (lf 7453340371076686266388) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 900818890580885556) (lf 882790194729222170) (lf 1122439)) (node (lf 16040452263) (lf 7896026217641687826484) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 1130485978969063432) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7305586267904576503816) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 8191183122324250886182) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 7896125297933001785398) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1130534358286712852) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 1117018061242564708) (lf 891809488611885104) (lf 1279038238836817932)) (node (lf 15235326147) (lf 918844281992085576) (lf 15235326147) (lf 15235326147)) (node (lf 9224371956933029675162) (lf 1103489671985922086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211583) (lf 7453250294686092181516) (lf 3211583) (lf 3211583))) (node (node (lf 32438613270563) (lf 835612) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166948361) (lf 9150639019429028773972) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1103490773510832196) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 7453223278585886048278) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 7305739397988488773654) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 9150666042126304673878) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 1130525565817438282) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740957921293) (lf 954863185889493046) (lf 7010555471708161441828) (lf 24740957921293)) (node (lf 12550856883) (lf 9150503893848021368884) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 1130514566271811592) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 7453223270889304653832) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1080980467862077524) (lf 8191264187117543702566) (lf 12282159251)) (node (lf 103916399648939) (lf 100062404018230) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 1103503964563554326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162395) (lf 6124985642184786214924) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 16644104312) (lf 7969885253729721565240) (lf 15235113123)) (node (lf 125908377182403) (lf 125357748158536) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967062734) (lf 1130522265135022122) (lf 14967062734) (lf 14967062734)) (node (lf 3342667) (lf 6124994653782087483412) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573212) (lf 972859988790345750) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 954857685445673004) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058124478226456714) (lf 15301640288) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913600174) (lf 6493884492663606050824) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385041) (lf 102261024309259) (lf 7305793448880598712356) (lf 385041)) (node (lf 9002857885867424759972) (lf 1116991671688233012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 1130496974353940492) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 6789167505832317108232) (lf 2007277) (lf 2007277))) (node (node (lf 1515669) (lf 1117010364392734806) (lf 7969822195638356869162) (lf 1515669)) (node (lf 12685058221) (lf 918836585410691130) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764553) (lf 1130534358689366042) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162411) (lf 675616915288408076) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 1116992771199516700) (lf 891820483728162884) (lf 1026915284114751620)) (node (lf 1630279) (lf 1026932872072429644) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 1103503966308384816) (lf 15772442787) (lf 15772442787)) (node (lf 3539285) (lf 7969759133148945661972) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 94564442800139) (lf 7453277323980437848090) (lf 10000375941)) (node (lf 7449468971) (lf 8634103141776224976940) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 1080992560946430054) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1026930675263766600) (lf 7305703377987562766374) (lf 1543675923)) (node (lf 135802102669479) (lf 8855274924974350483510) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1130494775867523092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 7305739390291907379208) (lf 3285391) (lf 3285391))) (node (node (lf 85232590831888008332066826) (lf 128649974775819) (lf 7305739412282139934768) (lf 85232590831888008332066826)) (node (lf 12685090993) (lf 125356808634426) (lf 12685090993) (lf 12685090993)) (node (lf 1558295504352788506) (lf 137999715794980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 8781388846397831544844) (lf 3506485) (lf 3506485))) (node (node (lf 3825606695) (lf 1117010363385823260) (lf 3825606695) (lf 3825606695)) (node (lf 963880284776317062) (lf 119860995244116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13208400238163494748198) (lf 1103489673596534846) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3318163) (lf 909808493958610964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 963869285364187188) (lf 6494001601647080685604) (lf 1122313)) (node (lf 7583703085) (lf 819754095073476660) (lf 7583703085) (lf 7583703085)) (node (lf 7449731147) (lf 1130493675550572552) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 8191029983444245594120) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 1053954470104891403) (lf 7969849215037097885734) (lf 10182981046450943836164)) (node (lf 1405189058262908980) (lf 112162400469046) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 119311441748167) (lf 1103473178237517846) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 8781532959386884407304) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 136348770959462) (lf 8191327243009885143088) (lf 6375596059)) (node (lf 14161633475) (lf 954873079011115080) (lf 14161633475) (lf 14161633475)) (node (lf 14832853205) (lf 1103492970520854566) (lf 14832853205) (lf 14832853205)) (node (lf 3178821) (lf 7453277316283856453644) (lf 3178821) (lf 3178821))) (node (node (lf 90068884478223274941366282) (lf 16107044892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460473106039095304) (lf 136353669906516) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630361895557480490) (lf 1103500669115629636) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 7010510428015306260502) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 7969741119849947774998) (lf 155653)) (node (lf 102815948431523) (lf 7527082324569524437036) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125705) (lf 1053959967663194198) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234498250) (lf 1130514570432561222) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1138699) (lf 1053941278180196404) (lf 7453232293481722200100) (lf 1138699)) (node (lf 16174686381) (lf 7527172400960118521908) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 7305604282303086018568) (lf 2007253) (lf 2007253))) (node (node (lf 12147925125) (lf 13691347020) (lf 882796791798988838) (lf 12147925125)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 1103483073842315286) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178773) (lf 909801896888844296) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 1080992562758418538) (lf 7969849224932702535736) (lf 2617548835)) (node (lf 55530505183301) (lf 8412679177889687191624) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 1103503965637296166) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 7305739392490930634764) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597573) (lf 100064618266635) (lf 8781478923887937257494) (lf 1597573)) (node (lf 1351106279510458380) (lf 8633913990591875072044) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 14630518874) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929895) (lf 138003608223824) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 100064618659894) (lf 7969786163542802956324) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 9150539922645040398388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 1130525561388253192) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1693419988264353848) (lf 6494001586253917896712) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1237141) (lf 14228185172) (lf 8191327237512327004198) (lf 1237141)) (node (lf 102816351084699) (lf 8855464076158700388406) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 1130494776270176282) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389))) (node (node (lf 6778429477) (lf 1026915279751708700) (lf 8191264197013148352568) (lf 6778429477)) (node (lf 125907571875973) (lf 136352864600136) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510338129) (lf 1103486374122078256) (lf 6510338129) (lf 6510338129)) (node (lf 3490125) (lf 6493992585651732906004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 136348770959388) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 963864885103083564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1080992560946430048) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 630578719991365640) (lf 7584211025) (lf 7584211025))) (node (node (lf 1433735) (lf 12482723851) (lf 7969885242734605287460) (lf 1433735)) (node (lf 31339772796951) (lf 12080431156) (lf 31339772796951) (lf 31339772796951)) (node (lf 8043744303020015894674) (lf 1130512367516958732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1810621) (lf 8781415865796572561416) (lf 1810621) (lf 1810621))) (node (node (lf 1515657) (lf 1053962166686400523) (lf 7453367404769078444074) (lf 1515657)) (node (lf 11732412989545260630046) (lf 116560715481146) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711885015) (lf 1103478676735262756) (lf 16711885015) (lf 16711885015)) (node (lf 3375405) (lf 7453178237092054122508) (lf 3375405) (lf 3375405))) (node (node (lf 6912663591) (lf 1117002666804314140) (lf 972886377069412422) (lf 6912663591)) (node (lf 56630687883331) (lf 128656551526476) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603336999258325028) (lf 1103489673193881656) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227993) (lf 7231952420594004721684) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221798021) (lf 1053936877918584843) (lf 7453313352777456877594) (lf 13221798021)) (node (lf 11879702695) (lf 9150638997438796218412) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 136355146301546) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 5682272789415183171592) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 1080973870792310856) (lf 8781442903887011250214) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 7896107283534492270646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1103486372243030036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 8781478916191355863048) (lf 3211529) (lf 3211529))) (node (node (lf 119859250946186) (lf 136348502524000) (lf 8781478938181588418608) (lf 119859250946186)) (node (lf 1597507) (lf 9150639005135377612858) (lf 1597507) (lf 1597507)) (node (lf 121510733439131) (lf 1130496976098770982) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178809) (lf 7453232280287582666764) (lf 3178809) (lf 3178809))) (node (node (lf 3825508361) (lf 131948912312348) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 1117009263874277460) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355549839560) (lf 1130514569895690302) (lf 136355549839560) (lf 136355549839560)) (node (lf 3424613) (lf 6789095455934860443670) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3473779) (lf 7453250300183650320406) (lf 548871)) (node (lf 129205167022243) (lf 9150395803058917769260) (lf 129205167022243) (lf 129205167022243)) (node (lf 14564270217) (lf 1026938369630568534) (lf 14564270217) (lf 14564270217)) (node (lf 9224444022773874507946) (lf 1103503967784779846) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 614411) (lf 12080021515) (lf 6494019616045590200356) (lf 614411)) (node (lf 3959857203) (lf 8855337974269622157364) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1103486371437723656) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 8781343808202534502408) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087049461892) (lf 981901276059746388) (lf 7453376409769309945894) (lf 954862087049461892)) (node (lf 16711622837) (lf 8412679167994082541622) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 1103490770423824406) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326229) (lf 1071931485487497224) (lf 3326229) (lf 3326229))) (node (node (lf 11476967587) (lf 15704612970) (lf 7453367412465659838520) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 8634058121173113978952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105784551419033653416149022) (lf 1130500274902138922) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408201) (lf 8191183108030599725068) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597575) (lf 1105931) (lf 8191210135125922136086) (lf 1597575)) (node (lf 97318390292621) (lf 7822320301741961707564) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314784459) (lf 14630568026) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143666798638) (lf 1130534362850115672) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 94567463469188) (lf 1116992772475125814) (lf 7305739405685070168100) (lf 94567463469188)) (node (lf 1387139475112869908) (lf 963869283149594676) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107619411) (lf 1130484879725854732) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 7305658325498614562824) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1237129) (lf 117656804655190) (lf 7453277332776530870314) (lf 1237129)) (node (lf 9224218816401005428890) (lf 12214648886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 7969660049559096819724) (lf 3522845) (lf 3522845))) (node (node (lf 125906229436579) (lf 1116991671687872540) (lf 8191327247407931654200) (lf 125906229436579)) (node (lf 125908377182341) (lf 8043744298613848326220) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1103490772168654896) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 6789149498030877360148) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 837764098019508268) (lf 7305658335394219212826) (lf 2483200005)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104460) (lf 16643981408) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194349) (lf 6051198663690790535176) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957193) (lf 954873081225707592) (lf 6789167522324991524902) (lf 1140957193)) (node (lf 31339772698647) (lf 7379535399074901999670) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522515988) (lf 1103503963892465676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 925793) (lf 7453277314084833198088) (lf 925793) (lf 925793))) (node (node (lf 972878684649324680) (lf 14630838362) (lf 909820588586516522) (lf 972878684649324680)) (node (lf 105015911309487) (lf 117660227125306) (lf 105015911309487) (lf 105015911309487)) (node (lf 16711885001) (lf 1103486373316771876) (lf 16711885001) (lf 16711885001)) (node (lf 3506477) (lf 7010501415318493364236) (lf 3506477) (lf 3506477))) (node (node (lf 95668720124038) (lf 963886874261880860) (lf 999917870841004112) (lf 95668720124038)) (node (lf 98531217821735768159698950) (lf 963886874932985940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789605) (lf 1130514569493037112) (lf 15369789605) (lf 15369789605)) (node (lf 3391835) (lf 7969822183543728963604) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 11543085067) (lf 8781478926086960513050) (lf 188423)) (node (lf 12819226795) (lf 6863008549512073887796) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 6789077433839769534472) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 13422362635) (lf 7453313359374526644262) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 900819987877920822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 134700107169812) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 7969849198544423469064) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 1138784) (lf 882802289357127728) (lf 1279038238836817932)) (node (lf 13356277955) (lf 7822338331533634011208) (lf 13356277955) (lf 13356277955)) (node (lf 122610245001371) (lf 1130504672680280102) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473723) (lf 8781397853597086302220) (lf 3473723) (lf 3473723))) (node (node (lf 1333096279248764936) (lf 1117018059967332380) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 48933166964745) (lf 125358553464916) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644964552) (lf 1103503967247908926) (lf 16644964552) (lf 16644964552)) (node (lf 3359079) (lf 6125057705276382412822) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 7969786155846221561878) (lf 286739)) (node (lf 8633913990596238000266) (lf 8412535047308448284716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 14362132566) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 134703731048522) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 900819990092513334) (lf 765702101975515172) (lf 1663115)) (node (lf 12550840499) (lf 8412634130898297126964) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 1103490769484300296) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 6789140484234552836104) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 1026937272601968724) (lf 8781541983078813581350) (lf 10256777044238822162438)) (node (lf 1414164371814629418) (lf 981884781170737206) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571222) (lf 134700241387542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 5534689831825006821388) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 16107233392) (lf 8781532985775163473976) (lf 12013854883)) (node (lf 125907571876035) (lf 1080973869248675912) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610245099727) (lf 1130512369530224682) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162443) (lf 909804095912099852) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 109960491499548) (lf 882787995705966614) (lf 1335443)) (node (lf 103915728511141) (lf 109962706092076) (lf 103915728511141) (lf 103915728511141)) (node (lf 129207314768067) (lf 136354072559706) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 6051162634893771505672) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139275) (lf 954865384644313146) (lf 8191183121224739258404) (lf 139275)) (node (lf 103916265447603) (lf 9150566944242804670516) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698586323) (lf 1130493675819008012) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 8191102041038283653128) (lf 2056429) (lf 2056429))) (node (node (lf 14563860617) (lf 1053959967663112203) (lf 7305739408983605051434) (lf 14563860617)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601495457864) (lf 134700509823002) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3408169) (lf 6789077436038792790028) (lf 3408169) (lf 3408169))) (node (node (lf 125906229436549) (lf 100062001020956) (lf 909831583702794302) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 119860458373196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 134701986218032) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 6494019607249497178132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 954857688331354156) (lf 6789167515727921758234) (lf 10000343173)) (node (lf 7449485359) (lf 1116987273641721900) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 128658162139236) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 6789068426640514777096) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 109960223260744) (lf 8781415882289246978086) (lf 5435957257)) (node (lf 105015777091751) (lf 8043618185729653817398) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330785989) (lf 1130488178797658132) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227907) (lf 8781442887394336833544) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 125353654517856) (lf 8191327239711350259754) (lf 50031738724379)) (node (lf 12819308721) (lf 1116994970223116346) (lf 12819308721) (lf 12819308721)) (node (lf 1558297154224275530) (lf 1130512369127571492) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 738667310071709708) (lf 3391797) (lf 3391797))) (node (node (lf 3288653861) (lf 117654187327516) (lf 3288653861) (lf 3288653861)) (node (lf 118211393151171) (lf 9150548947436481200212) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 1103503966845255736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162463) (lf 7305793440084505690132) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 900818886352863243) (lf 7453376403172240179226) (lf 1237127)) (node (lf 16040583343) (lf 8043600170231632674868) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1103466580228128776) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 7453160220494521352200) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 112156629106699) (lf 8781478932684030279718) (lf 1220629)) (node (lf 66524279136309) (lf 8412634131997808754742) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641372183) (lf 1130488178931875862) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 882780299124572168) (lf 3293453) (lf 3293453))) (node (node (lf 156132597465100) (lf 15301640203) (lf 7969885249331675054128) (lf 156132597465100)) (node (lf 13624729795) (lf 112163608428616) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029609626) (lf 1130511269750145062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277119) (lf 7969759128750899150860) (lf 3277119) (lf 3277119))) (node (node (lf 58827831877675) (lf 1117021358502264860) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 128657088397396) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098570) (lf 1130512371275055172) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 6272640665065582018582) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7453313350578433622038) (lf 1106053)) (node (lf 26941055131661) (lf 7527109346167288709164) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 131955757547606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 1103512764146368586) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217707533) (lf 963870384875814966) (lf 7231916400593078714404) (lf 42334217707533)) (node (lf 12282388643) (lf 112162266251316) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192721) (lf 134699301863432) (lf 62128917192721) (lf 62128917192721)) (node (lf 136356019486902) (lf 738665111048454152) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14429642899) (lf 1080980466318344203) (lf 8781559997477323096102) (lf 14429642899)) (node (lf 103916399583387) (lf 1080963973644025910) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1130525562327777302) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 6272559594774731063308) (lf 3195163) (lf 3195163))) (node (node (lf 8338730055520019054755) (lf 16643981323) (lf 8191246182614638837816) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 13422608456) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967029966) (lf 1130525563669954602) (lf 14967029966) (lf 14967029966)) (node (lf 3375437) (lf 7453160227091591118868) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 117653515763723) (lf 999881586957221910) (lf 1089541)) (node (lf 103915460010125) (lf 8412670155297269645356) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058123378647646346) (lf 128649974825056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317913600174) (lf 6789032397843495747592) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 647199) (lf 102263910301754) (lf 882795692287361060) (lf 647199)) (node (lf 9002857885867424759956) (lf 12080382004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134467) (lf 1130500272888872972) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 7231889363602151653384) (lf 2007261) (lf 2007261))) (node (node (lf 1777813) (lf 1117010364661170262) (lf 8191183124523274141738) (lf 1777813)) (node (lf 1564735) (lf 8633995063081749282874) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1103473179177041956) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195179) (lf 6051225687487578062860) (lf 3195179) (lf 3195179))) (node (node (lf 1026919682161262724) (lf 12214255644) (lf 7969885260326791331908) (lf 1026919682161262724)) (node (lf 47833655337027) (lf 9150611993433217990732) (lf 47833655337027) (lf 47833655337027)) (node (lf 1053967672365564066) (lf 1130525564072607792) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3359063) (lf 6789194534027151147028) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 94567328907308) (lf 8191147086930162090010) (lf 11074117765)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 15704342630) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 666607517010395144) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 1026930675532202056) (lf 7453277330577507614758) (lf 1812111379)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 1130496974890811412) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7453313342881852227592) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 128652189450336) (lf 7453313364872084783152) (lf 85232590957989897410068490)) (node (lf 1548473) (lf 1053944574500454458) (lf 1548473) (lf 1548473)) (node (lf 122610379350227) (lf 1103500666968145956) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522869) (lf 6494001588452941152268) (lf 3522869) (lf 3522869))) (node (node (lf 3288653833) (lf 14362001436) (lf 3288653833) (lf 3288653833)) (node (lf 963883583378350214) (lf 1026937269984690260) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16712081637) (lf 1130511271360757822) (lf 16712081637) (lf 16712081637)) (node (lf 3342687) (lf 972858889278717972) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899086345) (lf 963869282075574283) (lf 6789149506826970382372) (lf 4899086345)) (node (lf 7583703057) (lf 9150404814656219037748) (lf 7583703057) (lf 7583703057)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 8781325793804024987656) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645083369476) (lf 1080976068271767563) (lf 8191210143922015158310) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 7896161326730020814902) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881991) (lf 1130494776001740822) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 891787498379329544) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 1106022) (lf 7231979461982978293816) (lf 4228112407)) (node (lf 15235375299) (lf 8634031099575349706824) (lf 15235375299) (lf 15235375299)) (node (lf 14832853197) (lf 1130514568285077542) (lf 14832853197) (lf 14832853197)) (node (lf 3195205) (lf 792710505600253964) (lf 3195205) (lf 3195205))) (node (node (lf 90068884532267570048622602) (lf 16643981340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502125765) (lf 8634058128869695373398) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411962059) (lf 1130525565414785092) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506539) (lf 7231871356900223533078) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 8191102048734865047574) (lf 286725)) (node (lf 129204227498147) (lf 7896017206044386557996) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490512009) (lf 1080981565830070358) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234498218) (lf 134703462613062) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 106507) (lf 1116991672695062580) (lf 747687703466000420) (lf 106507)) (node (lf 131953275027628) (lf 7822320306140008218676) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040714443) (lf 1130500272620437512) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 7453178234893030866952) (lf 2007221) (lf 2007221))) (node (node (lf 14295408773) (lf 963886877550231636) (lf 7969876236634862157862) (lf 14295408773)) (node (lf 16711622839) (lf 116560447045686) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 1130504671606538262) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195157) (lf 7969903241739952013320) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 1117021358502264843) (lf 8191210153817619808312) (lf 2885984291)) (node (lf 55531042054213) (lf 8634040106774604464200) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690001951) (lf 1130525563401519142) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 7453313345080875483148) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138823) (lf 109960223064075) (lf 7305766419586253045782) (lf 1138823)) (node (lf 1351104630041640972) (lf 9150422824656682041388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509478091) (lf 9150612001129799385178) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897103) (lf 138004682096720) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000834017446539126980612) (lf 1053942377691824182) (lf 8191147092427720228900) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1103512759717183496) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 6789149491433807593480) (lf 16712130777) (lf 16712130777))) (node (node (lf 10134659209) (lf 14227767307) (lf 8781623047872106397734) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 125356540198966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769431) (lf 1130496975293464602) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 7305577262904345001996) (lf 3440925) (lf 3440925))) (node (node (lf 55528894341157) (lf 1116987273641295900) (lf 972878680488017976) (lf 55528894341157)) (node (lf 125908377247941) (lf 7896161338824648720460) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288977) (lf 1130507971886301232) (lf 6510288977) (lf 6510288977)) (node (lf 3539277) (lf 6789140490831622602772) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 1105948) (lf 8191093043734633545754) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 9150548925446248644652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1117021358502264928) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 7969624018563054534664) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695879) (lf 12483387450) (lf 972867685371740196) (lf 1695879)) (node (lf 34638441930791) (lf 128654940913716) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1130514566540247052) (lf 1744981) (lf 1744981)) (node (lf 1126034063100707004) (lf 6789194527430081380360) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1777801) (lf 1080983764853276683) (lf 882798990822244394) (lf 1777801)) (node (lf 12819325111) (lf 8043744288718243676218) (lf 12819325111) (lf 12819325111)) (node (lf 136903762026697) (lf 1130500274499485732) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391789) (lf 6125057699778824273932) (lf 3391789) (lf 3391789))) (node (node (lf 56628540137507) (lf 13422362652) (lf 999907975236288582) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 9150666036628746534988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603336999258325028) (lf 1103490772705525816) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277145) (lf 7305739396888977145876) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7231862348606289805445) (lf 1080958476085461003) (lf 828746999200677914) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 128654404042796) (lf 12819243183) (lf 12819243183)) (node (lf 1062970472097464460) (lf 136355548954736) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007251) (lf 6124994647185017716744) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 1080973869248479243) (lf 7010591501604692099110) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8043681236124437119030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 1130507970007253012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 7231979435594699227144) (lf 3227913) (lf 3227913))) (node (node (lf 981886983751221386) (lf 136348770959456) (lf 7453340386469849055280) (lf 981886983751221386)) (node (lf 4765294659) (lf 128655343566906) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 1103478676869480486) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309881) (lf 747674509326467084) (lf 3309881) (lf 3309881))) (node (node (lf 3825606665) (lf 136347495694364) (lf 3825606665) (lf 3825606665)) (node (lf 40136939708425) (lf 14227865684) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964580) (lf 134702925742142) (lf 16644964580) (lf 16644964580)) (node (lf 3457381) (lf 7010456384819777716246) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 6789194535126662774806) (lf 155659)) (node (lf 6862972516324592599178) (lf 98967589650476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972888033719779464) (lf 9150611998930776129622) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177963) (lf 1130525565549002822) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155211) (lf 12080734260) (lf 6789167521225479897124) (lf 1155211)) (node (lf 3557187619) (lf 9150485879449511854132) (lf 3557187619) (lf 3557187619)) (node (lf 1071978770998051014) (lf 1130507969201946632) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 6125057697579801018376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 116557293027412) (lf 891803991053746214) (lf 1237015)) (node (lf 2039993) (lf 8855401025763917086774) (lf 2039993) (lf 2039993)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 8191327221019652587528) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 1117024658043895920) (lf 882806687403638840) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 119860189937736) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12913153249393756454942) (lf 1130504672948715562) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424585) (lf 8781478918390379118604) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1204363) (lf 94567328481308) (lf 8781505945485701529622) (lf 1204363)) (node (lf 95119232770189) (lf 900814489917128748) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 8855491117547673960538) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143398363182) (lf 1130534363252768862) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112159649513604) (lf 12214919222) (lf 7453313358275015016484) (lf 112159649513604)) (node (lf 11363446580124630417428) (lf 8855401024664405458996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107586627) (lf 1103464381473275916) (lf 6107586627) (lf 6107586627)) (node (lf 2056427) (lf 7453232278088559411208) (lf 2056427) (lf 2056427))) (node (node (lf 1515671) (lf 117654187327499) (lf 7969786166841337839658) (lf 1515671)) (node (lf 9224227823600260169882) (lf 128655075131446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426865737) (lf 1130511268944838682) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499013) (lf 12080021532) (lf 8781623057767711047736) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 8855401037858544992332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 1130512369932877872) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 7305658332095684329492) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 900814492802809900) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 3288719403) (lf 1026915279752134700) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 1080989262411513956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194289) (lf 6124985639985762959368) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473613) (lf 954873081494143048) (lf 7010528451209908797478) (lf 3288473613)) (node (lf 34638307581975) (lf 7527109351664846848054) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 1130525561656688652) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 792708306576998408) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 14630469643) (lf 7969903260431649685546) (lf 1269787)) (node (lf 105015844192430) (lf 8634058113476532584506) (lf 105015844192430) (lf 105015844192430)) (node (lf 1117012018962530504) (lf 1130507971080994852) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522861) (lf 7231862344203410636812) (lf 3522861) (lf 3522861))) (node (node (lf 100066766635142) (lf 116554675683356) (lf 100066766635142) (lf 100066766635142)) (node (lf 113812943986883) (lf 8412679184486756958292) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906676933) (lf 134702523088952) (lf 15906676933) (lf 15906676933)) (node (lf 3440987) (lf 8191183112428646236180) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 11543863340) (lf 7453340374375221149722) (lf 319495)) (node (lf 16040452267) (lf 7379517383576880857140) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1130484879457419272) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 7010438362724686807048) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 954875280517398604) (lf 828753596270444582) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150485880549023481910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 137998642053140) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 8781505937789120135176) (lf 3195149) (lf 3195149))) (node (node (lf 156132597514260) (lf 1053967664244621323) (lf 7969876242132420296752) (lf 156132597514260)) (node (lf 13624713411) (lf 7896125307828606435400) (lf 13624713411) (lf 13624713411)) (node (lf 120410684874907) (lf 1103486373450989606) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506491) (lf 6789167508031340363788) (lf 3506491) (lf 3506491))) (node (node (lf 1400875) (lf 15301640220) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 1080980466318491732) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355549839560) (lf 1130525565012131902) (lf 136355549839560) (lf 136355549839560)) (node (lf 3408231) (lf 6789140491931134230550) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 8781442895090918227990) (lf 548883)) (node (lf 8633913991695749628042) (lf 819749697026965548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 9150639020528540401750) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 138002265931850) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 918834388870463542) (lf 7969759141945038684196) (lf 1155085)) (node (lf 12148170915) (lf 918833286875807796) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1130512367248523272) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 7231862342004387381256) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044239291965446) (lf 116557293076564) (lf 909818389563260966) (lf 10256777044239291965446)) (node (lf 1414164371814629402) (lf 8634058111277509328950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076770979996205891734) (lf 137998776270870) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 5682263784414951669772) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 16107044875) (lf 7453376419664914595896) (lf 15235080355)) (node (lf 117111747289283) (lf 1117002666804510792) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610177982670) (lf 1130514568553513002) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195211) (lf 8191264172823892541452) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 116557292929052) (lf 7969876227838769135638) (lf 1597587)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 125351171489888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957436268750) (lf 6124949611188743929864) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 139271) (lf 963872583899070522) (lf 8781478931584518651940) (lf 139271)) (node (lf 101716973740197) (lf 119858847760436) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916739) (lf 1103473177566429196) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 8781397851398063046664) (lf 2056413) (lf 2056413))) (node (node (lf 14564139159) (lf 1053959969877868630) (lf 7453313361573549899818) (lf 14564139159)) (node (lf 1548469) (lf 900822186498523194) (lf 1548469) (lf 1548469)) (node (lf 12691900407449987498056) (lf 137999044706330) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3457321) (lf 7231799293808627335180) (lf 3457321) (lf 3457321))) (node (node (lf 810742502000967812) (lf 100062403674140) (lf 8781560010671462629438) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 1117004865827766348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 138000521101360) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 6789167512429386874900) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 981879282806915079) (lf 7453250302382673575962) (lf 11074084997)) (node (lf 3154468903) (lf 11543511084) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 131956697071716) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7231790284410349322248) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 109957605818379) (lf 6789194543922755797030) (lf 5436219409)) (node (lf 105015777091735) (lf 837769593094619190) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237829) (lf 1103472078591655956) (lf 121510599237829) (lf 121510599237829)) (node (lf 3252619) (lf 7010591485112017682440) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 9060532320) (lf 7010591507102250238000) (lf 50031738740763)) (node (lf 1564857) (lf 12483035194) (lf 1564857) (lf 1564857)) (node (lf 1558297154224275482) (lf 1130514568150859812) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 7969732107153134878732) (lf 3424565) (lf 3424565))) (node (node (lf 3825524773) (lf 1026938369496236060) (lf 3825524773) (lf 3825524773)) (node (lf 7896134315035445444742) (lf 117661971955796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808136231) (lf 1130525564609478712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244383) (lf 891794095449096212) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 909811792493494298) (lf 1368199)) (node (lf 1450033) (lf 819754094670823476) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 675614716265152520) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 112159514951756) (lf 7305766428382346068006) (lf 46732801187861)) (node (lf 8120639543) (lf 918834386387435574) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 1103472078725873686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 7969876220142187741192) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 131950455947366) (lf 8191246178216592326704) (lf 2080595991)) (node (lf 14161600707) (lf 7896161336625625464904) (lf 14161600707) (lf 14161600707)) (node (lf 9224362949183415074970) (lf 1103490771497566246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 6789194529629104635916) (lf 3350935) (lf 3350935))) (node (node (lf 58827831894059) (lf 15704342556) (lf 58827831894059) (lf 58827831894059)) (node (lf 12101460473106039095364) (lf 9150666041026793046100) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630363545429098538) (lf 1103492972534120516) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 6494001593950499291158) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 828744800177422358) (lf 1138821)) (node (lf 24741897609229) (lf 7896044227642150830124) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385855918090) (lf 136353804124246) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217674757) (lf 981884783653765174) (lf 7305703376888051138596) (lf 42334217674757)) (node (lf 12282388627) (lf 7896161325630509187124) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 137997836746760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 7969732104954111623176) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1080980468130512980) (lf 972868784883367974) (lf 14429905047)) (node (lf 105015911276715) (lf 1116992771199860790) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 1130534358420930582) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 6493920523659648335884) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 16644137080) (lf 8781541992974418231352) (lf 1351717)) (node (lf 112713432342661) (lf 9150639012831959007304) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610177982670) (lf 1130534359763107882) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391821) (lf 6789095454835348815892) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 6442680331) (lf 6272631660065350516762) (lf 872488965)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058124478159274122) (lf 131948912361568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436039342) (lf 7231754255613330292744) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81605370723245044590002182) (lf 1053944576715079738) (lf 8191237164420267802660) (lf 81605370723245044590002182)) (node (lf 9002857884217955877012) (lf 9150611980239078457396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1103486371706159116) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 7453250292487068925960) (lf 2007229) (lf 2007229))) (node (node (lf 12416360585) (lf 14362402902) (lf 7453340383171314171946) (lf 12416360585)) (node (lf 11732412989545260630046) (lf 9150503897146556252218) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14564384981) (lf 1130494776941264932) (lf 14564384981) (lf 14564384981)) (node (lf 3244331) (lf 6272586616372495335436) (lf 3244331) (lf 3244331))) (node (node (lf 8412526040113556504708) (lf 1116994970222805020) (lf 8191246189211708604484) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 125358016593996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1103512762401538096) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 7453277320681902964756) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 7010591495007622332442) (lf 13221601413)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 16107044966) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 7969660047360073564168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 109960223309896) (lf 792724799251415078) (lf 1812127763)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1103478675661520916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 828737103596027912) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 131950455947360) (lf 828759093828583472) (lf 120409073868947)) (node (lf 1548465) (lf 1080966172667330618) (lf 1548465) (lf 1548465)) (node (lf 122610379350219) (lf 1103503965503078436) (lf 122610379350219) (lf 122610379350219)) (node (lf 3359031) (lf 6789149493632830849036) (lf 3359031) (lf 3359031))) (node (node (lf 3825524745) (lf 1053962166686400540) (lf 3825524745) (lf 3825524745)) (node (lf 963883583311200390) (lf 116555078434900) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175112393) (lf 1103490773108179006) (lf 16175112393) (lf 16175112393)) (node (lf 3514795) (lf 8191327227616722354196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 1026919680147488820) (lf 7010510435711887654948) (lf 9740205138888510980100)) (node (lf 11216124826914795126800) (lf 100067638165556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 1130494775062216712) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 6125012661583527231496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 1117004866834595916) (lf 8781505954281794551846) (lf 12147925139)) (node (lf 12416639157) (lf 954863183003811894) (lf 12416639157) (lf 12416639157)) (node (lf 135804653084887) (lf 1130496975025029142) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260687) (lf 7969885227341442498568) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 835595) (lf 7305766438277950718008) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 9150539933640156676168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 134701315129382) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 7969786150348663422988) (lf 3227973) (lf 3227973))) (node (node (lf 90068884532267569981440010) (lf 6715425585324827770924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512069) (lf 9150566962934502342742) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 1103512763743715396) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539307) (lf 7305658333195195957270) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p37740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207437652d380be02c2968c08f00a602b2967c6b316c14b3623d847f1c094b2e3c586df817e1b7c38146d78dae4b2637e80bea58f02fc1e486fd257720443c352a780de01c46bc43cd86d613d41e652038d62480a952c035042d49f66d992071b5d49b6048927c90b3481c70746dda5764a5c94082711bb21acc36e8d8d1976095404380cf069e0b0c16f8cff105e216465e927f254d32f603686da90b311d46cc482f81b2037c92e8d268dbb32f46ec92bb06ae4a5c13880770d660d3c16182df105e32c436e821b24da32d236ec06d04b6022c42c8ccb01ae11d436e427f84fe02fa42cc17724fe32ca417c82f109b341c03b81e124da33e2417c077105e4a923a8c75108ea327a417c0cf043a096c04586b30d624b1c0658859109a055441752c781be05dc036846d0db54a9603b927f254a49b46914cbd9bb24aec13886b3197a0d3c16182df1a0601b412d808b1b6e034423a927f1a524aa4962c0df0db54b0e0368110a5834af405f46db8db602fa95fc8110e254af638988110df91b6e36d86fea57709c491e92b983164ade03b81cca56b03546db475184aa4aac64f86dd817e192413fc70104fe1b743a852b39a56079c63b52b1a55e34e40bf8cf4a55f05dc0bd8d1ca55b02240458d26a557035c0698c9ea55334a40bb8d02a54f349c0bb8cfea4f3023c93c529b903a1c3a91ec2710d660d3c16a923d00a64a6a952cd2b03c234a293dd27b0dc54a8e27a8118a54309c403b82d503954a7e4008720a5374a6c6a38d4b03ce31ea94dd29b190e07946d1529b83c60784645523d8d721ad4138808f247a4a2612180aca47b1acc35792889bb31ae435a86b30d5e48f494d808f1bb249bc138835904864a260c98216a4df37646b18d8b03aa4a2236dc6db0e2a04426ecd29b247a08dc6e0926f1b1607740ed8ca9028a3762937d29b247a08dc6e0807704e2062c0e582d51bb2079c9378ca8a53b05dc088526f80e649ba94dd23d06b24a5a94cc81f0e394a5e35c86b50d661abc123824b012609b4949529584964a4e0c68216a47b48f49408d9f06b2370410e8cd1011e086c6b1929180ba02b2947c4410d621abc90384571c263804713836707c61b44717928d890a166a3c1c81d0f051b46238807102f602fc37c86fd0da21b5c3d48787093e16141e3528b903e1bea92fc6770cd601d403b82eb24bd4a1e38a88010e614a1640f8706a47b1acc943923d05fa4a141a7523da50e0d546e0923d0d6606e46b181d51b164a1416a834ea50f48f46ec92870372358c0f0928986b23702943cdd9247a1ae435986770cd6198c15d82bd00c206ec0c592851b160d3c17581df024e32a2942d23d04e2099c6c58dc103b607546ec8d63061206e2941c823100d4a0635986af0383024c0e051f3812a47ca399c6dd0e651fde41087f6a4fb1acc358927c838309b410941b98372008c0e0527f8d661ac4928c09102c948f691e925f24a149f60748168a4f7207437c527980b602b293bc6b10d5e11f423c92679c26481c70f525f8d6603141a75251a4ee09c41338d8b1b8207740ed8ca91bb2499c041814b24a2497a93bd23d0d660d3a93ac07704e249ce0c581caa47b48f49398ca900e6499c2068082a4e749ac91e86ab1bb2077c0f28d8b1ac649c603b926f84e249b60c581cca4d729ac934c6cb14ad499e35a86730cc6015c02c85d4a4c30fac713523da4c219ac331923ca4cb0094931c039036d49869288a6aa4bf1784535525d8d661ac492dc09102d1496628a851724af12242cd52558912167a928d251146a177c929c6c914d149463588a4d0d6628a44378e2d0d6e19d4331852f1482138408081671352055469d524f8d0a0e742bf84dea46b48d43b4524d832a065c33f524b823e0baa924c15502dd491e409875590421d52921c6872485491634883c109ed490e14982bca48303242ce523f8d321a0491ec3050d5948ee8fc803aa47301740dd475f90461d7a91bc681052a0c3415e523590461d4a919c685052a042415e523189561332405c80b0cbd1f2e39387b5902e1ed2392c7cb10461c92370c6e10f961552917c061037548b63e887df0edd48ae3d8922990461f2a913c155063148963d887bd90461ef2911c6b306520cac1508210a4431c9c3abc8170ead487e14180ca8c9b1934363521d84da083a90dc26b042148662bf861d074e1182258c4ab09620e2c00d877b103a1b3a90bc6130afa10b423052158a42484e25484caa423008401b83b0a41f063c0c69204a41b0ca4902920b812606341368210a413142c28380f28a330dd428c5207812a120c1ba843e865b1acc19a832ca40b1acc19652038a16165a3b8c81d0ee1480619c86c680030024002800108e20fa427983c702261e248ffc8010e2947f61998295057547ee06180c7007547e60c781910cfd47de03c848307ad47d604a86af194a47ce242843ea3e309a48f7c48d019547b633686790a2947ae01b837106e6043415c867e8fab20743ea51e98d5e1acc5b351e780e6020a8f2c07323c7102c04151e181fe06a401d51df84d218fa28cc095090610da289c5190cde144a8eecc9b0aa632928edc1b5035a00ea8ecc193041d1f8e41087e2a3af03c40b14be3a3ae2f8c2918c06a3af149c2968bd2a3ab12dc25c803aa3a7064c13581d2a3a316142568554a39f149424983c107ed) (ReplayFast.packedGroup 6 0x9e01380890d621abc9ba8095090e10ec21f844106ca4f0412682751bd21b449c753c18d5e4dd404a86b1277f121c21f802d01954ea610d884ca6eb009c2a98de506b20d5c6d981e71b99009e2a986b10d5e1acc18993a90056009c01680c5018e085c9ba53bd85be361c0ef8dd6a7770d646de53b98d5e1acc1898d9d012649cc13793b7842e361c0c681d91ac14ed604a848701954ece24393b180ea032a9d7c6b31bca09d416b834f1b9a0b7c0ef8d7ca75709d406553a98aa61abc359831327524e34049927304de085c0c693ab275b1acc04986af04de085c01c86b1090e10fa9d5d39f1af94ea618993a38aa61ac435793a7012a121c21d843f08820d949d193a5019609bc6cc53a78d5e1acc6cb809324e609bc9d053a581121b4606a83eb0da14e8e12680caa743085c6be818d273f07646ab539d89d2044a9cdd3291b314e669af8de4a72f002403f47038e0602fa9cac31326e31abc3599370a72734742a98d12a723204436a538ba69e4e2a933c6b10d5e499a9c7c6b10d5e37846f792070aa637929c6d2f50aa636729c5cd9104b637c22c9c6b10d662d4c1898cff1b3a13d42c95389888210ea9c3c441093d4e160e882c3067d4e0e01181cca70319d42c1866b0776146c35886b316a62d342a9937f89ea344a9bed27b14d234ea9bdc5f308414d3e12c934ea6f334bc02283e700fd4dde27480df02254dd621f8d96a6e71b9c3d653718be62d9a9b7c6af0c814db612c8313002e00640ae841903fd4dae27a92e8a59b4b3470984771c3d4da637c80bea6cf4d441298d90a6cb4d9412f82611ae14d966c5825d1be1216642c8e1aa697175c9a553638bae36029b0c31306814d7e2f98c30a6bb363c9938d4a90132084404865ea6b70624189821903f14d66408871326414d5e189833ea6ab13a42cc53539b3e4c9c6b1535184b2093c6d3534f84c2367a9a6cd910592363a9a5c3e7079149de2409276a69320043ba53479b4e0b3c681534584ce0d3a9a1c0df02ee022c18982cf02b24c849a0d2bf0e3d4cfe1b384712517006c05f928b0da54cf63ed8742a677193c31c4d478d5e1acc6a38d8d2527024c9495339a67234ea993c18d264d4ce61898d9e8eff20443bf5337831a091a3c5c7770f154cd604786af0d6608b41095333a48e4c1a998d2d5017d4cbe0c681b6a65b1bec05f532b9b1a0c4c6d35329812649ca993c6af0d66024c1158214a543062c950532580d60334051807f26471b9c378532181be044298fc31303f14c763658b98a63712b42c28556a63301dc3b552b3811607e293dd27f02c949ce35786b324e53356400874082cb0594694927b19aa04ec09c92b282cb0d640b286770cd64c6418182e8a63349ec0928cd4a62b1ebc3bb86f6a6271d0c3ed86f4a4f7059418181651a5649ec17c931526254c5e047823725214c5669586770cd6051c0988c7705d2079c1ac8d28a62703d435b86630cd61abc33a84e10d5a2fcc07b89f4a4f703d433b86b90cc60af43578ac68dbf1b7c3d75273832609ac10b41cb84ca072a3b4d2bf02251cde3ac8167900a1cda0b2c76902ce059493f8cd482cb1abc4c686b10d6605940b3927b24e54bfe9818c64a4f71adc33186af0cea27dc1848149158e138407b8bf4a4e71ae433186770d5e0af469582f3158d497e33586751317146c09885108f9b02fc93d807e82cf1ac435981670122497a0b3c167067a1ae43e6813b06c51f3609c8c77131649cc0ef81e50f9949ce09d8d2a93171abc4c547cd9a4634943b5c26524e5059e8f481670ed31abc5974763a4fe34b218bc8210f99059e14886af02ce319434782f7062e1dac40b876305a2071462e41678d5e26343588c3105221ae433186770cd61acc3b482f105e61ab45638545057a30642cc8c4901fe16140b38d388ed31abc35c86630cee1acc18b876910461d4c1878dc31a564bfc1a782bd04e2099c5638d6d1b4607541555311a57e1cfa40ac81710294c3e38080bea61b34b49368d089a0f341c9368d2a8f6720843d9530b851a0ab2984c28d062d2d8e3248b62a60f0a3415553059bca11ec6f853038d963122673c0910d621acc0208ce724bf038c0b347078e0e207c3724a699a4e17cc699484d84ee213436e8dd90d6a497c0ed865314d2360292fc84d1bb20d5c13b86b50ca63744534c64914d121361ab86770cd61acc13a834f109a0bac92f8d6d03ba04b4645525f83b6079c0968c7ea3bb477463b523d9bae076c6c3484d8d6609d41a7835724be4a0435782df0c7219040e6864308da123401a818b24ba4ab495886b3069e0b7c13b884d247a01b498181e11b1e374412780d704fd4c0e6a18cb51ab6093c068827ea603093c1288d64a54712342cd482f80da36746ca882f02fe4a8a16bc6b305ae0d3a97fc0e324b94bee35992faa5fb1abc31c86410c8611b413f52fb86060d3a97cc309036d4bde05f928b0e791cee40e873aa5eb1ac43578d97240e3652979c1890bae0722978c8110e5d4bbe0888cfea5db07540ee8c7a8dcf204437352eb8d621abc64d9207192d4ba603680bf257a0462973c0d7017d4b964118768a5c71ac435792e1a40e382296fc14519054b766be85d71c091bbe40f86eea5b71ac43578d251a66175c9038d30a5b3170c941c65f25061f8296bc81f0e79480e244920296bf055c5af52d58df2)) (q (ReplayFast.packedGroup 6 0x34c06a8de904ce36da36bc0271bae02a45a683451be2025435886af019210fc1b78365049a481c93b817b011201ac05f86fd10221e1c36b8267275e4ed42eb928fa79635a236bc0271be201ac9c78d71269637721a2c0950d621abc064843f06de0d9421d8441049a481c93b817b011201ac3598313068a02fc06a92e31c4e4d8c5b04345849a05ec35786b30dfe20043ba86d7068a2d845b38625278a07146c046d78dfe20043ba86d71b152d365a6928f274b034c06a8de906b236da947c0a9004e2d346f8825b0d5e1ac46eb920724ee05ec044806b017e1bf4408872f251e4ebc9d29277011205ec6f8825b00d602fc37e88110f0e1be440e87a927a2175c32293c6a7a335a46b893cb86ae079c6b6528f804e49dc044817b01522d346f8825b00d602fc37e88110e5e1abc3588dd7240e4f44044817b04b601ac05f928f27954f469d28e08a51f4a3c92f53cb86b235c2947c7010fb6200c12d85d7251d4e9612d806b0d6636046f481890bae0d3c16181c8a4bf0d646f04b4d804e1abc3588dd7240e02a40bd80890d660c4c12c93cb16c22d3406a93a4969b49dc03580bf0df21bfc40e88010f521dd41a286b30d5e1ac49038b6124ee497c2eb8b4d1b01497e0e28d78969b1abc3598b670c4a0fac252858524be2d329e5d3cb01aa389a9e5cd8b04b249dc03580bf0dfe20043ba86d78d662d840e283448153009c05486d7265236446b1c3590db91b5e05486d71ac609b413193759ae207746d34d638dae009c0548df11bae358c9ba936504aa097c1ac8d68a6eb1ac435780950d66085c01c843d08820634109821924ee05ec044806b017e1be440e86ed279e4dd499a93caa74b36042eb8e089be337646f846d781521abc3588dd7240e009c93b817b011201ac6cf8d651b22097c9d28d630dae4f429d2c0271b3e359412f938d1bae025435886af019210ec21f844106ca4e929e8c7130d660d3c161882f03be33fc16b8d8e8153375c04a86b10d5e02a4064824d087610fc220836527a64ca49e853d381524f4c13193d8a56b034c95a53d9804e4f5c9e5c6b50d5e1acc32993cb02aa2d9c5b0862516d14f2e35793caa7af362c9eac1dd1b814f4e6eb80950d621abc05480c9087e0d9421d8441049a4f469c693a5a74a3662054c0271ac602a41a1d32924ee02240bd806b269e02fc37f88010eea01dc0e882c306854a3e322862e9ac7034c06680d51b3236dc99a8cca8153009c19e93650d5e1ac46eb809524ee05ec044806b0d6a1acc05f86f9103a1bb46b1928f0426085c10c8039031a10f422080a902aa2d9c5b0862516d2194c99a9375279f00fc05340a98882086403580bf0df2207437686b50d5e02a49ba93350ca64f2e4fd89f7270318944f953759972076465a528f804e49dc044817b067a4d9403580bf0e021f6c401938d1aca175c31786451b31358e04a80890d621abc3598d9f0426085c10c8039031a10f46b18441251e010c0538cd0a6c304bc1734dd7804e154c93b817b011201ac70b80d51bae093405f86ff10021dd49b08d9727023794138826727414d86060927304c64e826ebc5531c2e03540138e1f24ee05ec044806b0d66375c9ba8d9704b602fc37e86ff10222004389877526c201dc9e78de5069e0b0c9e553cf8d660c4c46380caa6c335f49b093cd1bc94dd635786b326e9375e2a98e1701aa009c70f927702f6022403586b3091e0eec6eb8d9704b602fc37e86ff10222004389877527024e3c1a782c3279a4f2c6be53cd83be07746e683551b654e062a98e1f26c305ec12d93609baf030c2a986af0d66375a013d381004e121c9e6936e804f4e0401393cd84d209cc9de4027804e4dba9decdbd03ba361a969c46f00d60dac96953bb80d64b4e1f583c89bfb085c01580ca804f4e0470d8e250d66030c2458e0f25a637bc1a793c91b3a009c95782d72779009e1f593811c360354013808900d61abc31c86431bfa093c9dd4dfd88de02fc37c86fb103a207c3d4873d1bf94f2e16f932127254b4e9c0848b1c1e0fac061846f01aa009c044806b0d5e05e49e48d9d04b202fc37c86fb103a207c3d4873d0c72190c6fec4a108821054221844503fa37f4667821925a54f2635786b324e64eda9dac06b08fa1b5c035878707920f9c6ba81dd1b554e069c0827304d2093406480c10aa61ac435793a1240e10ec21f844106ca4ed29e2c17b011201ac06a8473274a02fc6fa86f907e220749e0c7a909414ed69da93bf9b024ee60ee8db6a76b4e949d7cd79274707746d753a1a74236ca9c0c6af270219029d0c1dd1af94e0601393a10aa6122c2438e05275e4e029d0c6b10d5e4e8404a93bea7434e8412c93b50aa605ec013808900d61abc9c98e1701be035423980bf0df6207c38e873d02b2190406180c727824ee40fc53a18aa61ac435793a127460254243802d087d4ed603a8027274609649da86af278a19029e3c47301aa01ac1f584a50b0a0f2a9e2c0890aa6385c06a817b00d611cc05f86fb103e1cf438e86f9103a1b8c03a80c3091638141f593c103f24ee40ac93c3800a01fa9e0c183031207346be53b98d6e1ad410c93b9015a02cc02f8460a7731adc35a86b308ce331c0508b40a747154c9d093ad27464bd29d0c6af0d66365c9bac0931baf49cc9d04027804e4ee46f7835906ae36f4368c1e71bad) (q (ReplayFast.packedGroup 6 0x2fc0ab8b66a7971bf4408878724af0fac0359256a6e3355c013848527a24f2c6ab8027091a37c49b880a8a797009c2428d5727964f461ac8de4a79711b40448d57004e12346f880a904b601ac0ab80bf0dfa20443c383eb24af1ac41b592568153009c2468d5701524f2c99486dd1b214f2e013848d0152355c6f8848508da4d2c0a98157259e175c9628d6882a7054c9e3c25504be35a29a5cd8d197707746b240a99aae02a49948cba8153355c013848d1be2121424480a9278e4d2c9e58d5706b233029a5c6b70d6a025c222846726954f1e96e92cea6971acc5a040a99aae009c236808902ae05549e3934b01524f2e2098cbb86b23642054cd57004e12346f8848508da32ec0548cb8a78f355c013848d1be212142368d971afa02a612f80a8a69700fc1b58445014a1bc4408878726954f1616785f315b1355e01386b11aae166a9dfc07704ca032a6abc027090a355a9dccccb08263662946cd9f082633426abcd5701aa0334069802726aa385c6db8ccb08264e546cc4d57804e1ac49468d56a76b0fc424f536384e64dba6abc0271aae4986358846d0b3518f6357863c9aaf355c12c8179004e022403586b1017e1bf4408871324c24ed49ca8e05240612249b18d12a76b49849da53b78d62166a9dac6b1004e4e8c2cd407b82f2022403d53a3891212347095261804e1ac42cd8d5704b2498418980c900ee02240bc806b017e1bfc400877527094e1e0359396a4c349846ab93951afa07740ef8db306c23732930c0270d5e4e8c9308e1f091a09cc32052619aae0964044817900d602fc37e88110f0e1bec40f873d0e3a009c358936d270e0324139859f09d249841e353a3a7464e846ab8259011205e403580bf0dfa20443c386fb103e1cf438e802726da4d2c9df53879aae0964044817900d602fc37e88110f0e1bec40f873d0e3a009c9b6934b270d4e8e01386af2746387c246863d84d2193c31e53a39aae0964044817900d602fc37e88110f0e1bec40f873d0e3a009c9b6934b270e09a471353878d5e4d543208e26a6ab1234713534b80d61ac49aa4d57804e355c358928c9aaf4d2c6ab847508f6385a6abd34b04c205e4013808900d61ac405f86fd10221e1c3898d572652365c9bb8d95240612249b18cfea6ef0dac994806b0d6236649aac3eb24af4d541e34d57a69609840bc8027266a02a46ab802702f20984044806b017e1bf4408871324ae01ac3588d792406122467e9363a6ee167a9a3c06b268e045c68152578d62495c9d14d5784c205e40a9d3a1011201ac05f86fd10221e1c358836b02a635a46ab80c90b3e13a41e383eb1b01355e04986af0d66085c0c68d3f83c634fa0a9c06b017e1bf440887870bae4b4c9dc40a98126022403580bf004e1abc3598263264e104c10982170432060c0548cb502a6381265ac6b124ad054e37d881f0da61be440e86ed011201ac6aa8cc50086054a054c08900d602fc37d881f0da61be440e86ed196a010c0ec8d7d19720dac0544cb58df6207c36986f9103a1bb4044806b1aae32d41b5803f015302a4051533584c202240bc806b017e1bf440887870d62365c6b293631b2a480c244933519fd4d8e2eb92d31b314d2e01383411b3e024c9398d8b25c64f5299ac59f01be0b3c27492e8a5c7367c04992731b1607649a952b5a56a38142378e08a56b11dc2388e16a563094c12e8d68a47b1abc1a2c26f0c810d0635892a280f7037c16792e8804f009c03d8341068a4ac46f7835906ae36f436e923ca5634ac40448179062638bc95a8dbd1c4a4b1635a86b30c92194c5b452b58d5e1ac490392b51c5e383c23f825b00d602fc37c881d0dc61bf44088787258a01dc37f88010eea09949c252c59c5e383c23f806b1b0e175c9cb83c8868b01ec1a08d9d012a49cc6c392c506894ad635786b1240e4ad470752c5812a098c9e452b587d638921a0c07b06824ac606a8e249baf361c71786af0d66383c6b1c5d716b9104e13193348683009c03d8e2f1c3611ec044814f00d61acc1a08def0826367412d8d631b0e09c41a782c305be4ac496293929ac701ec1ac834488271abc359809324e609b49db4341804e01ec717834126524e546ce4341804e01ec717847b011205e40358261017e1bec40f873d1b0e0d046ce85f3062606240ff434180f6361c0138e2f08f602240bc806b04c202fc1a0834583ba36f21a0c0930df6207c36986f9103a1bb403d808900d61abc3598263266a084c10b8ccf0432060c01f8153a79e028c20980a982a6006a03dc0271bae02a41a2807b068203546b18de8868302a40138dd7068a01ec6f8825b24ee05ec044806b017e1be437e8701103a20443ed87a90f0e200c1a086dd1b4e4e3c6f4862d8c9201f43164341804e49dc0548dd7068a01ec1a08df080fb025403586b10d5e0fac36b862500f91b5e1f5809500d61ac435786d6868302240bd825b06822d361ac8de886831abc358920724be01ac05f86f9103a1ea437e88110f0e025435886af07d6191403ec4a50942161422083c706ca10f203dc17b01120c4c03d8265256a0d0203dc34101aa033404a807719961abc358920700f61acc0e68039031601f421e8d5b1672115c0f2840f0292374236bd3bb07960d942c2938708790d0693b825900d602fc37f88010eea0d021a2c0a91bae009c5a683450dae) (ReplayFast.packedGroup 6 0x37a401386b10d664e941a1939b07950d0e1a183cb04ca01dc01386b112a2032a479c44511e50d0e1ac83429c030dac9bd49df878e005c1b581191a251dd635886b316a50d0e1a1877502f2495c2448de08eeb0d0c1e593291c5a009c35886af0eea36446f08df1240e4e623bac3cb265238b49c5808900d602fc37f88010fb20d0c01386b10d664d849d28d9d091236521a1ce2d07964ca401386b10d5e1acc1a1817924ae36446f884851bca17cc5a7815113bd0d0e1e593291c5a4e2c013808900d602fc1a186fb103e1e5c3ba8def1be212146f2836b1c011dd61e593291c5a4e2c044806b017e1bfc40087750686099403b92e306264e12971d3291b3a121437e88110f0e4ca49bb8d96868738b41e5826500ee009c1a1933525c6370c0e6818b03ca353a9aec0bf0dfa20443c386f9103a1b8c1f5939727754cd62c183bb0d6219ac33a851b1a1213d46004343879609941a152e384ca01dc16c81d0a4c337849d28d94a4af05e40bd8dee9c5b0f2c6fac265267535560138cf38d621acc9d2459388da11c49db8e2c87970d641e58de90796009c35886b31b022d4c1898d99264e07646ad43cb879649842c98d7107961ac42cd80270112122424684851bc237c46f285d706d64b4c7008b358f0a253640f87968b27164c236847108ea11bc31e92668b270f2c35885930b3510ee04a843a8b2705e41e5808900d61224246848526ca02fc37e88110f0e164c6bc92571af9164e044817900d602fc37d881f0f2e1cf437c881d0dda121424480c90186009c35786b30b260fac9d18e0519e6107c20d85f3001235522c9c08902f201ac05f86fb103e1e5c39e871d091a122424280270b2638146798b350835164e044817900d602fc37d881f0e3a1be440e86e3004e4f0c044817900d602fc37e88110f0e4b8c99a85d7264e4b4c9cf43cb804e022403586b10d5e0f2c2c98e2d129a37bc6b88de102f6481c6f2863d26ca37c405f86fb103e1e5c6fa8e009c5b1ac4357847308de21624a6c5930796009c31e9365129a1abc3589207011205e403580bf004e1acc716935d274a1bfc40087d90df6207c3cb8179004e02249b6535d87c201e41b283d89c5b1bec40f871d0df220743718179004e02240358e2d26ba4f0e189935fa78605729aec6af0d62481c03c86ff10021f6437d881f0f2e05e4013808926ba163c5c785a126b64bd46cd841b07fa110c6c9494d8d621acc5a9894d062636549adc2630126032a2c9c3cb004e022403586b10d5e030c064846d0b2637bc6f0817b240e122c6f293651be202fc37c86fb103a207c37687971c0200249ad935f1b214d6e35786b30826084c6608219088a029a700d37b083636442228413198137d635786b1240e379435b86b506ca0da46ee81d91a9e0ffc2e98065262e119c1d9459388da0f2c013808900d61ac435786b302f237d49b280bf0df61bfc40f88010f2e1f642c992071c024d6c9b693a586262d4a9b6c6b70d621ad49ae858f0926106c5da92f50826119a9aece1b1b3a106c2098445199d4d6e1e5806b004e37d4236808902f24d9405f86fb103e1c7437f88010fb24d6c00b815d0626077c0ec836126b94d6e0bc846d26c2361a700c6af0d62481c37f88010fb21bec40f879702f211b40138e2d1c024d6c9b0c5a50b1d4d6e23680c90186009c044935a9c031bec40f879708da030c013808924ce106c2208443088a3804668805f015d4d6e9e48e1b26f63672716c6f9103a1b8c9c34593804e1ac43598d7916a60c4c2c94df582f211b406480c301121abc3598487091638146bc825d017e1be437d881d103e1bb438e873d0f2e33cc20d800926da35566ca84130426331410c80a699e7097406180890882110c2228df5198a104c02f8d9526b602c259ac17901124db42c9cd9503b24c9c6aa43cb804e1ac4679863d07964f6c6b843cb99e618f49b283eb08e2009c044806b0d6219dc33586af02f202fc37e86ff102220043c387d9079613a459a8095087e00b401b80cb04c6164c9b08122966b1bf440887870df6207c3cb83bb08e2009c04493a527762cd496e85d708364dec2228cb99aca104c65c4b3588e2009c9d286fb103e1e5c1f580890d621acc7178e1f25c613b420d83131c5a110c59a84091c014e9635883c518590f2e1dd83c707960d941b593cb25ba387a679c0270d6233cc6b893a527b737c49d3c5d7185933e666084131b2133ce1f58471011201ac0bc93a526ca02fc37c86fd103a20443718787274e33e4092807f001201049dd8cf30bae336a67cc08902f201ac05f86ff10021f6406480c3004e164c9e4932709ea33e40ec8cfca74f1bf440887870df2207437183eb08e202a603580a8a74b032499dc6af2675355e03586fb0dfa207c408871d0f0e0f1c0bc80270112005c1b5815d06264e9a013cd57274a009a9ecc0bf257a044a9eac6af27a709d432040a980fe00241e340278d62009c054859aa7a30b7c1a753cb8d621abc5a6c095087d02a66ab8027091212340548de1169a36bc36e925f83ba35e25a6cd57004e122492f80a99aae009c24680a91bd22d346db86dd26e307746c04b4d9aae2d34054cd57004e12346f884850d6a1abc05493710ca64f2c36e8de51b4e17cc3248c62a797009c24693711aae37c4054825b090a11b4044806b0d5e1acc9d085f32796)))) (q (q (ReplayFast.packedGroup 6 0x1abc3598d310c5e365238ec0270d621abc3598d331b2e18be95281688b2705f40c08d1d24da34e21e5c08d07d601ac35780bf0df218e440e86432781054e035808d25964b4a013c02701a603546db835902a50d0e6b88df10d621abc6f085d71855054e01380d5019a034c6db8de91aaa4ee2013c3cb0686054c013846d1b6e4d8c9b8458f8d621abc42c43cb804e054c35886af1c4e11fc23d82df9c12481c70b40278686163c01382df0dba0f2a16fc0270b1e054c3598275069e164c1278797058602246c082df26c6345c9718e2d01be05dc9b545938b1e054c6cc809324e64dc2013c1530c5e0224035858f0686164c9949367017e1bec40f873d0e3a4e6c6f48153004e022435886b3062622e40ae801501ba07e410c821d043633bc6658d5b00c202b23cbc1dd0b1d18be0bc8de88b27163c0a993708b1f054c1a18db682a7164c0a942d786260b3c56a41f78d621abc93e4153868607dc16b86dd02a60f2e0f381dd06ae35b20a9c153068607dc16b86dd24de4ebc69f86b50ca602240a7806b1ad20f2c05f817b2552480c6de43cb8df6207c3cb83cb1b1a09b46a343cb8d5e1ac49038db3004e02242f9937b083e30bc1b484951b560ffc5c642d786861ad40fb8653004e0b5c65d81f707964ca49c5808900d6009c0a983430d6a194c16b862f02f202fc37d881f0e7a1c740a7858e8c5f1ac43578df11bc236443249207105d163e6cf933916a10f2e16b802703ee0d0c35a865319e50b5e1a186b503ee194c0a98027011201ac35886af1b4e36bc6e08b4702f2481c130809324e636cc05f8d690dfa204438983cb0c5e36f416b858e8c5f1ac42cf850b09d24d1a2c7c179011201ac13080bf0e021f6c40186ff10021f6437d881f0f2e1be440e86e3004e163c3178499092e4e1c20d43cb8686024c9398d6903de03246a342d79862189461941f782a60d0c35981f704ea0d3c16b83cb26c60b5424581e71b910f2e1a182d707964f5216bcdaf09164f520fbc153004e1ac435981f726524d8c245926083ef054c0fb8bfd004e1ac435993a505ad1b4640487ee85af054c0fb82d70797122c92f41f78686009c35886b31b5e122c91e89de82a70d0c01386b10d6a07dc32981530dba49bc65d93a71ad1054e0a986b1079607dc5a993292716009c1a186b50ca62d1c0a983eb011201ac35886af017e1be437d881d103e1ea43cb86d11be236443248e01129212849c48de48da307dc5a993292716022403580bf0df6207c39e871d004e0d0c35a8653168e1b441898b508da31ac43684b53868607dc01386b50ca62d4c679d277197719246794b538d6235a49d38dc083ef054c35793d302a64d8c35881f70797166c92b41f787d60d0c044806b03ee4d4405f86f90df6207440f86e30e3a0f2c5a9831317fb07746b84b53804e0224035935e87970224035834326a202fc37d881f0e3a1be440e86e303de009c995935e83ef07dc0a982d78d5e0d1465d41f78686369c6c6826f06820f2c6de41538686009c35886b50d5e054c99481f70dba194c5a382d702f2495c6f88d91090a1924417cde50be630ba16bc0270686054c99481f70dba1ad43298b472716022403586b1017e1bec40f871d0e7a20bc5a8831305ae37c25a8c02701121ac4359815d16a2005413d81f8968f1ac435989dfa6562d4a417c6b50ca61ac46c686d19b3e0b5e3248c3283ef054c06486b3091a07dc92b93d1255d07de243848d02a64ca406483eb07760d0c013806b0d6219ac35786b30cea0b5c1a782c305aa0b7c28d882f0da2093c6818bfd03ee2d1a368c3eb0686022403580bf0dfa20443c3871313be340c3688da326fd340e6de84f51a0520be1dd8d9d1b2e33fc1b5882f09ea1c643c583c685af121c24681530192031c06183eb0686022403586af1aae4d4405f86f9103a1ea431c93830c861294250844105ae386c22280af199d0b5e1f580270d6216846aa8deb1bca110c16b8ddc9aaf121c246815326520fac1a18027011201ac3588d911b3a36346cb825306d602fc37d8d57103e13b43cb8d9b0836110c6c982d788122e3a0a9c343004e1ac435a86af05ae194c0a9817902f637c467986491ad236f49b785d7090a30ac2f993a099e71ac4619415386860b5c69f80c9011201ac35980bf02a61bf4408872f19e60d3c93782c325e64a3a679c34305ae34fc0a98343004e4c040ee8cf31ae14c066798da69a7f4d949e3926e82a70d0c35780c901861acc16b934b042e00e41dd808900d602fc37c881d0f524db469f848f02a649de0ee8d8a9a7f0fac35886af087a1104250864927ad0b5e1a1848d05ae05ec9de42d7891a0d0c9de83431a7e07bc16b930104ae35a216bcd3f019249dc24383eb0686022403580bf0dfa20443c382d71b464f346be4da3811201ac05f86fb103e1e5c013836b08424bf40fa877485af03240358d691b660dac0ef83c71b4613d416b8d029a7f1acc06480c306860224357934b042e06349ba937704a234fa9bbc0c906864db29bac6af0192030c359934b0426086403592fd26df03249b6cd691a8f07646a35277891a0d0c9de80c906864dd41e5c3eb0686022403586af256202fc37c881d0f5218e432185a509490d0e1e58265068611b42c9936f24ee1ac42cd8e24a66b389c971c48b1c110d0e1ac83429c5b123471243438686) (q (ReplayFast.packedGroup 6 0xbbc21f93b70626163c35886b30c7a18b456a463d8c7a33f416483611ad918f635786b3059e343c68f87d91ac518be9ca8d8a8c5b031c35b86b50d5e1acc56c8415159e119c230805323c5163e01386af0d6631fc63993c5195110fe18987750aa6163c71743cb85ae4df433b866b05be0bbc6c88d6519fe0b3c1e583bb196a1ac49c68b188797365436b8b2c85af19dc33582df05de009c35b86b504d20b5c0b28d2d1a6631dc6928cf51a6e01cc16783cb0916032c047843f168d0f2e6928cf5059e19ac33a807d1a62146c69c84f516250b5e16f83cb05ae01e41dd848b196a09a433b866b05de1adc35886b50196023c233862d1bca4e3c6f488f3198118b635886af0d660c4c44988b9117e22cc9c98415059e35f216bc6770cd60bbc358867500fa146c16b862d1bca35c46f08def1a1213d42a98b09059a0d846e1462d8cea19ac03e851b0d660c4c3ba93930c5a35f47028e1b059e13d4569462d8cea19ac28d86b32726154c6c38e0f059e2b4c27981471c510b5e33b866b05de009c35886b318fe31cc64791dd05ad0f2e13486770cd60bbc01386b70d621ad43578c831b22365c6b28cff00e60b3c1e5848b0196023c453889f087f119c20a8896879733fc358866b0cea01f46ca851b1b3a13d42a98b0885bf0b7c1e5937d025a10fa2c7c5f31bad10fe01386b10d5e1acc63f8c8f193632a418985f3169e47749018d63192d0f2e31e8027079604b463b43cb891a009c21f83cb025a329221fc027025a326a1e5c2df025a154c01386b10d664e9464742df804e04b464141f783ee096412b8d7083ef277c6c841cd9afa0b1c6e6416990021c2a03ec48d0c79009e93f807d02d21acc138834f05aa009c69581cd03ce34a20e6c35900f905a693f862f00fa009c33b866b0d66099c1a7835505d6043c9368d0703be349203ec0270ec601f401381cd0f2e4ca41e5871d05be1abc3589207012a1044013806b0cd61ad435986750c5a499c0fb8d3125ea034c9368169011600dc21f843d08da121422080bf1c12194c2c7851b0df2192465d881d183a1ea42c284a28c5b252493f862c8e031924250462d804e01ac3588d2919ea4ab469d80d308fe02fc37c86fd0e02207440887db0f521e1c401862d27960d941b78d2f07ce0f1c27484f50b3e34e24a4c02700d649b469492ad1a76034c23f80bf0df21bf4380881d10221f6c37187a90f0e200c31693cb06de4de2316c0271a7611fc69480d30d6a121469b86531a7218b465d471d890e4d8a16fc593090a1c720e6c2df0f2e4ca493f81cc905f4e742cf47d996a2347a3e6cdb31b1a17cc6e0479780fa49fc31742dfa4fe0b7a38ec0270d62166c2c942df85be4d8c03e862f804e34a401381dd1a490f2e9a893671b190b7e03e927f004e12342c98949091611b406480c300d634a46998d371a62094c04683cb0882110c2228d2f1966017c058821925f901f6013927b00d61ac435786b3105e01f4696930d1be202440b48ce7006e0b7c045825b0be63794903843f1bc211b424289491bd237bc1f5817f0f990b7e03e862f04c6364203ec82f00fa0b7c994927f039a02549df42df80fa009c35886af0d660b7c38e8095240e10fc698803702d11c7616f882f00fa49fc0138d31039a01e49ad42df80fa1ac42cd882f26ca01f4013806b0d621abc2c982df0822025421f803706ca0dbc92e8d2f1a764b6c1f3847f079225fc3c388110dfa252405f42df85be49fc38e42df905e009c2c9936524fe03541dd92cd004e34ec6928d330bae054a0e6c02726f901f6417802724f61ac4357807d0f2e164c0e69329269e1f6499a8d990be60b7a3ecc0c726521c7493686b10d66030c0b4803501b21e5c23681cb058625247128d171b3213d404592e88e3b009c69b41cd804e01f43cb85930192030c41786b10d5e1acc9b281cd1a6e49b40b4803501b2085c97089490e391e5e06480c3004e49ec35886af0d664d542428d371c2e05a42f98035042e36620e6c66b105e0eec03e80270cea389c69b8d811c4a175c9368d170a3613d460a407d8192031c061882f004e1ac4359807d0f2e164c3ec9329269e073453447d9804e01f43cb8593105e4d943ec47978192030c013927b274632d424287970be638123ecc0d508da0324061806b0d621abc3598a6924da05a401a80d9042e1c74208920725ea35e4687808b059e1b6a38ec46d004e49ec035871d011602fc37e88110e262d4c2f98d7d0fb2344a5a9c06b1a3e1f646c5471d88da0324061806b0e3a359467f808d059e02fc95e92ee94d3035423680c90186009c93d806b0d621abc3598d311a76481c5348d33264e104c109808d1a4632cc10c80bf0086111496a80a680fb20bc93f807c96a317cc67f47d9859e044236bcd9f0bae359203ec0d508da009c93d806b1a76098436b9329255a29a424285931a7202fc37c86fd0dfe207440888010f521e1c3ec807d26c11b5e0138d3b24f61ac469285d716a229a424286d718592d46013932703b2348a36bc0271a7634942eb83bb04c20354236806b0b26123c69c897f017e1be437e881d10221ea43c386d6968f1adc35886b50122023c04a8cb308ce23cc69941cd82d200d40e649df84ba35924a4c02701aa49fc69b48598f061b8a317c0270d621abc3598d2d1b220244317482f84d24cea3cbc0270d62) (ReplayFast.packedGroup 6 0x31cc64582cd18fd18b635886af186247a4357815513ed105e3bb879a88271bb41a0c81d0e35044606d811085bf00dc1db407ba4fe0b7c1a082df00f64ca46fa937c85bf104c03d841705be104c3174417804e1c2c6474413882e18f420944178c5a0c4c31e807b26521bfc03d86f90046105a37fc027190e326c35a8ca90ca61bfa20bd329082e023c35c86b50df2062c94446f984e64ada20bc027190e326c35c86b70d621ad435786b3048e31ac10e8a251442119c20b462d80f64ca4316863d80f61be40bc863d0e16009c64d9395195118f603d9329004e1ae433186b10cee19ac3598c830c7a350c0968cff028a04e403680df269a4c846c782bb05d23374387804d055220745368a750e0a055407c463d828a18f2385c36104ca01dc33b866b025a0ba40e846f99bea01ea36bc039076d18f603b86770cd61dac09682e8887f062c0dd41cda5ee07fa03dc6b900f607341b18027028a31da1a0c027082631da0e6c07b004e1ad404481cd191e37946b88da700de09441a0863d1bd2194c37c843f0c5e1bf436b8dc28df337c46b881771a12480c6f08cbb0bae055c9674341868218f66d38d710c5e370c6f79257004e323c128806f011237a431e86fd0daf2044389812d1a12037c16681108c5f009c0a28c8e83f301cc02b8082839b022403d802702f24ac40fc862f193635f46d98e1f1c2e01bc23a80d7017e1bf44088713025a051468981cd264118be0fc807b02f2022435c83630c5e1be436b81450126009c35786b318fe01bc3a88219042a063497646f98d720d8c31786b50ca61be40a286ff804e1abc3598c83193e0c4c2f98b628df31abc35987cd26562d9a36bc027028a321a317c027028a32a22c7c0930d721ad435786b3252a084a0fcc07b03f218bc20986b304de1abc0498217031a009c9768c7e83f301ec01386b903f2163c64d463d81ae11cc05f462f804e104c643462d85be009c96f45938dfe02fa2c7c14506c507e603d841303f110fe23792e688331dcc9ab4417882a2872209c14505bf1ae41b141f9a56205e4044802718fe327c6418c8700de035c2378313031202fc37d881f0e7a07e410c821d043631ac63d82d7811e4a4203ec06f268501ee01386af0d6601ec0498263042e0b5c63b841700f60b5c03e8d3b1a4a34cc69684130d6e19dc33586b51a62175c16f82ef19ea0b3c233841885bf19ac03e82d71a7634940138c771a6634b403d84130d6e19dc35a813305ce34ac23382c7087d0b5e359807b0d5e024c1318217004e0b5c647841700f607bc16b8cf9264e353c0248d7100de01f49828de501124d9435986af0126098c10b81831bc20dac16f8d0901be05dc00d86d3103e1bec05f80d11bd10b7e013812d191d0b5e044807d0d6601ec357809304c6085c109821908264c9c0bc82df05ae105e01580230687101c04142d7804e326c0138ca908f631fc03782d685bf05e4044807d00f619dc33582df05de0d0c6be8d131c3e4b741678b2c86871ad435b841308ce024c99382630d5e1acc1098219042e02240bc8343254e060c0f78417087e163c67e82c9028a35b22c7c6b50d6e119c1678d171962343c22285d7178110fe20981ef0832163c65c843f1b01106635886af08322c522c7c5d71c12331421fc44515f51066594841515ed105e0448d1f1c4e4a349a98e1301be105a1a1d2cd254e0d0a16fc07d259a4a9c359807b0d5e024c13182130432104c993812d068501f6359807b0d5e024c13182170826009c35b86770cd61ad433a846708321234245807d1a7234c46968d3318ee349469b8cb305be11141778cf50a360b3c27a8af280fb01ec20c848b091a1ad435b841308ce1acc357809304c6085c0f780270d6219ac33a807d191e37946f48cf91bde378416f84450aa6342428d84f51759106635986af0797024c04cc2631bf901f604480990d5e01ec04982630d66084c10c821708264c9c953807d256a0d0c16f83cb1afa344c7028e17198e386c12e82cf01be13d406892e8879701f4335867705de4a9c04486b50d6e104c23386b30d5e024c1318217030600ac011821304324c9c0f786b10796037c20c8553010610fc09c840b059e336c6ba8cb91b0205ac22489c8887f1ac458c44199c4a383c6b08ccf082f0dac024844501a2029c00d93910de10f2e35a86b708ce1ac49c98d17196211145da4343804e0b5c64d42df806a00ac33b866b0cea04cc1738123026a144216bc02718fe327c63d8c6b04ba012422280d103ef4cc4053407b8d5e1acc03d809926fa05e40bb92571bca35c46c88df11a12480c2f98de10686175c0ab8b5c81330264696807d0b25026603e925680f74ab401386770cd60b7c17782d726fa0f2c21f807b191e37946b88df11a1217cc2c786b10d5e1acc56c8b1702aa26e203dc6770cd60bbc359831300f635f468982cf15bd01ee33b866b05de07dc1dd807b0c5e0b3c9ca8d1e80f70c4c35886af0d6622444498ad515b2105c2a987d90be6106406f8d8b1c5e4e8c0c4859f09d201ec08c871510021b643a0801b03f200f404c8219015a334221fc3cb05ae19dc33582df05de009c357843f191e37946b88de11be234242eb85f31652163e16681451b8510fe33582d707964df433b82df05de1acc189843f1afa344c70f92dd059e2b5a21fc3cb05ae4df433b866b05be))) (q (ReplayFast.packedGroup 6 0x1c2495f80fb0a42044a57bc1391f6205ac06e804701461bc438492bf028a43b4096900115be0bcc07c482386e60dc433f423f80ba08fc22f80b08f9b08fc3e6482182f61e52041c11101063abc0f3835721d9207e88c83f5222d1bee3af8752810704b480086fb010512c60b582ec867f0cfc0ff42ed81ba1062172c2e50ce20bb219fc74126920cfa0fbc08703ed12be25784b0903b018c8f5415388ee054a40bc10523c1106612c84189023022c98f480f81aa4ed2406c2772589202e0468e00879b11e41e64805810e4c92401c6b324190d0e03c83429003021c9e747fb8d6247d203fc06b00fd05660448158814f021c05341fb811607ea0adc08902b50576044815c879301c41e440a3810e028a20ec08d08390f1e03883c6839301bc0e4411980da0462089c06d022504560368114822f01b408b441b811a106a20fc08d083d029604380a483ff022c0ff4421811a10820fec08b03f91fc640b880a8fcb205c3f847bf902e1efa3c7c8170f1d1f7e40b87e48f3f20843cf474790421d1a36ac8110da91f1640887c48e1320443844795903a4da2367c81d0d9d1de640e87948ebb1de43ae474f8ef21d3a39cc7790e711cb63bc872c8fa31f7c3e847c18fbe1f023dcc7df0f711e963ef87a48f271f7c3c9472b8fbe1caa3fac8050ff51fce40287f28f4720143d14791900a1e423f3c8050fcd1b6641186d88fdb208c3fa47dd90461fb23bbc7770fb91f263bb87c88f5f1ddc3d747818eee1e023edc7db10051d9e3ed87668f8f20043e346d3903e1b4a3bec81f0ef9197e407865e900f203432f46d9900e197a00dc6d900351b5636a801a8da71b4c00d46cf8d9e006a579c31302f2096419f4adf81be01b494e41cb80ee072a56cc333246d2b5e199923295ab024c90d4ad381264872567c06523c910de04a84368163023c05842bf8d0e0afa21cc095087110f604a843c8c0f1abc30341d380ee074a0e7c077039d074603b81d0842f024c10b420f8126083a108c0930421084e049821294eb024c8ec421581260852194c6b30651138634284e08ae71ac42b9460b8d5e182a2bac6b10ae915de35885768ae31ac42b843d980f20f62091c075024502be04780ae8167023c05945d58d061752273c68509cd138e34284e289bf1a1426f44e58d0a1392304c6af0c111836357860c8c0b1abc30242bd8d0e0af2160c68705810aee34382ba8d5b1a04356432f8d660cba195c6b306550c9e359832694d302448eb41638122058a0b0c09102c115e6358857887b701e41ed43dd80f20f721ebc07907ad2896208862c9443009c9754a1d8d0e47f24efc37523ed272603b91d29373009c6544949804e3292479c027193d22e60138c9a9167009c64b48a7804e324a44fc0271915225e0138c869127009c6414891804e31fa417c02718f51da60138c6e8ea3009c63546fd804e31da05fc027191d020e088805300e6023c82780df02ee01b486e90d1049e022c0a3911901061d4420380bf221a1bf427987688fb3086496847cd847a1b1a3a8c07308da032c13a911d08ea445a397c2190ea11bfe72d816b1c85044639781110dfe4374387812f22b91e6e2dc803a8f2f184c36347638eb21d2e402874a8dff1cbc0888763025e1c3c37f47758672090a3b1c72f02223abc09781e721d91d0e30e86c68e5f04b408845898c42090a20cc08b02f20c4c3b181588223106408890f90b12459a390c1391fa516260ed814523010446088905b21ba44b48098089062609740c487428223162439787750e420624045825302fa0b3c3cb8f45043a07ec088873e8f2f0624045825306261d0e0ff87138e7e204438987148e5f094c868904f20023d9404581790626037c10e81fd0e861f6c391815902d604e47d845898b121cbc3ba47878c4211823bac1450e7b076c89b472f8e5e1cf2088c81102221dce0ed9064822301bc3898111027e3e8239ec1db028a4192397c1890116094c18981ff0e7e204438987150e4305140ed901c8e2b05e403782cf264116262c4904e8df7035c88b4589a00201b40bc90d10626094c3b9873f10221c4c99081450c79106638a872f083243748688eaf209e4004045831302f2037c390815d0aa2034c035808b04a61dcc39f873d1022207c38986fb0b1202fc88d846d105d1626069806b04a616223b9c08b0ee5162639f873d1022207c38986fb0b12044a390c3130116094c39088010e821dce0ff81fd030e086416b9084815b023c0564751854e06da20cc7510ee60974044817908321e1c896472f8e2a1cbc31e875121ba4344757904f1eca094c045831301a600fc10e81fd0e861f6c37a80a302d604ec7d8472f8eea1c5404481790e5e43748688eaf20023d94129831300d608740fe93590e7d1cbe0bc808900de09743cb8ecd225a404c7bd83130312037c066803f03fe1cfc39e8811103e1b54389872f0df6006c08c81c9017e0d941e184e908da45c41efc07907bd1e5e12e817901121e1c20cc313031207fc39e881f08311e1e0ee8ebe8b13162405f4775a09e1dce74381dd20b51d8e3b181fe8ed7166c2ce84bb0aed1d8e66a87208ea30b3c80981dd1ce91c3e0ed870e8e371b141b14715a1f2459c0ee8ee88e1f077c766470ba2ba1bfe0ee8edc8c7b18f480082c921d918f616782c7203918b61ac807a82cb18b40b2462f804e) (q (ReplayFast.packedGroup 6 0x2ec00d8ebf01aa453200dc2350176006c7b980d12299006e041801b0176051489b81d7196102ee11a824501aa41dc11a8245019a03547ca808306b2091400d82350176020c0ec81df08324c5c8574419993e062418981ff0e7e4afc38a9317025e3fca19fc35f0d8d091611a801b0106091474387211e8a034483b424581060d64122423b84764b42176c7f10f9e1552122c245003608d405d8139024a32ca122c01b0312020c11a80bb067e0bb4122812d0dfe12c406891b4848b062420c82450e7e1f640fd42ed9dd20bb472d44b1831201f425846ff9f2201f479c433f8dfe32d419f872f025a390a397d317025a1cba19fc18919660cfc0c4931725a208640fd873f257e1dc265ac12f028a32ca19fcf91067e3ce2659c1891dd239d419fc3130e2a4c440ff423581060d6411a833f003632cc0ef913699670cfc89f801b046a020c0ec813b21264c5c7b990571f7203740b58cb50e2a32ca65ac03f0e2247fc37792850dd2028c05280f901f601fc10c82a7070606e42e99144996704bc806423581060d6411a4acf85260aea11ac083067e3afc82b8089003601bc89f825d02f2051489b81d721262b3c0fc8057228a45341f08407081a45248a7836708e24b2495d92bf078e0f2438a84ed0bae40348a89153024e1234134864f0c7608d41434cb1a62e424a19fc08306b20cfa654c48907bd32961ff83d887871b344c9433f867e0f0c0418ca500350d6e1ad86c6994b0d840ef906498ef00fc1f8844900fe1c5e99180a487870cfc00d81df01060f0c00d825703120c4c0ff873f257e1c54041833f03b2077c63b8717024a077c09d901c8e2f12c409787171f0d12c679c84b11f3931de63b8c9fa62e42e263bc25703120c4c0ff873f257e1c5463b9317025e42ba63bd3171fe52c26309860a8e2f12c47e443c386c2460219fc08306b2006c041833f20de3a1c3908f4518ee0b3c0be83c302723e821e1c2570312022c037804701b64b0c388871723fe1b4c399859306ca072423683c320ea207e20383d88e434c5c0a2904503ae419219fc01b01060cfc0c486ff0e423ba4258807d16111c863908139025a3f4c8148047048a1bc440f80a3236e0864594c2690c9e0a1a390c189096201f459446ff812e095c0c4816b0e423ba437f831303fe1cfc95f8715024a39d2390c72104ae062418981ff0e7e4afc38a8b29825a04e47ce4b099cea049472d481f84ae022c0378177259211d48da4245828a4afc09682448833062420c807d01ba04b47ce433f867e006c12b8189011601bc40f8ee91c860c4c0bc808f03fe1cfc96b92bf265a1c5423693b11ce9207e00d82570312020c40f8f91062607fc39f92bf0e2a04b479c481f84ae062498b92d1043207ec39f92bf025a05143b8c2450e2a3fcc0eb901c848b40a41229180867f006c041825703120a041b087711f223e1c1898179058e0cfa3b8d31725a21cbe74d81d71db9006e041835900351c7e11c86c683fb096c964401b80363abc38f8f65019a00fc868904f21f209643978b0903fa421437686e30146029403f82190ee23ec488b806107e22ca4881477183fa1c1406e84b101f203ec0c182a7070606dc03291028e5f413c868801b1d5e1c7c7b280cd007e020c0b58fb10e5e01fc09e881e8e5f05ac7d890f90dc61dc41b08af3024a18f238fc01b1d5e020c98b908503ca0d8487641fd862609641a0873b022200540ff4111862605e40ac401ba09e020c00d8f6521a204e47d8811106b243e2088c16b008e037412c831302f212c40ac8183030e1c7c39190850e124cf402b80f90e5e07f200dc08300a6479c827808921a204e409681471f62400488c80dd02ee04440368187009a101c205910d0036440a11ac239046a182c33d81910b660af40de4c9b8a7612cc9274c9786ce0f1a39ec6330195044698b90848107020c86e811122ba1cf43874c9381c2048a647c06507611cf604190dd225a062482d808900de04448ae81d7027242847df8acf00ae03748b5812d23ce013c8098407048a45c438883670da509161668ade8107020c08882450e79322e24686f4990f0b8c16e867e990709d48f74c7f8b66182a63dc0a301f21c2437847738c1e182a122c083022209143b94c77825a3fa2584c21f16112d9e5b380f898e7190c2f44c6f88920292635c57f09c1020e827808321a104461ab8110985f00e40de4c2b856e06f25fec113250e072200dc4f306ce044c8ff801a978347e40dd4bad8d021b1a5c6c11316cf4a6c382411989ea04625b1c79527812bde26480fa8e17483c0db46f584ea18fa0b4c16900350916041811116ce07740ed8189048a04e409d870a848b093c1228f871f920874067816b008e2bda122c24f171a07ec99e86f516c605141224b8d843a05147214b6786ae076c0ea818900de093c045870b215e014c09c812d23ce2b3c7e4901d080e46848c680dd02ee465c06b804f267d2d8e06b81451e092d76188834e96a715fc3634b5189160db41ec4b4f8db21d4a122ce430dfe396c02380a2848309143618240847b017411e80ac968f174c1da47c18f82197a594c3e107ea0fac88c910d09b6174c58bc36d07692c5630a8246961301240c38af781464c4c0fd408381063d9410e80cf15ee3abc01f81e721da04bc09d814920023ec488c817701be05ac05188050de2) (ReplayFast.packedGroup 6 0x23a405085dd11ba06ec1c481a31e9d02761c1849320e640d48a391bb1f2605dc06f806d03e207cc1de83bf013e0274945484f89d2030c0608033003e00c442a885310d217742f18861076e074c43183df109e0e240e283c122013f260618095012219bc2ce857892ab0e247c145a9812a024c20c860b12aa16a41c4865f8cbe3f0e3dc84ca9f83185c3634fbf8c161834307863e9f43150c28a4959861e267c4ac8fa09f3b3e743ad4fa19f421b244ccc87113313eee2e18f798fce1d62438c339011e024c14288709e9b0a2c1564959918e25640188219003e4be47bc80c10062074c049907906c23d348464f79818200c40e98093028a3de475181e306c2432a7bcc09306c23eea7a6c1dd028a3a424acc3610432023c00f803106ae25641898f7925f23d324acc219003e00c44ac4fbb83b2075475c4f79843e086c7bc4f91818602540488f910b3a15d27a0c755260d25667a092f912b13d060478091043e086c7a04f4d9e9a087484d4fb983463ed62d685c29f63030404a834f00f53e56365896c92530254048857b12513d962668f3d855a32c63ae87ba92b3023c04980911e7a40fc10e9040925312d42bb45018a0200bc091812f1ef6267a44dccb1049121c630d82468edb1fd43b643c38786259a437c30f1ef9140644d88711252140419e80c1050e2562280c929118e226c438884b067a1b0404a8093024a256428088b110de0bdc7b281f5131a193c3044f65812602447b24501805e048c04a809102aa14027b2c12f20a9258e0d18d9e92b304bc38d492991363d944b1450192a224a44ac84bb0a0215e2494c57b12da14b4494487190e23e527b2c6c50d82023c0498285048d21c644d88c701820d3c09286c10d8a3ec40978871011e02447b24fb1812a024c18483630262049415e82c10cf6182c7d88fb5050a258a7dac01f006206ea7d8c09303623e847d886cb12b93ec60fa91410d4644c27d0c6cb10b9226e098889a92c71b2c364896290e30bdc17c88709137226c01781231f2225424acc08f01260c4c7ba816b1f75226e0178123024a34fc463808f012204b40978f9502aa256444d8f451d160304018809103be074c8284959812204bc7ca8155018200c43658fa10d46074c82581c512b13e86047809105ee3d1269cc6871a713e763dc84cc9f2b1b2c4204f91812a0244451c4bb0aed200601f807f2646200244dc89b0a5a228a7bec6970d593dee34b85450d593d9682f8f8102d63f0a7a2cfcd20d205ac7c54ee984d6064c95b4ecd84ca4ae275fc05f01613a6e08f84b309be145428b848919490c569728314833306640cd867e9d0f022c127930e994b0db46524e5b81be37726c9c439169a15f46c94e2f820a0b02716c0d301aa428a714c32302c1389e8c883f1234d389624583dc9c3f098c10882870c1e181270dc2630456385e0c6820e9c27456c1ac917e91f316b42e348db9bde032c04892049193236c464838711f1236e1c4838311b5383e22284431e492c8e2d585af164538267df8fc10be63ed2702c60d0c2610da700c03f1beb1114052473b8aa6106a0abc21d02ad1bb61fa83f1206d055e05193132565003623d85f304b6034422280a50dda1cec3bc841d083e003400c8cd102ae07fa6f8c0d508de377257bc04f15ed37be049826d019537ae90385191bd3184c303470787e61324383807e9bcb036c06f8f168e0f1c1c07d4de19cfa17cc73a4ddd80da4f626ebc065007537362ea861d0c3e02c26e4c0c9256e008c8f34dc381d2048a6e0c4fd1b7b12241ee4d81890636026dbd2c1022d36ce1918ad29b5f1a6418086ac9b570d1c14d83269b4f0c3415e4da3a1e20b248024d9f8b56170a6cec4a90a3e13326cdc7dd0fc136663f185c29b2f16ac96c4d9582120c2415e4d93897615ca6c8c4b5249d363e25a84de9b1b183c3634d8b861e1ab26c0c37507b134763ef87f88773347422743af875e00941dc4d7d80be115c1b783b09af31d741554d758cf617526b8c7a3089d35a62bd84b509c1359614a92049ac712d42724d6186120b026adc3a709c9355e08f869b0a35355634d82e89a9f0e846a3c4b309c5350e3da84ca9a7f12cc2704d39866e1b1a69bc337057934be3f687449a5b0e9c2ea4d2b8d36047c1744d2984120cb2691c5b30c09347e2be842d0ae134763f6879c9a2f1a6c08f853f0a29344e2db85b50075343e19a86c69a1303dc0b94d078e9e089a681c6650c0d33fe104860699fb08241934cf9850a194a67ac28d063133ce0c682108fe302340458ce68fb320543fc463d8fe218f43ec90f899df1f4466e4ce78b5a17ea66ec4ab0ab5336e1368323069d335622687a30e513346046847b0f29333e04780ca999700840db4cc78afa15da662c36d07fa0f5a368c6d10bb1330602f80ae997333040bb8cb8998333047f3817f20e133060be817903023faa65cc17b02f240b265ac6ef0f0932ce06a80cd01a63df2658c6870d0606f264fc04507ce0f2442c807e98ff014c05747f18c7a40a23ecc2cf059a46023cdc0e902c11dc616492c28e5f03bc14a81608e4301648f2471582fa0b3c96146ff81c60582258c1b903760a5c15e40a781a2012c22480a68833184463f437982c249440788570848b015c20691e6846b16ec3cd41cd8b7a19fa05dc37906ee19fa041c08b04b20c4c0e6401b846a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc496895707823f1c7d781df1cb1071e4af8977127212a492292251b39031618680c5003a00ac454854d0a8a071c0ef882711aa0f144398fb1066e2b64160883303761b34472828503e120ce2ee8fc8904f009c7f38681018e01e403b802d003a0fac1f891132202165c1da83b1113215f42e9833f20890f1646680f71065071e18688a90082232403a85450a9a3f9c06a807900d240048ce902307d6036c41388cd00fe234441988df0dc60f1407b86cf10e6071c7d88894a003031c2ce4fd587d60fc48c548c9861a151406380770b3a43ca454c30d0a9a0c347f38681018e01cc016801d1faa23342a2883301ee21cc7d883371b4e0b0433e86770e5e40744549001076a3b8c76c8e830b2e23240b58cc70afa38f422d86c6a03b031c03b8073003a3ad473f859702d638dc05780ad0afa1f32800c895018e01d403982cd0b3a39ea7eac30d018e01cc2a28fd50b3a3b8a7eacfd5018e01dc039802d003a167475a8ef9076a174c0eb8ea09fd315f469c4fd59fce031c03c807307c616747804e5780f2395c1f583f11fa9395e03c80731cb20f8c72b4fc98d9a2392499ccb501492266016801d0b9e0ed2437c61f0d8d14d603c80731e1e0fac8e4430da03a14d47f3807700e600740158f0f224a077c0ec91ad21920c3418388a9037914d629a830b0d5a19c47f48f7d066e3ec403c807700ea01cc6ca889910de3ad4889900703ce13cc871889d06b20b240f948999266400428f88989f631a641808fb090df01dc7f490f28a6b21bc1788fe91fce1a7c03c807700ea01cc014801d247e053408684c71f9240fc75a9113200e035423885349f933f9c039801d005622a40ef81d7037a3a82437c07900ee01d491f886f061e3fa4879919d204613cc49948a98bba3f248008499115207144bb4c9f86ce327a29ac4f30a6a1f1c054504580f201dc0398ead2083420c0f190daa07f01e403b807307d20fd4756503d870e420281bc2ad1fe73de42e04fc98bc23f227f3cff31fce4072817c1d503b23b42816c8611b3d40a603c80731e22175c77f501da03a3fae063807900ea16747f5859a922f0a2c0d285ab1b3e1a4c9414899922e071444c501d818e1a5c2ce4ff39fce473403a8ff3207940363be838aa00322840e289569fe701e47f984f3238d3fce03a8fe700f2144c49f49339266071444e4feb8976145a7f4c0c71efa16727f3c6ab018e01dc03985450b3a46a478581df22413f4e19986c69f9b07740ec90989f9322540e288de9f7f35d415d4fb180ee01d414982ea9f2701e40398edb03ba456a7b8c01d005606f419d81ba8f831a443e0924491371afc44d40a98dd21e241f580a89e9f1a6c05d4f3b866a0ca2209c0d102f605ac2a98c6f0826056279bc36707ca0f1a6ecc025005a00cc01c91d509c536ae237844308360e2c3ccc77f0f3135e68fd83d89333122c1ec472384e24f42379c4570ad70dbc21b415981ba05ac0ad41578ad6496a003d24d03a50016189821d000e0564002801502ad001e391929f267a1bcc4088007014526362a9815c82af093c0ab498580da05fc987497b8ada14624bcc257039125761d680610ba925661988daa92a301dc95b8031019525062ab87258e4a05c249bc6b306621b1a48fc4b3122b1a6c33f4905870e195e2d685c08cab195432b8f6491ef1abc6ec82750c7123be216846891c716ac2e088c7889622c63d287e8915716cc1018606910b1a6c28841038532040c15f484f8b5a1f843f685f48da318942d785f48c770e541d2803a85bf008416f424591622604427829112b2021445589990d02030401881d306723ec40618095011e00cc01780930d26071446384190c3e215431d8249054a1ab42e982450bc217341ec867f094e221431285af0da1221644288e305e623a675390e907ce43aa463c1c512b2021445588e9118e18ee04288710186030431d8959109e22ac4cc803103a6140401980930d2e0f7c1a786a711ee2634477862521a923de7fd90ff21ee43ec31284f3126d23be04883131b4625047f084f32099231e43888c691d321c441a88c78d5a22f62a685e89157030401881d3010a21c419c89590186025404985e70832215431d88bd115625e44c9898505ee0714460d0cd21da17cc87a48bd818200c40e986c912f622b44c48889038a189417990f490d316b4431c5c310c335e43f5485d807e07da42ac08f0126187c0d8824890a7152c356484f810a21c446086cd1179212e2f990e490830b2483f4085810a231a41cd02f204a0b1c80448358186030404a80930cda3efa2d4c88901ee21121dfc337057502167ca899f12b23dec04243bd83461722042c085128107c61a78362813f027c79d84431e6d027e22284472069021627488b112b2140406180c100620244042859703a6027c0f8895102aa212a0f9d187205a0b3487e41f1a0d63fac1669052813f25b42c28950810b3ec40618095012202143b58574810b25642748fc90d5a147449488b10d2a0a440478033003e024c360857d013a0ec404288d910ba210448988f70706028425485a91ee207d44ae40858afa24a4019801f12b213a47e4809d076222c4280808f0d9a213c042883911de247c46780a10bba124c48a83851f2502160428904813b1534356408589d2030c04780850066007c049803101220f5c1d8809d106a) (ReplayFast.packedGroup 6 0x175215ad2b3267a3a1a11bc4c50cfd06161ae818507da0fac0268077223e0d840ee9178830b0d7429a80f500e606141f483e509e63bd411b892d0a620ad211bc3e1018e01e403a802d003a144c11b88df07610ad6026830f127508de03c80750a2623542c180c5121e14ac2978964830b01341ae853501b601cc784847100ee01cc759806906c20d5c7688eed04a2035c167817d0db60c0c412404d86ba14d41f0807500e60074015871f1cda036c5a38edf07c611c476c82b502fe13d44158ec7030a011c0268e3d046e3a520c2c8d1105201cc38f83e10a6a01d473680db168e3b7c1ae847107c63b6415a817f09ea20ac76388b70e2201dc7538c89113e01a444e889911523a540c286d306d63b74229833e913b01cc03a8e6d00ee3a9c1ac853f05ca3b5c167889c91a301cc38f83e10a6a01d473680db168e3b7c1ae847107c63b6415a817f09ea20ac7638c89113e00b400e83b10766135c2e7833e90531c7c039835d1dbe0f8c76c8087105238f4220892a905701cc03a8e6d00ee3a9c016801d04a2035c6ee882b105211041d842b58e3e01cc1ae82b51dbd22de38f807306ba3b7c29a80751cda036c24d82b5856a25a238fc35d07d601cc44f83e100f201dc00e802b168e23446e790ef03b20774858915f1152174c26b81bb1ee21c7a450d1b1234a17cc89e489580ea053224dc17f09ea044a1aec8b7112a22dc1ae853500ea01e480d80db2332035424d919d02fe11cc1ac807500f2406c03b90eb00d20b948bf825d059e209436d449b916e01e403a901b233201dc87585830936255c5c6833d059e0b944504b8d80f2384a4abc35d00f222dc03b81dd21d524e607a814c916f0d7403c8361029222dc8ba83f522e522de0a488b706b924ae00e80ae921b35a41d848b783ba255a45ac57d08cd20de0ec909e86bb01e403985351db624e41ae44f9845e02b21aec07900e60d7427c852b0a5e0c3c4b244f980e601e407a8029200213e40b18e8489f301cc03c80f5200213e4720851d192a22cc00e80af015a188441b8b8d116a24ac0aa8d0f116d22d631088d5121a055468788b4971b01e4039845d1dfa0fbc77848379076235441b44f980e601e403a8e7301b613e47428177171a3faa800c51d00f201d46b489070a26160c062890f921e14c44904feb808e05ac07d4413809e104a7f3c67909c93f6640c86a4927301cc03c8edb00ea39cc1ae84ef0a4a14a406289648eef16343bb87188dbf1b7c25145358a6a052449c4fd78f761d741594535927214d409e8fca8a6b14d4039893907d63f5a2c8c7190eee164229ac93900f214d27ebc13d1ca93e4e7c98edb07e6462a7c9c3ed07ca3b6249ccf9300f224e47f38fd907ea3f5a7f3c3ed07d63f7249cc07900e624e472c4f9382762d1e03c8b471f260fb47e4c3eb234d3e4e8cd8e9b87ea466272dc1a71caf0acc6dbcf790b91356e34d8e9a968f01e40398edb1dc20fa476f4a25805a007434286830769263e9d488929173289445c49779e0a111c722495f83b242c24abc07900ee444481f910e9273397c1f48e5c92371e2495d91ff2592003c08948ff8eb2059c0f548e58cf219b428b48d58afe34fa468d19911930f9c8c748a9805a00745a34535827a3f1a24dc49b00f20ad40398edb07ea3f5424c83e11152031429a489580f201dc7c990ea8a6b01cc03c8edb233601dc8758dc7005a00740ec90ad0ba63dc41da83b3112a135c36342378ba608dc0dd449b8936234415a813b02920fc41fa83e1018e01e403b802d003a14d48de91110b2e35a41da85d31191225630c889491a3126c1f883f5056a0f8403c802d003a04ec47288d1076a2352472c0c70a7e14d446fcd690b35234646883f107ea01e446ac149237923461fa85d3029201e403b91111193076486248a58afe356a419c42d0c09126e24980c509361474298852b0a4a23fc49d89210afe04ec69f449b856a01cc03c835d82923bfa15ac499018a22541f183eb00e60ad41ae8ed8892312d42bd814309c90d7603983e307d60fa40a48ef686a30dac20d42b587d61244249849b07c20d7415a835089ff05dc72d44f98052058a15ac073056a052477142b5818a153c016801d076a172c34183b1119222a406384f909fe166c33f857d0d8e0d4c2a784e9056a01dc03a807300d23a9c73688291dae20cc0be82cf1b6d0ad618182b5005200ac19882a486a300b400e83e106ba0ed42e98683076223241f583e91152031c03b807500e614d473c8eb31dc23a7c7f5859d0b361a6c2be86c706a23bb416788a5205207543278ed086bb0fac1f488a900e60d7429a8ee1018e166c09d8d689153031c03986b10b3625221aec3e11192135c454868506ba1b1a466c1a70b9122a61f183eb0d0a1244249849b07c201dc03a807300d200a400e889f1d4e39b476c84db09ae395441488a91066232449b86c7067202b40b08e3d1d06011c0b580a502ee4cc2464c02d003a18642e783b29153126406288958d96263a439c6190c1e10e2414c073010e02344148e3d08ae3b72415cddd0a7e20aa419c25f04a23b943278ec6861b3f5476d40c5861e0c342a580c4904f011403f838d0efa1b92062c0c5027a0c321e2c5ab0b81071e2549244818b0c342a680c5061a14747f3802d003a23ac72b83b50bba15141e28499038e246a1e2c07900ee)) (q (ReplayFast.packedGroup 6 0x33749168cf49a5f133c693c7b90fd1348e243826f1a4534962438cf899df33bc3fe4d23842e00e45a64d1d81d2058a683c8130eaa1ecc156865d099933968e8922b1b3933367eb84cc9993015c12545418d2e15042884cc58eae0aca5bbc5270a622dda53aca750b8132de06b8b6298ef389c770402d84020a146378b4d005a0a146378095019531be2438652971333d491a930694eb34742fd4a25870e4852034c0690afa15cc2be86b10cce48024cbc52b0a3e2e1a4c8c2f51e9926361d581b30ba908ce137865280d301a4119857d0d6221742be841103de2af42358381189230ec2d685fb0ff21f7c0d288f8930f1a0490049838a5614b44e24921a4420aca43bc7cb02dd02667eb84d080d301a443b8098910714945e8487f832609ac10b48778042058204cc57d0d62026442ec683240115be071810c864b14ac296851f17110266212823300d20ce404a8099049606340de4069846615bc2be84250d6207bc04a8219066a057c19283230d8e260c3308411003a01d403b8079021a0bbc28d806890630bd4026406980f201dc03a807300d21a04220846b070228941f0887710fe217441880f70d962482418c07700ea01cc4028831191a31f41678c7090bb33c46768ce519b231b423980d10302097442e487f997e31a46558cc3199233346578cb70302035423e80db09ea09746ee48778d061a0443b887f12de220c43d85ad0bf612a46a187f8846715f421282329307080406549758ca609bc6fe423384661ac44ba86830d8d25d6119822d0d621b1c34085e712e30d14329496f8a5a147c55849618a5614b4547400584a60012041c1790105256e0278e12830b11f40c2489b8d76226a054c0d50151254e1b48daa91c70e1447149478a7e356a0a9c0d502a5227e30a889e928b077c7e6494382f62632477c57d11dd247e342891e926b0344637490f84ce032a3b8c17d0ee123f60688c7690230964408480d8c462032405c47710150f3603883cc900b00fc40248fb88de243a455c615115522ee18788528ff70cdc6ca4027804e1fea433c0890d5e1ac40468d33240e34c40458d27265234949d688fd1a75219614a8f7090bf1844691485586762152428c05323cd210e1878f7a8fe309ac53a476d92a622ec4ad891d0eda1fc23a6d14b228e0f9c7604647923202c22fcc05d016115662ac860f0bf218444b8888d0c2a219c0d380870116219c113874d0e56210a2acc5f9132e217c2ac8087011a186c30b888d0c8e06e47a946478c2e186c3234559911a17e42ac885110ce23ec394884390860224043817090a3214442f8087011622342fc85590c2e06e43238f4890a322342fc855910a21104432891980460094470c211019210e2432c88d0bf2156446a861710be2144220808711c20324137843900720dd40df886491c3235430b88510882021c1088039031a10e4243848310cb191c7a88f5b11fa3d1a42fc88d0bf2214422085590165216e2b9867d2409191e0d281a110bd156632388510c36258404680870c36187c4b887f10ffa1e9422685a50ab1191e42886c1011a021c045898310ca185c4b781a7044e1d143a692290f4a113c1c08389070a24644708647126a137c25984b510b524d62a386cb130d2476044808b19e92446246890384de032a47ec5d712fd23ee043808b0e96068411348e7891213f466245598d82022404680870c3e186c4b887f10ffa1e943e8844f0ab20e041c48385128e247447384b509be151c4b086cb132121964c1861b10c9216e046893523a225122fcc88d0bf21b34323464b834e089a323c8510d820234043808b12b61854308885b12a6069c11387450e9a48a43d2844f07020e141c488d71222191c2a484de8c8f022404684a7096a156c4a145f990a217e432387f10c9521b60c581d28c9721b430f89748c8f21442fc87f90fbe21b430f89750b5a40fa2fcc08d010e022c32385f90ffe1ff43a787a50c960892323c087011623ec323822491f70234043874d0f4a1914226485190a21874481485192ea021c0459029208a214430c86131306219c3f881a71a0e1ffa428d045010e022c47e88510c1e069c47d82271a5e1fc2822c61b0c4223f2814d029209a1854310904511f54136428861310ca41163f885ad0ff21f7c81f504185360b9a81fc1a50b854076360901ca053021c04581a7044e1d143f687f10d9a23d4309895aa03b137c33786ac8c97192c22650018a76137a7f5c5430a253dc619983269d0f09940e84e858fc61cd2709c4c901f9381601a802103792e360c581ce968f38143034ad58cfa0baa4d5c6e300fd25e60c48978934b018408649a1871223e24b2c6910d1a31824abcb9d0c4a2e820abc0f102ad24ee36286c1040e0922496c18d037524ae25a857283ef034423a81f6921f0da4221841a91bf0d3c198920491ab064c56a4837a082077441b48d1890a22de2b6859a9153184c2dc842b0c0918e631c89a1034a269231cc1a1034626aa31bc637019218e244fc2090485227633686650ce619e4926889984ca4ada415c22d1053017c056435d8112037c0bb928a830b022403884ed02f64b2c79b404d80ea0d740c2804d10520fb41f5903a905301d40398e7907d239da412c57f09c91c7e33386610a351b6e1f18f0a8da712ac2654185830a01360a4804c8b0715b40b14535836e) (q (ReplayFast.packedGroup 6 0x185c5cd8f470bc631627a3c02b0c2e2efe3658c3a94f700ac30c89cb1416264401580f70c32185c30d8bbf034e29ea662c0f7209a23e253dc5ad0822170c3f087eb0fda1d746739077210526a682287e8932300ac505861b14f633144d480f70c32185c30d8411132229ac53a8a1b210a1fac3ae8f4694eb0a6c4ac83470d320c1446a82e693230e242d6899103de29d2662c6190c3628e253dc6170c36297a505c4110056331453d8f9d141626ba7cec61915393316015861b141d29ee30b8ac090b712a47ce41758d1629ea015c02b02ea15f435990291f991fe614582aa805705d42be802b0d0624da015c1750afa00ac7f98860805705d42be802b26063fcc632402b805605d47eb857d212641c43fc9099034e15f47f980f70b5a216c59947f981ee104484c81a7126e25641a3866103de235467390410ff20bc466250999fe629aa838c57d20e1424e3658c3b14ae069c2d680f71f760be4159507783de25627ebca050afa1acc1988bad159522c622788b10b8d384e1c480a10f4d2ece22788b10cad05d60ba89d302ea2fd40ba8bb30bba3f326b8c27719ab188c32947df8fbe170a5d9c175082200ac1dc8aa717562fec5208bed0142069c2f18b81070a3f5c47c43b98d3e3f320bac17513ee05d41dc85dd10c3191c4fe43b980560ee40ba89af10c226a44e5833112b21acc20889fd13de26f45d681a707120a2c2b389a113d248143f487eb0ce21e943ae844b0556124c178809d138d21864ac89a9139627bc4de81a705160bd443089a092330a2c17a82aa82eb05d448c8a658bba4bfa48cc02b077205d45638411178a03dc62a895914c905d61dc802b123203dc0ba86830a6a10e405985dd18de256419889370bbe3a1c2b3832b06aa2ecc5e58a6b174a2ccc626852b07060684179809897671b2c5908a571772310c17a81c501423d7a42dc28b1f760ac20bac85b082200ac1dc891919aa03dc0348e130d8a158c2b3920505120a6c2a080a11ae22c9c17982ad0eb61cac0ba454197962efc5dc9083034e1d643ad87e70f7223e46ce8387176615045ba4e1390b6104401583b91232335470980a11ae241c67f98c589c273fcc5e5485b882200ac1dc891901ee28e442d86c50ace4814144829b14be295c50d838905e60ab43ac875b0f461ee4709485b80560ee448c841119aa03dc359895906622eb450c885b0516053c17982ad0eb61cac0b7502986622eb27f9c681126d1e9e07b844f0f421e9c3da872d099e3424253814f0ae5335607b86cb132233540508c3b1ae3069c1c4902899ab2efc4ac85ad034e3eec841499181ee297c51c89590b5a0e2450d8ff313212f0e291852d1805246648c8a050bba2b2a29ac039004a14d248cc02b08222b0454e85ad0712283c050891894170e24050844f0f421f7c0d189a0940b1b2c55e4919889e1e843ef85c091c309dc32947ff8cce1b1a1dcc3b913a60ee401588e120e224645fa81ef08222fb467387ff0e9e29040d3822701422eaa48ccaa7077300ac470907103de10441dc89f713de339c3fc87df139618e44d046478d9627a21dcc02b11c241c448c864703de10440868a05077203dc83b8a0b0ace335483a8bc514cb0e24533907f014235c43ac4a0b86621acc5d6893714ca282c5e1507f94ce41fc597507781ee07bc20890770ace41d466a8ce70ff21d5c3ef9083210b06944d0508394722bec83fc1a720f30a2c1584cd588222efc61d8a5f01423cbc2d28cd502e941de0f7893720ee199c67385730ffe053c396816ea0ef0cc43598bad126e29745de8a0b814232aa1dccac708220ee2502c1ef082228145059302a0eb0cc4839c29b068e0ca2505c1ef0d9630ec67387f90fbe295c5dc81a71341281656383b9940a2a7456080a107120ee46734a05941628141c48d3119cd238601a803711c141c648c9071007214d61be836f0a6941c621c91fb03360634837c5d512e3177c1d8402b866a00ac4b8905ea0cb3de4158504d8fd21fac3ae87b9209a0ac282fc28520b7090c828c247209f0174057504d8cba133a822c7b909a140a64d08fd79162113a7e6cbe71c4f1b2c5fd4971850a31bc4b84e1389a2169c2254975834a367a471c49311c5217661c851f181d20b61c4921280d30dd42418438805b00b4034802b805a15f4687868300551f3629189d48edb148c6024069866a1acc1428243048e31bc22c87cd169a19a401b8163065900ae2be8425066a1acc04a9201050a19a41218247064e02ac1a480cb005606f2016c02d0afa1ac442e8069105a25d4016857d0d6236544c38e270ed925d6416802d084a02541428974905b00b42128069012a080441680ca9a1f1acc6874cef86de33ba698c7f90fbe195a677c54b09bd1b462988529180901a6034802d9c263d4c0168e1303de10446ca8dfd1a62312c5ab8c2513d2310c0aa8cef0da134c636689fb186634c45b44f71a45a0c62709c02d1a4633e2016ce13005a3d4a7adcbf90d922fea7a9cbf90d9a2f9a709c02d1b2a384c7a4ce2718961b246264e278d9a1b2c6334e13882237f47098c2513d212ac07b8e270ff21d5c3da84cd0a3a48fc5908f4785e63d32713cc4b0da2310a709c6cd13f630cc07b8ce5108630726fecc491b571b346314d95957a1b345644d5b804a06f26a1c0f5055934ee09285129a67047c7f54d3182aa) (ReplayFast.packedGroup 6 0x131601c84c4a207133c6938656a1fb069c3fc50f99a4e172286ac38911f13d9614584ab1ec936ae5e48c331b56112c5d1465f8952197a860d0c1044543462468596a18307bc43245418a82474285fc4bd07a20dfa85ec485087542ee91485569a4b0a2c0d08d24a173235416a8326a15f189462150a1890a10e284cc383242905a60b480f8a1271b2c6124f59831a3d62842c3031a55112e25584150a560e0c24984cb08961e8c3db5083804600e41d84b018d1e1a2c580508197ce14c45c0507f963e14ac577507785e62c124b0c961151e2aec2958aa492c341dc4b08531150d41de544852f1541302657f852f15d12e5e212846096ef12142ce4325972e0c945bb907697cb3f041934b9797ca30245cb4be5979a2f942948b789813148c2978b82972f2e5c2908c08a0ef2f542928b7ea0e31a3c3458b2ca09b125c24c8a84a08b2adc81ec585156540a613182869faf0ca419580931f813f0e048809306553f0615082a3007537c60468df09f3b03241434f5984c608427a3c6831f8120c6457883111d53a161b784389c2723547094d43894e19746a184e49c270d1c687c303208133e60d082aa99df47e40db48e386de10f22a0c7bf0f9d00ae0158cf90876121c4c885408fa3470c8e383e71e1515060158cf9087a1f44208802d11c64bfa015c02b0af61acc6778cf906622eb430b854099df1f4497f48b18c36343a431c5270a622e1a3e8c7d10056218c62a843b087a121c01c803711621b140b18991199a19c445d48b190c600ac3e88c55087a0dec677486380561f4467c85dd0a83178c2a585408fa31eec4588cf90876121c4c888b119f210f4012802d007206fc058886318b22f2c4308a6b0142069c7ac87d11ea933e662a802a90c7218c3dd4ccda40a0ca4136821090c722c40158c5517fe10ec2438991087a00e40648211006e0cc40b19075240a0a2436587fd14ae2c842d681a710c531563428619180715fc49b486385ea218a53dc67b064d29962948c0291631eec430802b14ca15ec34289370c36185c30c857b096a10445358bcb18b2069c05085ad11620e041c284df14eb15245d24a658f76191c01584b50af615cc34289370c2e053c20887fd0b5a1a1449b86190c361b2c5dc8a57188602840d388b11b3e0e043f484e50e5603d40b945418af612d426f8d6906de018c1d945359f760aca1bec57b096a019403084e4805b185c29a402b94ca1774016837d14ca15040158c550c3229d466684870c822d3401b8a7a999b194c13b8a4117da2c1c5f881a71b3e0bcc0e28e8503d100b61be8619005931562a08aa686fb29942a0802b087610f40648487007200941bd837d06de31540e985dd0bc626440df8aa7090e26442ee8bed175629045838b8117e20e140d381c52101315634086b305361a6433f4bff8c2e10ec21e848719f214d253dc331069209bc0b1832a94cb15047e649918c3633e247cc8f90cad24161c3890511f33f0c3f445a389522ffa2a0c5a30c32185c20888f90a82238e2f188e28a8300ac2d188f90c3210f421d8487240e1a7c30d80c90072009430b81bf06de0dec208899114f629d42f181d314ca069c2a08389217642fc85e90c1210216942eb8c428a83150407b89ca94f7384c07b89ee9323178c4c848f9a5fe168c30d802b0c32185c21d80c9087a00e41088025037e0dbc3dd87fd12b223e46268bcb14d60e240d390bf0b4a42f247cc5ad0d96295c6128bb91642069c255838905161a3c94188f88ffb2efc62c45a38ffa168c4fb48e398aa31245e28c5d11c62e823fec7fd0b4600ac53d802d0bba3332692c2f3055533364f785ad0bc618e42e187e90f7227a44f089c7095633162958387099529ee3fe86810056160449b4a6594ae28d453188e31471264655e8ac1153a2b144718a908ffb168c43047d18b4a31323ddca0515951e9e03283b48b471e9c53287fd0f4e00ac3dd8a75082230c462a8ac7095603dc83f87530eb648a43dc8555099a168c62447bba5fe1e9e01584110fa203dc4c887fd066229ec29a8b4d18de177413b85df14d630d46268ba50956068429584cd0f6e1ec43dd874b24521d741118cdd056207bc3d34a7b80561ff44c887d101ee10446668d251c2616b40d38cc5070e178c5cc8a7b171d384e2088c3b185233944218c109a4b10445268a5719ca210c5244ccd81ee104461a8a6b18b231340d385ad14f7170c25587e10fd248a43dc85550b4613324c8c7d101ee00ac36587fd14ae309425590930bbe2e640d082f90a5e33323fec02b005a349421d47d1805628144c8802d14f610443118487169a14d456085ad0bea1ff43e88acb156e2af48e88843156529ee19886b30ca629ec2df81b915962eb453a85e308a63a1c5078ac514fe2a440d181c5207929ee5658a0b8bba2b024c8c02b012a10ec21e80c9090e31bc01b816319f20cc41ac92228f4f053c144920480571e9c5fa87a713a6264401587a70822282c2d68a7b034e384c05088b1070a3f342f18b809c2718645d54a7b8c362902505c61717d9264655387a7805610443d389f70c321b0456389911416384c5e24a0b8c2e31524c8c61b14cd1e9e2088a0b132229ec3d381a70712268466287e90f4a112c43089e90926178c4e347a78056185c3d389ee9e7b3cf426847a780561b04505899114f6104405087a70706)))) (q (q (ReplayFast.packedGroup 6 0x41944664f359fde0b1c7f64f339e660b1c79a5335a19e17cc87f47818f021bda998c48306ea0f7a995c1b9087e0a4c17e833700c20af2994c89d1d9a1752993c36f21413ebe3088fae8c63120431847758c361dd2992c42d198d4c8e13981d0a64303dc7a646d780ca1b5c0df531f88de1282989d181007603fc15e527786660afa672c2ff052649dc672531182121524271530d890a10da982c67d0ce21452980c34b06c54bf62bf846aa5f331bc3198604a5ef1b1427052f5866e2b3e17e8acea5b716b43f387f525b6170a7f4c6b11fd1472e0328f7499cb0bfc9064ae788f211cc24091ca95cb035c3804ae395c62b9c5728ce515d14bce0bf84ef24554bbe23e8f36a5db11c42798f36a5d711dc1b583c68427084c107819b0c094b9e07485828e0f0104383518582ee044a82ec3530d8d04660bf8118a0b30d9c1f284c907153f8e82c8fe309ea41727d7c5b30c0d24ae2bd892a8f1b1ecc3c6499b859e4612492c8472615222e7a6884799623672354c1a5205900764b486cb00390136374807e803b24fc354804d005200744cd854b021901364cd86a9018a15342a588eb124a222c03c807500e6211c07b804d1c9613d472c404d809a01dc03a8faf03be3e6a7d7c07900ee13d40ef8faea5c71e248ff81128d531aa44b486cb1b16266a354c9690d961aa296fc601087140160aa931a8d53222c802899b0d3201cc014801d021a1aa2802d2e300f201dc03a92e7009a266c0628699115e23ac2a3893f25d625f40e292df20094bae03c807709ea13bc4be81c522214b9e4cd869905e622ba803c2c9058e401a971c69725c3266c3658968a59f15249674d9b9b36176a96fc4ed1ffd4b763f187f71b3e4b6e88d819f03de090a67ec33519f94b661048864a5ab3f9c2ea4cff8c2a33fa969c381081d4b3e1d0891aa59b06f40dd92cb86764b16149923d85fe0af2054c471015145162bf9144931b18844c64d238c02348a696c61d1a59227e19a889e91df184c4774d8f866648f248dc57b1b1d1196036891a88c711943608462a5870fc4022807e89ff022427f52c180ae48ea95ec28101954ad63f185c8a56303dc98552af86761b1a956c06307614aa6091829905794926924922126154a9612582490502085a234c08f012a11a294ec091012a15da090c12105d54a5660c8c490b0a30c2948c11b05d54a3e337867101e500160678004a0ff12ac2674c09981241fa946c4b50972496a945c8850cfa4832944c149025e144a84bc5b7212d4a1e25e837e95330474079496592ca2a6293ec5d306fd49ee0db9277831646d2939c63524c2194a937c1f5044549b603081b6909b225c4268750a4cf0f0460f481b8eba206c3525239874e11aa91ac39b096e1392919c18d246544be04880932409425e30b9234a11f44ac84782211edd3dfe89d9161043a3e2a7bac0952471245635889149eaf3d5c8978f7f043e42927abcf57043608847ba4f579eae087484b4915949a24524c7c89700f6263c417491589762452931c02d087122166ab8884a4c3098c1348606a4bf098c1075157a2ae3e0411090a8a4bb019493183b0909b4a04426821d112524d60258934a4af063410a523d852a0af2665c035199548e61b7803aa46f10f42da836f0ba948d6011803920dd48ce064820e97bf07145ef522d8226003c3ca522b81b6044a912c2850495112e5fd8c4d18ca2e945e5844b1869488e245851aa43b09b410b498f8d5e07044c751e984ea264289ad3cb00f50dee1bd8436a26744cc75d83e722693026604853123d1486e770916103ba43c2906c11f236a3554901c271256d48065bb8576a3fb12241ec51d3a3a629aa8fbc4f509fd47d628e8513064947be2d9861710be182c0c691cca2e73c3c8bd81dd2249452e767916d07ce45ca5ecd0a10aed168e8a585a317b147ae2eb8c9e887731bc21d51e995c62ba42968aeea3cb010403f51e38fda17da4a2c36d2301039e0738e95128a41f28f0c1a103d147760d09306a3b30bac076867ea3af4584859821b2275474e63281f516d547363058635041d28b6517852d1459292e3698a4aa3030a5c14c803a949b0a748e64a33946629542958a3e846708cc1094a4994ae29342c28a4881cf460407351cd853e00ea8e4d0f1216607647704153a34e468c878918523363b848d7906904be175c0bc8152a38f040c15f8297007546de5dc8415184946060f181d51d4d12fe34d84bf053e19fa8bad181210345d484051b58d36492a8c3c11f05c9355e6ab854ea0ff41fc5825181974a2fec2958c4ca2eb14bc2968b988d531aa434b86a722e3048c0a640e7a1ae251476340e581ca039c33f40838312020a620c1c518812a663458c14951b2a642498a8c906320c4445516b8692032a8b3c6c917c540d681a852f0a462e1a81acb7d0a522f426dbcdb7055540c681a8e7107d640c28a9c6490dbd45461b683daa29f0bcc8595119a23208a28a6c6ab2031452e25584ad17a945260c69238a28f149c5e751458c320e742304e139c2625628a0c523181544fe01c81baa27b14ec69f49a9882215524d0c38913522682698cd3122350ad612782b4a26f1e041c551319962133a85dd0bb0ea544b60d3911c8dc31b843f050afa15e312a3c9c7930fd144760d28a0ea23716b42fb51198e9e1faa88bc5af0d261894886c1c50bb1) (q (ReplayFast.packedGroup 6 0x4b240688c6900be4c5c41580ad18f2320410c81871021340634186810d7634026b7c51d17c620ec14089c50cce1984178811f197e258460485111a6a0324341868703ca077c70e828503a206e469e4d358d061a0469a921f0bcd34d634186bf0d021aec1b18c831a03194c2f34c098d06199435f86810d760f4c2f380cb243e49cc1b18bcda7a6194a538c6810d0a1a1c5389077154929c617c86850d0e0bdc5384ab985f20bdc53b49c581ea147417886610cce053428b8907080e258634086850d0e30244b0489b8cd21afc0188093003e023c897889b0109241e33086670a2a145c24486bd0cd234ac1a580cb253a4962140c83b0a3a03d4330866705022714483814d1572101c2648dcf0a2e2f3241dc51d1075241e1b089c5050214743308667120e2f8c67dc3d30a2d2f8e5f1887b0a5a2a3a5f1c6810d0a4e0a483ccfb028a27146e28d010082379c03f86e32536241c1ff8d6e920f37140208de700fe1bac3d786e325361e0c14086830d0234d44838d0d08e2179c32184a50b42167468d49078a3a4bcc6fb835717c6241c6f64d359b8a0a047038d1525d6036c24d91851c2a388c69a8dcb8ada165a6b7c2810d021a149c184c91a1637dc1ab8dda979b1a145e64d01993a169c43d4bcd8b4e2f3267dc145138a3714140851d0d06198434086bb0cce145c1ff85e70ca633ec6ff8c71193a13246808c8d1bee1c643e485a70a65340664e86bd0d0a1aec13a8ccf18d211ac2248baa99f71a0434182810bce1aec3298dc50082379c03f86e3253634046b782c31b960b544c181dd19f5372e330866905de369613989509adf4c8c1ab8dcb1add34066808df706ae36926f3c0d501a636d26e5c6e3253637dc67d81dd1a0135be6d281dd1add27166e286850d021a1c4b089c50d9638426e2c3e11b41260e06d8114850304bc096938d025e04b4644804100ea147434186850d0e373c06a807f0dd21f1c4c18381099214cc2d08dd51b42103c285848912164dfc0658d49050206e26d0c6830d0217aa4c1c12f025a32240208dcf01aa01fc37587af0dc61e0c03a851d0d0a371470e938f023e32fc6d0850b1bce37544c185a116f136863218dcf0cca198435d86671b8e14442388e0325d612846e58441214212149c542818d7e0a041b18da104e207746b5538f9b9e1a14340832507c2379c70e8dc70c8611c497584a51b9616845bb8dd4a71b32241fa8dcea71749cc0655389834a2faa9c3c45719812ae60a6840b1b89282655c81a3141130be0328c2f0769293e0d281a1149d4e161a782750ca63d229c1cbd50d962f32604c2f31811260e34086850d0e258407b898313ce14bc708537f8d061a143438bcf034a2a7a941c6830d0a1a1c5ee81a51541216642c92eaa48308244ac5059a506170270ec6811e9138465bc80f7138538363c1877a9267034497584451265380e975836506de0f1c2388e149bff0ffc6484df782fa48aa6f3c3ff1b892dfe06a92c2951f1a043438a8e801b05ac006483b998620ea4e2c6810d0a1a1c4e28b7e951f2ac43408685151e2f526f1c6810d0a3f326efc48b0a2116a634086850d0e16a44914cbf8cd21afc65f4cc38cc2199c03a80790a2d32fe8978500951f03dc4ed49c5951e03dc4e24ba7875e3242483d24119861a14340832507c221ec41d80db019611b42468485120e16642a88ba702fa044c38c91ff0f163cdc9758df71c2a02a42058c98974f379c6f1836b25d61e144a688fb0836376c2208445198232fa483c6850d020c941f080db01ea043c35d835706b205343298907174e373c70a92eb0f0a1e2494291ff081604546fc82f312b52e9e35e86850d76125c6ef840b08c236a42648ba69bbf0f843248e1d25d6102c3c28dff0efa306e0279058920f1a04342890697c7199c330810f0a2e20ec34086850d7638346618e0717c648ac0be8ddf19060d6460d8e1097c74afc661883b24822f8c43d4cc38d7a199c061929d0b2d2f8e34086850d76032c236848d090a381c7088be31bbe0d6460dcdad0ca619244834be39c06023470886850d020c9406d806d02fa09849648df101a2035c24e8c95198636b404080ad050a241e5f18c1a90f71a1434389d5155203dc5e6483b8d0a1a1c483883b01ee21ea9bec4f309de383218cc28d03ea0c629bdc209041a06ea886c69322194de639b91e0a6ef1f743a95375834a0bcc1458868a6e309c493a81d3032a0efa9b7c4fd13bd001e1388006a1873a741f690c2a6db016c058536b852e0aea8b7c3f122dd4da62bf83a709bd39ce0358e72a6cf096c12b824f21c939ce03680711ce54d9625993638d36047c28b4a238d0a1ac42bd86c68f331b043628246871b0da420e87990719280651181a51401345e2598d168dc312ac2d683890b8210543705361823e0532800c4b320014d7e1378216a6b315fc2735357870a17029aac02523cd2afe0d081a3157d27fe4ff8a79034228524ffc1a5034627fa677c05719dd4d4e021807ea02b074495b82db2499404680a8e6b07da40429a8c03f01454d3e06f8112a69b0664107534b86460de2923c5290d1a0be4352924719f14d1e242856aa68715440b1437386e60eca99fc19915a53eae12e82591f551bf693f86fca67b0dac23b83c8a67700fc03f533981da048a7f6c0211fd9419604580891e7d3fb601b83b2919b) (ReplayFast.packedGroup 6 0x179a6e4c40725663c6c9aa8dc8a76b0d6410d8f1ea5e30d6478f52b3a5660d0a5fec2751332122c01980ca802b0c4c0ae401182fa01b4167800f25924ba497880150391003e007801117f94e869d18f1a996f192465b5399a71e3c829c9c3551e414ace02b8f1903ae4e4a916c7ad0f524afc9164dc9880e37241ec50918c9e18fa6f2c0730195375e045825925912d760f281d91e420b6478d4ae59046375a10dc21b27423c6a10dc1151e6209cc95c8f19028a07847904115a73204b478a93b51e3e051479093a31e36051c796825508fe1c8479283e51e6e1e143c492bb25ae47fc3d6811505860b244e48f231e3a09c493a81d31e32060c10d8b5d256504560398115022e37940be817f01223c8c797827101963cac242909115c94ed69cc847f0e423c940a38f2d1e6e1e248ff81451e424ed416493a8a76b045c0be93a986b23c8a9ccd39909e64ea29d7c27301954eb61f583e91c624ea60a38f2ca74f079c0e782d91e414e962008930a747077471893a183b64e4a9cfc4711e554e7606b8f2aa73701cc6f75399825a3c529cbcee91e394e5671892b903c63c629c9c1451e414e4609981371c620fb4796538f86aa3c8a9c6c1331e414e2e1ff8998a7131bfc27051c1a7123bdc1f591c0a7130f8c1f38f088a133f34281c7bb01ee218227dc50309f619fa283c5070a1249329c1ca6b14ae14b4520537f8a1e19fa6aaca4d1aa9426e34d85149fb742447ed84471e55424622484431e51423684d908d04a6424284dc24f04b2426a9bdc48b0df200e41ef531f89e6045a6efc08b1bbd27164e28e20a62b01941db4801819a2002971c05b02194a0e22191e30be6492e3d5894d0839488e031810ca3c7110c98f5185811e37b4124507781aa0fd4252937300fd401e1408c398d021a143438c39200e147c2938aa4a00f30e43408687200e4a0a61cc6830d0241dc9418523034a30e283bc6830d021a1428f85272711401e2918aba9fcf4c542504fd79dd23b341244f3f81aa4d4c9618d509cd337742328e39802e0f1a71ac2f1200e07ca715c56124a13866357867f063e182a70ac0ef02c113de25684f69c230c1c172493180b2479a2a2c5450b31244e229855f268d1dce04a80930ee5242e48585230a5a24c2485c90b0a4e244a705c4a90a461332701c61d1c0522fe04a808f012602440508f731e7e10540aa88be9c0715fc1d384689bff0e848004ded803e00c40de4de3811e024c58a4de1812a024c0488f910af21b0433c860a9bbf096465e4ddb843e08747d24dc5866244ba1e1c87107851d1693781f523c61d12228c0a108a136fe0478093048e023c00f80930062187c0de82408ec747743b1926e844308846df8e35043638ea6dfc21d043e3a4a6c4cde11cd135be75185f31d6d0f360bb80df09ea4b8c1e64d659902024c0488d009a6b024c048833506553406198832a9987024c04883331ac9088671c8e9104423ae247fc8ff055d0a9601c80370549326630d8bac991b040408e853f029931d62bf83a71fce34b21e5c2490796092a634c33517ee08145f24bf78076057c7eb42a38b6600dc10482a319fe1064196848702be10da547c093012a10624fcc209066a241e0578248910f16dc0d58d2c8b5328746c7806126f50bd6774889d0c0d031e44380c70d021a1454782f517ee03dc4fc42f5920e221c341868105ea150c2f742f585020bd406389070b520bc435f8e211b72330c3248c691c552a3e34086871595221e48380c70b520bd417886bf0d021aec3438653151e221c634c36304ea320c065848b19312a3e6f180f70d022182483c0c7151d21ee2138604818f21ec63486bf05ea0bc41b186610cd2031c925811f069601dc48386bd0cc61a04342866718ea0244018801f005e00cc04a80c30ed635e46ab4c758cc219a4178924b00ee047c17a86bb019632343298c74818f31a417a86830d021aec06386230ca617ba653c091019532663308667131520c633486bf0d76024c047912f048e0212063c87b18d21afc17a82f106c619a43438831018e024404980c111bd031e17a86bf05e20d8c06380cb04e209d46c481db1b7d031e14086610cce031c64c8e2b1906377a64cc2f50262051c6468ca703ce36fa646c0c70cc2199c6419222990321c40424c758d061a042f74c6998d2150c43d4c6985ea0a046dc887b0cc2199c0f38ca1025a101c28b487b8d9621ea5f1c6cb14ed26ce06d817f022520ae09882e885eb0d6441582f105021a0c33086690d0e0bd4098812d194226cc1548d5d1c0a048c57ececd05cd27161f58e0a93670bc433086690d0e26cc53982e703ca3b346ae49b38d021a1c44dc2f715610bd617886610cd21a0434382e905ea2ac417b8a7285eb19a4178866105d21a0434282f505e62c4217ac2f515fa03dc4d9482b86b20bc43348d2b05e20a043308667113620ac02089611c42330c06a89c507c201fc3718783181214447058d35090a4bac70c49c58d061a0434385ef050a06e40f28d5c905720ac4b0c6830d02150c2f5483b806a0582415c89b0d06198434086671942330c09685170a2a1224203921f0bdd0a0633086670a3a20ec14082f117c62714096811f197e25841f08c090a22103c69a846d090a16542468d1d1a020d646b78c8d193a325464c8ca718ea09840bc8071011a4bac3c292bb25ae))) (q (ReplayFast.packedGroup 6 0x2478a817f09ea094406c8133001e4ba20afd3a31e3e002478a82cd272502f69d18f1f00123c540bf80031e4e13d412880d904d204cc6ee80151e2e00dc01a808b011a3c7479484870c02085c0af8b4c809b11f48fb4015805e005478f804d00524e740ff80ca802b02f479880151e36002478a81770112000c793825101b200bc134813303fe37947188f2b03be11c479081c9197907fe05e8f3100123c540bb808900063c9c036825108da121c24687031e523cbc795878b06d613d49d683c6809b4e7405e8f31002a3c6c0048f1500063c9c13a8f23059e4e7c02640bd8266005478d80bd27463c7a05ec0091e2a005478d939901790726167938e817b000c05e8f26802b00d400a939d11323c7a00ac1c9006a005402641c980063c9c014802f08da11fc9d78f30817b11fc026c0091e2a02240bb80d904a232f2001cf2b006e07241ec83e100123c54014802f277a013479781151c62000c05e817d02ee3c8c78b890f1e3e0ffc79292c30dd61ebc0ff84a1088225ec7ed41ff8c8619246458f30800700dc0e483df0012045471893bd09d23c5406c8113000647fc23a86e91e624b0c9c58f24809b4ef40048f1502fe11cc9da8003806e07241ec83e107be13a40048f1504a203640898ddd23fe000c02641c980123c5412880d908da12242418f2f1e523cac0bf808d277a377479593bd00123c54036846d09123cbc0bf825109063ca404687950dc600dc27484ef07b63cb41fe84051e4a4b0c7184083a73a4b0c6528f2480334ba400ac2c3039d002600480151e6209a478f82731e3607740ed938d1c61005600480191e3e099478d806f002a03a478b808904a2020c3a081332659020e0748f170012006478f82671e46098c78e831304ca3c6c0c480150192094406c803725ae4a640ff815d0be217cc2a88b4d1e5100669d18f1b022a38c401a93a6802b002406480e91e2e00a401781791e46045448782711c623c7c0ee8f1a801300247918d931e364e8c97840099b263c6c03780e91e2e0224075825101b200d419e8179001204cc0e4929f002a11b4245848d090e1c0c7938f2f1e52105c2a9894306d60c4c00c8420802b072494f8009026603a478b8179067a364c78d80ed01d6036401b80350b261cc40418f290bfa08448f98f1d0aa20052041c03700121cc41e48f27026603a478b808904a205e46c98f1b00de03ac07685930e06105c1b5864100de32b465585f108421544286867f0bfe020a286c50d0b3d1cc6004813301d23c5c044825102f2364c78d806f006e03ac07685930e06105c0e4929f067a036401a8cad19563cbc3988f290aa6250c1898f1d042217fc2f8867f08420dac793850f21211cc678b85fd0c632d3421c857d0ae517f603785f10c02020e0418f1c8b2732b465585931e5e11f423c8f271e5242442fe937e8b270f249cf8f268793142c84841c9826603a478b81791b263c6c037808904a2164c9aa8f2f1e5611c42378f271e52142c9984009801204ce9de8f2a803317c41088f1c80133cc408e80e91e2e022412881791b263c6c03787410e06105c98787db006e002479780190bae3c9c99883db1e520ffc795855311f63c9200cc2510c6217c439840099b263c6c03780e91e2e022412881790e824b2495d930f0e6600dc6548f270bae002479082c70392075c0ef80191e3238c41e483e103f100266c98f1b0bae01bc0748f17011209440bc92c90dce4aec0999391001238c23a0c0eb01d2120423f847b1e5e3c9c794920926611cc60748f1702f20cf46c98f1b00de03ac01a82111e3a062418987310e820b1c4088f21043204cc71881d91e320c2466547418112094406c874125ae4a7c996815d08fe11ec2a88f27240e3ca2108c2171e760842398c9790e624d245794d938236364a128c251049a492e01a92b69b2700d40e942519e36094478f825d275117f624385fd1b25383e22085189bd701e41f085a1277a05fc0bd81811e2a3c5c791809125861bac3d7935d0906243c78f812f03ce3c823d5c06b08e64ef49e044fb8f5632b465585071e5e06540cb84fb1e5a168479881931e3a096c0458475277a00e40118e0f07b232941f084071e4a38c4035924b1bd612ec926850f1e2a05fc9e0524b88ea3ca47ed935d0be60da49254e0f9e623c7424183d31e5218342f98e0f23ce38c2707c5a107ea2e4a3d5c03907be4cc484883db08da12247948f311e5e1eac78d81931e3a17cc201840707fe3cb47188f251c1e16841b4924b101d1eae2448f2f08da100c20383ff1e5a38c47928e0f0b420da440787ab03b2253478c841d031a17cc78e5399859a0b3c9cc53c388ea0984964535da77a3ca47ed846f093d1c6638c818127511c661f593bd08fe01c412d808b0b261c0c8ff878b26ba175c78d8e8705861c6478a84f51c7204629aec08b04b611fc03893bd26b9119623283c6a7834b2437392c2a77b03549da53bb8c021902004c07f00120f2264bc3e3192d4ee60cc8216a76b0454718535588e63caa98fc22b050d4ace16181d2a123122c1ef4f3789e605247964dc98676490a38cc2651d9a07445ae8f18843711bc1b4841c822b37247938115276a3cc4791821b1e3e0d84390826916523c840a38f251e5a4acc78d82c7025a3c54279817d263e1c643c58f3708da4242959c3390c9e3a1c7eb923f0c3e) (q (ReplayFast.packedGroup 6 0xaec33886ac95e70d1c14d8d2a802318440084ae5823e49943018a4d24f52a2e1488808950f339497a4a8588e212823c0c04b07161e040524a75860e3dea416c51f105927860dc81bd0c364cda4bdd07d21520b3c7f7497990863d224a2c69f1e9123be1468db689f316cc0ff861d002223bc02e84f8928701e44a248c79dea11147794899813e40ca40ac097043a423a408ca8b0fb32a141c48a86813303dc04c47a586120efa3d0c3091b1d1e7e28c840e8e7711e439d471383121c4c408479d868a4f4c19347478c2a261a3a0c3390c36288a2facd130362098a2a0c05b015d113622685410a9614fc60f4541889a15fc2a0854b1795150622685410a9629d22a0c5f5089a15ec2a043018602490a2a0c51d0e82152c61a8c61082a1614256854124891d062a58c4c8beb11342a58c64889b1a7c97f857b0afe113436591b6889b231c22686cb0a922e6229ac1a50a6911362bf844d089f1b2c5dc444d89b2147436586c1089a12546258741187616b41c293570fc21fa43f687a50bea113c31180a10ca60a1452b4741889a1254625896d12d2310c34585af0e82295c4a18abd1322188c17c85f50fb21a923a0c68b12da25a436286c101421d1c55e92c506ba2c840cf82f70e823f623a3c68b05f20684352881310321d1c3aa8741044e477459085fb83de25645ab444d8d3e3d24621879f0d1616bc52b80a1089a1e843ce88150fda1a942fd82f103ea2d5c6c787f785f22af23cfc899187625b44b48943157a0a14621868b0b5e1e7c40982f90d491e7e36286c10f3e1fdc22685fb012e07bc123494383620d72463c9f710c215fc4e5857b13c210544f4851d0a8e14f44e389dd095a16148e887cf0f7e49144f94899870a16b4463935686bb1b04362835d1aea0afa44ac4c30982476a437c687230244d433f46f38c16092424386f29067184c41948258072083c10a826f11511c0e0d287030565202e763915f07e245623edc035004206ea3d5d1190b851d1630a8209066a09223a0c7f302ce07148868d7103d11cf63578d8c8c6b18d439e47359b321cd22e0c3890b811cce1d488248e630cdc6b04719866e4bd403092c48e073de42e2460380c2015c0a645ff85260bfc8da45fd866e0a4c97a82fd15fa0d8a2f2c46b08ce0dbc5a64019812a00622cbc6c306c5164e2c28c1c8ac319bc33e82e88a1b1a0c4374507850a0d8a27dd1c107e23bfa210c33102c1105e2d985e486e7183c42f83730c09101614681a7063207d4325816b05610f262599368871b14fc69f435d87360eb426e91c685c31ac42be82db8d0e4aba135c39d26b1098e30f85d484a31c2407d42118c2a082430541ff885a2c22085c1af02160afa0e4c67b0cda0b9a099c6250b5e1d1208cc45711c5045e0718162822b0cdc96240838c6e18fc243860a80530a5493b40038106000c9d040158ac2058a001c1151c62020c9ce81c9049a09cc798826b1e3a3cac0148f2703c63c6413b800308ea022c0f38f21002a1aac2f585ed0c2e194a014c0031e5607241358f1d04e63cc40648083273a04547188ca51e4a36040998f288007020c0e4824d04d63c74795808b018200a47938003022d00a608a8e31023200a479741179e4a0454718808303ce3c840e482731e620f840f18f191e5611d4064806b06ce2e3416c8f15022e4aec1e384e909ea1674797400380ee04547188003195a32ac0f181e71e323c840c58b8d05b601942e98c2b15c9072604181152729020e0418f1e8307098c98f415f93924c6412441338be611ec02283f11fb60da41c692830b7e31ca041c0831e36045471881df06c23c8208cc3ff1e4a100c79681151c6237ac3d540839e563ba478e81191e62096c132895101063c9c08a8e3108da4ef438c8f2f090a3ca41b581151c623b3478c804304ca4adc0c18e871dd201ac6568cab12b22d740f28f151e420d7480a81571e2d04663278b2906723f5c30a8636810709940418f2a81e3493495b408392a2122c27d92b680531224014826512a100a62448cad19563c7c01483df09d2142c2838f1501061b8c94d80f0822f4ef4138826b04e63c8c78e8f3102fa022c9e140f1839e4adc1618271022e05f4791402980523cb41fa93bd00720d941b683751e4a3ca42378ee90df23c747988649250500a62018dc0802b3cb41f692a1171a3c8c16c8f1509e605f473440118b661752007c36d2715002603988948007000c793939f00123cc400a8f1b001e3cbc014802f022a47c471881dd1e3d002608c8f1f01e2002478a80151e3604cc12880031e4e175c00893a8823300549d040f180063c9c0048f15002a3c6c08a8e3103be3cdc7904019890a032a00ad24b04d63c74045825104ca3c7c9ce80091e2a01b41388f2302fa1c0c20b82731e6203240078f2f002a3c5c0018f27003213a405e85971e5215444054019a496099478f939d00123c541388f2302fa09ac78e808b04a2036401a8018817b12146e5400f806a003c78d80bd04e24acc0078f1b017a09c40048f1502fe000c79384f5002a3c5c07880ef04a2036401a8cad195604cc974808b011a3c74794832310fe074c30182e10cfd02f679180031e4e03640048f15017a046495f800f1e3605fc03681331bae4e5a05ec00f1e360b0c01a81ce801f002478a800f059e057c791400f80063c9c05e8f310bae) (ReplayFast.packedGroup 6 0xb34420415f995a47b209ac52f0a5a28ba079c1a32239028e02c83b680e7053c051826d04ea01cc2dc84350c1901ce0a780a304da09d47d780c90272051c0a280730d82183c079859d1efa3d22079c5730cde1ab42f3407384da09d47d780c1028e04b403986b1026a181c30485630cf619b42dd80f30d5a00ec04085ea8147051c0968139028a01cc1ac835302be028c9cd80cb006602547c88de10d821674305881f11c9028e219834f014615dc2bc86c1091a1824302867b0cda16e4079816905d5028e21980730cf2130c26084fb02d2028c360860a82d3064c3f891fb0c2a014c664415f80e641d40af81690cde19e433e84c309821ab479388df041a47ec02c808100ae00442f74169886615dc2bc86c1091a181432986090cf619b40cd85b901e61ab48fd8081082d057e065815f11b602546f088310d821574338867b1c31057e1a480cb11b619f494e413584ea09b4681905c822311d465b40d39bb6000a051c0c3086615d42bb8c830cf21832002c337000901d602380cf043a034a002cfcb1b1e057c3cd906701ba01d4153924305820af4280818f053200148af93171c364c647c4913921de011c0b5818900de094c0518edf02220d9401d8065231e0d9c8cc81230a0a1c1c8d3411181ba02240b440a39f96057c6c7879b20ce022406e924305820af4280800522be4c5c7c4816b263243bc70d9139031201bc0518299031e19c433e8075054e373c6e8805703f23c6c09a84b106ca469c31d8111231d028e0238075043206bc8c083650daa1bc40518253819a1202002c2c102be490c002918324ea43bc0ee848081a703740b58c7a800b0b047e58d8f02be1e6c83380dd01120a9c129817901a60b5c7c4804702d6033c00291390fe2385c877826f00de46ac07c87050e120d043ca8cd10de2056c23f91a1014a1544707919881a70af416092431b1e057c7e58b35035e1e6c833850101a612060968ede81a705e412980dd01120a9c035804101a601fc37186e50f2a4a1407c813102d6469c7c4895b231e413c4a18457233211dc8d0415f9b1e3f2c80f815f0902457c19b924305820af416b8219045e385489b913920ce469c0a38edf0e2a1c4c5c690ee8e2b460c93a81dd21dd12060af93170901057e0af8481866e0b020afcfcb1f12011c80f80db1b1e0a9c240821906760af414c816120ce05ac0af915f019e31ea0afcd8f09020cec15e829902c2419c9218219203e08e4115815f227243bc1ac8713230512067e58f89008e407c06d82a70902457c76690ef06b2460c38a8711250a03e40b590670e5e34da240cfcb1f12011c043901f1b1e0a9c06791cd031a1fc470b8ad304de43bc1269183235605f4167848120ce05ac06d8b6715bd12067e5901f01b6363c9288cbd08f612048ec51cd9f123f2c6c782a7227247340b5906702c203bc69b51d9a35215b48d051cd843a033c7e58047203e036c63d513781b60a9c02e808f239a01cc968885118fe0cec0d483e108824c4c1b28391231e013c4ad84c9226e1c328e6c51d1273043c49c41118112013c4ad870506821b3c088818921dd044693a89c92306044489c4b3586760b041f08b3503f23b7a59ac33b057a0b040d792431b1e140459a8131234d2cd61f683f32332250c8c748298116093c964473786a22cd497541ed8e6e07b20abc1570dfe38ac270446788ce20a4230478d8c9e3eba1fbc521242a1e341fb51c58b564d5a8e0d3690cf234b23e0c525095a16143e051bd8a9209aa8ddc5491b2146de259853f09bd179636286c30bc94526259853f09be44b67908d1722330db48fe438d89660e3429f8f211e520db426f50a9949a00ec2dd891ea0df121c21b5065806e00940864cada3fa2392568c36d1e4129b60aa92b1244232b24d8ca6d136203dc56850599506270407b8b44a02b48449114fdb8cf62d7212cc25d04b24332658ccb105613f6633886690cee19f49dc4fd78d961b2460340eb81d6048a7bcc1610aed3cde30790910c092f1e3668bc69e6314fc2a483da9e5f16b482c4f2d8d96302a795c69516653ca6080810700753c9e30792f8800b05e4002435188ee0d4210dc443043535862a48d608e8f1abc3a34c9788e2325a170c62105c13c96117914882170cec085484da52e2132791c0cd26751dd614287749e4314fc9b24f1f89da4bba6a7c53b1a9d259634f89649c63186c7184f1d810e419278dc07325813c6614f91d89e2f0ce49524f158c1e473277ec61720dd3bd6153912c931f1acc4c74ef18c1e49ca718c33924492e5e2be8b969bd718646374de586da0ddc27247778eee48aa481c6050c16122c4814dd7837206f40c687989b97018491d4db782ee4d3a6ccc21d26a10056071801495ab15b48f944fb8cde2b521f2c4fb23820fb41f483e51de913ee27d8d9907e60fbc77e4d99a3760fd477844fb89f646f2186c30d2331364e13881d08f271e4c8e74d8d8d2a0f042d581c50bb535d620189989ae3186c14289e12449358608383a309c534fe1c984de9a5716ac88644fb89f64712283c3390a0d339607b84d0995b03dc0b74cab8b863de46154c6798c2319c3128c648ee31dc49a0811099530bfc9898105248518fe305860504de18fa652c57f09bd31ce66589a4854b0a9405d4c2b851a0ac25aec2e905d609c407845cf8b9e17a257ec3370616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d4913523da30635a291dc62104a548961468cb0a4431b2c590521f9eaa0d8a132cee904c903b607682e89eb71a7c7ad52178526042491e4265a56e099412152098d061abc2d984bea3ef3ba437c860699f7150c67d51f197ce149c5eb47cd8f9a273a8f6d0a10055476e07f8f38995306b465443c98a7e0f228ecc5b502bd475601c8025037547363658c42a397158407851c7925612148c1518d824a0b92109c2130c11218e4318b92a30712d42bd8f7901c615da6b8c3391ae111362268802a3031a1433f86b709c145de34286b1096a19fa8b5c8b91099451e0a4813105d52f768a38bdc869b0b9c175834d2761139e19c8248872f15fc1d484e109be0e5c79443a98afe12dc79a8f290752139a84ac243212a091a80bc6af202d3e1e7c3930aa26f0a7c9484cb1895203dc65884cc85ff0cec14992cb05fe447640b82baa2374c745d2510d8c323fa285dc4350c0942a60b588fca14707d47b8509580ba06f2822c19904292dce0e28b72a03f0a2c8164f71882a12b40aa8f710ab500a601488028e4b1c942ad4f8782aa42ea721c7e10fda446a70cce1912ef25dc22284431f0525de8c684491f0d231e4638977088611247214e199f124684223918e9793403c7f781e31cd90ade15b8e188053058c08b87db0051007600e8bc8903f007440f4ca7803a329a261c01d09852d9e00e8b668c77007431d4481803a1202004c01d00110e3600e838ca02f00748544dcb803a372a794c01d1e51240e00e890295cb00745724ca9803a32a244ac01d112917d600e85f48033007400c435d803a0d72437c01d10dd18d600e863497fb00745fe5013803a472a805c01d2755355600e8d54981300746044c69803a31a2689c01d1a252f9600e8be49fe3007495e4fd9803a4c4a7bac01d1ee9245600e89149f8300748b54fb1803a46027c8c01d238d293600e8a4c9eef00747e04f73803a4d6a6f7c01d1bdd243e00e890e999f00746674c83803a320a7aac01d243d205e00e88169e7300748ed40cb803a032a01dc01d00753cd600e91d49e631fbc88642db8c420b6a78dc0690af10de61bc85749d27079c7554cc98c42261a574c6cb15d12fde7da8cc90fd5131601a84c486371a0c5fb866f06352fde00e842d0b662c24106932514f6485c18e83ab07322fda53dc01d264a347c216860f0646320c30444e5841229ec10840b1875a2574272405b81623afc02d84e49cd302c475f805d0021322e64583232649322e309842d1916182244ccd1f0cf2226218dc01d151e16cc3cb831b09f122662be842d03fe4d2c2ba431b83fe0eac106831b1131379633f8235803a08d263ec53f1ad11e5e2be879694d30e5c6524995864649424bec50f07bd029e27a80a6918f231c71f497b87ce44120b4c97b02d23cd47f8496986ce0e2a49fc61904a523ae53482be915f07940ef908a818b075463e40799caa3a0c71e8ed91dba104c77140778c3234e200ec01d132a178c970401da5c200747d88969018a1694475884300f201dc457897d127e07141e0910e803b210c00e4ddf814208a24cac9690d9a26526b1c57b1ac52b5e2a8843694d319f427240b9817201fa488c4f500251fee0ed8e928bdf186c16d450183c63aca226c4b514d10c560fa83150fc100262f787fb0cfa0cdc08483090e62113400484e4889b01942e984b080130c2456b810900120cdc92187fb06b219c445d86c1270900262f7800902121fec33e82990cf60cdc1848ddf0e622b5c1b1850124be472c27286c11652181c226450182121cc43fd867d0ce222ec00485490a0217bc14c867b122217ac2e9837f23b5244600481090ff619f4338867b0cee0c2456b86851e6237943608e0f089917be3fd8671117600242a481090e6206c42f54501801215243fd867111760cdc084830924862b5c042885510e217ba004c7fb0cfa0cdc084830924862b5c271800912221404390814c9223042439887fb0cfa138c0328309053219c445d83371bbe244401d839b0bd5386603284b09c1f1814305826f269937d61368fd89bc303241a749119ac24c4c1c989109bbf0a5c3fd4a7785220a3453b43f98b560fe237dc6fb05a5015602a91e69413293c5044ddb8552340a54ac5f322b920464088aa307062a52681d045157933466688f8901ae3dda668c0cf01a2457a664c74f24dd32d605080028ad3015c65a91e688cb339407b8cb0802739a4009846486f715a4242837a865f0cbc92d4cb5827232d23f9c0db0fe532f619a8326996f19dc1744cb583162e3402b92cd2406045418181b70a0e32b62f08f4898f7022c043808d1ee52f268ea84e488ff0d9c23f4bbb89e613bc8bb404d8112013223fc07108fe4b1a5d4c5790b012d9e79484e296a7402c80b85f320252cd63648bc891331ac444c4911a3aa4c4244cc67f0987130c260803a813f027c44c8f39089240e246dc04702d637d23f9c17d1bbd17164d292230ba90fe63f387910fe617141fc81d90bb5214e183869910a5210622e8cc0906308442438cfe865f058c19741c18fe207041734821890e4b7a053cc97196a029a40fc09312211c5604488208e2713bc6db432186423852383cb7317520e1c5dd46d595d22c6c1e08b0a8c774eac38d460da12a3d5410e90a28abb16145c544818b7216ec7944417a6661a92129c68516a5066e198832682d3) (ReplayFast.packedGroup 6 0x532744c1b10bd139f689f83b49cc70c2408a8293265604ac1754dfda63249d41b1404d809a37f224ec1f9093939767bf9021235a3e2c8cd91a7014e4642026c945009926162559102845708ac7ac449d82720b02026cf49093a0bc44c2804c9c930b8408b4985866e07e44c24e4183ce07940ef907a92af3a6474e83e31d2d0b6e16d8eb0809b0cdc24e82f1009a213e160884d827a2bf2413cb8f0aba2e623cccba30e1f1b345cc46d5909e3ed216dceab07c63ab20c1c70f1daa17cc75c407d875e0b6c22e8798809b17a40da81ad0362174c2df849d05e20cdc42693171d9a39041ac8ec303062ca4143886501820324126872f12ae16747ec83dd006e048c03e813d009a077c893912921fe445480491230b420b2436a404d9c9239f47468f0d1e063c4c068804c80fb0d9403e81df1eda442c89180cd0892209a03eceef1cc639247628e7d1d6e3a340b5807c9c833b3498b85e90362174c1788337054e0d640c18b29050e2194064824d0e5e0f742ce9031026204f406fc0df12f7077c464c8c907e20fac88048c992f6443a3b3cf6707e23d8a01fc041007e000a06fccb91ce63c745c38e4101be1d3406882fb0eca1d9c3ca88c908ea3c0a3a6cee7058e0b341f1902681bf1d3473b8e891dd639740b580de9c8338fc72283e31c812e1e71b8eb101a24652426c5e9035a1274178833706c6480c4268b870c6e255c0f381df21c92e1e31b89571daa076c75b484d866e127417885e9035a0d8c9018ec30ba206c40da80ad109a2eb490585d3170e3c4415c813d206218dc06488df022e159c0f381df1097432c42590dc9e230cdc1788ec306c62b646f083dd03ce077c8a583f121b13b0e91f82930d32451a5c3c5e90ba20cdc24e82f106c606c40da80ad109a2eb490581ad2406174c5c382b9027a18dc81880c911be045c2b38ef311660fbc7618f110be63c1a818c3dd07c92e1e19b82f106c60a9c56c82bd064203ac1a78b7d1bc209341ee9031170e03448ca81db1d920f8c76551959cce39fc756804d1d6940c671b81db1c75255e4ab8ba29adf35bc7574efb9d6e09847544ef39d7a3bec2f98ef29dcf40c41648ee69e0b018c03282c0970f3b3c7448ec100ea39724c2cafd02820b02464c3e308e240c44c28ef891673c3478285f31d81229e47988a707c622ca186c30d170e232476f506da35646842f991389d373a6c76f83e91db53a6e1f68e9aa04b18741294fd58d9a302a7e8c6cd1641164e2c98c4a9f1f19ec1bf4dc1a5ae464263bcb7521aa2e6a602c1a317ed2e4e3ee87b0893b3d241848337093a362c3388637057a04e45c990af235e3b945cc83f307da46548a8919e97271274366833706122bf46c58671057a04e45d18309172631dc2e985e8972714ac2928bd2893b4b2c24e89e90c6e127418489fb270246ac24c89c6932f1b345d145938b2630ca24ec309066e18dc24e90af132e04f41b18ad905823f4498b872f1f1e05ac8364997893a18dc4cb8309215e37841ee919f17320c2409e81471dca0fac002449d893a265e09e8ad8893b18dc1848337132e2e4c602813d06c61cbc16081310bd206c414380050192093424c849d07ba255c812906d233e01348d84c059bc20f7418486370bd230140a3835912ae4dc4772916503ba43d25c9c309066e17a409e81470582174c0d88ba3000a37041b1828701920f745c94dc19bc20f74602c309066e04f40a382c1000a174c5c9c30d170f3f541f18ed8932f37042ce80c30192265c2f44b7d9bc216724cbc309066e04f415e82c1003219f433d829924fa3ce2441c0091086220c5c38b7d0a3e2e4a441c883132e1484602488391062f8296bcee107ce466a96ac38721f22892965c13d02294b1e3668c48910f344c526891e803b31d470183a70afe1874235805d003a221c05652c58916144a961c1df0bb54b067018c751a5a04040838d12a57b1754959c67909c54ac632c84cea4f7024c04782488e5f1cbc93d52918a7e12cc65251858c36024c8c252358af637fa7c8c6c50d864b52475d23511d60eb47c8528d9a4a2902940cedd1dca17cc75d4a9f81aa01fa291c523153e149c5504f2b866a44bc7958f288753380c44383a926d148b6998840ea38f0cd4795c2a1040a2f6608b9204925712d45ec892a820706c41d081029beb06943fc4d999f620aea69ad1f300552a2e74393230ca517d693a89c910c9042e2558a8a82070cec08185f504c619ec0854c69805e4a423cbc6b10f2d236e06888da97cb1a347954a33819a3662272c33509c90b7618f8df481d70b7407546f38de6181a29ac2f90a691dc6036922c8223095408840df81be1dc240ac277102928b6946938893f318544fc4855a5024cfa09ac135146517d642a85f4939b34d463447cd9f862f9209aca2d026a14c451d452d8f9a14b429389cca307460c21c86ff238d4abe03183b6a54308744004aa981ee382a291c52d0a462aa294fc53b1a8d34fe79a854909c2152469f8f28a3e316648d64bd18a5a149c5e85141a3e214b48a050518672186c8288774a5230cd401b802117ca0804065511d852a44746c74bdd822e200a5e1cbc317b905d63478174a5072fc42968c4280530a540144321864249ee37f82bca4ef2c842968b06a4e704147d8524d8a92246a925c0a11e95489e1a2905a9e7b03dc79e42918522)) (q (ReplayFast.packedGroup 6 0x3ae74f90c707d64312053c063076901368b79178800f0c2419b849d000d003610f8eb2800f0c2419b8687001a029c97a83bf0cfa19dc338804d06c60c942a780070fd9013618480a7143a013497a8c81066e0b0408283bf052e3f6414c800d0ca2193c0e5825d06b20584075832502a6250c7df85ea82a71d941f2836f02a6077c0eb8e9e84bb00342a74259a4863a32053c00d066e0c24053854f064a0d8c93887ec814f00341848337014e490c2a78e8c81d7049407540a7824a029c766800d061203ae1ac813d064a0b941638ae915dd029e026828501fe0a0c67980a706b221940b040a7801a0134766828500c201f4053865113be22e469c80eb05720cdc4018c81262e118c7aa8581091215e444a85ea843f441c1f8911e830b0fc487740eb8612049406fc35905c9029e026828500c201f4006854f07c901f62e98e7c801b0c2419b800d109d006e83e8f5f043e4332006c00d1742013419b85dd00fa0c240068883014e0d8c06f84b1004a0f6c1808dfd1b4e03ac15b867d15b20c84640920b05b60c345be8de10c62402c00d81df03b639ac7658ed51da63a042eb83cc81bf018409e843f0fd901f60068883009a177403e88a0814f003402685dd06120cdc15382850ca2193c98b8ecd05061f6c67980a715b2369c18084b106b2320433882b7004a487c35683db026205845d0869f05b60c3412e80df0a8a12145cb86d512f6231c57c40a7809a0a1400685dd00c206ec73e803907b62e8409e83e4801b01342ee83090c860cdc006851d1b5e362c6fe86711b4e01840c28363024a09640dd8e7d125a49e4018803907b60b2c17d8c83201611b42438463014e111c0ed81dd1d7638f4463821d1455111e2238cd122be44ac8ac915b201e45748b191e304ae13cc0bf8770888f118c0ef8e6b118e0b3457040a788c6029c86f90d921b63fdc86e844309e62dba17dc5dd05f6060c329861910e611b423f81db03ba3b6c7728ed91c7a111c76f447f88fe077c659915922b647ac8b2447f9d923b3c7658ed51c76111e22485d70e0d060e0c181db03ba4a020c1c18322562a548b2418383be060a17dce730c860bec329861910e642842368447014f029c0f390e91ebe433487784492541029e7558e371d6a3ac47568e671d4608740534447a1be43647528f5d1fee432c87180d50b421124043936702fe1b7a17dcd6f1096079c8748f5f219a43b422392a0859714741f2425b87e60fb48c54259866e0c241b1851d1b1619c46d381250cda19bc6d785dd10e2186c40b82cb019231bc17d81ef1322188c712881f06fe0e046988b9b1d3609640ed851d20222eec1668b0c84b3096475883e91d5909661f683f5221d061619b851d1b1619c46d38061061236bc6fe819f0bba09dc142864f262e0d640dd8e7d125a04946b2921f10ca00e437f83db1e3a0f94459825904ba1b5412d8485197211fc16790191e66408c7f2901b030a0334736425b88c641b44bb8b7284b314741f2846d04b6439c7af8ff91d4e43ac12c80cd09e605f4009425b8a3a0f9423688e90c7a121465c8e3504b63bec5c3425b84b60b247998fe110723ff47ff80cd04c2061212dd0cf21fe096c48848e9a66a0b2441c85f31fe900360cf804d0bba0c2419b800d1b5e362c6fe86711b4e018445081bb1cfa24b4092803907b623a43f6d21b0fda3acc0f390e091d309dc1ac83e510ca22cc163c8e9058e266c81042c7859a0b1c81548e99b4643ea450c3371b1619c46d3866d0cde0c246d78dfd0bba086414288710c36141c40b82cb019231bc17d8f25132238941bf83af088222847598f690eca2002450d21b0fdb076c0ef8ed08ecb3acc88883eb223d0bee82d8e4911bd0b2e4388075a0162642006c04d0bba1a7c1848337054e1a9c03e87db1cc637f409e8ad91b4e12c492b867d056e009402e83db001a0d8c098816116fa0d3c6f0863104ea15e4165882711420bec7d990e320a63dac03a90d285970b2c474874d03ba39547418ebb00ea38f23a6d15b22b20f9c76342cb85960bee0ed8e0916a60b3417d876525362b7c7f18982859735bc0f390d907ce436a006c04d066e177403e8309027a12c401283db00ba00f46d382b7051219dc56c92570d4e398c6408dfd0fb6067c15382770ca2193c1ac8d39243e11b4098816113421d34459800d000a0b2c3f691891f0245fc76b917d019a47aa3f6c2cb059e45347368f3321523f9223fd1891f0245fc76b917d019a175c23f42cba1d23d7c75390a92095003636a82cb090a18f499a82c91e663f8441c8ff5001a400a165c46d091e10441658b808dab0b3416381df1cdd0b2e5cd8e35197216b47da86d50fc21fb4673825b170e244416586d909522e2a488cf611ff643dc066891083e738d40f99023059e43ca459ca1115d62fdc566474d8d3e0b6c186825d01be15142428b9712f63bcc4598af50e9a0e1c583425d84ae097c12e9142934336245718b8118ee12a45c289a116dd2b8e2be84630a8a209c2088fcf1c6a2b8a6c4c69f05b60c346c480df090a25ec77988b307c639626c4cfab04ae097c8a14af59b12231c1668af480fb0c240268337050a21c40d481af0c36141c09e8fd91b4e19f433b867b05ba3264828807d048e11644c88e2506fd3ade1848b9f866e1272464d035182e2fcc2908b9e85b7232416d4e8da552) (q (ReplayFast.packedGroup 6 0x3d223bbc17f0eed2bae3578de495d31e7c79b840e846f187411b4197832e344c06092b695cf1a1c5e04ae39b0226643044ae18a7e351a56fc8371d5a075476547438afa1d0a56ccbbd184e10546294ad3a5a634c207fc0ff020a00ea566ce431f692a562c28940839b47e40e64a5596aa2d0c28f8b4a94571a4c0e28d9b12c528469579315057d1066208841893cf28fc523851f14a9274618485069343177c002499b8952147c86a498b839e2e349b5497b8b5a4b74798485d90ba2faa4bbca4701422ec23b6c76d17c1259e60b8c470a3e2fca4abc9e713a2147c4ed43cd8fb60f324a1cbc7176d244613d8132921708245ec49039a4e367242fd267174908de11b85d485234b94148482390be314a11bc823046d23ae31a8606918f231c3b942358396024c11a90bb007522a649488a891d316ac2ec463f891a18fa427c84f043d231e33c929c916748b423046df8c261b7a454c23522ed228630c839d25f917061c48d2f0b8122566c08b510c09220e06481d2909f00d47bc42139b02084c01c884e90bf2d640fa8a5c904b19f47c744478b722094223484f8b7217f2166c2cd18850f3e1ba83cf0c7d212e260837e843f184c584821f0c0920e643581f51185202e27e8f1a8ecf20e4776421387b226646c080c904251b7e35782528bfb183c78a860486e73dd478a83728ae700dc2bd84351ef1146e7ca899e8a03242c49189670a3e24f2107c20f0105111e2158b08887f113c5e54413a40215ca166cc2d0b0a3052160cc4d186a161460f42978ce219f47d04005861200120c1c6170ba900165cf8004817702ec28b40078d962f2a002c3370612001433b82bd0d6219ac33a8007027a049492c4005800e210c0038a87000901e621f85fe800b00147a4861900f20a5c19b830906c62ff4329407d8306212c46081e71add01e67a48297000a0c2419b82850a02360403e82c1057a4c5c03c407d9e920a140028297001249e416680611b0201f423142cd9e920a1493c82971b0214040028309066e0efc03cc07908c50a5e0028309000e0cdc7a486191fd20b3414b86192546194a166c0051e920c24003833705060b3498b82970032118c2e985ea859b001c19b82c1077e19f433882cc800b001c421800487ab0f540f281df210d09c6138851a87ab3a740eb8eb0800b00147a44301888e0c32166c13d0533049428b427182561442002c0071086001c00282710d360d642fe4271800a0a141848007066e140413882cd09120f5418082c1057a0a644594301824a04f408280ff260a47ec15d81ad0bd50b361388005066e0c240048007052e16542c086511a710a5e14b82bd0cfa19c44c54297824a04f42894271800a0a142808f5480f33c144a140058612001c19b8363000a4bd4149804d823e0d2c42f4005866e0c24004836311520d3c13a86530c2e0ebc18488a9066e0d8c0038de1069e09d4329911b0c1e09b482880b304e20934190800909d2213c160804d0262001445084fd00d2202c65983010ece2b9c03c84ff2096079c82440799f3601e47fe900308263f82002c60f0d820a5c3b588c71106225400282cd03062be214bc61723aa21ca026c3e5009a05342858069001a077436f8e471e123c3c7838ef71d16104c72f400d852e0032427c13d2236213c3f646df8dbe04d2454c33706c6001c66182951f82363c50e80ff027a049445483d511673ce42f548a98a26239424685951e4e26445ee48a185b622841f583f103ba45a2450c1dd229501e681c83f12065001603c8004912b392c73a8e7b1ce238cc73284131ced202e0ee81df1015220e1808eb11c9e39fc7578e3708263aaa42fc69b25720baa427c04d052e076c0ee8edf07de3b62026c04d109e0fcc1fa916c909f3b3c1f78ec8809b0134768484d8b561eae05087aa907346e41f891b28dbf1b7c1f78ebd1d92087471f47719906194a3b2cd811332217a376c56b0c7d1b7e7678e45043a3b0236dc03707690d761ae88ea8dab40ec3768e78800f002400343b3927e0eca31ec8e300f6413c94b45d18c2e16dc2ea430b9d360c2a2a2c9df1c4a217a17dc2fb1d4d0c0618091208a03330c042449da4e23b341b1447f99860912223c2db03b625ec765914b07c63b22218c97b12ad0c0675a83f122110a5e14b8eb107e6441214bc3f507de3aaa003ceb7000d0966413917283633ebc2f540078612001c19b868703621cf4307825925ea1e943988a1d0cf60a5c0828c811fb218d430288a9086a160212cc30106120cdc307854f04b2018407f843106c617ac54785cd0c6a181c7938dee88630c243078337050a193c0e58093031a24b47b98fd90862217a180c3010bba0c24307847f027a1ab433688350c6a181c2d4844688ff0cdc30781151b4e2b64640867b0c6a181c223ce1b0ca50f3649681ca836306c42f6430ba3363f2477041b183620c06426873085f743ac1f590ee8597075c75a40838106181a0d8c3090bda001c0d885e90b9a1744165820b1b1e174c0da81ad19860cdc7ec813d0d5a032c337843112060dfa165c8651f5e0d24041425d9df21b6c780421f84de083a0e5c6070c12025411a41b18bda0cdc0e5830b06c6001c35786870bd22a3c0d681b10b9a1744569905d0c0e182c243863a8397001c70d8e8916523ebc2f4415382a640bc74f81dd2149054e87085012111) (ReplayFast.packedGroup 6 0x221e7d3936d1e951e8e40d87a28fe709548a947a380ce1fcc34f86cb24421eec3d18a568fe71fcc5df928301e6367a431c4330055215e1988f551f820d8a41bc091012a15d240dc69f16111fce34f87eb0eba49dc9c187bb21fa1ff23c8ca8f002248241b946d18da2218a26ac4b30a7e2d9a265c83715be3a62228c6790ce63f6a1cac95920ea3ba41ca40678d3e2bd403342338606141a033c4d50d3e08cc03341c9860607221b9c3ad0736221a131d23d1ad2246c1b7918280cf019c4a2406997fe18b2033c06708a20dcc28e82630606185c265806889ab098c033851d06e6114444a806980d214a2171c4b50af6206a034cf210e4601a491e42638d3e45d403340d381ca1712033c0670d3e034c119c2850bd9034e34f8f4915f211441b9806704c60c0c341861701a6175444e82e281a70c0c26580b307020d7c511823324a2238c31686c709ae13740698f450c8d132e198834712b241d451188d5072b347417242638d3e3d24525826300ce114430b90970506175495b82e386b20722131c69f1e92292c8418af90702019c228828312624adc1ac918705ca04c406991c880cf0dcc228869f00ce098c18185ed0c3e0ce4121850716fa174490e42638c3e0ce41258b6f0cda3304131406780ce2512119d1490af61c8a033caf90d3e0e9403340d392ca159c40c879105f20e52033c06715f20dcc26584510c2e1a7c52582e3122a13541198353027a051c22880b302620b949349157211e034c30b80b308a20b0c3298cd104e625445e4846d0fe5202e2ce848d0ca5135657c845100ce1a7c1b98a4b09960b8c3629149122a185c11980b30c8648f45168f570b32202c17c8a0e85c70d8c171885709aa24c409c92b3169513564c78f4709aa1744901815289ab1a0c26a85cb09ba321c0a648578d0604c40a3898f1e8e134c26b8b5d0cf62d2a405cc7b23ae45847c5913b234641a48d680cf049e11e40bd855310ae09fa171c66b0cda0b8c7a38b4b09ba1c8426b814c8e4712cc29f869b023e4962265c61718de498a10ad23700f5019e1b984510d3e019c30f833904860c0c2f690970a0e065e1a3921c80cf251434f84511496245430b880b0a9e02cc10a8683169619e4339867b0cda2d7426586c520ba19b434186730cf219ec5ae811b039204b40928067032d132e1b18723025a054a10ac3730d3e11445258915212e0854405854f1d7e3d5c908816115f240541c089651262159c0a688130f662e7c26586cb14752e7e391815289971a7c38d8413094e132c7e6491586620d1c1b1480b928a1a7c57c845106e6245452590970c2e1a0c906867d0cf60a7c70a85d50b8a202c2c0920d0cee41748c386f90ca5202e08f8931029a202c6ab93270b2a228c32993d30e35245634d891516df2564102861f06620d1c14d8265208204bc17749158d36384a44ac331068e158e181836286e71144008837307362a3c1d68a4d0b661abc48f83a10ac614a6365931d0a52302a40dca2d0825158e2b1869f00220dcc1d085ed112a0d7c40d489595f211440088373074216cc357839b151e0eb4526891f122a184444a872106062dbc5c2c2f914092dbe2cc91ad2336469c77083eb104d159e34f8566922b00441b98a8f074216cc308869f0bda158c327860508663d522b1c69f00220dcc54783a10ac617b22b3c6a5074b0be43dd439595222b145598a9d239e2af21b9c6110d5e1a0c1d2856700221a7c57c845106e61c8448a85df0729245628e8325202a0c0c9b043a596de25121cac5b3151e1a0c34f85ed074a0e5448a916696df2a3c2b1c611170d0dce5c2837316de158a2b3c581067d158e34f85ec86e700448418a8f0c221a0c34f85ed06e624dc3c68b8686e71a7c2f68011210616cc30884510b020dcc327878d0c0a159c83a43738d3e17b422886110b66004484191f7112a292c908871b068e0dcc2fe80591226158c6ab878d02a52e1e31a865296fb0ce4660824a96df2ec40084a4b8606114251dca4b147511465be845115f22dba112c225044d2df617b845188a22df458389450bbe2e1c2289080970f25145cf8e3118fe114484b8285039e2e1a5cfcbb708a22df458086a5173e204a5dbc45116fa2be45534b9f8eaa4a325becb9f0a5e2df44a285df15e12e7e5cf8b7d137a195607b86551a0e1a925cfcaf917c62df65cf8b7c976333047184b9f8d1e25145cf86a510261d549908646973f14bc2ef931c972b03dc898932088a311445c2c5df1289114657c8b7308a2187c4a28e31172a14745c24b9588a2251471888510eea27241428b8781ce05240a94b859982150495e481b8d06004426b873c8f471a3c40d8d2488a3114417c8af905ee2f8a228c6cb14ae4c743658bb9170a2df4365869f24420684692875902ce1e8c430845103d60714621445187e60fd42284b85a4d22df43658b850d4a204c3aa8d2524412e16345868f16352df657c8a0496e70bdc5b7c2f917c52d568598ee103c6458224acb99092a2ee24fcce1508251bce36586c91fae14a45ca425f866a082437941f784be07da3a2c9f900be1d125a9c42d08cd0dce84183729697175430b85ec85eb193c17a4b29852a1e9257cc69f15f12c265848b0d85ee4882584caf90d962ee43fe86cb0e620c249b6886114ae068c925422583c208923c6d25f0f192be60028af58bbe)))) (q (q (ReplayFast.packedGroup 6 0x153400281b90d3222ec34082f10262051c5ee845101e620bc3ef8be1068e0d2c1ac80df01961fec95b802300720ed40568b8917761c1c6cf87e10fd64b943a7875d122a28e45a08a9d178a10144e54bbb9bd6118a3efd23f028e16fc2a680050372210c34c88bb01e60bc4098868108a204f436186c506620d4c1af8e1115d20ba42b0880b176e3ba48fb828913f22eec41382cd17a216ac3ef8749149241645f1926f03ea079c7484be398621f0460c4be1a43e03245e340df8c6a183c47587f101be194a5eed23f0b7e22f25e8cb99181631244828be697931a643408035256e3c625e3c6990d02472c1724bbd82aa411a5ddd0a703ce3a825dbcfa503ce39325cfd2870075280e0d181d7034a0b6c5014b89a13a079c74b4b7b83c207947294b0d915e3a82574c29d10551fee5748e410ff63a3a574c1e103ae07947524ab582aa2ad2552cb6b154a3182309c5990c25048614f81208c270b047ef442b848e092c0c68196879f184c1e7842b06fd2a4e1c38a9295731f8c6cf4793870a1e4c8e24905895214844824aa985360d1c4154aa58b5632aa0afc5b902bd25be55d896f1549292e5e5838917f51c1e2df870707122dea2abc57b0aad20ce2bf84608d47347c419881f03fd17fe42f8c608aaf12d4209404d970a01342df92f5265617fc08a800914961c6449689590d46067c07a869f0d9630947e6864716ae055425592310f6e1ec43f392291b3e0b342ab4a4b970a01342df92f5265617fc08a869f149644347a44a4b833e03d4004869f0d963f346058bb91c160e2487c49f7a5aa2ce491289c6931f0d6432949659eaa032c329834b04e6461a4a3c60f11d5225670689688c07024c04782468983214423542bb9262053214bc6f91d9a194a040c33901963fc4980404d928a21c402682ff05e2372434f89450b7e17ac04083910a0e0d2c4c88139027a032c11ac48b081d020602682f11b92042419d8293057606a40308687128a186c260873d046a1602026c9450b7e0204178869f10e2047c2f58543009a1dd44c8881f1dd20a5c8da404d823e0a443018d55149a013243dce051349159e2f5898f0d6e251a040c081112a2514438861b05e20ce41428507069626444b285670196188c319887a92ab18d44c840818b7e1a7c2f58549128a02048de839d228a4cc4173c139081d02063d185bf0d3e17ac2df8291128a25542a482f1004602040328d6106fa19bc33c867d15d22bd41738b4a92ab16fc0de818d16950b9e90e887f05cd225617c852290f7204c40c87b325b62b1c60c8bf5155227da31fc63f0c091db65e8876c8f2f1e5c7f2817f20d51e5e0bb817b20451b7e1488dca889f184c2cd92a310f50a4601c8d5a80532c34014410b8666292a014d071089e00a43108797066e1a7c3658f4924420b8461282851322188c62185ab12f634ac97f87ef0dbe0a447e6810b16ad1cd63d292730e610a464c8863310e23f0496c40298d3e1e5c22785bf0e6a17c43658f490c8e488452b910d00523ee46128b5705221f8239ac44f0d3e1b2c97f8f492442295c6218613034616ac4b181c50e6a1f840f487dd04ee335469547978f2e28149ba92208f2f4c0c3cb8895089e0ce436f4797912a28149818945089e0ce4438879712aa1a7c3658fcd157230942558917250525564de92770caa2c1a3cbc7970cca18d44194899954e2894559464b86721884142864a8053443414a80290f491396216821109ca19e444c481b99fa20c47e0444f8b7e113c586881a89830cdc34385070c3621c41428fd920b600dc90e8def1c5222c46378581132213042468578846b0cdc7ec80370c6a08d240dc69f1e921e8c40d819f20e247342d58d9f24421f840e287dd0bb2188c4c8481b903600244aa4029866e00a24aac81b0f4647542fc9269262a1a7c4308fcd01420c244aa4b73806e058a525cd8f0b520a545ec481b96e61e8c502819f0d964884145902d1885133e1c484ce8f4717ec17c8a4b0bf6206c5b987a31289206e2fd881b25ea2e12556ca0712c62ab249cc28b1e9a24e41694b7b870a2dea55cc69f0d9621847e68ab90ca908a63a7822896fb31fc660840e94f30be417b8a78903717ec40d8b7296df0be444742b7856e06e218dca8f06351e463578790945716ac5154573896a15ca495c57b12552b7e1798df494d3330c56f44b7896e29a20b2d27f02c9113633e844c85731abc70742b785720ada18dc6af06352d2e142905095bf0cd488e4a7b99863f0244cca7b191622621e2c657078a317251dcc370d9a313a44fc52f0ca921a634686a48bf7227c56f85fb00ce28ec5df81a50d3e2d9c146886925fd28ee0338bbf0d3e1b2c7a492ff26ea2bd4590489f8d3e3d2451d8adf0bf60a143ba889f03de2d2c3a08b67034a2e24365864702aa30925b3c6cb16ad2d2e2278b4b0d3e069447783891f992d2e1539059168a06941c48e56961332846dc81e31ab92bd618183470a0d2b7e34f8f490bf628143d1ce310a821cc2325c9910c464b6a2fdc44f15be28ec3d18ef524d21b2c4f480a115ea1fac3a7875d0c964c1c2fd4af58d963bd46cf8c4295bf1e8c525d2f5140928ee0338bbe945b0c0c7a5498f8d0a12cc34d811f1e4235845ae83d1149924561c48385170122761c485c88f471e8c0338009177e225634f86cb24421eec6218ef5203d) (q (ReplayFast.packedGroup 6 0x8860788a6a84271a6c35884bb023e2d7414e845115e6084c15c91f7110a157c82e918683af03c411e820f03ae0f8419286170d06064c53581a1044215f449b89fd183e2fec9128b6a84430f8460f8bcb18c22fec249838310be0fda0ebc23d01e2083c30b8683032615ec49b81d714d60884131851d13fa307c5e58c6123a6319434883c1092602842d782250e921e3c3f292c307f50886341857b126e007437f855683af03c4107823d032612d430b86830af624dc51182f10b661a8c7348a6b0342155c210879b006a332c8fb82e50f1a36cc3068493179507062bd9148832703c43dd82f1047a03c41f0820f117a0f0c0eb8193044216cc20281c1212e00449a385fc84430f8422541c18c2e101410990972515064e1f080f1047a083c1e181d705e222f408f861706a6064c17a82f1023e1a0c34d845107c2185c2ea893107560bfc1cc8d55241a070401a8359015a17144b286531056122c41682a9044218340f383eb213d064e1a9811f0d061a6c22888bd0c2e111c3b2819311090d4e1a9842724ca174c8f982d708c5109e08f86830d36114430b85d507560e646aa92a3131d0d4e2d9844e85eb49942e98297236a461c27d8a4d110a01741ec83591775064e33e84fb241a064c47541d785ea03c42cc854f064a0bc445e82c10c2e075c1a9840521910bd607885990a9e0c9417888bd0582185c17a835385e222f4192854f0b320b040eb83532192232463992570c2645540fa905883af166416081e103ca075c8bd8f0f224a1c8499442f58b66185c17a818b23de449421381db1eaa45ea17ac617219207840eb917b05ea44921e1c72305e208f4078820f117a0f0c21b8861186a4bfc5e58c1f16d6474c1468f70886f0bc445e820f047a03c41608599078610145358c3513fa2dac92881a1177910162d9861724ca47bc21b80c91c2e23aa1e1c6170afe0e9c00e927908d50d4e51f8a47134e4894513423d81e23d22107c0f1009a1ff20c5c18b23ed03c6078820f0bba06e2107c0f105e248fc34c8aa9028e210c2a6926507b606e42e988bb033e1474107849d0dc20d6418089970809083e178923f0d322aa466581610262210c2a688bb0d721b141a9823d078615845e38413019217942b340f185e203c42ee869911760134107923f027a04c40a3870706b21312383c699196e2f82078c0f11f3a0d6438342db83ae0b6a383d3bf0dc103c6178923f0d3222ec38385e1041e0d8c1a5813d028e032c078882b0ff6480c01180ad1132420c6ca8f53055203dc5c489cb0706271a44cc4250c3a22d2078d23f041e0bc4098836306961a6455488bb10861c1c34088990c6e22bc36e80f0915f48fc0a387fa91331a0434c84510d5e184404180f109f64d32370c6e1247d083e36286b90d861a0419f820e85972c3445782ca81e303c495b420f841e17740268699117648fc09e8147098b20ac114c9ef04522b02078c4c501e120ae5bd8bb68dc304c4708420f85e20d4c91f884306621b1434c820f105619f44fc420f8d3222ec91f8331041e15342f486c30d0204c422882e90baa0bfc2b3cd951ea6159c6d58c4a8acf4b1c3668a5716ae310c0d08910841f48fc2a685e90d3222ec42183310d8a1ae43618681002216cc1e1834b041e2f2414e908316a608da1e1d23f0a9a17a42d986c30d3204c457491f71c210bfe1cc83ab149908a607b8bec813b013461d86cd18ad01362b385bf045200c400f804d013a4bd41e181ba852f062c14b42298ace2a1c2b38899022a0cdc00292f505e212748c6834b04520d1c17f82850c3606a44c8813d027218d4320935f0916416c1c8840e8453159c026809d25ea16fc38c892d11320bc419b811524f206ec0c891d5093a002407a819f0d0e21845358fcd0dc244341db8bcb01420e242e48f630fd6076c11446e19f9a0b042d18c3511a616045e5873d0dc24bfa469c61911d64bfc7dc91030fc20e0491489a908c5233e20a8f968acf02742b3804d133d23264648b6513ea305c9128bf28acf02743dd8899013a0134178856715ea141c19e895510c24bfc2d68b6b034a32ac7da80f70fc23f3497287412612055461a45678ace313243bd2d11165159e0d288610ace389c07b8aa515e641d460f814f10ee36722b3c567068e0cc41ca83630ca2288a2b3c1a50b7e06e42b388cf0a92234c6b480f51549234e5b58861186a0b042cc815524a2411a467c5bf0bd51a8e35786a3264a19ec336879b16b9232e1c48bf2917b0d1c1ca4899813a3d22416ca3f01ee269a3e0d1bb04c502761e288530b7e02746f680c3018202540478033003e00c491f88430a9a479c1eb83b517ba21c495b8463140626046cf87e90f7210c446c88d3119e20b44654707917a48fa04ec09d078b48fc06fc54d0009027634c82f1013a037c17888530e0e0f1434c86ad14ea1a041428507069604c406584511e4e2f421e2c2f10d321c1c356851d14ea037c30d88530d022bd4142850710160d2c09880cb08a231bc79387c1078a2a445c581a513ed0f161c383c50fd21ee490a889919ca27723e0cb8117ae2fc45538b450b561e4c14687c117562f6c48ac57d06f11c1e53a88530e0e3d4c5cc8abd18161f7e0d292d48e0f3d4c3668ac91746069438343f9944a0fe43db4707a5aa1b3460e440593862e0c5448b37244a2de206fc5bf247e) (ReplayFast.packedGroup 6 0x26e40bd81f682231acc357887f112208b40ea8896817f19cc4c686b90d621abc30f80bf049237342c481190c5902fe35b861f0ba611ac98b861f0d6e174c23486b9043211840888491017e21440a285df11ee0d8a05fc6b10d5e481c95384110dfa224c44b88f314424aac44889b908e20624243900b017e0c4c0bc82b48223187c98b86230ca6044436e85690dfa224c44b80bf11e60c4c40641118d621abc35b85d30c3e11849038411262e11040b2811110a2178463386cb215d0446953927f10ce1acc37e889711e6288444881110c9232ec2eb8b5e89231c742b489b88223229c08888f288fb498482d444f98d2032c0b182011a01082630f820901050c6e2d9857d085a12ec18d884e8897171c3dc92b0883307bc20c855a85fb045417e8ee9231910de34185d50d6a19fa219c693166510c61f0800484e709cc95c442f9536068451b442185f229ca105c2f3113507f62b6930c8117022c0fe41c98aa21662076d07512b2082c65380ed068e10cc21040ed86622564106829b01da0d1c0e48959053610bc307820b1b8a181431980ca872b0c0c357842f06623d1c2d9843112b2082c106829b1b8a49041a3871b0c6a215c70f801910c60e52218c959000a0bf42ef85a8880b0694202442f84be3d22213c34708430c0c1ca4405957e2972182c00515220bcc0198af084bf1a641828aa9247d07fe30f85b30412004412f81ff0e890fee14581c50df634921fbc27b038a4de469242a18c1e0cc410482850eea42540c882a110350f560d08762878b0fac01f40eb81d6430c1fa83e91d310f0e0d989cc876b177488d43ab95224c1c59c43a5836606ac01d403f807e01fa1bfc52d12ad0de62a784910b31039e3fd80e686e328f40d08aa286a73b7477185531d050bfe2548d9685eb34a433d821085d7277c8a8846085d3445c9bb8f4c85b716ac2ed42b988de110c40742b187c62a12154d29b0f0613d423e8e3909350a1e101824884bb008436d423d82c63332112cf3509c5083e7c98dc0832f3e1471e83e71f05064e1ed919a818331d403340818c6e16641608c67236100ce01983c50a360202026c839131100ce02686830102024406180c1012a00cc00f803105e225440c9811f1086065c27d8237041e166c663897910e206dc77e420f823e1a6c7d082248327083c0268081018603044a8801f006221c40db823d0bba024483a850116de230c444893d108a248c0c9886a847b177404080c3003e380c49485df00ce167c8f382c10595083e7a48081009a03040618951003e17848f3820f067236fc1ac86e0809b020406180c10066007c02688811bda0be44b9923f1086214c2a683b511ba479c1eb895104b908de4948722844b00cc017801f006235e4442420f818603044a8801f00620a1c0db87fa8103020410785df044a3d22040c005010108961e28080842727b45ac8c2715b2208c0aa9056841f020402683c50ff9065e336845081e3070430f8011254903b67749203064d027610787d0810303c404e80ed050a02040d581c10eea1c8477487fa8103027407882f101da141c30f82250426065c14285b31e4e0202112c50724060d1c2ef82850bba187c11089910102479c641863517fa31bc0cb92190eea174c2e687870afa08940908b9e844b0c942a7917307ca209a076c09d195a03b442185ec81db027465680ec84270ce41ac905a81db17b410980ed013a16d401b803901e20bc430f8699247e2aa411282370dc2058411e85d3028e1a6491f8aa9006e058419c86e1004a0aa49988dbd06ee15e42c080af22d62eb2154c02500720ce415484c306fe10bc04042a98b3216045d68949114e209a11ec5b5004a00e419c861f120e17540cb836f06e21d1c31f8ba8846f0ce424e8264844b48fc0a382f10d3203c419c809d0c3e03b42da83990baa127491f86e102620bac01c808106b2108c4128e250a8a065c17882370d9a089211bc07d18c5089603e8c4881db17b41ed821301e20bc404e8699247e2aa40768225004606cc11b83390c3e09940088f1710a20f5412e8ba3047a125212ec2db086108f624b8b74846f0ce430f802303660994370805f06b2092a112ca4d07620892076c2f10d3248fc55480f1013a088409e80ec8443187c01181b3075602ac11040ed8d320bc40788a4d01da08960e0803b023644dc90182e881db075c2cc82f10ba61c8407687691292376c41740ed8b96174c34c8683046e03b41a58bc88443004478b421390a63d22107c25d07d60fc48df41c18c3e16dc0d585d4813b013404e88430ff9027604e82f101e2141c1a3834b050a0ce430d880b0382032c4aa8c6f08560de42be8b4b18fe413c43f87fa838301340e0820f009a027417880f10a0e0d1c1a582850672186c3408699247e04c422880cb1e4e10ac04b8c3b18222fb44f78c2916b612a40aa8a94841f013442987fc8383070462c41d78d6215f466441218d360482076c0ed0cfd01a630b8683067e1abc358806881e308f407885df041d064e0d0922481e3064c07886cb05f22a22078c19301e22e920c9c19301e20e920e0c2f91581020e2d98082832703c462680f10f7603c411e83e1041e064c0eb81c105e212ec34d86170d061ac408f8af308a22d7425f82890b8a084c8228221034227f48e98bfb01ee0ac47d1875919de1d2c72881e70445))) (q (ReplayFast.packedGroup 6 0xb9c878864321de03440008fad008e025c87583e908e20ad4220844521da02541b783bb122607f41bd9347209613842a880a31d4e029c1e240a386de01644b880a2877743bc875847121e20fa432190f30b4241dc2528ea70f520aa41b3c12d1ff10b9e0a390ef00023eb40238ea711fa43a41738f2300aa1b8c220844521da0254054831121d60d9c87980bd268e0e668258551014d0d9e154824886230ff44ef42e7a1de3a9c47e90e901a20f8417d815b11ce43b48798e010de24afc8a8823f80023eb4274850513663fe2054c40909d200047d680a902b64dbc28290f31ff205fc91591ff0dd23c8c0b640a9a1de02a4753853f057102a6274836f21d608fc06880011f5a011c03f86eb0f5e11c43718783078e005c12480a923fe11c404a80011f5a36dc6fb849b2096439c879801903fa320c133844121ea1c0486b42b99afa3d7c068823f06de43ac2388147025a13a487580951ff2144c47284850032093400984ff02fa412c873856d15aa37bc8058b46847f43ac1f482fb042f051c87841d599823d7a0bdc08700023eb406d817f1bba0934653415b87c23602053c0011f5a05ac06e86e30dca0d04377815b00023eb40b5817b02f243cc87384851bde243c05341c781b613d42c8849a82db051c753415da09e1e8a089cb7f26e60ae2070d0f107d243ba053d0cd1466435a031d0ef1d4e0fd417d850521e1015679180cd0e2d012e291896e802b13a44054001814e43a48778055024a3fe4000847102b9000607090f3027a43c400084e909e643ac244859c8003038487980a721d2018c877805507c2012c6b58d6d022643ac000817d02ee439c82580e3022e1bfc00a85830ade154450e905d21da08fc39b84451ebd044e05390e907fe0152000c13d21e243bc02a83e10002044c3718139153e3a9a089c78325360f1c00b811281c343bc09e90f1014e43a402a81251ff212541f080e102bb0ffc87540e181aa05fc00082a91355029e87780a721e611cc09e90f10b4204947fc84ef01c205fc82581170aa2163409c87d71d4e1b9c5bf40e1814e43cc09e90f121de04947fc871323fe1ba45bf8494814f04e40928ff921de3a9c5bf86e325361de40ea904b1b6e13a40724055827a029c87490f100aa3a9c1f9911b014e43a40708f7d21de0154072c5990aa23a9c5bf86e30ef223ec5bb90ec81c343cc7be90f1014e43a409c81251d4e3fe41f984ef1715029e09e80a721e2057487590ef07d2071a053c13d09d203840ae90eb009643c41dd8ea707da039410b91ff21de11c4053878b0dd63c8c7af800525c5029e070815d21d6018c02592eb078e43b41b284551eea029c2db816d098903960ae90eb00964ab41b790ed073211a2070c15d21d603840718ff9209603942748db723fe125410bc0a921dd0396025825d01c23fe40ae90eb00c635ac6b6821721e2153c35385cb01c9085e2798b8b07da10da0aec06300962c5c1b683b108820b9c8258367006a03640708ff902ee0db46c083db07b247f45a8876521da13a4064846d21e636dc2a98711253225340ae841f0622085c4604367800a488a173c04b00c62c5c1b683b10c3a02440718d1302db038c00285c4809703d426390ef06ce43c402582e721d604947fc85010a5a3a9c06a842b06da15140848a891386156c29987c30f8e4a6c3748db71e464d4c490816c8ab713a427783d7091243ca2a2c2e721d610ac1b690ef06ce43c402584bf8b4247f4879442b8a5a3a9c877836721e2012c17390eb024a3fe428084c721d2246c5bf86e3253612fc29084e9085512fe5bf86eb0f5e1ba43e38533057213a425f452d80960152280c3ef07ea43a475383bb80c6479a173c12505ce12cc1b390f121de0fa41dd804b0a2e1a5c88d442b9b6e045c82542e786ce43c487783e90096071e2158b8a80970d9c87890ef00961404874891b0a5a43ac20781c705cd14b62038ea716fe1bac3d7852105724cc487642e786ce140448d90e900960f8487890ef098e0b9c87584071d4e2dfc37487c70a6614862d0925521e50b9e280836707760b9a280c3e106ce43c487784c7073a0e4c20583ff1d4e43ac2348501085713cc0928ff880970d9c21590eb193613a41f090f121de131c2a08f5f009643a41c9840b1d4e1406054839923fe1f1c87685330b4243cc0fe84c5a09604946db8ff88097325c0258449112910ae64d83e121de131c20383ff1d4e43a448d804516fe14642a086e521da38643be842a892b04e475343678a921254220853f06cd125687784db21d21254263853f02823a9c0228b7f0dca1df44b4838b21d60da425fc9df21d912561f881411d4d0d9e26d90e921de131c1b390eb0282277c75390ed07e20114248cb7f08860da4248436789b643a487784c707c60d9c0a085411d4e3d7c0228b7f0892124680686e488d315047af4437a3ce3a9a215c36907150e661f688591e4509a613493b2862737b436f42b581a23f9c052424982623fe20fbc4490f01075608b85510ada23ec87641c789e6049c7fc4189925a43320b2c033005229e208cc42b06c504460e085e1210502fe29081c68093129c2bb85a2804f1adc30f80bf004e174c117846a804f1acc35780bf10fe1ae435886770ce619ac33a84410c3e086421b83990e421bf4417889100de0444125875111720124691802711e6) (q (ReplayFast.packedGroup 6 0x75201fc131003743ac7fc803f003613cc10b401b807e006c7fc800b21da43ac02392eb028e0382031c48d27a5011e0008fad01b6002c876836b08ee1e143c4894d23fe10744c1849b1b6e37dc16190f32096439c0488c8319b6230201fcff921d6002c87680011f5a3a9c020804705f600fc97540479d4e006c7fc90eb09d213d487982fb00023eb4020800b21da43ac1b5847721de035403f86e30dd61e0c3bc87af267a0d4420e80470941014e00590ed08ee2dfc06a86e30dd6327c3bc87af043623ec8f180478c4a154486890f48037006c877403f8f121e2c8ff86eb017248aa00dc441001643b422284431ebe33048744019888643ba00bc94d039223ea005c01721de006c00590eb0806277a005c017049211c400b801b008e002c874803f1d4e2dfc371929b0dce0354035849b21e602f400c904b049a02240bb92c8808f00047d680db049100fe0a380168037002c874801700361b8c5bf816c803713a400590e9002e1e0c94d8c9721d613f411f90f28017005c0008fad270e3d7c054831121d643bc00580d102d6412c0a38ea705f600fc37181311ff20aa405e90f2802f006c7af801700a6011c87990f100023eb4057845721de43a41f785a10992018c29984ef06cd018e0008fad0f864a6c9798366802f011c8798411002e43ba023c0011f5a006c7af90f100c6110422b90ef21d2011c7538b7f0dca1df460d90eb029a142c072404780c6006c7af845721d243bc22090f100023eb402390eb18361dec3c192ed06cd011e031801b1ebe011c0558342808f00047d6801b1ebe018c22b90e921de1104023904b01ba02b40008fad21e2132402783ef00a60174753907d16fe1b943be9285071e06944ad406380363d7c059806321d2006c7af821900e60094029805d21423a9c83e85f10032093410190cd030e07ec39f86e700b101ce00d80af1ebd018e00d81d480b32dfc8774055825a3a9a023c01b1ebe0254000804721e612142b680cb0b06494401a8021006e03bc6c780af015a2b5467e845b04020cd4641826711564252023c04700363d7c20890ef002e43c42d080011f5a31fc22b90e926b213244e7404780363d7c20890ef002e014c87885a108e602540008fad18fe110422b90e9009e13241f78047093e1eb495d92bf0efe1f1478f92f307160e3c29c90eb1ff20d9401484830f3625f4526834c808f43bc878801b1ebe104400b8c7f08ae43a41f780011f5a013c22092d10b4211cc0a780b7016a035c86b812d045a4c5c7fc90cd20fa13bc0c38777095e1c9200bcea701aa005a00dc0011f5a006c825816b0015006e2088047003623448794047808e120c87880011f5a43bc005816b209604b47fc8055116e43ca02ac0d108e613bc0bd4047a1d643c40008fad21de002c0b5904b025a3fe446890f30b4211c40bf81c680373a9c0668017a1e243b40008fad1d4e010487783f50b4211cc03f90770dc61ba43c187c70036005c87484c91e3e14cc87584e92661006e87684870c8a43d200bd0f121de168475383f508e600047d6804100fe1bac3d7849f08821b8c94d92f31ff21ba43e390770c860254035856b0aa235a4065824d0e2a412c0748017075e420c039901321d6019c2768536802f3a9c87890ef07ea00047d6804100fe1b8c3ea85a108e60ffc87584ed0b15002e00590d7014e3a9c00b801b00ca00047d6805901b63fe42e98047100a086410e8188808f0f8417d806322a1002e05380011f5a016406d8ff9002e028c052821900160f8417d806306da3e741eb400b814e3a9c00b801b00ca00047d6805901ba412c04880db1ff2002c06c90ef01a2011c02a8f230882111437390ed06de3dd40fe818d21e64334239826906b243d487381810115029e00080a71f59006e0008fad0036029e02c80db06cd006e051801b014b3a9c0008fad00b2036c7fc90ef100a0fd409890f080b3005c05190ef00023eb402382e721e2029c0ad80591d4e0154791880508821b9410c928501f603e426382a70036174c36b401b8432025c0739029003501ce2208ba300e60ebc4ef849700ca13a4033853680b3005c9d2805880e70dbc486851880b343bc00b82e721e2029c0ad80011f5a011c87580a50882016407d87050e1a0d043e4807321e613b42d0853280e70dbc0008fad03fa4d1c850904b0aa205640bc807321cd0166053801706de02942208059098e102c1d840a5a1de43ac238801705ce43c4053815b01a200047d68047014a1bc437b87090f5e03ec24f84c70a3e102c15c8b8a82b70fa40ad90ea814f0b9c878801721de03440008fad008e43b422280a50de21c2407d80a71d4e07dc1f0893083ef005c0008fad008e43bc87890ed088a029c75380d1014a1bdc3d7846f093e147c49993a521d5029e1fa8054802f43bc87488fd1d4e005c1f78216802f43bc87488fd1d4e00047d68217126a1bc438480d109922bdc00b81f6814743bc06880011f5a011c17390f1014643a41f784c9126a07dc378801704a1028e17390f10c8643bc06880011f5a011c051836d014e43b4222846f014a0ad437b83e10f5e12fc25140a781460db417390f10c8643bc0008fad008e056c05390f30b4211cc15a907708823a9c28c805908022432053c0a302b60db405393a51d4d029e04a80011f5a011c7918055088214640fe83988147) (ReplayFast.packedGroup 6 0x2acc55e826304d312a42f185dd15222b046c68b931989098e356867101ea34dc6ca4255838a0bcc0d2800b171a42ca079c5dd0d5a19bc63585e309c63fb47be923f01e604b48b8423b870e0fe20c2c6ad0ce203d469b866f1efa48fc5898b2d14fe06142f185dd15e22c9c11d8b0701ee26f211dcc6b16421e4c57d4185a47e3f4459840dda28203740148185177d02062bf801d074e18740838080830b3cb429386c90a52177c625415d9bb2138c33e84b9225e0e9422640dd8a521b24365851d01ba312c92786751b220e7425b857f228a186449f88a1169a22cc11d8c6e81bb1a7c97f82670d962af401980dd01ea1e8c0cf82b30eb21f9c7da815d0d96099c55e803301ba03d43d1819f05661d643f38fb50d9214741318b57030a177c4f19249184106164f292491845057621392cf177d037628e826904ce147436586a1157a2d5c146815d04d64d6400e8c6b0da20e0406e825482bb1b2c5ab815d030a099c3d185290bbe06e20c2c2670d962af414686c90a3a35a434f86f3180e27946228c2314a646f4851818482bb1b2c3648c4b06720c0c30d8285023214a48de815c84f7068452142699ad2109a133c009228109565328b9a83cf4c2c5ab41db83ce076c0ef8e6a83cf399c0f38ff684a3386c2d4822a84931b34587423f92be3b7a116c1c503f5086e0328bc0842f085c76481df21b1085e0ed8e92842316cc23e808284033ed456341ff985a12b460a402f806a00bc1cb825c806300cc2108b10803f00c400f81b683fb16ac56f81a51f7507ee4c5800a83ef470403341ed8672009c81241d5820e04042b98a4d1151022e547808a81cb03948f641c785e60fda0dfc615050d05b6336816c8313121443141878ee6251a0c2cb351285005e184801681731a2c05c418186062bca0bdc03314e105e6360865282ef1ac431e40bb897a02ea0b6c66508a101561428e310eea214402a416b98822c7a0adc5d3108238c20acc89f17cd05365c689c90ee9046e2838d930015022e04581fe822709ec0d081ed19f103f67e586ab1fb903ee0d28ab881f30b8c2cc40f39176152c18782bb0cde138a077c97713b503a6696806681cb00ac69a40e181da00a206ec4a71e5d036e4e49275048503664d882b281ab0e0c5c540d18ba620941d240cda1a2194a05ec3e502920c3205cc691183d02de2da85d4816b03cc52f81a1158102a64d689f513da4dd44dd402b8afa186405a80bd01521ac405b802b08522b5405c8936817b18642be842d118e18d430440b98d7e19a490240b586621ac42be8619015210b405a86c70cd210946f78328816f1a1c7e940b58d620c742b686c70d0e00aa054c0a90afa186423340a98c320cd40548285016a090c40f8652816b02d430c857d066a1ac43638f4705c202a405b822f116902de1428669066a461430c8771197902d605483350c3215f4358856d084a1b1c19a86691e7637bc90240a98afa20dc054857d0d620cd430c87ff0ae102ae1ff848e81531394170802a814f07847da40a580662cca051c0330d9a2cc2045c5b3042206ac0d982a3086a00ea040c0ad08d501ce7d48fb303b23982038c0310126007c04a81bf0c2a182a02fc3b30f4d01663b6896680ab3ba4073405395fe2f7c5c68fcd061e002c1798aa1000a178c7a9404f8346281a023c13901cd01064158fa71f7a078c72a403f8c3e139a00dcabb05e62c7a00cc68b0865005e01b802f006a3ec407f8d368017005c00d800b07fe43a2005c01921e2005c1f080011f5a00fc7538041001643b4264849121dd006600b84030035005e01f8ea7008e43a40c2804f21e6005c02390e9007e3a9c00d8019047e47fc37480588033011c874800b21da006400b8001008e3eb487490f1099200fc0a6811d001643b402790f308f20da4753804107161dec3bc841b0e7615440b1904a809f005c01f801b0002142c27e814c802f43bc00590ed008e43a401f8ea707e22dfc08986e30dca1de400b88fb0aba43ca023c01b008e13a48a8404780023eb401f8ea700d6006c00590ed011a003c87a90ef01aa013c02990ef001643b400d800f21ea11ec01f8ea721e20fd402a90f30b42011a02ac03f009e006c000850b0299014e473850521e63fe411f80db02fe4afc6f893c304aa439c1ac90d6809f454400d403f80364e9400d840700023eb4874800b21da43bc221814721e213241f7803f16da2144231403fa1d2002c87690ef028e43c41f780011f5a013c26489530aa2110c00d8d4726b214845b8401b807e006c09682fa807f43bc00d803f01aa015201fc00b21da00fc87592eb0f161bac00d80011f5a479402a403fa1de43ac01f90f1003604b475383ed00023eb402084ed21e613ac27884e9001643b41b5847700e202346b6805301aa011c874807f0a4e147c37186e50f061bbc942933d00be048c6e1802101b2412c36780fd11b616c41478f5f0db220246608841015a1d4c3b08cc912722c1499c8c6a80bf43ac01f90f1003604b475383ed001643b40008fad0082035403f86e30dca1bbc3bc8477008e149c27690f309d2014c874836b1ad635b408d923f00e63d7c660884100be110422f80ad06a2107482e85070aa217c40404073a1d6002c87680011f5a236c222904b26860d42023c00b21da00047d6804101aa044c03f90e90dd61ebc24f8441088a))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc7be923f01e6036c000802f054e0bcc02f89c9050e073c6c981d103361b14011803501920584086859d0826164c7e7402f81e648fc06d8b308003036c01780f300e602b4356866d0ce219bc7be923f09c6329426f891b203a1b142c98599013a2e8c2f0828702720494083891b054e00042a0819f03720a440de8dd71e561e7c0c683590c1607cc5928adb164632aa04ec91b0b32164c1f08113013a061400680f901d6077c78740f981f20fcc1f78f0a81f3470c1fa8ef881d7246c2c991f081b71774039923f01b62c9c07581c505e6046a075c2a70bba06e42f180db173601cc7be923f01d628244ff81a104d6149452140eb8bba178c06d8b9b005e01cc056923f164e0a2c0e282f304d623fc1f990aa81b71ab4337802f0bba178c1538073015a19b43388f7d247e036c41a80ab034a071c07589630fd21fac3dc875d20f22bc45898a2501f103ae50d80eb1469071e0e38963142603ac51741c7834a1fac3ae9079164102ae28380ab23d20d3a06dd23f0d5a02b403985e30cde00bc06d8f7d01d62cbc5908b13120a03e63c98b07194a2bea075c1a5051607141798255001623fc0c2825a81b72e840d28fb50fd61d7483c8af080bf0714179800a805f0a9c356866b1efa48fc02f80db0bc617743909151173600bc8b8922309ba075c0dc80b501d5036e02f80f3247e036c59285e10ba62e8c3908f7d22a201cc91f8b0f07822c7429280eb0616079477f40db81e60a9c03980ad0d5a19bc7be923f0e420714179800b050e073c5c68e870d8a0cc401a80412446058420980f90b2642d48b181e31dc5017e07981c7247e2cc42df82a70d5a19ac91f85e30e4207c419c8507050a186c06d80e700ca0a4402f41f1a47e3df40e385e30e42454415385bf037227fc0758af083af0ce464c41c785e60a2c03985ab070202b481b40f380e602b4356866d247e075c0e380f30e42075c38782f31efa03cc8a8830a805f00bc7f640f381e6075e91f8fd08107187c19c82090106386c0f840f380e602b4356866d247e03cc0e3c5e105e60a2c0e281c700164c8c4e482870d860ce417486a90c0e296a079d23f0d5a19b4039864301e506161ed83dd0072220a089c13909c503ce0e282f30bd2002c6c98b8d1d0e165c2ea4073a47e3df40c280730bba178460a8b2d1886317c5ce852505e612648d34073830a0a9c7be923f00e608640dc8c15165a310c05a82f321661b342928c5f0bc62e72039d23f165a01cc62140ab854220c467f86f519f901ce0c282f318a2069405690790eb21f9c7da875b0f7201cc35686710cde3df40558d9d14c631745f8833909c6246c4f982cd03fe30b44858f8716c102ae7be8c1480e7061415380ad1efa48fc1c080730156178c2ee80f30372044c52c8a45142e28c40d28525229d044e0c282a700e602ac2ee81b9247e02b41c080f30bc63df40d0811305e62cb2089ce5b173642cc2928c0c815701cc1c08185015a48fc08985e103ae2cac53080ab189d075e1c086cd01e5044e03981851efa48fc8a885e90ba6075c58d8c3f1722044c52841d78bd2174c03981851efa48fc3668c13165629845d1852505e60684859411385160bcc0d08113215a0fb485940f3963630dc52880ab8516069c4664073867206141538f7d247e0a1c39080ab00e603cc83292af03ae166416692231c0a0002079c07301561c847be923f01e60f8411c82df22e108e610c80ad0d5a19ac7be84411992075c22e8599059a000c4008e6081e71c847be923f04ba45c2039c0ab06721c8491f8287030a0a9c0568f7d0bc2174c079823903ae16641668072847348448b840f381e61664166800081e7075c80a40ab86721c8491f8287015a1ab43358f7d0156098c28640ab8d5a19ac19c923b0cda02ac11c87470c2a15ec26e80f30dd908e605582390c36141c1428bcc847317a41d1863701561ab4335833924763a14390923f050e061415380ad0cde3df413184e1130e16742b882cd000206f40c68239054500061658001216a076477142638af613742cc82cd051d02ae356866b067248ec390923f050e0e040c280ad0cda19c47be82630bd20e4c1d180ab1ad2155c07191fb0dfe2734191819d033e28ec2e487eb0eba41e459642a380fa30f43668c5a81570ce439082870b320b3415188e301550a8e3a384dd051f39847d981df1f9d098e356866b067248ec7be923f0bc632647f684dd22e102ae2f486370155061656280050bc60612056c0ad0d5a19c407a8d37158a098c05689f301ee2fc2131c0f501e602b40c2cc430d9a317a056cf7d04c602b45eb818501ea03ca0c2cf7d015a3f5460e40ad8d5a19c407a8d37030a098c056828f05e62a9a147d23f0d5a19bc07a84e10d8a0a1c7be8d690b32138c05681850ce234dc0e282f3157a340c8928525060a178420591711c0a0b2a056c1850d5a03d4337923f015a13843628287038a002a056c263030a1ab433880f51a6e48fc0e2800b264627246c98b8d039e3a1c143819b004600d42cb833920b202b40e58a41211e07d45fa42879b263a1c1b1426384c603dc1438f7d13b90a1e13180f7050e147c4f4428784c60614135c6ad0cd63df491f81c505e6002c4e48d93171a07440e78e870192008c01a80390b2e1c6c5aa87210b3a0f7c0918987015a3972131c1850d5a19c407a8d371efa) (ReplayFast.packedGroup 6 0x13446ce854d10860354478415f81be0002094c00101be23140008089010e2234424891d0ede1cac2a58d09124d049e4ac834705f90476019802880f34bd438c80788227191c086c6cb005200cc0868c491f721f9c40c8113150e099c4348c0a82271b2c014810d18923ee43f5875d0b5a1a7c7a48033043216fc55e81b923ba14d43d18b5701ee31547e6410d8d96068c014803301c22d5c621868b12c61fac3f3875d10324c1c3528abd150e099a083c2850c36194c40f8b4a820300a45df40db8696032a061c1e7157902ee3e68b730655025630d905e81272ad45404083a66e092a029c53b19360ce42598d6100a6400494f924d26221b040418093012a180c05d84d503821b04061904f1bad030e19c8541049502ee360833907a204341488b7d0495025629d8001050a3d22049c519217a103c0938fea8107014c94f8c9b249a024c04185df09664c4419c91850902135485f90010d820a1484a860102f1024e01c80928107014c94f833920021b0464d8071012a004410882030276020a04ac53b0002179a049c6150b7602ea029c0530c2a0e4c2598d610126326c19c86851982025489e833f0202378c58a824b031a00ea04acc9b19820024029861507260e842598d610a760ce42bd84dd018649ec04a40c38c2a06f40c880bb840e048204ac339037e1d1449d80cb24a200ec1e9811d251e145a029c53b1936014c0008bb11e91014e0298393074212cc6b08339012a1f340c680090379025619c80710126014c04a8393074212cc6b08685017647e401d811d19f616f443781bc817714ec3e080bb023a0404928928e81770ce40388053012a0e4c2598d610076063434b8c9b16963d2204acfc30489014e64d80710176014c6f0809480a70e4c29d83ff0176030c0848c9b0f460e841f08071067213a406d91850002318445689731112264c179805281b714ec1c984b31ac201c47948f77040a04944728d930339030e2598d61193601c419c913d0d8249ec4838cdb05ba09b41a78205153200ea05dc393074212cc6b08c9b00e20ce42058107022644f463e859b0176030c6f08c8d01b5044e08383a1096635840388113025237842cd41298212471c0de4113820213741c983a1012614ec259868512521f046e586971162179a083c53b07fe12cc7f585110ce234ec08e8393074212cc6b08c9b00e20ce489e8c7d020e4d1466080091bad041e89780db81b600ea05dccc100120d546eb4095a68a33046f78240812714ec64d8071067212cc35986af0d6a19ac33986770d621adc8c0900111c601ec6f080930a820f2a049c6af0d62238c03d86b3268a05da038c09300e2345c79084890d0a45241ec86b71e9d01c668b8f21091202ec04a809300e21a6c259868507a24edc0e640bb9e4202ec1ff912c8177044c29f811f01261a6c19c84b30d0a351c26f81070d821adc93d89070176066479441138a7e047c2598c9b252231ac34d84b309b6145c88c909a812b024c04a891f0226047c29f91d88227044c259869b1a9e14ec91a812924b1044e0498095123e16dc90640958d6e37fc35b914881270ce40498a230e45024e11b829d0d820e32038c113053a0a7c0af8071012a00ec1ba8f2080e3044c30a867b0c16024c302807105361a6c68b81d52545057e08380718c2a0ce45118f21022601c433d84b30e66185428c8605001e3c8430a81130cf612cc03887330a3218140128d751a8d0486303906f0c1501c6089829d053e0ce430a807124f600ec5688ae080e3044c33d812102be2a3c038415f95c2044c14e829f02421abc1b981bc82670aac55e411382661abc48f85b30b76185434d833909661a1408f8ae10a7e057c08983a3259a49ec57541338d360484357891f020216e42d985bb0c2a1abc19c84b30d0a0c4c93d8f2882430ce490b411b8c323d22089c113069600d495b83030241044e14f9084821b16d494340f9a56e4ae42e8406580ca015c20740f399c2338c36340eb97ca307a06dc163241d02b60e29112815706840d28a4f1402249451e4001861e0002053c69307f502760d28389055e1d643ad87e70895013e039804f155501ce0d2827a80a7071414586930b56069481f87e10fd61d7c3ee873905a20b4c2ec82db03d205f4130862704fa004a017c9991321000601785e3000a00047be8ab3005e178c00285dd000201cc356866d0ce248fc4478a9114fe2b041e08d8d038a28ac3f78a0f0fc62af4142814d0156046c29290e1014e2b1a017c0eb013a2bf40cf80050bc20cdc3568671057a48fc23f802f00e602b4336866f1efa03cc61d8c0b164216ac6cf87e10fba002440b8053222e12a462485c101b62ee2079c6cd005d03ae017923f1fa2027419b86ad0ce20af457e80050bc2067c91f898b005e01cc3448f7d01d604e4092800901e6304461d8bed0a3e1fb2079c98b1b3e1f843ee87ed038a07ec16d81db09e63f52075d23f013a2bf419b86ad0ce20af409c80eb1efa00142f091d51f3a0f7c8ef859d192609dc030892d033e262c01780730cda19bc1ac819b03e61cbc2078a111bd218c42bc929514921b340998b5681d7002404e40db87220f3a017c02f00e602b40758afd0012036c0cf85ab18962fe448185c281d7000456440db800a178462b40c99b3a2fe204ec0011b2900be7be8c1c800301cc05686ad0ce2)) (q (ReplayFast.packedGroup 6 0x22c2bc8c6f0c024f4a045c06301160d3a07cc3390d621a0c3a18b4b01f209bc4c840f986721ac43418743020e187c142850701f2194c0a48871031304bc96280ca81f3177c19c86b10d061d0c5a58507050a21c418780f90b663c9c10180ca81f30ce435886830a0e187c3638741064a153c0ad81451322070419c86b10d061d0c5a589a1050a09bc3208e2526be03e40c483c30b9a212a0a9d21d2526420c2e840f981f2054a0ddc1f91262060a05bc39b016d06be1f28143061906a65c2810d940a105c5b340758a622f9a024c69f1e920434365869f12da012452b81130ffa01d428e81a90bbe45d20d4c303150e2b940fb40758d9600cc03a4049821a06a45b386cb0066012403ac6a50d16310a024c6cb00e22f9c4b6869b0d3e00cc28e917506062a1c2838abd0c8e29b403a804901f504360d48b670d9600cc605868d0d4a03748a085290d5e00242ef8abd0c8e30ec146810d14ae0ce43a0923b184a1e8c62184ad033e365a0d4c0ed0352060406e41a980661a943448959068e3ba468741998c3a48e2069c68301a5021e04387f2832b021c5b14185810e1e520bbc08704fd05a60bb8dd282534bdc15f4123a09a2a3204ec389034a008404e865b0cba171c69384ce814b4b949148155083233d2051cb1f16221494577409f8bce05e42f4402180423d24051815f0042365202cc059067636640d48fd880b30cec0d78e2e809312ec1e985950a21009630f86af004e0852010c1bf000a178c0df833700660bc44c5802105ee318405281bf004201241788507066e00cc0948c81243e027c1b181c500b2193c012886080b306fc01082f10e6205a409c81e51d520b247334025804a1b040df8005066e00cc0948c8105e2008417b8049243e0294283809f06c609dc004812301ea041409e8139079a0b1c02c83d31fd6103c2ca838101f631645fd898525fd016642e805914aa30145354123866e0d8c128819f000a09dc2838d370cfa19c433d82b719f6061c09181f30582319488685af14d631643d58bca824716645cb87fd17962134535409f85e2005c19b80050066049409181310e6212c41e9806480930d640244077969a443421c404985e200cc0948c81004a3784360863b0ca5009601981bf004200941418049066e1a1c17880770d8e19dc69b8125027218ba03bc6510049012643681d3032a1e92012c1bf066e1a1c39e802105ee04a40198c81014a002400b82f106c63784190900b1bde4dc40128185033e26448ea82d70ca61ad430c807710e631843b5931501d6048c0248bcb0aea027c10982c51b2d0616023873080ef00142a186b510e6228c3b58d3b030900960df833705e20d8c019802105ee4dc40948de11bde320480580a50d0e1cf40028009004a0f4463081c5080e0ffc10b88910ca601dc439807d1796232c62c4025814a06fc01082f7025200cc19b82f106c637842ce9371064231841ef869d2662071401283770aea0b048718d8703c217bc573908a825302940df8009066e0014343803305e21acc3d08a1d0bea04140cc8a7b037634e403b85ef0e7a04a48ea92af038e04f409c87ed081e19341e9933100fa01620e3c1bf014a0bc41ac8199866e06641b141bb85e228743d08cc30d6600240028687006629ec0dd899114d204f409281391906122c2078feb0d3a20720ddc00514f61b043d0810505e2287414a86b300120cdc343803323aa06ec496920f03222f642b2910d0cfe4abc0e383590ca604e411a41c78a861a720dfc0a3037e178c3dd41bf8042028c05285eb108606f455e8ac5156609a4553419b8fb20e1454940a58bba177c002819a804300840528033244100860bc80050041066650e825110c9008601080a3006629bc5c2817914f9028e17c80a2804300cc010869f014610c453f4021814a0f840028020814706640bc82f30066028c42181bd0bba2c9c5838af10fbe2c4a051c1bf05e6028a0dfc2f300662c820dec54b000100863658020836b1b34557419d8d9a2b0a0cdc7bb05f2066601982f31665008601987f7163d005e0108016832719f43388298830b0bc469b86710cfa1cc419b8511254601944c884b081f7424c61a80fb171e05e62a6800081f703ec8498c3481f705e41f08c2d030a30a407d8b1900660c1c6128f7b18021e4c1e08bb50332152c25b819283330f04348817904762f6a07dc185185230b42188ab701f61fbc6c68843180106160c285dd186506163668c2482f305e461a8531184905e628e800082ef0a046704129846224b2081c85b0185039642382b281bf00cc56e82f3150100c6105803081ab3f0c227404d820603544948cc31c0621ac4228a8f1296240402688be81ab04241d080d5035a06d42a4822481ab3e441ae40bf92c63182046ca9b135a02845064087810e1b2c4b5402d805a0392044c34712b20cc41158562810f03544b5899d0002037c4a780010a9615344218089010e02343e9872d017e04a44848d09107904a62c284ad108600042a6854b011a1f3c3df851d12fe491447640bf811a1f3c3df887d10ea21e42c280bf12fd0236044808d19ba474448440d58112021c4ce80010252057c06a8abd108615342a5892f11ae2f9c2ac8ff30afa20fc47a8d090f96426206ac12902be212419885591fe6288c2be888d124e000428e8089010e03dc68487270f6a) (q (ReplayFast.packedGroup 6 0x4a6c0098e05052e26940b080f2802700f470e81610d76194c34186bf0d0e004c01b82430169004e01e803109d20a04009800f19ae33dc6db8d210ada045a027cda107c201fa01ec03109d236841ff806d02c236846f383e1009e1eb4373807f1c3a00f4021406d82c2387435d8653001e12246d2404f82c2368470e8de707c2190c036804f1b420f8470e864302c236d48f18db080db0584036403d8d761af4230828102c21a0c35f8687007a01144f0854119d101b66d481dd1ae5013e0ee8d7b23c635fa018c1611c3a1aec32986830d0e42449bd82910189004e0078e1d02c21aec285880a801f004c018806d09d2003c6388ca1009e3224063812b18d9013e007803118e2004c09b8ca0801f058470e86bb0ca600c4036810f09d2004c0078e210a86141409b812b02a6056c0638cec801f058470e86bb0ca600c4036810f023e32fc3308667001e054c2a18511025e3022007c1611c3a1aec329803100da043c27480130cc2199c1f583f1009e003c138851119d604dc063815a809f37ec282804e821f19843338d151f421c7c0a9800f07e2342a036c031002638740b086bb0ca6190c03683e1021e01ac6f381651a2a346c68c8473080610246868d0b16fe1b8c37587830f5e325c25291e30562161c6888449030a121c657824d199d05960988013025e00846e9410f8062004c6388131194101b60098e1d02c21aec32986810d0a3894036854f194101b60a986810d0a153c4e2404f9be637e41f58c908063043c34186610d02199c0188fa10bd500c60098e1d02c21aec32986830d0e013c702827300da00c4340868715621a145ea8161134a276c07b8c6d01e7337c0ee8cd880631a0434380310d0a1a1c5598bd70caa2772036c1611c3a1aec32986870d06013c148909104e601b465181c71b7501b627a81611b5a32540ee8d76809f38740b086bb0ca61a0c35f8687009e0314774937b048602d46af84f51aa5013e0b08e1d0d021a0c2f5806d00261aec32986bf018a3ba49bd8243009610240278c791ab2357c6a28d411aa635446f3817f08e620a495d8c96809f1a0c343804e8097058458440139c3a058435d86530cc21a0434286670a3a03cc0878515064a0f840c48021009635246af8d45018a05fc2778a8b1dd20b549bd908d1ab211cc06b80131aa5012e28e86610cce03cc08785150d0a1a0470e8161064a0084343804b0d0605a435d865305224244207937d0702305414085ab0e0503ce0b0816501e6379c06b8c8482cb38740b086bb0ca61a0c3438d151c460494676828109d213b4703848b07be401c1488d5881e714740798ca3036631c40b2812518d9059634086850502132427484ed19220c941ff8c9481e738741fa8165037e1eb437391e5004203cc09d812f19a503ce35e86bf0d76341409280f282cb346c34186810d0e07346ea803302ca05ec092801b035633c20e6c1611b761aec1818a8b038f07746c241bf8b4211cc70e86430d061a1425284a307c20fd41f78441174d06ce6508c9d0d0a328c2d08be68357147c14040c58356031463c81dd1a7903160f180c4835705846428d4503b2359a028c6830d0e02d2021c0431922014463c4043808a010c6a8416997862172096c12d080e103409c8d051b8e374c279816883131a0c34086850d0e012c61c81a51786303a0b0c0211c3a0d843418687050a06e40b041758a864d8a0b0c0b51a91056e6e783eb1b8d054e5ce911b02a617743cc4153800a2a445cd81a51736446c010897503fa1fac3ae8af104be0eaa09fc28700bd01d6297807482671b2c09941078d1e1a2c5808175136e227c57640f18d96204c55e8f4116ad036e55e930716ad025607a809481771b2c5028be70fee2d5c53b86551346270c92389d4815f499466581611255025636580c28117071453e4083a582153a013c72110a203c2006c871001a009c06d8232804f187c1428653001a177c57a85dd06721a0c319848b004a009c11086c723ce056c1818033061a446a012d05b26be008c0578082801b2644006808b067209bc08380950ba602ec7a392fb004902ee0ad80958bbe041c30f8285001a00dc137808b067221c434181c1012a052c09f88511c62163c23181b30d8e08942c040958bbe041c05d800d04de022c0a680951c49053617880bc820f02ec30f8285001a00dc1378ee90bbe022c19c86830a0e26541a78937063e0bd43ce848b02b60c0407cc1f910a238c205dc5df0769025643892a30292062201bc26f18de4eea006c2850672187c3ba8247209e1dd42ef85d30bba053430f8339050a091c42881b3000a022c4388683004e07b43298037074a02547128bfd01760a9428785070292446c00691750ece1b5416780d1a4422cca04ac08b0c3e0a1434185df0672091c01386530d8e116401b8163254607b43ba85d30bba05344288871012a034413a832d069d00de30f82850bbe0ce4123865301164a8c0f687750ba617740a68851006e00bc04a83570602446a04ac2850a0e0bc40a4812f017a4a248fa82588117177c34183390d621d0c04a83390d621a0c3a1861f132203e4083808b1c6219e466085d481f326440d5861f0d060ce435886c70e8203e48f48743050a21c457a81530c6618ea0d5c35701f1041e4c88871036606ac261808b81f2336c30f868306721ac48f48743050a) (ReplayFast.packedGroup 6 0x36c0148021003a4b041e480f5033e030c15980ce81e700a434f805901be036c0148127053625641989075068e22f485c8d1d05de19b40748ccb031a08f2070caf90051037e01480dd806e251206dc69f1e9200a4021caf9005200842ef8042819b1b2c06d404b809a12d4452861d074e15ec01084c1009500a634f80290ff9023e34f87a3009a17b201bc5df006d00a608e80cd001200a402488130fc6023c3d1819f0b86196c3aa813281ab358c07d40cd8052035402488130fc6023c066889d033e1e8a066c0cd011e2cd206acf5b019b023c2fd83b9033e012440987b30fc6033408a80f51c162a1c6cf8c14819b0334047804910264ad41c487e31f6a1d5406a8201260e2bd459e40d5811e012440992b507121d543f180e11b3e2cec9838a96811f251406e80cd01aa023c3108285170d03764a2802900922064066869f0c964bfa06ac945019a1884014833910e20a1432983030c6a0462067c9af1506401455940cd819a00a402488130eaa00cc2df811314ce038451480cf016a4c1c50740cf822600a402488130fc64bd40cf8d9f14c50336014804910261f8c2df8fb5033e4bd405a40438086054a063c38302a503161618021045a3182028c61900c500e60288c4d17f6016462c80390a3e307c0c09375166501660068f48807300e4028cacb06120b8400b403997f600e407b89fc80732fec01c87e90f7248c407d802b1e9100e60d285f100a1005e01089fd133e00e45b58005009a2fec626800500b20e4400b816301f6055483083e1043212ac22080c51e8620047418147027241a42648f9e818b025c4a085a520cd00e600280590722005c0b18295143a0cb41178463084600e205ec3151f7102ee1f2840f02a5003e007821a8163003c39e4091801e2152040c00f19dd01fe007835a80eb003c49b406b801e47e2031c00f0d8d013e007867e809b01342a38000809b046c2a4804f00c6013401487fc80c7018c8de810901ea46ec07d8c9b00d62af44d68a811562024c80287d30e5a05cc04b88a11e9101ae03a91bb073a46f403588330822018c084857f0a92137c25380f501f6101403f85550f9e1d5c1598c2b01bd01fe8dd8c9b058101d62a4804c80db2b2c1468b6a80d70e742bf854909be19d419c825280c7046c0078c0280a33ed4632404f809e01442a4804d10a6179a028c39d0a9215fc64d88a10c3221da027c549073a15fc8de8c9b0c4204e4459404d87520202025c3a72522054c90c89df035d011601b894480730ce47e080d4806f00dc00281530072010e34f86cb0f760564323403d8afa03ea009c101001a04040028013002200e40cf815300ea00dc08386a510261d543658abd123205644da401382a600e403a80370d3e001408386a510261ecc1c0803d0202004c01c815300ea0014015831b017500f607d86d31f99004e0808039000a019c009810100ce001400692650eca00dc0a981f9017900e60808617006e001434f8153007200f42d980e924ca174c3b28043008a2574936932f031e04848bb891b0a7e1a72022c5d324ca16cc30b8d6302424cbc02b80bc8087040401e8039000a16cc07492650eca174c30b803702a615fc26080bc807b040401c8081020200e430b8037000a054c033801f24ca174c01e80fb0086147429880dd157a12cc6a384d509be03d40c6818f0d8a2f645ab924913d1010e00781010072001430b80670ba649940fc819f20e200dc0a9810d126e010c115920b0096053438d40438202185c0028037007241c4033819f007a043466581631a020d240028037020200e434f907100ce067c30b803d021a0cc45ff85d324ca007c0fc85cd1a021c2c7e0895d008605743278153008a0c34247853f06f1011629f83da8087001401c810100ce007c065846d1996185c01e81630ba62e3493281f90bf241c401b8043008a012e30b89990ca501160808067033e00dc0028153041e0d5c68081a88087190c0a98149026214fc00583db101601bc89981970e9a1e5c127821d019e05da01ec00f0af624dc0574039801a040201bc005170900c61c38152805b00340168617074e20ca011ca8f241216cc259857f0162405a00ac04d0009004e006925c801f003c0a280211b4204b4007ce1d02c21aec329800f0062005435e86690cc6199c246827500c64a8c3b58435264a208446f86670046004c0ba8da080631afc011801302c219843338363029204bc28b4023801e38740b086bb10150056011800f002a15b470e81610d760332011c00f002a004c330866712c24b9c28b4015802a024470e86650d76008c31a86048047387400781610d76194c2468344802b199400786bb0c16008c0318031002a0312018c6bf0cd20c9c35e86830d0e199c7028f79065d008e70e81610d76194a00ac0131b420f8470e864302c21a0c35f86850d76194c13986f915163ba41218023007200cc0288c791ab235146a98e2d1a8235240358471049e0b6416a8cf71a9a05f441481950dce11041db8f3e802738740b086bb0ca6003c332801300c61dcc31a4013801e004c6d08403194238740b086bf0d760d8c09d8c6d002a0a02009cda10806004c02581611b72387435d829703ba360a009c03109d236841ff86830d0a1a1c1408013008a010c43d8ce8802700c4274828102c238746f386bb0d061a14343804f0dc6)))) (q (q (ReplayFast.packedGroup 6 0x1e94360810f0ffa49ac4b187eb0e9e1f843ee80e310c20ccc14a81270fb6200c9a1803d087e014c3118034802b1eec08780050bbe005431187fd0c1e49ac43080e312c61fac3a78053087e019c329835504ee4302029c8e11bbd00563dd810f0ffa16ac09380150fc21f7401ac10f1a56034200ac0e30b85003600a800d018a17aa016c0071e91003e09b802c801b00547a480c5000a003c0628617151614fc0068015006a174c93580d1021e07143dd81a11a4a1d640b3806d211203c4843403595c2014c01a85d3236d014e02992c1006a0424007813b0272185c0348a8b01cd00d60928015018a13648ec85ed09ba1b042ea809d0d8a0034035811b006a4d0c907406b89ba1b042ea857f001a067c04e80f5023606b43dd926b087e218403580a10eb61cac0b9815501b5046e084926c818b014c2ef80c481c7068c93540c580120054087800f00e31ff40a687ba80d7008415940539e92005629e8000801f214c68b8f210912003c8db80c50139003e29f800f1a2e3c84244818102ae0c0c08f83c907420eb41cd82bb002a428426e8052802b003c00a869b00e212cc357879100d606da066c01914ad02be8c78edf02364662007c0af0212003a057ca7500e206e40668129013a1a6c25981811c5602bc3cd851501c6135c57040cd825215fc03880cd1d7e4db457040cd90c2054c3fe80cd034e1eea0a9c07124d50336094857f00e20274362815320e600cc0668a2c82a700cc0aa8303208504a6429818100e246dc1c087bb24d61ff401981a711de036a007c69b00e212cc1498005227a14ec94f86b7001e04a2024c31925fd00de01b80f7009105360fe80d0807700ec10681cb0c1605162438ad6825f04bc8d04137808a028457d4133804a0ab2066c0c101420332098ce5502363f1a097d1a90aa6419a096c029013a1382067c0cf0b0a0362054c0a7007a087c41d80a88243031c7e6411d87c6054a08dc3e702a504661f58152820f0fc40a940fb87e6054a079c49902a503c61fa815281bf0f040a940d78a56054a062c5510b3502c62a8843c815f154492d40a98aee03ea053c42d01f502762bd80fa812f12ec07d40938d6203ea021c0d70085022e01091e0803700cc00d40878042029a03dc02107a901b601081ea80bb15fc0cc40538b3a228c2cd404388ea021a01ccca9159d00ae430917508c90096146828b015d00662498152802f10fc3dd809d1f99001e003800d0bd5001e00392ff10e22552003c019004a0a146f5861b0ca61234015848b00860d5c00b8019004a0a146f5861b0ca61234003802b80562452003c019004a0a1430d86530916123400687fd0c96188c026810f0b5a0ce407d80391a66001c4bd80de807302e40798807007201b2021c339001a186c283807b00c60c240a48145081e11741cf8d70804b0a1430d86530be20d1400687fd00320ce4142861b0ca600942f893d30a0e0bc432587590e5201343ba8247033e017414880970f9a44d4031857d060602a4021809302e100962f893d313a100664c880b1001a1ff431183390c36043c14285f125ba1fbc012905b00a60d1c0f7848b00322b34474819f02262ca4718808b16fa150c06240b18a0e186c14285f10c4600343fe83390162122c82d81ef0292051456940b1850a186c029c339244d001e00384ab001a1ff4087891701a1001e7e6874100a603ec00687fd0b5a001c6058b21095a1a541458b4f15bd001e7e68053000e11040624007801a1ff4142861b0042069405880070fc21fac32987dd0eba188c08793071a56012457a80dc8163013421f4007801a1ff40d2833917ce3ed497f80b1000e15fc71340c5887e00343fe85ad018a00cc2f882850c36041c3a080fb087603c42cc841506064692083c00d0ffa03644cd8e26818b03ac06280fb0e82036400687fd1c4e041c068851f0516197a062c55101e2031420a843e818b03ac06c80d1095a0a2c17640138026031201cc0130071005e009801680db004c036401580260052045c0130115045e00989e6811b004c04640bf802602fa051c013014503ae00980ea8127004c0494113802605aa077c01301dd006e009801a8153004c054410f80263182086c013085d042e00985fe820f004c525410180262952079c0130b4503c600982c081d3004c8e940e180262c4206fc01314f903760098b0481b7004c5b540d98026307a067c013189903360098b3e8183004c51340af80262b72024c013168501160098a18806f004c4df402d802626ea014c4b501f5004e0148013001a2512009c0e1140a004c014402393ae03dc5e74013928a00dc01181a1005a038401085df002603c402440438ff24c1c06c4037805a0e5406e4023a4a6008c3d1819f01c200b401085df008a012407680f0804700b42d986110042494c01b804901da204c2238755062e010c074857f074e008c8f784f91a862924208855501f5010e0219252812b177c8ea408fa5ea0454995918c80cf00ac0854059a21a03ea025c37101ee18e2016c0df01b600a434f80cd0096049c4ac805900ce00b40474059925215ec1be818d265e34fc00685ec809700a434f805901c2036c06680df0092204c3aa80290042012c04a80c08097036c014804b015d033607980e101be01244098755005200840678067033e0332067c0fb01be012440983170eaa) (q (ReplayFast.packedGroup 6 0x1455e830f001e2a7400c918e8023003c002800903362042007c00300220014505800e8023000c0028011002600c4000851d002a006c3a38cc9158e024c25588f88037000c018800d000214740028ab324261edc3f38a0f00620ef200ac003000a2af41878011002600c4006803d03920054010903d232500560018013000214740088031007a1b4c3d892290f6e1f9c007800d0392001455e830f0b7e0024617845308ba45447188aad2636053c010814700a1004e0048005154d00460bc8002801f00146ca400d9086000a004c1bd0005001e1ed802a800b057c001c02d000e0014001800d1e92002400792650bbe0f6c010801109b6050c0a0802a802300140038f490006003c00f80090bbe01846658d13001a49941ed81bb0ba602ea007c0071e92000c00685df001e020c8e0400f9e92001c00185df001a185c05b83db0012043c9b680d901be001493587bb034200547a840098006001c7a48617000a00342ef801318ea02dc1ed80090126027406a812d075a003c03f814b06062a2c08584ca801f000c04e802900b6043c01091e7001e00447c281191f1100460108003001a03bc04680df215a466408681a10199003e001800d1c7a004476d400980263d2400380030012003c9598182801f0024001800d000e3d240e480cf0bbe185c00980b707b631d40878ebf0042006c181810f00060034545800f1f323dac0e280a2801f000c00680ef001e037c0564009800600340038f490392033c2ef8617002602dc1ed8c75021e002475f80210292006e001800d233a3e34008c0df01dd002600180071e92185c00980b718ea004405880b30011004e0028f49000e177c0018617021e00340cf9265003e332c2e985cd07b6035400986af00363154076807500761a7402b80bb0f76000c00680cf01721474269804f0512008415587530f7a036406f84f68037004c00180071e92174c06a85df000a49948f7801b05ae017200dc14515ae48cc0d840138006001c2e980d5000a499400e80b10bf2002697f8003001a07240678015119e10fa003cf49000e0014038810e800f17ac0028007037202d4001804d0066001c18180b3002a3d2a002c0090007004c09d80050a12000c02180051e92001c00982f10f76186400d803d00ea04cc3ad87b90ea64b943ac87e7004a21847e6926b034200e48ba84cd09a232c432c8381006a4bfc01b810f0c52036c315807b0632034413c84ff010d006e7a480050f763f3400380d10036014c03440438606004a01cc5df0ffa25d408740039e92001c0598039002a000a01cc0050a1100569358861014210fa009c0051e92001c0098015037100de97f87590fea03a42fb4015806e004c00a83310086022401c4043866203b401cc0d1027e043a01bc013000a3d240038c73002a067c01b875324d63f342818861004200e48f7804316ae01240538e69196a10fa021cf49000a001c00a8013033e00dc6398fcd0a06008401c86170b66062c087805f19c62184935875324ca01ac06c80db01a21a6c024811f05ca13ec048808100ce177c5718c8f002d00e692b80e91f6d005600287ba802700143dd8f49000e004c0d0926a80273d2400380210026218493580051f9a140c7d392791e96026c159875b0e561d643a58167002a002c02382770c9e088c85890b704ae00e423a84e902de049427f8fee8073008430c8d4b007242d4067803d06be018a01cc6190042352c0e4803d00c60d7c02340158042070c045881511aa1fc407689c8802700840028f49000e49ac7e6843f10c2140c0508886800b3d241848039000a001c97a83bf0bbe1ff4144801501d60cdc087801301ba038402281a305fd00e67a48309066e01640cf8015066e00140038033022a1c6428d80950072045c8ed80ff24f20dfc3fe932b011e24b40c8800b068e0c840c3806f02024bfc0fa91391ede41545668bf70b4e02840a880428073005408a80f5000e01b45f38a57181600e425487fd00ca1332036ce27002a045407a800724d6036401c8d9d0ffa01963db87e7017d00e600280070a36025419b803880b3004c0684015800a177c0028543000e005403c808500b21cc43d2873507a2064a02cc007002a01e404287fd000a150c19b91d500b20a2433d8fb100ca0f4c90f80cb067a3bc493580db017a4bfa02cc005066e001c69b922f0322041449680f500f237f48ea8015010a150c0c3813925fe01641e9921f00ee4f4c7aa807c80b31ff419b80bb0702284432b80590fd23f343dc907e80934b942558155014a0122033c5b300cd01ae07289250342030201bc021260e00dc1594067812e02a2015c02b015d01460978353023246748318553232d00ae0158ed90232462a015c11d020e3b6a00bc1311f89005602880151e9200ac153800d0a12005c2ef87fc805700347e68051002a00340c080d1051649ac21f81a1024200aa028c015001a1acc0c08f4906620344028803d00ce006c0298e2700d3035c0108f6480a7177c3fe814d021d006e1538a5713d22f9c00d84ab1e9a3d945ca87590fce059c02985df017e1ff2033c2a70a11014e09a80d701f60684089806c806b00f40538460802b3d243dd800d000a00542ef87fd25fe043c09383330d663f34935886101c6258c3f087eb0fba1d3c0298051087e02841c48bb3044e17cc01a4053852a) (ReplayFast.packedGroup 4 0x13342548c0a801f000c12f80210012210c000851d000a003c5f3810313a9003e001802104be210c0078009001a270449289d2802300544f480130d9a000c2ee80108033017c4f840158006004c2ee8009002a0032005c003067200846e8850d0c3e0024013823f00163ba4132803f03821174088401780122fbc006813f1605005607b8f528027000c00a802102f2210c00680010a3a0014004809f002e015400d80190702454412e90ad24463e9c00980df13d602645f440198006005c0bc8001028e006200dc003001a0084421800500120684504807306e2006c44580ab04be285200cc0192155006e00680050012012a00bc003013e00240bc800503723814617829101f226940178229002d0056001802102f200340028009034a027c00a801b037230bc19c80f9050a3b6424e915903ba002a00dc003004200340d28179002a210c00090ab22a242b48588119028e3a5200ac00302f200041c08015028e006674a810721610056001809f02f200140dc829101f200bc015401380060034004884300450046006800917f203dc4fd400f8d9a2762006c00302f20014007800d0026031c54e400d800600440028abd0bba00340da8003061e004400785dd000a2af40918021001a463c8a8919901be0672008c0110012003c1d780030042))) (q (ReplayFast.packedGroup 3 0x4c2c7a68ada800b000c00880130bba00840bc800d04be005400280f3000e002c9858b68801700243ad87b90191001e00181790026004400a800501e6177400780210012210c000851d00161d6c3dc8bd300361332002c00302f21a6400880130bba0084000851d000a002407e8dd10256001c0b685cf01a5002e00180130022005400685dd04be00840bc884305664c2c0cf81a11692287c079800a8037000c2ee817910860034000851d0cba12ac79e8381018e001c7e580f3023a2ebc7e3861d007a0baa003c00302f2210c0028009000241940a08006802b000c12f80210012210c000851d000a2f9c061875b0f72) (q (ReplayFast.packedGroup 2 0x140038b208003000c007801100420024421800d0002147402f8c15000e2f9c42d8f4c801f000c002801100022e347438147027a0102005c0031086177412440078d9a000c00880130bba0024003875b0f7236747a940078006001400880130bba00840038331050e005c0068b3100424c8400c4007801a) (ReplayFast.packedGroup 0 0xc18780031086004c0028001000e002c58540078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37740 : (runProg 6 (evenMask 217) (s37740,get4 s37740 0) p37740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h96 h104 h115 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s37740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7221,(R u1 Z3 1)⟩,⟨Z1051,Z5194,Z1051,Z1051⟩,⟨Z1848,(R (R Z5795 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2761,Z6628,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z182 76),Z4292,Z7493,(R u76 Z182 76)⟩,⟨(R u96 Z1210 96),Z5338,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1997 7),Z5982,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6768,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4548,Z7605,(R u76 Z470 76)⟩,⟨Z1424,(R Z5468 u115 115),Z1424,Z1424⟩,⟨Z2222,Z6190,Z2222,Z2222⟩,⟨Z3388,Z6866,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4708 u63 63) u115 115) u127 127),Z7735,(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5671 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6432 u104 104),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3641,Z6992,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3875,Z7253,(R u65 Z21 65)⟩,⟨Z1088,Z5227,Z1088,Z1088⟩,⟨Z1897,(R Z5817 u112 112),Z1897,Z1897⟩,⟨(R u126 Z2818 126),(R Z6674 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R Z4342 u112 112),Z7516,Z267⟩,⟨(R u121 Z1279 121),(R Z5375 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z6014,Z2053,Z2053⟩,⟨(R u64 Z3077 64),Z6803,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z535,Z4582,(R Z7624 u104 104),Z535⟩,⟨Z1485,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1485,Z1485⟩,⟨Z2244,Z6238,Z2244,Z2244⟩,⟨Z3446,Z6891,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z875 20),(R Z4921 u78 78),(R Z7754 u104 104),(R u20 Z875 20)⟩,⟨Z1752,(R (R Z5704 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2459,Z6494,Z2459,Z2459⟩,⟨Z3674,Z7062,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4096 u78 78) u112 112),Z7309,(R u1 Z37 1)⟩,⟨Z1123,(R (R Z5276 u63 63) u127 127),Z1123,Z1123⟩,⟨Z1924,(R (R Z5845 u112 112) u115 115),Z1924,Z1924⟩,⟨(R (R Z2877 u115 115) u127 127),Z6724,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4412,Z7545,(R u71 Z325 71)⟩,⟨Z1340,(R (R Z5407 u63 63) u127 127),Z1340,Z1340⟩,⟨(R u121 Z2126 121),Z6068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z6824 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4620 u63 63) u127 127),Z7656,(R u76 Z587 76)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5541 u63 63) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2276,Z6354,Z2276,Z2276⟩,⟨Z3522,Z6921,Z3522,Z3522⟩⟩,⟨⟨(R Z916 u84 84),(R (R (R Z4978 u63 63) u78 78) u127 127),(R Z7808 u104 104),(R Z916 u84 84)⟩,⟨Z1773,(R (R (R Z5746 u63 63) u115 115) u127 127),Z1773,Z1773⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6532,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3722,Z7127,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,Z7354,(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5304 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u104 104),(R (R (R Z5868 u63 63) u115 115) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),Z6745,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4499,Z7584,(R u65 Z415 65)⟩,⟨Z1385,Z5443,Z1385,Z1385⟩,⟨Z2185,Z6130,Z2185,Z2185⟩,⟨Z3341,Z6844,Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4663 u112 112),Z7693,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R (R Z5580 u63 63) u115 115) u127 127),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2325,Z6392,Z2325,Z2325⟩,⟨Z3574,Z6962,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z981 20),(R (R (R Z5035 u63 63) u78 78) u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1818,(R Z5770 u112 112),Z1818,Z1818⟩,⟨(R u116 Z2706 116),Z6576,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3775,Z7175,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7226,(R u1 Z7 1)⟩,⟨Z1058,(R Z5201 u112 112),Z1058,Z1058⟩,⟨(R u116 Z1858 116),(R Z5800 u112 112),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2769,(R Z6636 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4308,Z7497,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R Z5356 u112 112),Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z5990,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6774 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z482 76),Z4555,Z7609,(R u76 Z482 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5473,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2232,Z6200,Z2232,Z2232⟩,⟨Z3415,(R Z6874 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),Z4716,Z7740,(R u1 Z823 1)⟩,⟨Z1729,Z5678,Z1729,Z1729⟩,⟨Z2412,Z6446,Z2412,Z2412⟩,⟨Z3647,(R Z6996 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3931,Z7259,(R u65 Z25 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5234 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,(R (R Z5827 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2837,Z6692,Z2837,Z2837⟩⟩,⟨⟨Z271,Z4358,Z7522,Z271⟩,⟨Z1302,(R Z5383 u112 112),Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6028,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3106 116),Z6809,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4588 u63 63) u127 127),Z7631,(R u76 Z575 76)⟩,⟨Z1496,(R Z5499 u115 115),Z1496,Z1496⟩,⟨Z2250,Z6252,Z2250,Z2250⟩,⟨Z3455,Z6895,Z3455,Z3455⟩⟩,⟨⟨Z895,(R (R (R Z4936 u63 63) u78 78) u127 127),(R Z7760 u104 104),Z895⟩,⟨Z1756,(R Z5712 u115 115),Z1756,Z1756⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3689,Z7092,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4119 u63 63) u78 78) u127 127),Z7321,(R u1 Z41 1)⟩,⟨Z1127,(R (R Z5284 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1937,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1937,Z1937⟩,⟨Z2888,Z6730,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),Z4470,Z7561,(R u71 Z332 71)⟩,⟨Z1347,(R (R Z5416 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2151,(R Z6082 u104 104),Z2151,Z2151⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6831,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4640,Z7667,(R u80 (R u76 Z591 76) 80)⟩,⟨(R u96 Z1581 96),Z5556,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u76 Z2283 76),Z6362,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3530,Z6947,Z3530,Z3530⟩⟩,⟨⟨Z943,(R Z5004 u78 78),Z7827,Z943⟩,⟨Z1788,(R (R Z5751 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6544,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3732,Z7131,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z88,Z4244,Z7358,Z88⟩,⟨(R u71 Z1165 71),(R (R Z5311 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z6752,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4504,Z7589,(R u65 Z424 65)⟩,⟨Z1390,(R Z5447 u112 112),Z1390,Z1390⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨Z3355,Z6850,Z3355,Z3355⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4670 u63 63) u112 112) u127 127),Z7705,(R Z651 u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5585 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z6408,Z2332,Z2332⟩,⟨Z3589,Z6967,Z3589,Z3589⟩⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R (R (R (R Z5041 u63 63) u78 78) u112 112) u127 127),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1823,(R Z5774 u115 115),Z1823,Z1823⟩,⟨(R u116 (R (R Z2715 u84 84) u115 115) 116),(R Z6584 u104 104),(R u116 (R (R Z2715 u84 84) u115 115) 116),(R u116 (R (R Z2715 u84 84) u115 115) 116)⟩,⟨Z3782,Z7182,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,Z7241,(R u1 Z13 1)⟩,⟨Z1072,Z5210,Z1072,Z1072⟩,⟨Z1871,(R (R Z5806 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2803 126),Z6650,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4313,Z7503,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5362 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2035,Z5998,Z2035,Z2035⟩,⟨(R u57 Z3032 57),Z6794,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4563 u112 112),Z7614,(R Z514 u12 12)⟩,⟨Z1447,Z5479,Z1447,Z1447⟩,⟨Z2236,Z6210,Z2236,Z2236⟩,⟨Z3424,Z6880,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),Z4723,Z7744,(R u65 Z847 65)⟩,⟨Z1739,(R (R Z5688 u112 112) u115 115),Z1739,Z1739⟩,⟨(R Z2426 u63 63),Z6460,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3656,Z7003,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4062 u78 78),Z7265,(R u65 Z29 65)⟩,⟨Z1109,(R Z5253 u115 115),Z1109,Z1109⟩,⟨Z1909,(R (R Z5834 u63 63) u127 127),Z1909,Z1909⟩,⟨(R Z2851 u63 63),Z6713,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4368 u63 63) u127 127),(R Z7526 u104 104),(R Z296 u72 72)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5388,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z6036,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6813 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4596 u112 112),Z7643,(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5507 u63 63) u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2259,Z6268,Z2259,Z2259⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩,⟨⟨Z908,(R Z4952 u78 78),Z7767,Z908⟩,⟨Z1760,Z5723,Z1760,Z1760⟩,⟨(R u57 Z2522 57),Z6510,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3707,Z7101,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,Z7328,(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R (R Z5293 u112 112) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5856 u63 63) u115 115) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2917 116),Z6736,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4478,Z7572,(R u7 Z338 7)⟩,⟨Z1363,Z5421,Z1363,Z1363⟩,⟨(R (R Z2162 u46 46) u58 58),Z6100,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z6835,Z3318,Z3318⟩⟩,⟨⟨Z602,(R (R Z4648 u63 63) u127 127),Z7675,Z602⟩,⟨(R u96 Z1633 96),Z5563,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3550,Z6952,Z3550,Z3550⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5019 u78 78),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1793,Z5757,Z1793,Z1793⟩,⟨(R u116 Z2599 116),(R Z6552 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3739,Z7136,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4256,Z7367,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5317,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z5962,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4519,Z7593,(R u65 Z431 65)⟩,⟨Z1394,(R (R Z5453 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2197,Z6158,Z2197,Z2197⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4683,Z7712,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5656 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨Z3606,Z6974,Z3606,Z3606⟩⟩,⟨⟨Z1025,(R (R Z5048 u78 78) u115 115),Z1025,Z1025⟩,⟨Z1831,(R (R (R Z5782 u63 63) u115 115) u127 127),Z1831,Z1831⟩,⟨Z2719,Z6600,Z2719,Z2719⟩,⟨Z3787,Z7206,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,Z7249,(R u1 Z17 1)⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨Z1888,(R (R Z5813 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2812 126),Z6658,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z259,Z4330,Z7512,Z259⟩,⟨(R u121 Z1271 121),Z5370,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨(R u121 Z3048 121),Z6799,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4575,Z7619,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5487 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,⟨Z3430,Z6887,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4728 u63 63) u127 127),(R Z7749 u104 104),(R u65 Z854 65)⟩,⟨Z1744,(R (R (R Z5692 u63 63) u112 112) u127 127),Z1744,Z1744⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6476 u104 104),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3665,Z7031,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u78 78),(R Z7278 u104 104),(R u65 Z33 65)⟩,⟨Z1115,(R (R Z5267 u63 63) u127 127),Z1115,Z1115⟩,⟨Z1920,(R Z5841 u112 112),Z1920,Z1920⟩,⟨(R (R Z2873 u115 115) u127 127),Z6719,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4392,Z7533,(R u7 Z304 7)⟩,⟨Z1322,(R Z5397 u112 112),Z1322,Z1322⟩,⟨(R u121 Z2119 121),Z6052,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z6818,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4610,(R Z7647 u104 104),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5531 u63 63) u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2268 u12 12),Z6284,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3515,Z6911,Z3515,Z3515⟩⟩,⟨⟨(R Z912 u84 84),(R Z4962 u78 78),(R Z7787 u104 104),(R Z912 u84 84)⟩,⟨Z1764,(R (R (R Z5737 u63 63) u112 112) u127 127),Z1764,Z1764⟩,⟨(R u121 Z2550 121),Z6518,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3713,Z7112,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,Z7346,(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R Z5298 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1959,(R (R Z5862 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4488 u112 112),Z7580,Z387⟩,⟨Z1375,Z5427,Z1375,Z1375⟩,⟨Z2175,Z6118,Z2175,Z2175⟩,⟨Z3323,Z6840,Z3323,Z3323⟩⟩,⟨⟨Z620,(R (R Z4656 u112 112) u115 115),Z7689,Z620⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5575,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6382 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,Z6956,Z3568,Z3568⟩⟩,⟨⟨(R u20 Z973 20),(R Z5026 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1814 u115 115),Z5766,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2635 u52 52),Z6568,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3754,Z7154,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4275,Z7489,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1194 20),Z5321,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u7 Z1992 7),Z5974,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6760,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4530,Z7599,(R Z461 u12 12)⟩,⟨(R u20 Z1409 20),Z5460,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2216,Z6180,Z2216,Z2216⟩,⟨Z3382,Z6860,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R Z4700 u115 115),(R Z7723 u104 104),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5665 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,⟨Z3620,Z6983,Z3620,Z3620⟩⟩,⟨⟨Z1044,(R Z5054 u78 78),Z1044,Z1044⟩,⟨(R Z1842 u52 52),(R (R Z5787 u63 63) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6610 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3805,Z7217,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R Z7222 u104 104),(R u1 Z4 1)⟩,⟨Z1053,Z5196,Z1053,Z1053⟩,⟨(R u116 Z1852 116),(R Z5796 u112 112),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2764,Z6630,Z2764,Z2764⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4298,Z7494,(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 Z1217 96),(R (R Z5339 u63 63) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u71 Z2016 71),Z5984,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6769,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,(R (R Z4551 u63 63) u127 127),Z7606,Z476⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5470,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2223,Z6192,Z2223,Z2223⟩,⟨Z3390,Z6868,Z3390,Z3390⟩⟩,⟨⟨Z811,Z4711,(R Z7736 u104 104),Z811⟩,⟨Z1723,(R Z5673 u112 112),Z1723,Z1723⟩,⟨Z2401,Z6434,Z2401,Z2401⟩,⟨Z3642,Z6993,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3881,Z7254,(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5229,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1898,(R Z5820 u112 112),Z1898,Z1898⟩,⟨Z2825,(R Z6678 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4344 u112 112),(R Z7517 u104 104),Z268⟩,⟨(R u121 Z1280 121),Z5376,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,Z6018,Z2054,Z2054⟩,⟨(R u64 Z3090 64),Z6806,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4584,(R Z7626 u104 104),(R Z545 u79 79)⟩,⟨Z1487,Z5495,Z1487,Z1487⟩,⟨Z2245,Z6240,Z2245,Z2245⟩,⟨Z3447,Z6892,Z3447,Z3447⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4930 u78 78) u112 112),Z7755,(R u20 Z877 20)⟩,⟨Z1753,(R (R Z5706 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u64 Z2460 64),Z6496,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3675,Z7083,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4111 u78 78),Z7310,(R u1 Z38 1)⟩,⟨Z1124,Z5279,Z1124,Z1124⟩,⟨Z1925,(R (R (R (R Z5846 u63 63) u112 112) u115 115) u127 127),Z1925,Z1925⟩,⟨Z2878,Z6725,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),Z4416,(R Z7547 u104 104),(R u71 Z326 71)⟩,⟨Z1341,(R Z5409 u115 115),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z6825,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4623 u112 112),Z7659,(R u76 Z588 76)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5549,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u76 Z2277 76),Z6356,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3524,Z6922,Z3524,Z3524⟩⟩,⟨⟨Z917,(R (R Z4995 u78 78) u112 112),(R Z7809 u104 104),Z917⟩,⟨Z1777,Z5748,Z1777,Z1777⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6536,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3725,Z7128,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4236 u115 115),Z7355,(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5306 u63 63) u115 115) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1972 u104 104),(R (R Z5870 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2950 121),Z6747,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4500,Z7585,(R u65 Z418 65)⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨Z2186,Z6132,Z2186,Z2186⟩,⟨Z3351,Z6845,Z3351,Z3351⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4664 u112 112),Z7694,(R (R Z647 u78 78) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5581,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2326,Z6400,Z2326,Z2326⟩,⟨Z3575,Z6963,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5036 u78 78) u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1819,(R Z5771 u112 112),Z1819,Z1819⟩,⟨(R u116 Z2709 116),Z6578,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3776,Z7177,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,Z7227,(R u1 Z9 1)⟩,⟨Z1064,Z5202,Z1064,Z1064⟩,⟨(R u116 Z1860 116),(R (R (R Z5801 u63 63) u112 112) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2770,Z6638,Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4310 u63 63) u127 127),Z7498,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),Z5357,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z5992,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6775,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,Z4556,Z7611,Z486⟩,⟨(R u96 Z1433 96),(R Z5474 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2233,Z6202,Z2233,Z2233⟩,⟨Z3417,(R Z6875 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4718 u63 63) u127 127),Z7741,(R u65 Z840 65)⟩,⟨Z1734,(R (R Z5679 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2422 u63 63),Z6448,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3651,Z6997,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3939,Z7261,(R u65 Z26 65)⟩,⟨Z1103,Z5247,Z1103,Z1103⟩,⟨Z1903,(R Z5828 u115 115),Z1903,Z1903⟩,⟨Z2838,Z6698,Z2838,Z2838⟩⟩,⟨⟨Z292,Z4360,Z7523,Z292⟩,⟨(R (R Z1310 u30 30) u58 58),Z5384,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3117 116),Z6810,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z576 76),Z4590,Z7633,(R u76 Z576 76)⟩,⟨Z1497,(R Z5500 u115 115),Z1497,Z1497⟩,⟨Z2253,Z6256,Z2253,Z2253⟩,⟨Z3456,(R Z6896 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z897,(R Z4946 u78 78),(R Z7762 u104 104),Z897⟩,⟨Z1757,(R (R Z5716 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6504,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z7095,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4120 u63 63) u78 78) u127 127),Z7322,(R u1 Z42 1)⟩,⟨Z1128,(R Z5285 u112 112),Z1128,Z1128⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5851 u63 63) u112 112) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),Z6731,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4472,Z7567,(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1348,(R (R Z5417 u63 63) u127 127),Z1348,Z1348⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6084 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6832,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4644,(R Z7668 u104 104),(R u76 Z592 76)⟩,⟨(R u96 Z1584 96),Z5557,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u76 Z2284 76),Z6364,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3531,Z6949,Z3531,Z3531⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5011 u63 63) u78 78) u127 127),(R Z7836 u104 104),(R Z964 u84 84)⟩,⟨Z1790,(R (R Z5752 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u116 Z2589 116),Z6546,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3733,(R Z7132 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,Z7359,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1976 u104 104),Z5956,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2954 121),Z6753,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4510 u63 63) u127 127),Z7590,(R u65 Z427 65)⟩,⟨Z1391,Z5448,Z1391,Z1391⟩,⟨Z2191,Z6142,Z2191,Z2191⟩,⟨Z3359,(R Z6851 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z657,(R (R (R Z4671 u63 63) u112 112) u127 127),Z7706,Z657⟩,⟨(R u1 Z1672 1),(R (R Z5586 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,Z6410,Z2334,Z2334⟩,⟨Z3593,Z6968,Z3593,Z3593⟩⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R (R Z5042 u78 78) u115 115),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨(R u116 (R (R Z2716 u84 84) u115 115) 116),Z6588,(R u116 (R (R Z2716 u84 84) u115 115) 116),(R u116 (R (R Z2716 u84 84) u115 115) 116)⟩,⟨Z3783,Z7185,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,Z7242,(R u1 Z14 1)⟩,⟨Z1073,(R Z5215 u112 112),Z1073,Z1073⟩,⟨Z1876,(R Z5808 u115 115),Z1876,Z1876⟩,⟨(R u126 Z2806 126),Z6652,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4316,Z7506,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),Z5363,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,Z6000,Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z6795,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4564 u112 112),Z7615,(R Z515 u12 12)⟩,⟨Z1461,(R (R Z5480 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2237,Z6212,Z2237,Z2237⟩,⟨Z3425,Z6882,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),Z4724,Z7745,(R u65 Z849 65)⟩,⟨Z1740,(R Z5689 u112 112),Z1740,Z1740⟩,⟨(R Z2427 u63 63),Z6464,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3658,(R Z7011 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4074 u78 78),Z7266,(R u65 Z30 65)⟩,⟨Z1110,Z5256,Z1110,Z1110⟩,⟨Z1911,(R (R Z5836 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2854,Z6714,Z2854,Z2854⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4380,Z7527,(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5389 u63 63) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6040,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6814,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4602 u115 115),Z7644,(R u76 Z580 76)⟩,⟨(R u126 Z1533 126),(R (R Z5508 u63 63) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2264 u12 12),Z6272,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3505,Z6904,Z3505,Z3505⟩⟩,⟨⟨Z909,(R Z4957 u78 78),Z7772,Z909⟩,⟨Z1761,(R (R Z5724 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2538 121),Z6512,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3708,Z7104,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,Z7329,(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5295 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,Z5858,Z1955,Z1955⟩,⟨(R (R Z2928 u104 104) u128 128),Z6737,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4480,Z7575,(R u7 Z340 7)⟩,⟨Z1365,Z5422,Z1365,Z1365⟩,⟨Z2163,Z6102,Z2163,Z2163⟩,⟨Z3319,Z6836,Z3319,Z3319⟩⟩,⟨⟨Z606,(R Z4651 u112 112),Z7677,Z606⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z5565 u63 63) u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3563,Z6953,Z3563,Z3563⟩⟩,⟨⟨(R Z969 u115 115),(R (R (R Z5020 u63 63) u78 78) u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1796,Z5758,Z1796,Z1796⟩,⟨(R u116 Z2602 116),Z6554,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3741,Z7139,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4266,(R Z7372 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),Z5318,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z5964,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6757,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,Z4524,Z7594,Z436⟩,⟨(R u20 Z1396 20),Z5455,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2198,Z6168,Z2198,Z2198⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4688,(R Z7713 u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5658 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨Z3608,Z6976,Z3608,Z3608⟩⟩,⟨⟨Z1028,(R (R (R (R Z5050 u63 63) u78 78) u115 115) u127 127),Z1028,Z1028⟩,⟨Z1833,Z5784,Z1833,Z1833⟩,⟨Z2735,Z6602,Z2735,Z2735⟩,⟨Z3789,Z7209,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7250,(R u1 Z18 1)⟩,⟨Z1077,(R (R Z5221 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1893,Z5814,Z1893,Z1893⟩,⟨(R u126 Z2813 126),Z6664,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z261,Z4332,Z7513,Z261⟩,⟨(R u121 Z1274 121),Z5371,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2048,Z6008,Z2048,Z2048⟩,⟨(R u121 Z3060 121),Z6800,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4578,Z7620,(R u76 Z522 76)⟩,⟨Z1478,(R (R Z5489 u112 112) u115 115),Z1478,Z1478⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,⟨Z3441,Z6888,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4730 u63 63) u127 127),Z7750,(R u65 Z856 65)⟩,⟨Z1746,(R (R Z5697 u63 63) u127 127),Z1746,Z1746⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6480,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3670,Z7040,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u78 78),(R Z7283 u104 104),(R u65 Z34 65)⟩,⟨Z1116,(R Z5270 u112 112),Z1116,Z1116⟩,⟨Z1921,(R (R (R Z5842 u63 63) u112 112) u127 127),Z1921,Z1921⟩,⟨(R Z2874 u115 115),Z6720,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4395 u112 112),Z7539,(R u7 Z305 7)⟩,⟨Z1336,(R Z5401 u112 112),Z1336,Z1336⟩,⟨(R u121 Z2121 121),Z6056,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z6819,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4614,Z7648,(R u80 (R u76 Z584 76) 80)⟩,⟨(R u126 Z1544 126),(R Z5537 u115 115),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2270,Z6292,Z2270,Z2270⟩,⟨Z3517,(R Z6912 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z913 u84 84),(R Z4964 u78 78),(R Z7798 u104 104),(R Z913 u84 84)⟩,⟨Z1765,(R Z5738 u115 115),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6522,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3715,Z7114,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4227 u112 112),Z7347,(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z5299,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1960,(R Z5863 u115 115),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4490,Z7581,(R u1 Z389 1)⟩,⟨Z1376,Z5428,Z1376,Z1376⟩,⟨Z2177,Z6120,Z2177,Z2177⟩,⟨Z3324,Z6841,Z3324,Z3324⟩⟩,⟨⟨Z621,(R Z4659 u112 112),Z7690,Z621⟩,⟨(R u96 Z1643 96),(R (R Z5576 u63 63) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6384 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z6958,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z975 20),(R Z5027 u78 78),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1815 u115 115),(R (R Z5767 u63 63) u127 127),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R Z2637 u52 52),Z6570,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3756,(R Z7158 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,Z4278,Z7490,Z141⟩,⟨(R u20 Z1195 20),(R Z5322 u115 115),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1993 7),Z5976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6761,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4539,Z7601,(R Z462 u12 12)⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R Z5463 u63 63) u127 127),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨Z3384,Z6862,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R Z4704 u115 115),Z7727,(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5667 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2380 126),Z6426,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3632,Z6986,Z3632,Z3632⟩⟩,⟨⟨Z1046,(R (R (R Z5055 u63 63) u78 78) u127 127),Z1046,Z1046⟩,⟨(R Z1843 u52 52),(R (R Z5788 u63 63) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6614,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,Z7218,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7223,(R u1 Z5 1)⟩,⟨Z1054,Z5197,Z1054,Z1054⟩,⟨Z1853,(R Z5798 u112 112),Z1853,Z1853⟩,⟨Z2766,Z6632,Z2766,Z2766⟩⟩,⟨⟨Z194,Z4300,Z7495,Z194⟩,⟨(R u96 Z1223 96),Z5352,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6772,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4552 u63 63) u127 127),(R Z7607 u104 104),(R u76 Z480 76)⟩,⟨(R u96 Z1427 96),Z5471,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2224,Z6194,Z2224,Z2224⟩,⟨Z3412,(R Z6869 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),Z4712,Z7737,(R u1 Z814 1)⟩,⟨Z1724,Z5674,Z1724,Z1724⟩,⟨Z2402,Z6438,Z2402,Z2402⟩,⟨Z3644,Z6994,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3915,Z7256,(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5231,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1899,(R (R (R Z5822 u63 63) u112 112) u127 127),Z1899,Z1899⟩,⟨Z2826,(R Z6680 u104 104),Z2826,Z2826⟩⟩,⟨⟨Z269,(R Z4350 u115 115),Z7518,Z269⟩,⟨Z1282,Z5380,Z1282,Z1282⟩,⟨Z2055,Z6020,Z2055,Z2055⟩,⟨(R (R Z3095 u52 52) u58 58),Z6807,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4586 u63 63) u127 127),Z7627,(R u80 (R u76 Z573 76) 80)⟩,⟨Z1490,Z5496,Z1490,Z1490⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨Z3451,Z6893,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z879 20),(R Z4931 u78 78),Z7756,(R u20 Z879 20)⟩,⟨Z1754,(R (R Z5707 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u64 Z2462 64),Z6498,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3677,Z7084,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u78 78),Z7314,(R u1 Z39 1)⟩,⟨Z1125,(R Z5280 u115 115),Z1125,Z1125⟩,⟨Z1928,(R Z5847 u112 112),Z1928,Z1928⟩,⟨(R u64 Z2886 64),(R Z6726 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4419 u63 63) u127 127),Z7548,(R u71 Z328 71)⟩,⟨Z1344,(R (R (R Z5411 u63 63) u115 115) u127 127),Z1344,Z1344⟩,⟨Z2131,Z6076,Z2131,Z2131⟩,⟨(R u126 Z3209 126),Z6828,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4635,Z7661,(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1579 u63 63),(R (R Z5550 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u76 Z2278 76),Z6358,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3527,Z6926,Z3527,Z3527⟩⟩,⟨⟨(R u20 Z926 20),(R Z5000 u78 78),(R Z7823 u104 104),(R u20 Z926 20)⟩,⟨Z1779,(R (R Z5749 u63 63) u127 127),Z1779,Z1779⟩,⟨(R (R Z2584 u52 52) u58 58),Z6538,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3727,Z7129,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4239,Z7356,(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z5308,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1973 u104 104),(R (R Z5871 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2951 121),Z6748,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4502,Z7587,(R u65 Z421 65)⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨Z3352,Z6847,Z3352,Z3352⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4666 u112 112),Z7696,(R (R Z649 u78 78) u79 79)⟩,⟨Z1659,Z5582,Z1659,Z1659⟩,⟨Z2328,Z6404,Z2328,Z2328⟩,⟨Z3581,Z6965,Z3581,Z3581⟩⟩,⟨⟨(R u20 Z984 20),(R (R Z5039 u78 78) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1820,(R Z5772 u112 112),Z1820,Z1820⟩,⟨(R u116 (R Z2713 u115 115) 116),Z6580,(R u116 (R Z2713 u115 115) 116),(R u116 (R Z2713 u115 115) 116)⟩,⟨Z3778,Z7178,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3839,Z7232,(R u1 Z11 1)⟩,⟨Z1067,Z5206,Z1067,Z1067⟩,⟨(R u116 Z1864 116),(R Z5802 u115 115),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2771,Z6642,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4311 u63 63) u127 127),Z7501,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),Z5360,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),Z5994,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z6778,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4558,Z7612,(R Z491 u78 78)⟩,⟨(R u76 Z1436 76),Z5475,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2234,Z6206,Z2234,Z2234⟩,⟨Z3420,(R Z6877 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4720 u63 63) u127 127),Z7742,(R u65 Z843 65)⟩,⟨Z1735,Z5683,Z1735,Z1735⟩,⟨Z2423,Z6452,Z2423,Z2423⟩,⟨Z3653,Z6998,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3971 u63 63) u127 127),Z7262,(R u65 Z27 65)⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨Z1905,(R (R (R Z5831 u63 63) u115 115) u127 127),Z1905,Z1905⟩,⟨(R Z2849 u63 63),Z6700,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4364,Z7524,(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5385 u115 115),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6032,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),Z6811,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4594 u112 112),Z7637,(R u80 (R u76 Z577 76) 80)⟩,⟨Z1498,(R (R (R Z5502 u63 63) u115 115) u127 127),Z1498,Z1498⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨Z3458,Z6897,Z3458,Z3458⟩⟩,⟨⟨Z899,(R Z4950 u78 78),Z7763,Z899⟩,⟨Z1758,Z5717,Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6506,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z7097,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4200,Z7325,(R u1 Z43 1)⟩,⟨Z1129,(R (R Z5291 u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5852 u63 63) u112 112) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2905 116),Z6734,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4474,Z7568,(R u7 Z335 7)⟩,⟨Z1349,Z5419,Z1349,Z1349⟩,⟨(R (R Z2159 u46 46) u58 58),Z6090,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6833,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4646 u63 63) u127 127),(R Z7673 u104 104),(R u76 Z596 76)⟩,⟨Z1590,(R (R Z5558 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u76 Z2288 76),Z6366,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3533,Z6950,Z3533,Z3533⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5012 u78 78),(R Z7843 u104 104),(R (R Z966 u84 84) u115 115)⟩,⟨Z1791,(R Z5754 u112 112),Z1791,Z1791⟩,⟨(R u116 Z2590 116),Z6548,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3735,Z7133,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4251 u63 63) u127 127),Z7361,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),Z5313,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6754,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4511 u63 63) u127 127),Z7591,(R u65 Z428 65)⟩,⟨Z1392,(R Z5449 u115 115),Z1392,Z1392⟩,⟨Z2194,(R Z6150 u104 104),Z2194,Z2194⟩,⟨Z3372,Z6852,Z3372,Z3372⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z4672 u63 63) u112 112) u127 127),(R Z7707 u104 104),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1689 65),Z5653,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2336,Z6412,Z2336,Z2336⟩,⟨Z3594,Z6970,Z3594,Z3594⟩⟩,⟨⟨(R (R u20 Z996 20) u52 52),(R Z5045 u78 78),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1827,(R (R Z5778 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u116 (R (R Z2717 u84 84) u115 115) 116),Z6590,(R u116 (R (R Z2717 u84 84) u115 115) 116),(R u116 (R (R Z2717 u84 84) u115 115) 116)⟩,⟨Z3784,Z7202,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7244,(R u1 Z15 1)⟩,⟨Z1074,Z5216,Z1074,Z1074⟩,⟨Z1879,(R (R (R Z5810 u63 63) u115 115) u127 127),Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R Z6654 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R Z7507 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1268 121),Z5367,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,Z6002,Z2042,Z2042⟩,⟨(R u57 Z3034 57),Z6796,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4568,Z7617,(R Z517 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5483 u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2238,(R Z6214 u104 104),Z2238,Z2238⟩,⟨Z3427,Z6884,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4726 u63 63) u127 127),Z7747,(R u65 Z851 65)⟩,⟨Z1741,(R Z5690 u112 112),Z1741,Z1741⟩,⟨Z2438,Z6468,Z2438,Z2438⟩,⟨Z3661,(R Z7022 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4076 u78 78),(R Z7267 u104 104),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z5257 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1914,(R (R Z5837 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2855,Z6717,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z302 7),Z4382,Z7528,(R u7 Z302 7)⟩,⟨Z1315,Z5395,Z1315,Z1315⟩,⟨(R u121 Z2115 121),Z6048,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z6815,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4607,Z7645,(R u76 Z581 76)⟩,⟨(R u126 Z1535 126),Z5524,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2266 u12 12),(R Z6274 u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3509,Z6907,Z3509,Z3509⟩⟩,⟨⟨Z910,(R (R Z4959 u78 78) u112 112),(R Z7782 u104 104),Z910⟩,⟨Z1762,(R (R Z5731 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u121 Z2541 121),(R Z6514 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7107,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4216,Z7333,(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z5296 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,(R (R Z5859 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z6738,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4486 u112 112),Z7577,(R u7 Z341 7)⟩,⟨Z1372,Z5423,Z1372,Z1372⟩,⟨Z2167,Z6108,Z2167,Z2167⟩,⟨Z3321,Z6838,Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4652 u112 112),Z7682,Z609⟩,⟨(R u96 Z1637 96),(R Z5570 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6376,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,(R Z6954 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5022 u78 78) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1802,Z5759,Z1802,Z1802⟩,⟨Z2611,Z6558,Z2611,Z2611⟩,⟨Z3750,Z7145,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4267,Z7377,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),Z5319,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z5966,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6758,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R Z4527 u112 112),Z7596,Z440⟩,⟨Z1398,Z5458,Z1398,Z1398⟩,⟨Z2207,Z6172,Z2207,Z2207⟩,⟨Z3378,(R Z6858 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4691 u63 63) u127 127),Z7714,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2345,Z6420,Z2345,Z2345⟩,⟨Z3610,Z6978,Z3610,Z3610⟩⟩,⟨⟨Z1032,(R Z5052 u78 78),Z1032,Z1032⟩,⟨Z1836,(R (R Z5785 u63 63) u127 127),Z1836,Z1836⟩,⟨(R (R Z2740 u54 54) u61 61),Z6604,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,Z7215,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7251,(R u65 Z19 65)⟩,⟨Z1079,Z5224,Z1079,Z1079⟩,⟨Z1894,(R (R Z5815 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z6670,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z263,Z4334,Z7514,Z263⟩,⟨(R u121 Z1276 121),(R (R Z5372 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2050,(R Z6010 u104 104),Z2050,Z2050⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z6801 u104 104),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z523 76),Z4579,Z7622,(R u76 Z523 76)⟩,⟨Z1481,(R Z5491 u112 112),Z1481,Z1481⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨Z3443,Z6889,Z3443,Z3443⟩⟩,⟨⟨Z859,(R (R Z4731 u63 63) u127 127),Z7751,Z859⟩,⟨Z1749,(R (R (R Z5701 u63 63) u115 115) u127 127),Z1749,Z1749⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6484,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3671,Z7047,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,(R Z4087 u78 78),(R Z7284 u104 104),Z35⟩,⟨Z1119,Z5271,Z1119,Z1119⟩,⟨Z1922,(R (R Z5843 u112 112) u115 115),Z1922,Z1922⟩,⟨(R Z2875 u127 127),Z6721,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4396 u112 112),(R Z7541 u104 104),(R u7 Z315 7)⟩,⟨Z1337,(R (R (R Z5402 u63 63) u112 112) u127 127),Z1337,Z1337⟩,⟨(R u121 Z2123 121),Z6060,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6821,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4616,Z7649,(R u80 (R u76 Z585 76) 80)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨Z2271,Z6350,Z2271,Z2271⟩,⟨Z3519,Z6918,Z3519,Z3519⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z4965 u63 63) u78 78) u127 127),Z7799,(R Z914 u84 84)⟩,⟨Z1767,Z5741,Z1767,Z1767⟩,⟨(R Z2556 u115 115),Z6524,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3716,Z7118,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4228 u112 112),Z7350,(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,(R (R (R Z5865 u63 63) u115 115) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R Z6743 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4492,Z7582,(R u1 Z392 1)⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨Z3326,Z6842,Z3326,Z3326⟩⟩,⟨⟨Z625,(R Z4660 u112 112),Z7691,Z625⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5577 u115 115),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2322,Z6386,Z2322,Z2322⟩,⟨Z3570,Z6960,Z3570,Z3570⟩⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5028 u63 63) u78 78) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1816 u115 115),(R Z5768 u112 112),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u116 Z2703 116),Z6572,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3757,(R Z7163 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4279,Z7491,(R u20 Z160 20)⟩,⟨(R u20 Z1201 20),Z5325,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6763,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4543,Z7602,(R Z464 u12 12)⟩,⟨(R u96 Z1421 96),Z5464,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2220,Z6184,Z2220,Z2220⟩,⟨Z3385,(R Z6864 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4706 u63 63) u115 115) u127 127),Z7733,(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5668,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2382 126),Z6428,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3633,(R Z6987 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z1047,(R (R (R Z5056 u63 63) u78 78) u127 127),Z1047,Z1047⟩,⟨Z1846,Z5792,Z1846,Z1846⟩,⟨Z2757,Z6620,Z2757,Z2757⟩,⟨Z3808,Z7219,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,Z7224,(R u1 Z6 1)⟩,⟨Z1056,Z5199,Z1056,Z1056⟩,⟨(R u116 Z1854 116),(R Z5799 u112 112),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2767,(R Z6634 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4306,(R Z7496 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5353,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u71 Z2019 71),Z5988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6773,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4554,Z7608,(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),(R (R Z5472 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2226,Z6196,Z2226,Z2226⟩,⟨Z3413,Z6870,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),Z4715,Z7738,(R u1 Z817 1)⟩,⟨Z1726,Z5676,Z1726,Z1726⟩,⟨Z2408,Z6440,Z2408,Z2408⟩,⟨Z3645,Z6995,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3927,Z7258,(R u65 Z24 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5233,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1900,Z5826,Z1900,Z1900⟩,⟨Z2831,(R Z6688 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z270,Z4356,Z7519,Z270⟩,⟨Z1288,(R (R Z5381 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2083,Z6026,Z2083,Z2083⟩,⟨(R u116 Z3105 116),Z6808,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4587 u63 63) u127 127),Z7629,(R u76 Z574 76)⟩,⟨Z1495,(R (R Z5498 u63 63) u127 127),Z1495,Z1495⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,⟨Z3454,Z6894,Z3454,Z3454⟩⟩,⟨⟨Z882,(R Z4935 u78 78),(R Z7759 u104 104),Z882⟩,⟨Z1755,Z5708,Z1755,Z1755⟩,⟨(R u64 Z2471 64),Z6500,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3679,Z7085,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4118 u63 63) u78 78) u127 127),Z7317,(R u1 Z40 1)⟩,⟨Z1126,Z5283,Z1126,Z1126⟩,⟨Z1931,(R Z5848 u112 112),Z1931,Z1931⟩,⟨(R u64 Z2887 64),Z6727,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4420 u63 63) u127 127),(R Z7557 u104 104),(R u71 Z329 71)⟩,⟨Z1346,(R (R Z5414 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R (R u126 Z3210 126) u128 128),Z6829,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4639,(R Z7662 u104 104),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u96 Z1580 96),Z5551,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2282,Z6360,Z2282,Z2282⟩,⟨Z3528,Z6946,Z3528,Z3528⟩⟩,⟨⟨Z932,(R (R (R Z5001 u63 63) u78 78) u127 127),(R Z7824 u104 104),Z932⟩,⟨Z1787,Z5750,Z1787,Z1787⟩,⟨(R (R Z2585 u54 54) u58 58),Z6542,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3729,Z7130,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z87,Z4243,(R Z7357 u104 104),Z87⟩,⟨(R u71 Z1163 71),(R (R Z5309 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1974 u104 104),(R (R Z5872 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2952 121),Z6751,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4503,Z7588,(R u65 Z422 65)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨Z2188,Z6136,Z2188,Z2188⟩,⟨Z3353,Z6848,Z3353,Z3353⟩⟩,⟨⟨(R Z650 u78 78),(R Z4668 u112 112),Z7699,(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z5583 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨Z3586,(R Z6966 u104 104),Z3586,Z3586⟩⟩,⟨⟨(R u20 Z987 20),(R (R Z5040 u78 78) u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1822,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1822,Z1822⟩,⟨(R u116 (R (R Z2714 u84 84) u115 115) 116),(R Z6582 u104 104),(R u116 (R (R Z2714 u84 84) u115 115) 116),(R u116 (R (R Z2714 u84 84) u115 115) 116)⟩,⟨Z3780,Z7179,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,Z7238,(R u1 Z12 1)⟩,⟨Z1070,(R (R Z5207 u63 63) u127 127),Z1070,Z1070⟩,⟨(R Z1866 u104 104),Z5805,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2800 126),Z6644,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4312 u63 63) u127 127),Z7502,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),Z5361,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2024 u104 104),Z5996,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),Z6793,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4562 u112 112),(R Z7613 u104 104),Z493⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5478,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2235,Z6208,Z2235,Z2235⟩,⟨Z3422,Z6878,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z4722,(R Z7743 u104 104),(R u65 Z845 65)⟩,⟨Z1738,(R (R Z5686 u63 63) u127 127),Z1738,Z1738⟩,⟨(R Z2425 u63 63),Z6456,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3654,Z7000,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4056 u78 78),Z7264,(R u65 Z28 65)⟩,⟨Z1108,(R Z5251 u112 112),Z1108,Z1108⟩,⟨Z1908,Z5832,Z1908,Z1908⟩,⟨(R Z2850 u63 63),Z6708,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4366 u63 63) u127 127),Z7525,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1312 u58 58),Z5387,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2100 57),Z6034,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6812,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4595 u112 112),Z7639,(R u80 (R u76 Z578 76) 80)⟩,⟨Z1499,(R (R Z5505 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2256,Z6264,Z2256,Z2256⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩,⟨⟨Z907,(R (R (R Z4951 u63 63) u78 78) u127 127),Z7765,Z907⟩,⟨Z1759,Z5722,Z1759,Z1759⟩,⟨(R u57 Z2518 57),Z6508,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z7100,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,Z7326,(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5292 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5854 u115 115),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2911 116),Z6735,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4476,Z7569,(R u7 Z337 7)⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),Z6092,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,(R Z6834 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z599,(R (R Z4647 u63 63) u127 127),Z7674,Z599⟩,⟨(R (R Z1605 u79 79) u127 127),Z5562,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2289 u112 112),Z6368,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3534,Z6951,Z3534,Z3534⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R (R Z5014 u78 78) u112 112),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1792,Z5755,Z1792,Z1792⟩,⟨(R u116 Z2598 116),(R Z6550 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3737,Z7134,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4252 u63 63) u127 127),Z7364,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z5315,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z5960,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6755,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4516,(R Z7592 u104 104),(R u65 Z430 65)⟩,⟨Z1393,Z5452,Z1393,Z1393⟩,⟨Z2196,(R Z6152 u104 104),Z2196,Z2196⟩,⟨Z3373,Z6855,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4679,Z7708,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5654,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2339,Z6414,Z2339,Z2339⟩,⟨Z3595,Z6972,Z3595,Z3595⟩⟩,⟨⟨Z1023,(R (R (R Z5046 u63 63) u78 78) u127 127),Z1023,Z1023⟩,⟨Z1829,(R Z5780 u115 115),Z1829,Z1829⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6592,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3786,Z7205,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,Z7247,(R u1 Z16 1)⟩,⟨Z1075,(R Z5217 u115 115),Z1075,Z1075⟩,⟨Z1885,Z5812,Z1885,Z1885⟩,⟨(R u126 Z2809 126),(R Z6656 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z247,Z4328,Z7508,Z247⟩,⟨(R u121 Z1270 121),(R Z5368 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,Z6004,Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z6798,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4570 u115 115),(R Z7618 u104 104),(R Z518 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5484,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2239,(R Z6216 u104 104),Z2239,Z2239⟩,⟨Z3428,Z6885,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4727 u63 63) u127 127),Z7748,(R u65 Z853 65)⟩,⟨Z1743,(R Z5691 u112 112),Z1743,Z1743⟩,⟨(R (R Z2449 u79 79) u112 112),Z6472,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3663,Z7024,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4082 u78 78),Z7268,(R u65 Z32 65)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z1919,(R (R Z5838 u112 112) u115 115),Z1919,Z1919⟩,⟨(R (R Z2872 u115 115) u127 127),Z6718,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4386,Z7530,(R u7 Z303 7)⟩,⟨Z1316,(R (R Z5396 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u121 Z2117 121),Z6050,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z6817,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4608,Z7646,(R u76 Z582 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5525 u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2267 u12 12),(R Z6276 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3512,Z6909,Z3512,Z3512⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4961 u78 78) u115 115),Z7786,(R Z911 u84 84)⟩,⟨Z1763,(R Z5736 u112 112),Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R Z6516 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z7108,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4221,Z7337,(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,(R (R Z5861 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6740,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4487 u112 112),Z7578,(R u7 Z344 7)⟩,⟨Z1373,(R Z5426 u115 115),Z1373,Z1373⟩,⟨Z2173,Z6114,Z2173,Z2173⟩,⟨Z3322,Z6839,Z3322,Z3322⟩⟩,⟨⟨Z615,(R (R Z4654 u112 112) u115 115),Z7688,Z615⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6380,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,Z6955,Z3566,Z3566⟩⟩,⟨⟨(R u20 Z972 20),(R Z5023 u78 78),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1813,(R (R Z5760 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2632,Z6560,Z2632,Z2632⟩,⟨Z3753,(R Z7153 u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R Z7383 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5320 u112 112),Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6759 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z459,(R Z4528 u112 112),Z7598,Z459⟩,⟨(R u20 Z1403 20),(R Z5459 u115 115),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨Z3380,Z6859,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),(R Z4698 u115 115),Z7715,(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5663,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2346,Z6422,Z2346,Z2346⟩,⟨Z3613,Z6982,Z3613,Z3613⟩⟩,⟨⟨Z1038,(R (R (R Z5053 u63 63) u78 78) u127 127),Z1038,Z1038⟩,⟨(R Z1839 u52 52),Z5786,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6606,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z7216,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7252 u104 104),(R u65 Z20 65)⟩,⟨Z1082,Z5226,Z1082,Z1082⟩,⟨Z1895,(R (R Z5816 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z266,Z4340,Z7515,Z266⟩,⟨(R u121 Z1277 121),Z5373,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R Z6012 u104 104),Z2052,Z2052⟩,⟨Z3071,Z6802,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z529 76),Z4580,(R Z7623 u104 104),(R u76 Z529 76)⟩,⟨Z1484,(R Z5492 u112 112),Z1484,Z1484⟩,⟨Z2243,Z6232,Z2243,Z2243⟩,⟨Z3445,Z6890,Z3445,Z3445⟩⟩,⟨⟨Z864,(R (R Z4732 u63 63) u127 127),Z7753,Z864⟩,⟨Z1751,Z5703,Z1751,Z1751⟩,⟨(R (R Z2453 u79 79) u127 127),Z6492,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3672,Z7058,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4095 u78 78) u112 112),Z7308,(R u1 Z36 1)⟩,⟨Z1121,Z5275,Z1121,Z1121⟩,⟨Z1923,(R (R Z5844 u112 112) u115 115),Z1923,Z1923⟩,⟨(R (R Z2876 u115 115) u127 127),Z6723,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4408,Z7543,(R u7 Z317 7)⟩,⟨Z1339,Z5406,Z1339,Z1339⟩,⟨(R u121 Z2125 121),Z6066,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z6823,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4618 u63 63) u127 127),Z7654,(R u76 Z586 76)⟩,⟨(R Z1574 u32 32),Z5540,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u76 Z2272 76),Z6352,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3521,Z6920,Z3521,Z3521⟩⟩,⟨⟨Z915,(R Z4977 u78 78),Z7800,Z915⟩,⟨Z1770,(R (R Z5742 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2560,Z6530,Z2560,Z2560⟩,⟨Z3719,Z7122,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,Z7353,(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,(R (R (R Z5867 u63 63) u115 115) u127 127),Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6744,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4494 u115 115),(R Z7583 u104 104),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5430 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨Z3328,(R Z6843 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z644,(R Z4662 u112 112),(R Z7692 u104 104),Z644⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5578 u115 115),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2323,Z6390,Z2323,Z2323⟩,⟨Z3572,Z6961,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z978 20),(R Z5032 u78 78),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1817 u115 115),(R (R Z5769 u112 112) u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u116 Z2704 116),Z6574,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3763,Z7167,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4290,Z7492,(R Z163 u12 12)⟩,⟨(R Z1206 u32 32),(R (R Z5326 u63 63) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u7 Z1996 7),Z5980,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6766,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4546,Z7604,(R u76 Z469 76)⟩,⟨(R u76 Z1423 76),(R Z5466 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2221,Z6188,Z2221,Z2221⟩,⟨Z3386,Z6865,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4707 u63 63) u115 115) u127 127),Z7734,(R u7 Z723 7)⟩,⟨Z1706,Z5670,Z1706,Z1706⟩,⟨(R u126 Z2391 126),(R Z6430 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3635,Z6988,Z3635,Z3635⟩⟩,⟨⟨Z1049,Z5193,Z1049,Z1049⟩,⟨(R u116 Z1847 116),Z5794,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2758,Z6626,Z2758,Z2758⟩,⟨Z3809,Z7220,Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37740 ok37740)
