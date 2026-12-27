import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s36474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 936845485422542896) (lf 57349)) (node (lf 6375596059) (lf 112156897542155) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 100063612010550) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350219) (lf 7674584199774221926408) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 7822230218754297856024) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1008918473160097864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709823778976) (lf 7453205258689818394636) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 11879456909) (lf 819749699509993516) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 1008900880973905964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 117654590095446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1712305) (lf 882786896731209748) (lf 1712305) (lf 1712305))) (node (node (lf 7896026205551422750854) (lf 100062403674123) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740181) (lf 954862082686779444) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544182333624451366932) (lf 134701315194918) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 7305793446681575456800) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204357) (lf 3195205) (lf 936859785516154954) (lf 1204357)) (node (lf 35736342700049) (lf 1053958868151468043) (lf 35736342700049) (lf 35736342700049)) (node (lf 869299194305052832) (lf 112156897542202) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101305037) (lf 936849886690279432) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368229) (lf 864774698050256920) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 123152013983816) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808365639) (lf 936849886958714892) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10134659219) (lf 1053936879865249836) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 94564845682732) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1103458883646619656) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 7305649325995941199894) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 119855827861562) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957927) (lf 8265105214304626065460) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470487) (lf 1103492972534120516) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277077) (lf 7305703376888051138596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 999906875724726340) (lf 1409359877)) (node (lf 15101075617) (lf 123152013983751) (lf 15101075617) (lf 15101075617)) (node (lf 14161633475) (lf 918839882200711232) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 8781541966586139164680) (lf 15101321435) (lf 15101321435))) (node (node (lf 385055) (lf 83571943604235) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 7896161310237346398232) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 8634040108973627719756) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 828750302298767380) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182981044251920580612) (lf 954862082686615563) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751783085) (lf 963864885103083564) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 1103492968776024076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161176) (lf 855766398478565398) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897410068490) (lf 918839886428602432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 100062269489206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 7453115184498247565320) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211553) (lf 909828290939273254) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 128649974824971) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 8265105220901695832128) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 7231790286609372577804) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695903) (lf 864774700399067160) (lf 1695903) (lf 1695903)) (node (lf 1053937981793255562) (lf 810742495758942252) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 8634040113371674230868) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 828755799856988180) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 100064618299446) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 94566053888044) (lf 3557187619) (lf 3557187619)) (node (lf 102157552558725185994768402) (lf 134702523744288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3162371) (lf 882790195266093082) (lf 3162371) (lf 3162371))) (node (node (lf 14832377997) (lf 117656804573256) (lf 14832377997) (lf 14832377997)) (node (lf 12953559221) (lf 918834387595395126) (lf 12953559221) (lf 12953559221)) (node (lf 66526426865737) (lf 7231799291609604079624) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260715) (lf 7010555475006696325162) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548869) (lf 3506491) (lf 909831590682116158) (lf 548869)) (node (lf 10805829787) (lf 1053954470104891403) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 1008911876090232890) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 810731503863889944) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 112158239719496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181492323) (lf 6272640659568023879692) (lf 7181492323) (lf 7181492323))) (node (node (lf 14026940553) (lf 918828887084204039) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 7527136367765052981292) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1053959968602800214) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 8191246162823429537812) (lf 974899) (lf 974899))) (node (node (lf 48929945346069) (lf 100064887242806) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 1053941275965325364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1103490772168654896) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 7674737335355692335136) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3162439) (lf 130854232637528) (lf 1204359)) (node (lf 10625756950164884619280) (lf 981902375571374166) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 116554944118842) (lf 4765294659) (lf 4765294659)) (node (lf 1810637) (lf 7305766411889671651336) (lf 1810637) (lf 1810637))) (node (node (lf 11611021453) (lf 3252619) (lf 11611021453) (lf 11611021453)) (node (lf 1368201) (lf 954846689523990552) (lf 1368201) (lf 1368201)) (node (lf 12101460469257547055112) (lf 6845923400) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61029808136231) (lf 882782498684698636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 94566053412875) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 7896125292435443646508) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1103472077786349576) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 747680007421476886) (lf 2007253) (lf 2007253))) (node (node (lf 101715631349909) (lf 123154631229498) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 981883681524891700) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1103496271203270726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 7674737337554715590692) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 999907975236354118) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 123152148201483) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 46734143692867) (lf 105559827742784) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025162911) (lf 999873890375893000) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1187979) (lf 112159246352395) (lf 1187979) (lf 1187979)) (node (lf 58827831894059) (lf 954846691940007960) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 981896877006602316) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 8781370836397368541204) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12147957909) (lf 981883680853491723) (lf 12147957909) (lf 12147957909)) (node (lf 12953460911) (lf 981879283478380588) (lf 12953460911) (lf 12953460911)) (node (lf 15101206735) (lf 1103490770289606676) (lf 15101206735) (lf 15101206735)) (node (lf 2007261) (lf 891795195497594902) (lf 2007261) (lf 2007261))) (node (node (lf 10805797013) (lf 981890280943468608) (lf 10805797013) (lf 10805797013)) (node (lf 12953526455) (lf 8633941017687197483062) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 6124985639985762959368) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178789) (lf 1071957877524906022) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 128652189565034) (lf 15235113123) (lf 15235113123)) (node (lf 112163408068740) (lf 963875881427320896) (lf 112163408068740) (lf 112163408068740)) (node (lf 1585320401457315920) (lf 666609716570521612) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1140957193) (lf 954846692946640920) (lf 1140957193) (lf 1140957193)) (node (lf 3288703019) (lf 8264952087519248678956) (lf 3288703019) (lf 3288703019)) (node (lf 5436448781) (lf 8634085149367948017748) (lf 5436448781) (lf 5436448781)) (node (lf 1648378493358686254) (lf 7305703368091958116372) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 84023517546408279848181766) (lf 100064886849590) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405331) (lf 819754096281436212) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 134700912541728) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 828753601639006240) (lf 3260675) (lf 3260675))) (node (node (lf 990879889287708812) (lf 123154631229512) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1548469) (lf 954863184614424630) (lf 1548469) (lf 1548469)) (node (lf 53332287234073) (lf 8191029983444245594120) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211569) (lf 7305766430581369323562) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 909834889216999492) (lf 286731)) (node (lf 10671579287) (lf 963886877550231636) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 116553870278714) (lf 106115691421857) (lf 106115691421857)) (node (lf 999920078253801626) (lf 765686709349597192) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 614411) (lf 3391845) (lf 614411) (lf 614411)) (node (lf 10846928735012479320070) (lf 918817891968040984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 963883583311200390) (lf 1053958868151468104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772442819) (lf 7010528436916257636364) (lf 15772442819) (lf 15772442819))) (node (node (lf 7674638256168252833928) (lf 963864887586111532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 864785693166534700) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1053962166686482522) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 999880487445659668) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619751945) (lf 4832313355) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 918833286741590068) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 134703329247300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 6272640672762163413028) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3293511) (lf 891817185730150462) (lf 1335435)) (node (lf 12953329823) (lf 117654589980683) (lf 12953329823) (lf 12953329823)) (node (lf 6644359235) (lf 119853479051322) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034719) (lf 7674728314962298044424) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 13758472325) (lf 3449251) (lf 13758472325) (lf 13758472325)) (node (lf 12416491657) (lf 83569729404952) (lf 12416491657) (lf 12416491657)) (node (lf 50033081294923) (lf 128650914381896) (lf 50033081294923) (lf 50033081294923)) (node (lf 13208400238163494748198) (lf 5682272796012252938260) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161240211) (lf 98965106671668) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 918828888829296684) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1103490769484300296) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 792716003695263766) (lf 8121147479) (lf 8121147479))) (node (node (lf 828746454143238280) (lf 6845579275) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841239) (lf 8634085131775761973300) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 134704133767248) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490073) (lf 6494019617145101828134) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 1071971067906162768) (lf 9463472261)) (node (lf 6644080675) (lf 9060532324) (lf 6644080675) (lf 6644080675)) (node (lf 55531042054213) (lf 918839883811356736) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 5682263784414951669772) (lf 14967070935) (lf 14967070935))) (node (node (lf 1695889) (lf 9060679691) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 963853891194765336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 112157031956556) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 6494001592850987663380) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14295670933) (lf 98962757812235) (lf 14295670933) (lf 14295670933)) (node (lf 12953460909) (lf 1008900881242652716) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 1103489670912180246) (lf 15101206673) (lf 15101206673)) (node (lf 16577847519) (lf 999881586957287446) (lf 16577847519) (lf 16577847519))) (node (node (lf 10403094669) (lf 105562176782400) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 1008906378532159542) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 7674512142180183867400) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3391835) (lf 1237127) (lf 1237127)) (node (lf 55528894275619) (lf 7822194189957278826520) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 8634085138372831739968) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 6272568601973985820684) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2214731785) (lf 981868290979348504) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 7527091331768779194412) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 1053958868151615572) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943791) (lf 882806691967041556) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 963870384875814966) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 1053941275965210676) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 134702523777060) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 765699903489130528) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853150860) (lf 6845693963) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738356244527) (lf 8634040096878999814198) (lf 35738356244527) (lf 35738356244527)) (node (lf 103972048106303450790821912) (lf 828750301493461000) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3375413) (lf 936849889374634032) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3506497) (lf 936857586492899398) (lf 548899)) (node (lf 14966579351) (lf 116554944118795) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171361) (lf 8053653562) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832853205) (lf 792708307113869320) (lf 14832853205) (lf 14832853205))) (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 12282290339) (lf 7527136356769936703512) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852103) (lf 1053959967663112264) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778806309) (lf 7305703363693911605260) (lf 6778806309) (lf 6778806309))) (node (node (lf 5570207763) (lf 94564711235591) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 963864884029227052) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 123153356193888) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 828750302432985110) (lf 2007219) (lf 2007219))) (node (node (lf 10330573015638421454856) (lf 116553870163979) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 65424633159703) (lf 8265096207105371308084) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 16443179096) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 828755800930730020) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3457353) (lf 891820484265033796) (lf 1597603)) (node (lf 12953329817) (lf 119855827959898) (lf 12953329817) (lf 12953329817)) (node (lf 15235326147) (lf 6845923386) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 7453376393276635529224) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 1515697) (lf 8265060162915189489688) (lf 1515697) (lf 1515697)) (node (lf 99740291233317385855918090) (lf 954875279242330188) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960491) (lf 7453160227091591118868) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801122323) (lf 864790088797028363) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 954857685714108460) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 1103503963624030216) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 101165136805910) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 9329115194) (lf 50031738740763) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 98964100382772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 5903588682303826657288) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277083) (lf 792724799788285990) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 128652189450340) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 954868680830386240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 6272559594774731063308) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302663) (lf 810731505138958360) (lf 1302663) (lf 1302663)) (node (lf 783720904639398026) (lf 1053925882802765848) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 112158239932492) (lf 44535388921925) (lf 44535388921925)) (node (lf 876589) (lf 7453232284685629177876) (lf 876589) (lf 876589))) (node (node (lf 30238247673875) (lf 1053941278180196404) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450129) (lf 94564845912108) (lf 1450129) (lf 1450129)) (node (lf 6107603027) (lf 134702523695130) (lf 6107603027) (lf 6107603027)) (node (lf 16510730462) (lf 7305649328194964455450) (lf 16510730462) (lf 16510730462))) (node (node (lf 10805747853) (lf 105562445381696) (lf 10805747853) (lf 10805747853)) (node (lf 1414164371814629418) (lf 7822338321638029361206) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882073) (lf 5903633718300100444168) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326247) (lf 936839987864404006) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852209157) (lf 3162463) (lf 40133852209157) (lf 40133852209157)) (node (lf 10773132750418740527108) (lf 774702706844860440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 105561170149440) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714698912) (lf 6493947545257412608012) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5436088337) (lf 83571944390680) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 94562832302124) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 981902374564741206) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 101165002588180) (lf 16040943791) (lf 16040943791))) (node (node (lf 6715326495144419672198) (lf 1008906381418037302) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347856932) (lf 864790091213045812) (lf 169328347856932) (lf 169328347856932)) (node (lf 48933972369429) (lf 1103512761596231716) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 891813892027105312) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 954875280248963148) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 1008906378800791606) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224275482) (lf 7674566185375712411656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 7453376415266868084784) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 999895880608448560) (lf 90117)) (node (lf 4228112407) (lf 112159514984524) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 1053942375477198902) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 121510733373595) (lf 738665111585325064) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9740205143287027277830) (lf 3342687) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 8264952076524132401176) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 112156897542216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 720652912099065868) (lf 1859683) (lf 1859683))) (node (node (lf 14026940557) (lf 94561892663307) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580123788) (lf 94564711350316) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 1053959967663226966) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15973613744) (lf 8781532965983954173972) (lf 15973613744) (lf 15973613744))) (node (node (lf 1253401) (lf 1053942377423388726) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 963869282075738164) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 134702523826218) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7674728328156437577760) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335429) (lf 3227973) (lf 111063023157322) (lf 1335429)) (node (lf 53330676293657) (lf 116557293224020) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194036617376) (lf 1053954470104891450) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843421) (lf 101164197281800) (lf 1843421) (lf 1843421))) (node (node (lf 9887797121270329483274) (lf 3391859) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416589991) (lf 864774698184474648) (lf 12416589991) (lf 12416589991)) (node (lf 48933166948361) (lf 123152148201544) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808365607) (lf 101164465717260) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10403094675) (lf 1053936877918584843) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1053936877918814252) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1103463281693196296) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 738672808166719510) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349911) (lf 119852807700491) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957911) (lf 963869283015376948) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 1103496271069052996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 792723700276658212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 1071964470836396100) (lf 2483101701)) (node (lf 106113677861009) (lf 123154362826848) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235375299) (lf 954868679756546112) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 909801897425715208) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 647199) (lf 100064618266635) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 8265096191712208519192) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 963882478497087564) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 7305631310497920057364) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12147925139) (lf 954862086377865268) (lf 12147925139) (lf 12147925139)) (node (lf 11879702701) (lf 8634040091381441675308) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 134699570364428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 25233924214) (lf 7305793441184017317910) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698143899) (lf 954868683179196480) (lf 14698143899) (lf 14698143899)) (node (lf 106115288719541) (lf 7527136373262611120182) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 630578720528236552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244321) (lf 936849888703545382) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 9060679782) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 963875880085143616) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018337) (lf 7305577262904345001996) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695919) (lf 864774700667502616) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 963886876543598676) (lf 5167996941) (lf 5167996941)) (node (lf 61030076833839) (lf 7231889370199221420052) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84022336846697872777953286) (lf 100064886734902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 1053936878858616876) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 1103489671583268896) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 891797394520850458) (lf 3187075) (lf 3187075))) (node (node (lf 12684796045) (lf 119855827861576) (lf 12684796045) (lf 12684796045)) (node (lf 12953559213) (lf 8265096208204882935862) (lf 12953559213) (lf 12953559213)) (node (lf 48933972287513) (lf 7305586267904576503816) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309867) (lf 855785095679164458) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 104465953390654) (lf 155655)) (node (lf 10805829783) (lf 112159246712908) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 105559827677242) (lf 175926223028256) (lf 175926223028256)) (node (lf 120410684874907) (lf 747672310840082440) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 106507) (lf 3514795) (lf 106507) (lf 106507)) (node (lf 30239724199971) (lf 819738701776470040) (lf 30239724199971) (lf 30239724199971)) (node (lf 113263053914246) (lf 963886874261880904) (lf 113263053914246) (lf 113263053914246)) (node (lf 6913024067) (lf 828753600296828940) (lf 6913024067) (lf 6913024067))) (node (node (lf 11879587985) (lf 918828891312324652) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 7822284272944942678060) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1008926170010091610) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 909808494495481876) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 105562176487482) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 98964100153396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 1103496269726875696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293453) (lf 891800693055733792) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3211591) (lf 7305793463174249873470) (lf 1335431)) (node (lf 10625756967207516225552) (lf 1008923973335646294) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 1008923970718318650) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 7674701293364533772296) (lf 1826911) (lf 1826911))) (node (node (lf 13758505101) (lf 3375481) (lf 13758505101) (lf 13758505101)) (node (lf 12416589989) (lf 963853888912949272) (lf 12416589989) (lf 12416589989)) (node (lf 12101460473106039095304) (lf 128649974808648) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 65427854647335) (lf 8781532961585907662860) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 12013723795) (lf 94567329103916) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 8043699245025388494892) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1103478674856214536) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 6494019608349008805910) (lf 2007221) (lf 2007221))) (node (node (lf 6789122479188201341064) (lf 6711361547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669479) (lf 8634058110177997701172) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 134703462678598) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 891802892078989348) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 1071965570348023878) (lf 4630618117)) (node (lf 1335331) (lf 1053965465221333003) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 105561169920064) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321423) (lf 1071931485487562760) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187975) (lf 117656804573195) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 8265105198911463276568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 1008918473428697164) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 7305649324896429572116) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14295441557) (lf 981883684142137396) (lf 14295441557) (lf 14295441557)) (node (lf 12953460909) (lf 981879283612598316) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 134700107235348) (lf 15101206733) (lf 15101206733)) (node (lf 2007229) (lf 8191246163922941165590) (lf 2007229) (lf 2007229))) (node (node (lf 10805797005) (lf 981890281211904064) (lf 10805797005) (lf 10805797005)) (node (lf 106115288719513) (lf 918834384642572342) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426882133) (lf 828743704423596040) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195173) (lf 7305793449980110340134) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 774702702684110872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 981890278594658368) (lf 116561454579844) (lf 116561454579844)) (node (lf 1585320401457315872) (lf 8191020978444014092300) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 2214731789) (lf 954846693215076376) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 810742497637990444) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 1008922872817385556) (lf 5167947789) (lf 5167947789)) (node (lf 13503516619794991923246) (lf 7453277320681902964756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546408279781031942) (lf 918834388870463542) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 98960878813236) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1103512761327796256) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 7305658338692754096160) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853200020) (lf 9060515912) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1548461) (lf 8265105215404137693238) (lf 1548461) (lf 1548461)) (node (lf 66526963769369) (lf 828747002958528520) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 909820589123387434) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 936856486981271620) (lf 548875)) (node (lf 12819095707) (lf 1008922873824018516) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 119852807815226) (lf 106115691389105) (lf 106115691389105)) (node (lf 990912328639266970) (lf 828759097586614280) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1155211) (lf 3457381) (lf 1155211) (lf 1155211)) (node (lf 10847144907794593103878) (lf 1008889885857628184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 116556286296136) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 828759097855049740) (lf 15772442787) (lf 15772442787))) (node (node (lf 1204243) (lf 981879286095626284) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8633941012189639344172) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 119854821310554) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1071938082557329428) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233365) (lf 112155286781963) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307680295) (lf 8633995059783214399540) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653250196) (lf 134703463465030) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3342663) (lf 909831584239665214) (lf 1597579)) (node (lf 15100813471) (lf 117656804851798) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 123152013983802) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001999) (lf 882780299661443080) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 13758734477) (lf 3473785) (lf 13758734477) (lf 13758734477)) (node (lf 1515685) (lf 1053925882802536472) (lf 1515685) (lf 1515685)) (node (lf 58829979623499) (lf 8265096220299510841420) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400242012120989734) (lf 6272568606372032331796) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7748434236364146507923) (lf 98959939239947) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8633995055385167888428) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1103492968507588616) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 855785094336987158) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278472) (lf 128649974464523) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642742935) (lf 1008905280631341108) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 134706147213400) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162395) (lf 828755801064947750) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 6845923339) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715013) (lf 8633995066380284166208) (lf 55530236715013) (lf 55530236715013)) (node (lf 122610245099679) (lf 5903624713299868942348) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302667) (lf 774702707851493400) (lf 1302667) (lf 1302667)) (node (lf 129204361732267) (lf 1008889886126374936) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058123378647646346) (lf 1053954470105088076) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071985919098699946) (lf 828753600833699860) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117110136283269) (lf 98965375451188) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 1008900881376870444) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 1103490770423824406) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577847487) (lf 1071939182068957206) (lf 16577847487) (lf 16577847487))) (node (node (lf 12684845205) (lf 1053947875249963072) (lf 12684845205) (lf 12684845205)) (node (lf 12953526425) (lf 100062269603894) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 666607517547266056) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227943) (lf 891803991590617126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3440987) (lf 1368199) (lf 1368199)) (node (lf 29140078338053) (lf 8264916047727113371672) (lf 29140078338053) (lf 29140078338053)) (node (lf 47833655337027) (lf 1008911877701107776) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025113761) (lf 7305586270103599759372) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473609) (lf 1008889888475185176) (lf 3288473609) (lf 3288473609)) (node (lf 3288703013) (lf 8043600165833586163756) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 116556286443604) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958095) (lf 891813891221798932) (lf 1958095) (lf 1958095))) (node (node (lf 118208171548823) (lf 981884783385329718) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 98964100038708) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1103489671851704356) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 828759099197227040) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 128651921014856) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 963870383869182006) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 7231844327605877866504) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 101166881636400) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 108863999901766) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 116557561495636) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 954875276826345530) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853197) (lf 882806691161735176) (lf 14832853197) (lf 14832853197))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 12282355879) (lf 7822284261949826400280) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 117655797940296) (lf 44535120453641) (lf 44535120453641)) (node (lf 55531981545509) (lf 855785093665898508) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1812127763) (lf 94567328940076) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 981879282807144492) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 128649974825060) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929301) (lf 116557561364538) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578662) (lf 954862083760619572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 134705074077790) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 7010528450110397169700) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 8191246189211708604484) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 119853613269003) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 128649974808634) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393488019486) (lf 7674737322161552801800) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 1450121) (lf 918817893578801176) (lf 1450121) (lf 1450121)) (node (lf 99740291233317385788735498) (lf 8043744298613848326220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181459531) (lf 675621313871790100) (lf 7181459531) (lf 7181459531))) (node (node (lf 46732801155093) (lf 98965106786356) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369121227842879504) (lf 8634031084182186917932) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553310987325458780586000) (lf 1103512759717183496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023639) (lf 999900282413105174) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707987) (lf 105557948628999) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 1053941275965571124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 828739306377019400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 9060679780) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 954868680964603968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 6493920523659648335884) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433735) (lf 819738704125280280) (lf 1433735) (lf 1433735)) (node (lf 8633859947400709554314) (lf 83570937593880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448843) (lf 1053954471044661324) (lf 5436448843) (lf 5436448843)) (node (lf 827469) (lf 747678907909849108) (lf 827469) (lf 827469))) (node (node (lf 30238650343447) (lf 98965107179572) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460881) (lf 1053936877919043628) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 134700509888538) (lf 6107619411) (lf 6107619411)) (node (lf 16510730430) (lf 828753601236353050) (lf 16510730430) (lf 16510730430))) (node (node (lf 12684894357) (lf 112159246352456) (lf 12684894357) (lf 12684894357)) (node (lf 1414164371814629402) (lf 7896125297933001785398) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 6051207670890045292552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162411) (lf 999890383050309670) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3211615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 7084360455804573614104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 1053947873035337792) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958095008) (lf 7305604284502109274124) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5436219409) (lf 83572212826136) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 918828887084318764) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1008923970986836054) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958097) (lf 1071957876316946452) (lf 1958097) (lf 1958097))) (node (node (lf 7895918115861830975622) (lf 100062269456391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347856916) (lf 864790091347263540) (lf 169328347856916) (lf 169328347856916)) (node (lf 48933972254741) (lf 134702523793446) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 936849888300892192) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 963882479503720524) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 1008906380142968886) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224209946) (lf 720650713075810312) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359031) (lf 7674737344151785357360) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1071953475720118320) (lf 155653)) (node (lf 6375596055) (lf 112157031759883) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1053942376416755766) (lf 1581121) (lf 1581121)) (node (lf 122610245066955) (lf 828753600028393480) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 10268844169) (lf 3408225) (lf 10268844169) (lf 10268844169)) (node (lf 12148056197) (lf 810731502521712664) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768226848774) (lf 112157031759944) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 7010501415318493364236) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805715081) (lf 94567328596012) (lf 10805715081) (lf 10805715081)) (node (lf 846771849111306380) (lf 1053936877918699564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 117655798054998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 7674737328758622568468) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 1053942377691824182) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 1008905279020531764) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531272257522401300) (lf 134702523875376) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 882793493800976416) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3260741) (lf 114361558040656) (lf 1597573)) (node (lf 53330676293649) (lf 116556286296075) (lf 53330676293649) (lf 53330676293649)) (node (lf 869298094524989600) (lf 112158239719482) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 14832804045) (lf 999900281473581064) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797121270128132100) (lf 3424627) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450151) (lf 8633941001194523066392) (lf 1450151) (lf 1450151)) (node (lf 48933703852041) (lf 1053965465221333064) (lf 48933703852041) (lf 48933703852041)) (node (lf 56631493189671) (lf 7305766414088694906892) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013707411) (lf 1053936880133685292) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 94566053642284) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1103464381204840456) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462601) (lf 119856096297018) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 8634040095779488186420) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 134703328460868) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 855785095276511268) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 936857580050448454) (lf 4630585349)) (node (lf 123705863905425) (lf 123154631262304) (lf 123705863905425) (lf 123705863905425)) (node (lf 8338874188302428700867) (lf 963875879145504832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162959) (lf 936823495189987336) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647215) (lf 9060171787) (lf 647215) (lf 647215)) (node (lf 58826892337187) (lf 954846690597830680) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 981896875664425036) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 7453205263087864905748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408787) (lf 963869285364187188) (lf 14295408787) (lf 14295408787)) (node (lf 12953460911) (lf 963864886311043116) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 134702523645972) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 882787996242837526) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698111123) (lf 954868683447631936) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 7896071254737473241142) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 5534689829625983565832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 101166210547750) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 15235080355) (lf 8053899275) (lf 15235080355) (lf 15235080355)) (node (lf 116561924366530) (lf 963875880219361344) (lf 116561924366530) (lf 116561924366530)) (node (lf 53332689952801) (lf 7453151215494289850380) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7600842271574581133446) (lf 83571943997464) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 7822230229749414133804) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 981901275053113428) (lf 5436448837) (lf 5436448837)) (node (lf 13503516619794991923246) (lf 765693306419363860) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517438318590189256710) (lf 864791193073483830) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 819754094939258932) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 1103490771094913056) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 909811793030365210) (lf 3195139) (lf 3195139))) (node (node (lf 14832279693) (lf 123151745351687) (lf 14832279693) (lf 14832279693)) (node (lf 1581245) (lf 954863183272247350) (lf 1581245) (lf 1581245)) (node (lf 66526426865689) (lf 7674521149379438624776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326251) (lf 882806693443436586) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 1071961177267748926) (lf 548871)) (node (lf 12819112095) (lf 112158239719435) (lf 12819112095) (lf 12819112095)) (node (lf 175926222913568) (lf 1053947873035026490) (lf 175926222913568) (lf 175926222913568)) (node (lf 999920078253867210) (lf 828755799051681800) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 221195) (lf 3539297) (lf 221195) (lf 221195)) (node (lf 56628540137507) (lf 8633895965198249279512) (lf 56628540137507) (lf 56628540137507)) (node (lf 117661100425350) (lf 1008922871206674504) (lf 117661100425350) (lf 117661100425350)) (node (lf 7181459523) (lf 7305658327697637818380) (lf 7181459523) (lf 7181459523))) (node (node (lf 14027071633) (lf 954857688331354156) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 7896071249239915102252) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1008926171352268890) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 8781559987581718446100) (lf 811059) (lf 811059))) (node (node (lf 48930482233367) (lf 105557411708939) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002857884217955877012) (lf 7822338320538517733428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 134701986283568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326221) (lf 936836689329520672) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3227975) (lf 882809986475393086) (lf 1597575)) (node (lf 87046201075363972919787536) (lf 117657073123414) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6644342851) (lf 117654455763002) (lf 6644342851) (lf 6644342851)) (node (lf 53332690034775) (lf 855758701897170952) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 1008889885857742872) (lf 11879620745) (lf 11879620745)) (node (lf 12101460473106039078920) (lf 8053882952) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400242012121219142) (lf 891789697939456012) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14161207443) (lf 819754097288069172) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 8265060173910305767468) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 134702523547656) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 765694405930991638) (lf 2023543) (lf 2023543))) (node (node (lf 720660063086346376) (lf 9328951354) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802102669463) (lf 1008905279289163828) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 1103503967784779846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 936838888352776228) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 999910174259609674) (lf 2483200005)) (node (lf 2617548835) (lf 123154362990688) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 8781650052977196253192) (lf 15101321375) (lf 15101321375))) (node (node (lf 1302673) (lf 123154362793995) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 963853889852588056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 8634085144969901506636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139946) (lf 738671708655091732) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117110136316053) (lf 1008905281637974068) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450157) (lf 8634058105779951190060) (lf 1450157) (lf 1450157)) (node (lf 123709085556881) (lf 1103472078725873686) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 909809594007109654) (lf 1810621) (lf 1810621))) (node (node (lf 12684894363) (lf 1008911876090232843) (lf 12684894363) (lf 12684894363)) (node (lf 12416639129) (lf 954863182198407222) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603545) (lf 7231790284410349322248) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227941) (lf 882796792335859750) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3342681) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 774702703623634968) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 8634058116775067467840) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738332016672) (lf 8781316788803793485836) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 3288473613) (lf 963853892201398296) (lf 3288473613) (lf 3288473613)) (node (lf 3020251173) (lf 8633886968994110799916) (lf 3020251173) (lf 3020251173)) (node (lf 12248998395249496195084) (lf 1053958868151599188) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958123) (lf 792714904183635988) (lf 1958123) (lf 1958123))) (node (node (lf 100615582834835) (lf 954863185621057590) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 1008905279020417076) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1103475378200330276) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 7674593220167616217120) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853200012) (lf 9328951368) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1564735) (lf 963870382527004726) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 7305604282303086018568) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260721) (lf 882806693846089776) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 107764488273988) (lf 286739)) (node (lf 14966579355) (lf 1008922874092453972) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 123151745351738) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 7231916385199915925512) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1269899) (lf 3359079) (lf 1269899) (lf 1269899)) (node (lf 10847144912193109417990) (lf 83569595072536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 1008923970718318664) (lf 48933166964805) (lf 48933166964805)) (node (lf 128658095751330) (lf 7010555458514021908492) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 1543675923) (lf 1008900883591462956) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 918828887084433452) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 123152148234336) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 7305604289999667413014) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 112159514787898) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 918833288083767348) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 134703731900490) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3408201) (lf 936853182003937342) (lf 1335443)) (node (lf 123705863954585) (lf 119853479051275) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 1053965465221333050) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 8191237149027105013768) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351817) (lf 83570937364504) (lf 1351817) (lf 1351817)) (node (lf 99739700883462732043010058) (lf 954875277900152908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 828744804740546580) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 98965375107124) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 918828890037256236) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 1103496267042521096) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302635262088) (lf 9060679738) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135802505322663) (lf 98962892423220) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 5460866824533992112136) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 3422871587) (lf 9328967780) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 7896161332227578953792) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 6051198665889813790732) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433739) (lf 774702708119928856) (lf 1433739) (lf 1433739)) (node (lf 129204227498147) (lf 1008889887468552216) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 112158239916108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 876645) (lf 7231871355800711905300) (lf 876645) (lf 876645))) (node (node (lf 7822230218758660702340) (lf 98965107032116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460881) (lf 8634085127377715462188) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 134700241453078) (lf 1728595) (lf 1728595)) (node (lf 16577716415) (lf 6272631660065350516762) (lf 16577716415) (lf 16577716415))) (node (node (lf 12684845197) (lf 105562176946240) (lf 12684845197) (lf 12684845197)) (node (lf 864792845495992472) (lf 1053942375476953142) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 66526426882121) (lf 8191020976244990836744) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 8781541983078813581350) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 774702705502683160) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 105559962189888) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709890896033) (lf 675616915825278988) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5435957257) (lf 83571944226840) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 819749696892747820) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 1053958869091172436) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958063) (lf 909828289731313684) (lf 1958063) (lf 1958063))) (node (node (lf 118209782161559) (lf 981884783653765174) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1103492970386636836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3383707) (lf 7305703374689027883040) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 9060679752) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 981884781036519478) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909840411) (lf 7305631303900850290696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 7305793455477668479024) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 999907981276201030) (lf 1106053)) (node (lf 1318945) (lf 116557293076564) (lf 1318945) (lf 1318945)) (node (lf 869299194305118384) (lf 963882476215304250) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810651) (lf 891813890416492552) (lf 1810651) (lf 1810651))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 819750800901554310) (lf 7896071238244798824472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 119853479051336) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 882806691430170636) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 94564845453323) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 1008900880974020652) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8053899364) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 720658409657204758) (lf 2023635) (lf 2023635))) (node (node (lf 84122774184073) (lf 117656804573242) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 8634031088580233429044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 134706147819630) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 7305676355290286866468) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3162443) (lf 8781541999571487998020) (lf 1089541)) (node (lf 12953329809) (lf 119854821228555) (lf 12953329809) (lf 12953329809)) (node (lf 14161600707) (lf 8053882938) (lf 14161600707) (lf 14161600707)) (node (lf 12913148743045081579550) (lf 891787498916200456) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 253963) (lf 3416479) (lf 253963) (lf 253963)) (node (lf 1515657) (lf 8633995044390051610648) (lf 1515657) (lf 1515657)) (node (lf 113813212455107) (lf 8265105227498765598796) (lf 113813212455107) (lf 113813212455107)) (node (lf 7181459499) (lf 8781325800401094754324) (lf 7181459499) (lf 7181459499))) (node (node (lf 46732801122309) (lf 918833285130780683) (lf 46732801122309) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 954857687056285740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 1103463281961631756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023607) (lf 1071957876451164182) (lf 2023607) (lf 2023607))) (node (node (lf 10404224882845061103626) (lf 105562176553024) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076626847213796245654) (lf 98964100399156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 7231754255613330292744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326235) (lf 882806693175001126) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 8053882891) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 8634031095177303195712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8265145767599913156766) (lf 828743704692031500) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695879) (lf 83571943882776) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438154) (lf 1053925882802782232) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388921869) (lf 8265105231896812109908) (lf 44535388921869) (lf 44535388921869)) (node (lf 827437) (lf 8781397857995132813332) (lf 827437) (lf 827437))) (node (node (lf 47832447000599) (lf 98964099989515) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 94566053871660) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 1103473178908606496) (lf 5839151171) (lf 5839151171)) (node (lf 16510599358) (lf 101165405241370) (lf 16510599358) (lf 16510599358))) (node (node (lf 14832378005) (lf 116553870278663) (lf 14832378005) (lf 14832378005)) (node (lf 1414164371814563866) (lf 918834386253217846) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769429) (lf 6493929528659879837704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 1071947978161979430) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3244383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 810731500642664472) (lf 11611185315) (lf 11611185315)) (node (lf 56630687883331) (lf 954875276826345544) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976714698912) (lf 8191048000041778364428) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9731940489) (lf 810742494416699403) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 954857684640153644) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 8634085150467459645526) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958065) (lf 7305793440084505690132) (lf 1958065) (lf 1958065))) (node (node (lf 7896026202252887867526) (lf 100064887078966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 8633941016587685855284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 1103489671985922086) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 101165807894560) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 963882479772155980) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 100062404050998) (lf 12953575583) (lf 12953575583)) (node (lf 1558295504352788506) (lf 828752500516749320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 891809489148756016) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 891817192172601406) (lf 286725)) (node (lf 6375858207) (lf 1053954470104891399) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 954868679756480570) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 7231871349203642138632) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 684626317392527492) (lf 3440993) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 810742502000967812) (lf 8633886957998994522136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 1053954470104891464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 7305649320498383061004) (lf 7181475939) (lf 7181475939))) (node (node (lf 11879456905) (lf 94567060275244) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580074636) (lf 864785691287486508) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 1053959967663243350) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974931) (lf 891794095985967124) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 100064618807350) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 98962757976116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1103489672657010736) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7453376406470775062560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138823) (lf 3342661) (lf 122058139484248) (lf 1138823)) (node (lf 10625612834976808763408) (lf 116557561659476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 1008922871206674490) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 1071957875511640072) (lf 1810645) (lf 1810645))) (node (node (lf 9731940485) (lf 3506547) (lf 9731940485) (lf 9731940485)) (node (lf 1515687) (lf 864774699392434200) (lf 1515687) (lf 1515687)) (node (lf 12101460473106039095364) (lf 123153356161096) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 65428391780423) (lf 7305793435686459179020) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14161191059) (lf 94567060668460) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 7822338316140471222316) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1103469878763061256) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 7305658333195195957270) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88520954912905) (lf 123154362794042) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 963869284357554228) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 1103512763743715396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 101166076330020) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 8191291226307494019142) (lf 1409392645)) (node (lf 123708011454617) (lf 123154362843232) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1008911876090298432) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 8191291192222633558024) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370723245044590002182) (lf 9060286475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 8634031073187070640152) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 8634058123372137234508) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 720657310145576980) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283283) (lf 981883683873701940) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450159) (lf 8265123224305089069100) (lf 1450159) (lf 1450159)) (node (lf 14027448525) (lf 1103489670777962516) (lf 14027448525) (lf 14027448525)) (node (lf 25233924184) (lf 7674737329858134196246) (lf 25233924184) (lf 25233924184))) (node (node (lf 981871590588432522) (lf 963875882433953856) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 101717107974297) (lf 864791190724673590) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 5903624711100845686792) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326241) (lf 999900283486847014) (lf 3326241) (lf 3326241)))) (node (node (node (lf 73735) (lf 3178841) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 128650914381835) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 8634040102376557953088) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332287299617) (lf 7674512144379207122956) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187857) (lf 918817895927611416) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8043591158634331406380) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1008922871475208276) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627121710) (lf 7231916391796985692180) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 84023517546404981246148614) (lf 100064618414134) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405347) (lf 8633895980591412068404) (lf 3691405347) (lf 3691405347)) (node (lf 14295916739) (lf 1103492970118201376) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 7305649331493499338784) (lf 3227907) (lf 3227907))) (node (node (lf 846764701211852940) (lf 123154362794056) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685058221) (lf 8634031089679745056822) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769417) (lf 675614716802023432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 101166478983210) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 891820490707484740) (lf 155659)) (node (lf 14966595743) (lf 112159515148364) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421881) (lf 112155286896698) (lf 106115691421881) (lf 106115691421881)) (node (lf 999920078253867162) (lf 7305676339897124077576) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 352267) (lf 3309923) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 83567716024344) (lf 56628540203047) (lf 56628540203047)) (node (lf 117661570228358) (lf 116554944118856) (lf 117661570228358) (lf 117661570228358)) (node (lf 106993846205060452603936802) (lf 828755799320117260) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 14027202705) (lf 963864887317676076) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 8043645201829859950636) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 119853613351002) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 936830092259754004) (lf 679987) (lf 679987))) (node (node (lf 48929945346057) (lf 9060286522) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424645268) (lf 8265060178308352278580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 134702926594110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162383) (lf 999887084515426336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3260743) (lf 7674737351848366751806) (lf 1204363)) (node (lf 10805829785) (lf 117656804704342) (lf 10805829785) (lf 10805829785)) (node (lf 5033746499) (lf 1053959967663112250) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 7305793433487435923464) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 11610988677) (lf 3424633) (lf 11610988677) (lf 11610988677)) (node (lf 1450149) (lf 83569595187224) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 8053899336) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 999876089399148556) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12013756563) (lf 819754091852234763) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 918828888695078956) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1103489669972656136) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278484) (lf 9060532282) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642841255) (lf 1008905279423381556) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 134703731114058) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326231) (lf 999889283538681892) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 999913472794493008) (lf 4630683653)) (node (lf 2885984291) (lf 123154631426144) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 7896125303430559924288) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099727) (lf 5534689831825006821388) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1433745) (lf 9060532235) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 8634040080386325397528) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 1008918474770874444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857655943338) (lf 6272640663966070390804) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14295408773) (lf 1008905281906409524) (lf 14295408773) (lf 14295408773)) (node (lf 106114751766673) (lf 981879284820557868) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432081) (lf 134702523662358) (lf 14027432081) (lf 14027432081)) (node (lf 16376365244) (lf 936831191771381782) (lf 16376365244) (lf 16376365244))) (node (node (lf 14832378011) (lf 1008911878976176192) (lf 14832378011) (lf 14832378011)) (node (lf 12953526453) (lf 963870381587365942) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 7305577260705321746440) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 7453376409769309945894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3359067) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 7527046284777389129752) (lf 29140078338083) (lf 29140078338083)) (node (lf 116561924366468) (lf 1008911876358930496) (lf 116561924366468) (lf 116561924366468)) (node (lf 1585320401054597152) (lf 5682272791614206427148) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 5435957261) (lf 981868290710913048) (lf 5435957261) (lf 5435957261)) (node (lf 3020251149) (lf 819749695013699628) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 116556286427220) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 8781442893991406600212) (lf 16040943823) (lf 16040943823))) (node (node (lf 118207768879251) (lf 954863185889493046) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 98962757861428) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1103478676735262756) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 747685504979615776) (lf 3449251) (lf 3449251))) (node (node (lf 990895282450497676) (lf 9060532296) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 35738356244535) (lf 963870382661222454) (lf 35738356244535) (lf 35738356244535)) (node (lf 103971162662587912732344344) (lf 693629115311538184) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3309873) (lf 891813893100847152) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 1071964475802632260) (lf 548883)) (node (lf 12819095703) (lf 116557293060180) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 6711476282) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305051) (lf 7305703361494888349704) (lf 15101305051) (lf 15101305051))) (node (node (lf 1400971) (lf 3457383) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 864774696171208728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 117654455763016) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778806341) (lf 7231916387398939181068) (lf 6778806341) (lf 6778806341))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 954857684640268332) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1053965465221365856) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 693636811892932630) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233353) (lf 116557292929082) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 7896161325630509187124) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 134704134553680) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293455) (lf 747687704002871332) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3424585) (lf 7674737355146901635140) (lf 1597587)) (node (lf 10805780625) (lf 119856096378970) (lf 10805780625) (lf 10805780625)) (node (lf 14161584323) (lf 123153356161082) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938719) (lf 8781532959386884407304) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 7822338305145354944536) (lf 12416589961) (lf 12416589961)) (node (lf 99740291179273090748661770) (lf 8634031101774372962380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 7305586274501646270484) (lf 7449960523) (lf 7449960523))) (node (node (lf 29138736029715) (lf 864790093561856052) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605713) (lf 8265096202707324796972) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 134699301928968) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 8053538827) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1053941275965554740) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 5534653800828964536328) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244315) (lf 7305703377987562766374) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 6644097059) (lf 128649974808583) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 8265096213702441074752) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070879) (lf 6124985642184786214924) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695883) (lf 810731504870522904) (lf 1695883) (lf 1695883)) (node (lf 129204361715875) (lf 83569729634328) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 1053954470105104460) (lf 1679437) (lf 1679437)) (node (lf 876621) (lf 7305658332095684329492) (lf 876621) (lf 876621))) (node (node (lf 1237015) (lf 1053941277911760948) (lf 1237015) (lf 1237015)) (node (lf 1581233) (lf 1008900882584829996) (lf 1581233) (lf 1581233)) (node (lf 5839167571) (lf 1103472078994309146) (lf 5839167571) (lf 5839167571)) (node (lf 16040845503) (lf 6493992588950267789338) (lf 16040845503) (lf 16040845503))) (node (node (lf 14832328845) (lf 105561169854475) (lf 14832328845) (lf 14832328845)) (node (lf 34638576050203) (lf 100063611781174) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106505241) (lf 8781316786604770230280) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 909818390100131878) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 55528894275589) (lf 8633850929201975492632) (lf 55528894275589) (lf 55528894275589)) (node (lf 47834058006599) (lf 1053947873035321408) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095056) (lf 6051225687487578062860) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3288604689) (lf 83571944243224) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 8633895976193365557292) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 981902373222563926) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 936849887495585812) (lf 16040943823) (lf 16040943823))) (node (node (lf 118209782145171) (lf 1008906381149601846) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 7896071253637961613364) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 134701180977188) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 792721501253402656) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 9329115208) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 981884782378696758) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275530) (lf 7453205256490795139080) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 882802289893998640) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1071965575314260038) (lf 1138821)) (node (lf 53330676293663) (lf 116555078336523) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194305118368) (lf 1008918473160097850) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101305045) (lf 909828288926007304) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416508069) (lf 8265006119719660945432) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 119853613269064) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603336999258325028) (lf 909828289194442764) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5570224147) (lf 1053936877918584839) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 94564711465004) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 128650914381924) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 6272631657866327261206) (lf 2023603) (lf 2023603))) (node (node (lf 101715094462613) (lf 117653516009483) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 954862085102796852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470535) (lf 1103490773510832196) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227925) (lf 7010555471708161441828) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3195211) (lf 936856480538820676) (lf 872488965)) (node (lf 15100813457) (lf 119856096542810) (lf 15100813457) (lf 15100813457)) (node (lf 15235342531) (lf 128649974825018) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195735) (lf 8191246156226359771144) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 385035) (lf 3383707) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 918817894920978456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 963882477154910284) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 6272613642368306118676) (lf 7181262891) (lf 7181262891))) (node (node (lf 10182836929063844724740) (lf 918833289358835764) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1369129474381430800) (lf 963864884968865836) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396644407632502292496) (lf 134702523580428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 7305766419586253045782) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404368998033136959498) (lf 105562444988480) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651826838) (lf 1053941276905127988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 7305541231908302716936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178785) (lf 891813892429758502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 9329115236) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943860034904068) (lf 954868682172563520) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297))) (node (node (lf 1433759) (lf 83572212318232) (lf 1433759) (lf 1433759)) (node (lf 1053936882281627786) (lf 83570937610264) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996997) (lf 963886875201421396) (lf 5167996997) (lf 5167996997)) (node (lf 630829) (lf 6494019607249497178132) (lf 630829) (lf 630829))) (node (node (lf 47832446984211) (lf 98965375615028) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 1053936877919060012) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 1103475377931894816) (lf 5839151123) (lf 5839151123)) (node (lf 15973728446) (lf 7305793443383040573466) (lf 15973728446) (lf 15973728446))) (node (node (lf 12684894349) (lf 116557292929096) (lf 12684894349) (lf 12684894349)) (node (lf 1414162721943142426) (lf 8633995060882726027318) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287332377) (lf 828744803935240200) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244331) (lf 828759099868315690) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205138888510980100) (lf 3277151) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 7527082313574408159256) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 981896874993221704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709957996704) (lf 7305631306099873546252) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 10805715085) (lf 810742500255236140) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580123812) (lf 981879282807029804) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769924) (lf 1008923972329013334) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040730801) (lf 7453367392674450538516) (lf 16040730801) (lf 16040730801))) (node (node (lf 7896026205551489900678) (lf 100064618659894) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 169328347742228) (lf 918833285130944564) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531272257522515988) (lf 1103490771497566246) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 999900283084193824) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 112159246549068) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 1053942375477182518) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287405265141786) (lf 7305649318299359805448) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424567) (lf 909823887658270768) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2348f551ef801201fa8f6c397224547ae08d91e9872e45da8f3c03f01411e5e06387971102227437451e5a2f61f7a8f0c50b00ce10bc8f051e380ce478624d8480a3bf458404e5117a22e031a8eec54f01c91e663cc80c6a3b7031c3c788b90eee01fa8ecc067031605928ebc6c1097542163329084a3ab45ec42651138f1e031a45ed1130525228e45e88a30e21474e04e91a5a34a1f5a8d6c18b235947463e18226a393019c8e451cfa2f61faa8e6c0f12397019c04151c9808601ea8e3c18b01e20c3489151c580ce44e28e1c407067d45463328540a247019c8a888810fae0a4400a800722454546033877f0f5a45428a0d141052947063168228901f226c4075127818e449c11651bfa28a1eda895c01b018e44ac3b247e391021f8a898c0972261208e4548822a37b096c18151bb8242461a419c811106545868b080c6a3731e44063512d87ae031c89681bca10b031c2a090850f1d46de8d1840ca36b45f411351b380ce03a404e807d236345ec3c342cb87ae0b2a2fcc55b0c5a17e28d7c08f0595201645e8804a35b019c07881f7044e058c8d5d1450f8546a642888110f19469e3f191a591021e2a8d1c8af102d4686440876aa33f15642f2910c8ee31dc442e50b3a16619aa438c8bd10e146768a287de915f22c4457519b8f2e031a42bc8bd10ad46660c2837aa32f0d7c1bd50a785660c1a409c7db214e0ce2401c813100546568808378a327152c38147cf86be0de23b1d10f0ec61f3a8c8c3570841463e1ab841ca31b17b45ea479d8f3a22ec3bc518b86be0f6c40188bf11561d0a8c4c52501c9461e0388217074e05e28bac35f22e946161669183818e44ac3ee518191721f6a8bfc21b01c91f4e45487d2a2fb1f0c8bdc8a90ef545ae035916aa2f3062c113517780d2031c8a1816a8ec71d8c3f3833ea2eb0de413283daa2e722fc40142e985d20b328b8c37922db44043a14785a2da1e128b7c7dd22db1fa419d516b808201ea881d1030e8545a645d8784a2af023c035825322ae0b343e8916791761f728a0d1410fa545961208424a2c701ac8ab51618f1e22e43c1513d81da0bc419d476d8f9e1f5c3b1876d0eee20c489e515f8f26031a89ed13d00fd457606384810f26456e454882ca2b31f5c4408830a2af094c1495155885e1694243509d80a642728a9c0c70f1e1d8c3f3833aa2a301ec0028162a29f027419c914d8f0a1fa645d87e8a29702648a4c51f01c9451e8a180c6a27f44fc063514591521ea28a1c7a9228322a43c9513f8f2a425c0b147ef8eda1fba89ec00909011e9645c87a4a27701a402180f1031644e603d90df818e437c3bb47b991361ee289bc8290f7d447e88f87cea26b07f40b1513391721f3a3dac8bb0f6944c612d82e0905322e4414512f818e44b63da912b91761e42894c7bf0451445e88b8796a24f437c3df5125824205e23d5c7ab11361f52891c16300f644863d2911f91721dda88ec7c1223722ec3ce511986ae1092888c0972221424604c9090a22f0a4488ac76d0fad444e3eb80c70eda1e5a888c32905b9071e04a81c6a21f094c14841c78252071a86fc8b90f1d200604a81c68ee71dcc4004265a1be200a131c26304ca1c9a861c3e50c52430a886c57f221721743a287718ee222d2884c1750779441e0558506a20b1cbc3a050d1a1a2200a881c37b220322b43f9c8bd0fe543d6456874490c31cac87a476f915e1dbc40b84088eeb21843ba90ff91561d1287ec333081143ee3b188490a7943e61f4874ea1ef1cd423d85a6a1eb0dac1c450f3826a0dea878c771111219aa877c70f06f543b6849803aa1d71ca409a858c90271dd440950e990b215fa873c22308154396205839d10261fee45f87faa1c719a442b88bd1109438639485630c4e052c2c647f58fea102c3b78816a1bf22fc3f850dd8c4e1d3a86dc35d06f5436630d874ea1af173c23d904aa1ab05741ce48a5914a1c42869c54f0e05216645888588f631dc43d8486f917e21ba868c8bf1155433e1208680a19b169c42a90cb917e2182864d0c50e4d431e45887f486930d6c1a480e4a18b00d401b8694a18708f405581eca1831ce42e9815d0b5142fe38a9068a17b0f943a750bb86520b6285cc61b098e13fa85bc741216b19a4859c8af1162221a858c5c9215f155c2be41338b6a16bc09945c38876170a856c0990a4e10ec26a50ab867642a63e790a791721f9a852c0cd01a2197439d85c0a14714b410c85b50cb942861f1874ea13f01d4245509d80de04140d38086a137002400280010a1a12642ce847f02ca4266417909791361eaa84ac0d701ba00ea849c25d04be1c9a244c0750a4e1222848c52909a9423e29880e4a11b1884281508b8a464226107865c90f322e443c50878c42141a842c8b91091170e04c8527099916f62e1871d0b79420e33a874ea10319c43a75077813210d483b507f8a4241f603a8433091541ee0378521091541e60378109010d41de277851f099941d62908488a0e71ccc2f58744a0e31c5c837c62920db0fac3a7506b8e2e41a61f290678c521d3a832c32b05b9418e13082d8912322f444850618c421d3a82fc7310bb21d1282ec7330e89416e2b38569007541661b283ef07b1415e130832705394156316855b0bed2fae2e7853720a52f3e82a8bcf0bce2faa82ac5d10baa2f42829c47b094d) (ReplayFast.packedGroup 6 0x10a423f52858dde0392941c121030145ae10b807122d54a06114809f24ff45a43e0508f8662423a93ec52d0b6a123a93dc79f0f0d49e62968490a4ef1ecc0df523185d648c2916d17b0f3e4514916807ca45f03dc023922ea4eb0d7c1ec527389ce027a938c6250b1948be173922ea4df199c114526d82ca425c3b4526b8a42154a934c03908d1499e3be92658f8a08a28bad175027d498e0b287a50f35497607c925ca4c316940b54143828609fc01d525f8af6050292ec6672253222c894525b82ca46fc0df5247a48e100a92cc7a10ed1495e3688693050d49562198490a4a70e4420151e585ce00fc8f252518be606fa927d093050d49368bd807ea49714bc83e521f81e6129490f52498ed61fc2923c3310eb149162148480a4871cec3ac5241842e48fe0908178a47b011c04e486590ca1c4291dc405080548e68bd807aa46f07d40209226a46b040c27d80b4a46710cc23551e5859a479403d481385ce0c2c047914f000e204a918c049049e48be04e91a7059948b60a085c902c910e621c84370e4d488e100888aa43f144429e521188060cc4901c73b0c8e1d628f8c7fb0fe145be18582e5049e45bc16651eb8f9a1f7a8f3c8890cd1478e18691d981da0124178914ea3af04342a9478581da1e123edc0ed061a1f6a8e3d16901391e163c2809ca367062c89a43bf8e7e0eea1dcc3b90e3e0efa8c5c2e309ae02d28acd1590901031e10280c68107019c04148138616204a8a7c08b229d443e045910ea2c3022c8b048bd80d622f28a0c06b2281455e399918a8ec70c343b1476d80da1db289dc1f722750b2e04782caa2ab03d48f851518a1e4542889c30f238522fe04891d69177024490148b98a3a18f2458c31923d522a628a9154914f022c8d948a583ee488a450c0752421227e0fb91d8913b07dc8e3489b8a1a478a44cc08b23cd225e189915680ff019c03f407b80ce01ea040c067010101f6033807c837b02340de429180d60a42050c08b0141029604580a4859b023c16641bf811a06fa0e0c08d0381120e0368482890301b4240409d8116027225bc091096d11fe036847e890f01b4243448580da121214bc06b052d0a56035829482d701a40b5416580d205920b3c06902cd05a6034816882c701a40b144b5812212d225cc0910971027e045809e8147022c05142d1811e0b4225dc09109750b3e04782ce912b068c90f489391622292431c8b110c520de45888368fff22c43ff476791521d9a434c8a910d11f3645487cc8f3f22a43cf488b9172444a3b0c8b90ec120f645c8898903b22e441e481b903a206a405c81d10151fe640e87f89113222c4444875911621d2432c88b10c92176445885c9077222c41d488f913e225a41cc89f1071220e44f88928ed722fc3b54881917e2252408c811110521b6408886c90a3204442848279022209a347c8810d1d21fe440889c8ac3226c2b0486b913621fa429c89b10d51f1644d87c48ecb22ec3b24821917620823e5c8bb0f951c4645387108ed72284388468f911e1a3a2b0c8530ac1006e3b5801a8ed31da400d47678ece006a3b2c76500351d863b0801aa44f03c40339226a457019c0fa80f303220104913520180d6480289ac11b00d244d290ac1f5242942ee04b90baa0eb01d483a44cd8132133205ac09301690e2e395838a871b1cac1c644cf8132133a269c09909a50a76039829c85c3025c17042d9812e0b6216dc09705b50b7604b82dca0c7025c83142df812e0b7a2c6c7290b1905e6038817882ff01c40bf418180e206020bec07102f905ee038817a8b271ca42c9458f8e52163a2c5c7290b151646394859087131cac1c4438f8e560e3a1c3c72b070d123603a848c891f01d424751bb833e46ea244c43b0911415e0399056a2d70cc48c4481390260b32174c0f704a60234186819105d245aa914c0710416068c0bc5227a36a01ea892c20b00e2066c8925215811a4852041c667094a020a845c69100751dee3bd88a90fd60cfa3f4c0f322d507a6038820b034205e20f3c1e90e9a079a19ec30f01ee0cf23eec7e90fb91f6e035824d05e242ac14847a98ce6422a19ec40706790ba63bb88b90fb60ba2245c029006e122a3c8c77b11521fac8e140c78fbe1f7445488bb0f521e440638164a44b0c3c19e449180ea1242063c635018d474e376875e908b204442247b391721eca887c30d01da443c17391d2a343022c07682f1009202723ebc01b23421f5a911c115030a058a910c095042a483a90fc07304160ea40bc521d8416039290dc1730b81460e8c182d0a0cb025c832521980ae41e2149c06b0525485e2918702810f01bc04347958f2a031a90ac1170379484e035839722814846087852101c9483e087920d8a4603928b0d16101411e8644d87a0a417101c1135209820607c2903c08f22ed43ee41487768f1f031c87d878ea40b0d1c072476380ce1d8a8d5d1ab0459480e21791d6a283450406352018626443a8ffc197045147f608791f8a3f720ac41fc8bb107d47e604b831f01c9134604c84d0a3ef019c063878f11721ddc03f8007117947d61a980e4a287039404981ec905b031c8a181648f27031c3c78793117222a43bb882d00fa002423f51ef818e1e3c3c988b911521ddc41691ef08fd135604c84d4a3e701cc19080e4a3e3128429d4083810645f411651eb83fe)) (q (ReplayFast.packedGroup 6 0x1c9a9cac08f0616466a9c9c3eb261947ee289842f090e47ec25d539180d609343b0538f8a2e10bc3548486890b1aa4242538d823620b29c5c4cf09aa186c98d5389812214544454db981da03dc6dc53878cc6199c7235385849a09e29c1c6610c754e0608082f701694dfe35a82daa6fb042c9bdc20d01c94de60859377841e03929bad015094240929b9c52f091d4dc612d82d8a6df08349a8536d841a0c8c9b5c417080511f608d81fd00d246e48af91770eca1f4c23e8296a6d30154043535f80e24d7a97ec6230ac64bf24ffd36913b611444ff536988aa11344f55211841a48441245367a62641729b2c6850d122ffa973d2e708fd3c4e77286c11e254d8e734818f1c9d4d860c381951e614d7e03a85bca6bb043407f8e66a6b71b048b75359807e137404f53578bea12d28d3c2e7234d46be02f8154a34f02748d391aea6ab1b0425b535383fa046c0de53518646100a9a7c5170d820c5c07784dd013e1e0c8c0881d096e12e4006801925ee06e4168534da3aa14f29a5d2390f0d4d268b4809ea68f3ee47ee80f30a2e20b292fc04f24bd4d1604b832901c94d0e079807aa6831e840a0479d894615ec3ce807ca67f04bc99ec65110014cee08a811b1ca11e763ce8140a67304bc40051c780f6471c3bc482d80d220b28dfc1fd037a46fc0b2533780c600ea99ac42b08523fe23eec30b06721f748d753338616093c17282cca66308440948180a65f14b424753178a4e4c5a8a3c1f7228e05a2996c36b26570fa41c4532984260ca420150c7a18e205a993c629016607c2992c5570b8e15fa991c34b08494c860a48388a63f187c3a7531d8c3e162a98dc56b0c1d4c5e21d909e88df02cc183446588ca0094237530d820602d2980c05d09ee10d423351f58c3215942c650e98aae215c2be4e7d8aca16422e2c1750e7e171273dc5630b1d39be30f8a658ac61632530c3e10e9d294e40390c7232d2926120841e9477186c263860c946322143344a1f8e7e05d42df4a058c4e162a4f8d301110d26068748872923b2084425480990120dea467c14f0b21202638487448bff17742bf857d026a111c0f88507043a14cc33744ed901229242ff864709da28c2423c34323e913b62768873115e299439887428bff211c37685ff14c1211e276887710161d7c1f6930c8bff1b5452944ed811a024427685550bfe17f451d45ff901229242ff84ed0e3a1d6437686f30dea1d744c088cf0112023404585710ad615cc2488a31108e1844267854b0cfa083497a80e51cfa39ec12285a502f639ba423c71d0eb21d7410985fb8dea1bcc07293110aa219f2276c91d143e202452485ff1302233c0448091011617ec51d860f262e14cc2a485510a9627c4502844d09da211c42c90b114621cec3ae875904264c6637a80e4a62f202452489810bfe19da48ec809149217fc4c0891d0ced4c5639887452627468c205491d901229242ff891d0eb21bcc37a875d1302233c044855101ca084c30785fb14754c4611f823301c924764048a4913021ca42ff85fb1476183c48e8a05261f152c33b491d8e7a1c6c36b86df14c2247437691d30d9a428410982d3080535060a5858c8bff0234048862b0c82191c51d8a310ab617fa2fdc80914922604046809125f617ec2fe8a1f0c5615542ad8a310e7616ec33b89b1a0fe162a4c0c08d0122185c30f898090132024529498194764bec50f480990121b6c3148a04901326c44c0808d0122022c0478a530db61b5436e8a0514c2247437683eb01661d643ad874f1a8218ac1f684c707ba28ec40488750bf54c36046808f07ba26c2985c35f07bd4c2612d82daa60f0d2c20e53058c3a1d3a4c0c73b146229942e8873d0e5a2602981c5f9260221ca4c0c98113620234047836507be201c980c8af0e894bfe291855101c94bf60a8858ca5f715642fe52f980d620c48ad911522be004414952f78122145c44552f5812603fc07251438c52430c1f29142a5e7186c30952f189a2135421a9086a5df45a441552ed890243ec03f52eb8a5a08242d78607047e197284cc20f021a4832454c0690b4a22a484c816aa5d3188c0f852e7a1f601f2740cdf71ffa128c7fa4df7892e12747fb4dc19b8237dc0748e809b8303c40758dc083d304a40f4464f8c9e15ac306527f813a49fc11452e5879a0602971c203072e058a8f2c0f30626094c8f252e188da18642c652df8ad6185c31f860ca5bb06d40bc52db886616d493c52d981de012c27380a0a5af1ddc03f5117811a01ac18c81ff222d4b5610584170491422e349908aa5a71a5439352d18e7a1d6221fc6470ced10f621f843d0e4d4b3e419847ea25b023c18a912c870f0fa41c35183811e0c541eb9182a59b188427f52cba2b20a4a964c1e1258f077c3a752c58a42427a961c1550c4e07b2960c5630b154afe2cd8164a57b224c43985f6a577192c95cc6f30eb14ade2ac85f6a56b09348e4911f05214ace1b58386a563143c44552af80e2085c07252ad8ce60922955c73b0c8e1d72954c03f0942139c953c07d254b46c404f52a3843205e2950c6f70eb14a7e2098402a53b1bb4367521d80e2487294dc0e9007e01ea94cc31722bd4a5e0718552a52b086c20152938c4a1d3a948c3d703fe06f2947c3eb06094a36191821b241d4a2e10d908ea3d7093c16691eb04f54a26333853aa50f) (q (ReplayFast.packedGroup 6 0x110e22187268337066c0bd4fe18c12170a7d8c313052d3e96101816a8c9f186c25f864e9f3f07f408d818524b53e6e1118f91a6261d1a7b2cf2b0e4d3d5e1f581ed25d23d5609188009e5714ac3628443099d26c632386770ac626c42dd4f1f836e0f6a758c02d003a1a042a584689d3701c4037824703593a56038817b005e0392748c5631d1f1cfc3934e898ace11a273cc73f0b7d274e383870913a539c6311867c878f0f1c9964a698e7a0fe43ae4a4f839247d2522c20d268928fe263850494371cfc2dd4a038076416c0a2858c93970fac0598302926b405c7138497203d24167d98fc10d823f22013c027126a2412495d0cb0b51009e013892b0dba297a4d6c2f11d1d244604c80950c3a184246ac621149d009e46a80271221265604c80930066007c53449638e2221742be49119336243636e8a44804f235401387ff8c4e39e2013c027121a17743ff490d8dba286a3ffc21d0132024c3ff88890cde14cc36f8a03120318a4281402781ae03540698027012a450c47fc6df14051ffe45a905d0ffd235646f890111aa23fc486490b8c2e28fa47fc73307ca266c48b88ff0ab239c430e891291ff177404c8093012a1d1445688b510ae22244e5857f0afa087409a866f03de18a448584e709b23a7a46ac9011222258c46a8093012a0f944cd81ef122e04d40a8907311fe262645687f3232d258e4888093012a0f940a581ee9223189447dc9ad1215237e17788fb11be258c4bc890107a60f3c744862711fe23541b2802f003e025c04a890d02aa179409d837b0fe21fdc3fc87fb10ba22dc4c4857f20e624442ac89949d130f3c47f83d311aa0d943998e79121a3a162f2813b144d39e639490bc9ce3026404a85550ab2184c4894a6988d61412513c37b141f1fe445b87449397024c04a81ed03ce187409a89bf122526b636d891a92c7237c4bc890491bf23ec4e588df12c5266e1f28093012a289a49ac6dd1359237e1e983cf126a0d7446f8093012a0f944e78241135241cc45687f306f604d409d81ef0c4e266a4e5c2ef0ffe0f4c1e783e5139e106c20a89cb0126025c5078a69054e39e41788e71072e3a2273ccf2b072e3ec2534c093012e3f841788e9094c3145c3cb4a0f87a60f3c1f289cf083610544e5809714c20a9c5074a6185c6007c018828693970b8c049801f0062272c1eb8e79050e29824e5c2e3003e00c45348287139539e617582e51d2939de45687f30f9d29a6049809505d60b9473c4a619d0a0b9c7cf4a4f8132024c2a58502947f026404a86410c21289e311824103d9280e36e8a02941f3e6c78f83971f2126fe2ac857e93130d944c449b98132025430c89be93131ce40ae839d1d660f5c758495f8e72435247dc9b913120d941f28093005e007c04a83d3079e23ec4af89cf0482293c50781ef02aa1ca43a74a0f8c4e18745138a3f13b315642ef813b13a715fc1bd87f910bd273e049802f003e025496181e69397024c04b80951cee3d541738f569383024c04b8302937f1594309497587ce25d24bcc3e312f11dce1ce87730e8526963a689798126025c4bc49958132244c96f891692fb026404b929c92f30d2c181497585020c124b5c733073a1d143b9c773116d252e3958a609287191c33d47ff8dba25f22c1c03f00fa46c444c42ef85de00bc06981790302055c4d285830ffe160c01780d302f2060487082ef02ae035c06a8027012602541f6840307ca08e48a1896903ce07b409a81490c3a250c4b586db12f9250e04c809706ca1ccc4ba8943127e253c4a585590bba15fc42a876b0dae1a0c368895892eb1ccc1b2837b23e20e723ffc7ff12df0f9411c841e8fff02648708093012e02543ff872b07d205241c4874f12d2079c39186290c3a0874368896f132a26fc4e089cb139e274a4b7c099012e02544b7897912d625d44c285dd139f12cc7f5903307ae3d923ffc09921c2024c04b89d90ffe0fac181830512d20ccc1368a0f137e3a6c8048d8f0e9e102431488150fe6138c3e7893e937f27142ee89ce92d3024c04a8623047607b23ffc9d921c225a43ff89c50bc226fa3ffc73306ca024c04b809507de26547f18e9b073a08743fe87ff03ce1fcc40b813508120dec17388fe92d343844b785e112d1283e50785dd138a0fbc4b74a0f939e0fbc4bc49d9812e02547ae8fe707ae402a4cac73306ca0fbc8724583805e034c0bc89a505de03542c183eb07ca0fa42018994934b024c04a81a3033e079a4cac0990126007c04b898913b224ac1f78fe31d360b1c1758a6924ae3e922c1c02f01a605e417780d50132024c04a858304724494914840303de18a4507898913b20fbc74d84e32011160e01780d302f206048708093012a079c0f68135029218a430e8a0f147e289c4af8559232e1fdc42e858308aa297a177c9b9005e034c0bc82ef224a04d40c090e11336258c04980950e6626540f6861d0c4626944d485590bba44324cac02f01a605e41778149126a258c1ae8135030243844cd80d507ca0dec20187f9116e41742ee939e85df00bc0698179030243844cd8093012e02540f39229047626a44ca83eb120a26e42ee8ea305de3f9a4cac093012a07bc31489951372026404985dd1d46138c811532387c64c8a9d0c6ed0e054e7e95589a8a73b44840b1539b80ba02d29ccc7050e16169a9cbc26704d2) (ReplayFast.packedGroup 6 0x5044353d03f0df6410a350c51b0dc2234424e849701ba032c039847b0d521a843538d811fb23f342a9870109f213bc3a78fb91fae0e0c188895b1d9e23e49e693dc9d9f01cc7dc80f300e23ca4032818303523dbc0fb9147268e0d7408f924906f53b267648ecb8bce176c2e78a2327b228ca764ca61106e239c03a90451b561bec380904b1ffa42d47648f8b03524f340ee874e9d9301d40398fd301e60c6c0388f4901b603640c581f7113a23e48f6839107a6100c8184ec5a79a13e43a74ebf8bce176c2f48a23029623e275cd0b514c520de53088e701ba032c03a8eb91e0a154c41b85e70bb6173c5118a331d7b189453248379d7a42d452d8669110e20dc34e84a69d7b01d47654eb991ce125c24e8dc112423c3a6e0c02d003a1ca42358d469243037406585530df624840398ed51e061aa418d851b09ae036c0158dc11dfe10bc42186b50d820b847714dc180e63b543808ee701e63c0c18d84d701b600ac27884f30e9e39841f582d91dc60b9c8b191a51131248626b870109de13ec27c874f12423c2c06d802b07d60b646e093cd03063bb47348f1323ca3b92759ce5303ee393a490c0731da2395c1f580731dba3b6406d802b05b21b3c76782e70d8224826e0c07100ca370475e8eef1d923c3473680f3061a062c0fb80910a2600fc89c4dc180e201bc032851b1d6637047628eb91dd639940c581f7011600fc7704eb38d520c6c28d80db00e201940158091085e210c35a86c105b63acc72c8edf1d7e00fc074818b03ee3b8603d917b2065298647380dd01b6032c03a80730056298477b8ef31da6154c24b84d71de213bc37d8ef51df6144c217831b0d52210c35a86c105c23b82530ca6111ce037406580752826366480d9025092e154c80a84f92837076c3a75413a846504c2f385db2835504e47388f90bce504aa11c8e7030617a4a09cd9927924092530c07114c217a49fecf3903163df2530c8e701ba032c03a807300e201bc03281b311f223042f3901b1e723f148128f7d092e07dc2a980f1202a1bec277902920460c6c3548a60a16b42d43a353e9892e404a473c07500de4ff44738e1d094a406a765c2b31d95239e505941327fa239c25084a501ba036403a802d003a4fa481c94218cba47d423554178e9e077ca0b541f8e8e1dc485848e7941612949fe807511ce06a49e681dd1b561d3a473ca0b094212949fe8075005a00744739039029611aaa0ec02d003a11a2a0dc14b1445239e09a9413141612949fe853701ba036403a8dab27d24f9c32e88f911ce23b430d87310e8e1d3c45688ab07061fcc86588d706f61c3c2d34ec380ea01c478d81871d85506630d9402a82f027c7565415898e1b2aa09ca0b094212949fe8075005a007481c9411a7b211aa505d3fd0a6e01d403794110bce176c2f486670b9e282c5198a2311f237d431281a914c950469fe806f00ea38f2a07c07300ea01bc704831b063239043ab8e28a81b02cc283540b8aca1972a04c4150491501e12693aea7fb124c24d849900de4ff47195405885e12d29c6c1fd2719500e06c8029100150061f883d8a7ff00b400e846aa7fb00b400e846b0936126429a853901ba036c06c807300e201bc015872927d2379c70593d90cba47d430c874f03a637bc04681fd0f2e1bb43ab82e11c5a384445883d708f626ba3cbc07300de382c0328e4b27be0c6c3cb53fb85721c0a9ecc73b27b14fe6493895b04ea296a4c4c9890e8d4fde06c80cb03060924760527b813e49ec0a053f5a7de3872976c019000e4bb29f9c55721ed3b06038806f1d814fc61f290dc82b3056c0ac912aa7df126c250900ea7db1ddc414847ea5df4bbc04f53eb827616129f4c07500de392424d9048a7cf01d4038849b1e92062c7c553e5a3921ddc147888aa7c701d4039806f0932129470453e1a7c2171c2ed89e0a7c3279c2e48a2aa7bf01d40378e4b0d5238f2828c07500e23d3c82283970d5240d43ab9050a7bb01cc038806f1c163ca40c58f6ea7b74f6c9ee8a2b0bd227829eec5d30bae279a9edc8f311ca173c47653d980ea01c49ebc5630b814f5603a807100de39246f4859d1c7d4f4e711818d1bbd3b0676093d31b9601c403781851bbd4f4e0388ec100de37c2760cec10316064475a4ec19d82061c78c53d1852e1eac0b553cf81ba032c86c8552a79b036406593cb87ca09229e4c0d9019609241f280dd278f419c2a9532787d64c9a9e2c7f306f54f0e4f388e5044626f29e0c74f0c4e4efe3148466a77b0fa483353bb80ea01c40378f351c3a062c7bc53b991ee239423d88eca76f01cc038836b0779219639a886521ed4ed6039807107f20ee29d9c13b26494ec63be882f093611fc004807ca75f0c3445e476d8eda0a4a872c1fd03fe43929d6c7210e4a09aa9d5c61d03e14ea6214849508fd4e9e12693a586360a4a9d1ca0502a94e7e29d924da49a213296fc05101fa021a961c025005a00cc01c905b0b1d495e28584d9096a11644118840a12b425484f51f18a5e427a8d3c4f7228710d4266510d819a19440c050d5822e06fa839c73d0eb540ce18880ed22bd405e3038800908712dc372887f10851eee1eb82e70f7606f40028015202d1eee3dd87b90fc61e2416580070139407e2fa81c087ef081c18e83f6a02f0c2c8d3500983fa046c0b54feb80d208148cd4fe38ada)))) (q (q (ReplayFast.packedGroup 6 0x37dc078818b03ee227418691ed072240b4772c40f08053ac612988bc8f7701c40f18e7500e63ca418680db01b2019401581d305b23c5c79681f5221e1eec1c88f4107ca100a71bcee5283936b600e802b070a0a1a41ac497093a1d3c3e5ce471b49056612b87091b7201d40ac87cb0946129481b8da91c6d1f2e03a90451b56128471b903884f30c4c8b141599b7201c403a8eb11e921c2412b8dad0ce63e2c0c580f102b209e481c804500f601c403a8f490ce63e2c0fb818b01e2499a13cc07100ea3ac47a4870904ae36e46d686731f16062c07880731fa6406c29984470566129c7d58835008609348e487f30ef21f2c15c8ffd113a436c17982789d631c246dc807509463ac48078ee18a965072758cdb909461c2412b8dad0ce619c47708ee71d6219cc06d80d900ea01cc0388f811e863f2c44e83970722100c8154ee780ea01cc0388eb11f023d0c7e58d9f113a0e5c3a7840f20553b8638080751d623a02746c0f300ea01cc7ca8e8d00860bc49a588989c6b0b0482c4dad80ea41246d684a3094a40ec8238ee11b8d385681382b9200536e6384825700ea01bc6dc8e351c7a38ec24f8e2f00de01d47038d311c2938d60378e351a6e39142498e331c6f381c70a4e3580de126424a8e311c0e01bc69a8e15a8361a02703c02d003a16246e4c62108cd36f603a806f1c3a388c24c8e209b73095c3848e3500ea01c403786731b7238746ef8e231be206cc3238ece9b731c2412b8e3502b23b94777867100ea01bc6dc941d1dce37246df84951b7936e6777807500e601bc016801d1b72382424a84691c0d36e6777802d003a11a46dc4df385e2454a6dcc67300ea01bc38086fb1b7237cc71786a91c6d37ce03a806f092a3bc470b4db98ce601d403787010df636e470a84951c2d36e604d808b00ea01c40378065061a36e47788e2f1bc237cc71b859d031a07dc28d882d14c6005c2434ef180de026c6dc807500e212540258de31bea06340fb927f05e20acc6ff4eef8ce619c403a807100de38f469b8de71bf607dc6e48dc3011603ac37d8e4b0a361e5a6e4c01d1b913bae186824d05e2458405084790f0e1f4c1494ee780ea01bc69b8d31092a34ba772c54b0e113b8e3998ed9a2da436a723c02d003a1ca42354e3580ea01bc7248e3f093212547238e351db23b86016801d09f216242334ed980de34e46e3d41b0cf5285e014801d0e561ca40aa49f993fe27e42278a16941f283c8cb4a479f02126c7c147099b8e1c240ac8a4708f63b626e3c159149a01bc50985e11b8e4ffc7718e329b8f05645268a130bc21c2424b8a131b8e1d1a75fc497093601cc7e68ebf0d4d1c260ac8a4d00ea1c247708a130bc240e4771c45114853b8603a806f1dc63b8471e4ee38e12037406c80cb00ea3b848249039094241142a986250b16158ca05470982b2233412b807500e201bc384853327fe3b547708e3d203641247a482b301ea370415c8ffd061a3b747c593e703ee44ec8f6851120621d5c8254edd81b2032c03a81a90492076420291e31d591c26016801d08d6056412b8a4d283a3b7427c844700ea1ca4770901b094e20d441c874f0fe622cc1c18741129a1c241bd4ee182b229342ea8ed89dbf22b43f990da9dbb293403a90450bc217545098ed9a7b228aa76ac07500e63f4c9f18fd09b833eac2528fa884af095c03a806f1b9e3704765cf05094a3c1a6e3c8ad10ae16126e0c06f00ea095c6e78d491e1201c475b801d1b8219c43398f07035a063c2518efd1b8e23b42e488e923ea500c0f38dd789f637269c9874e9b8f19cc016801d1cde18fc6e34dc182b2095c299806f00ea373c06e80cb149a154c5218a471b82128c2f085d51dfa284c51584f914c93706526872f0e8222cc45588392196129c2238451142618942c885550ac643dc515425784ae127424b8dc91baa37044904dd5893a126c7874dc984ae125c24e849b1b923c44787807100de19cc75d8ec7035a062c9dc4dc99e2239bc31f8f0f005a00743398f011b8f119c27d940303cd095e0ac806f1baa095c6e38dd71b9237426ebc07100de3b2c0d64dc980de01cc6e486fb1bae3afe3548a469b8f01bc6e384951b9a3afc47985ed14993afe73793fe9b8f01bc6e9425780de375475f825727b6374a12bc06f00e237147658dc71d9e374a12ac25704aa1daa768c76b11553b3e0c6859d11d93b2e3398dd19ba612646e84ebf80de37540388dc502b23ae46e38dd3093216746e8867314553ae603780710d4308740d6415980de197c3508ecb02b2374a531c82f22b6425c8af800f02c90566765865f0d4201d40378e3d1d7e298c0ac86a100de0acc7014a6380de1a8471146ab8e421c6c2e0415981ba032c35081590aa6239c75c8ecf0e5218943a786ab088e05441f58a6327f13b3e014801d02aa3b2639593bc9d731a840ac86fb11ce052c75c85e70bb6288a75cc07300de392c70586a91d71298e2f38747095a20ee41d88b48d57037406c806f0b16158c2b2865d1c92125471a415991ce01bc75f8e44823b0c3403291b923364ebc3b291150d561a9408e811f05221dac0ac88ab0e8223e2350c8e71d92127485a86a094c301cc0388fb91fee40147988fa309de146c18d8fff012244ea468c31923d920de15c90008d433b2424e8497106e2984473802d003a298c23d86a11466) (ReplayFast.packedGroup 6 0x119c039807500de38240388de3260213ec71c8e3b0122142c15c8e17061a03ec41681f703fa37d40e58dec9b8304d46e0806f00ea01c46f181891b9236fc09a8dd1035a23a44768df98c4e29926e8c06f00ea34c49644dc980de01d40388de3022a500c6f681fd24c637e26e0c07500e247d450885bd0c7e35fe50985e71445298608e806f00ea01c46f1811500e6382470e8a611afe38ec71e81890b36172424f8e3f1c5e371c3408dc11b9238a497187a7223637426fcc04702813746037807500e2378c08a81df0282011c6df4dc99b921064037807500e2378c08a80db01b201940e68ded011a100c1c8940f0eae390428881df227e03bc6df4dcd8f3e1eda6e4c06f00ea01c46f181fd039a37b26e0cdc700ea01bc6e04dc7805a007430f8dc89b8334c43a74dad80de01d40388de303ee04540398e0901b6036403282290f86451445292e307223b947144d89808e03ac93d4d7f823a01bc03a80711bc629846bf8df5030a04d46bf806f00ea01c471e81ad0baa23e26bfc06f00ea01c46f186731c7e166c71e4a6180de01d46e28e3c90771d0441d84a8942f0bac70b82ab1bfd24861cb889c921f062c466d26700f520de17880a08f770e448a04771849a0a42384c2c720b119e63b88746873318442fa8a2882b3127424a8e1a823b0474311815884af1cc43a2415982b2047406e80cb035318a42a94159823a0564315935f00ea00b400e8dbd1ba2188c0ee81a904ae0e6482284a1207216249df439980ea01c49f084a3094a40dc7a385890b3628420d4c62b0c4607749af806f03524f8424e84990b32125450885891c6106a6315935f00e601c4384849b1fb23d3c7c6818b1d9620da08ec1590c564d7c039807100de3bcc1cc8dbd1ba204743dd85190cf238647228de71c1603ec18685a511960acc7f58e03222a093414883971c5a19dc06c80cb0e1206a4a0446798f7618ac9af806f0932166433c93db145606a46fc4679a6be19e23ddc07500de18ac9af80711c7638f46f186610b3628ac33cc679035228cc2f688ec823b36f4315935f00ea01c408e87bb094a3d1c0c7859b11da06a4519867f0bce28aa3ddc0751daa18ac03890451ffa3d2407a850f061a08141598dc100861eec76e8f8b0cca233489d47bb80ea019433c81d91d5a022c17891de823b36f4315935f00e601c428c849d09363f647a79001056608142d280f31d963eb4465818300f209349d7847502390e6677981590c5601c450b8dad0f760e6424b849d0f96243c6e38eba921f05641cc85a51de6285c6d687bb092e127449087cb0c564d7c5308eed1d96062c1598ec71d9a420c1f581df121e0bc47344a61893a125c3e5862b1b8d24863e5862b00e6371c76d439982b23bcc50b8dad0f7618ac03a807307323b5c6bf8dc6873305647798a171b5a1eec315807500e20e646a98dc71d6d0e660ac8ef3142e36b43dd862b00ea0e647748d891b8d0e660ac8ef3142e36b43dd862b00ea0e640c7818b1e0e36ac7c58dcd21050e661868a1701e605641028ef31b5a1eec315935f22460e641ca89210b3623b41e88a3322062512490c0751e0e36ac6e347bb8c564d7c06d80d900ea01cc0388dcf0f763c1c7fe8dab1e923f4c079830d0e9e08140ed8f8b031622748f683911dca40c23ddc6fb0c564d7c6e780dd0196154c06d80710056125c3e5874f1242076c53080f31dd63b8403c83eb03c60b6477787bb1e393bbe315935f0b4a062c4878e8305ce3dc2775c5190c564d7c03980711e523f747b785a505660c44465913b1f2d3b86079849709ae18ac9af807100ca3b2c78e8f4503f60acc27d8f231cea010c7754ecb8a32019410285a51196374a530c4971eee0acc5304dd381e60c34445882d0eee001403d4dcf9baa37162e785d5149936b650b81590c564d7c03a80711b5a1bec6e2849d1e6a166c6ea4dc58c564d7c03a807300e2406c79c8fc5205216943548a2e9b5b285c03a8ef302b218ac9af807300e201bc032802d003a371477c901b1e723f147f98519092e3bbc10285a5061a03cc80a88cb0cf6222c15f878303be36b42348ea305c6135c44c4dc580ea0564315935f01b60364039807100de12747f78f351f7e03cc102818f0b360c3489191ed11da0e4480381b3048e100a50bc1590c564d7c03a806f142e38747118599092a3b2c70d4a179b8a0564315935f142e373c9ed81a91ba616646ea4dd380ea01c40378ef49b9f18ac9af807500e201bc71e8de70b4a01bc0398e0b0df64f7c5174a1782b237143158dcd0cf606a450b874e9b9b076c33d4dc582b218ac9af807500e201bc6e78dc51ba6169424a8dcd1d973b846eaca2b0bce28ca6e8c0751ba237547654dd180ea01bc6e88dce9bf3198c6fc4ef59bc637d42cd866314553bce15c8ef18e0236f2777cdbd0c564d7c038806f092e12743e58f390b4a420c0d993fd11d936f603a8dbd1c0f381c24e8ee789364092703d01b1b73129480c48359b56128c6cf47098c564d7c038806f1bf639146f386650b4a28aa12bc62b26be01d4038806f1bea38f49c38de30b3628aa0acc2570e1236e40ac849b092e127470388350e020ae48124e3785724052703ce07208219c481f48359b72056412b8709106a38dc0ed86809c6f095c6dc8159106a127424b80db01b201cc03881db1c6e3e1480a8f451f9a)) (q (ReplayFast.packedGroup 6 0x1d3a1ccc50d00e601bc705811501b60364032802b03be07341f58dc31bde0b64045804701de07f4708831304a644b423e92531c590bd60378d371b8a390c17a8dc70ce6420c9af8e490b4a07341cc8dee85eb037406582f482b3047403781590892061c0c48e2288930754038806f1bbe127479c42f59d8a154a0accdbd00de11240ea82f502b2388a17ac11d00de01c42248ddf022a01cc7028d2d03aa019441a8dbb008e229426b84ef09f2387c289842f051637c417a87a7119207f46e88dea85eb022c039806f1c0a036c032802b107e45a43b28dc1096e093470686b51bfa0b6c17182f5014203b470948c9889201bc08e80711bbe075408a81650b3a388a145c047011604540fb8dbf01d61e1c3c191450ece222c1458162914b11240ea811d026a0374065807100de00b400e855308ce39bc45286731c4606c4712859911d9229603780710892377c0ea811d026a06ac6f88ecf1c4520d606e80cb003a13ec2a993931b8e1d3a224c44901e203cc07481d50936125c7788ff11fda3a4c41a8f7288930474020807b1b7a112445281d5093a01c479c8e4703aa12744644a17850e0afa464c06f03aa047409a807103624f24339935f204e169447648a58eee1e943bc811d0082075424e813500e601c403780650356230450b8f7d1e723f146e288a503ee04548118513085e232250bc06f023a04d403881ab11821ddc3d2877903aa126c020807300ca3dec79b8fc3114a07dc08a816508e611dc464c8c90ec924d610288cd8b4a0592464c28b111511260ea849700e63ef424d90130efe1fbc3bb883d2266036c03a806f00561bec38089351fda146c35483110676458c37282e326fe3f920eaca17023a01c403a84491e6a061c6c981d500de04d4703901b03624f24339935f14c24072224c1d5142e047403a8071005a007415c844911924d847fe84a51ff611a403a88351d3203a402084d7119a1de403d48cd81d201049a448c98892075408e8a17008200b400e88c9030e045446688351daa1fa43bc911b1b9211aa6e2c02d003a291e2779077121f47d423348cd919200b400e846909ae04540c380f3008201d406d80d900f61ddc3bc87a522d20acc746830d25c6027c7528e87082a494c95a48c981e6010403a80711e9212940ca8f4700f61de48b488351ce6507426b80a105e20acc79048359c8e00740f08dd68f9b0bc4126830d23b220d420287870f9a1f4c9c2829106ea0e441ea483585e202723bac20502c511260ea8a17023a01d42248075106a1dd40d4c41901ba032c3a7908303511dd615c804100ea036c06c807300e23a0407988350eea3d247e98187022a1fa43bb87790f4a45a497190311192420c0e68f6324a644d2464c07501ba032c2a984d70c52505a3bac0f3008201d406e80cb00e601c40ca84a31e863f2c08a87e90eee1de43d291690eea154c26b86290e9e027c0ef8ea68eeb01d40388f43210619cc0e6903b1ebe080495f4449889212942519036889340e4250904483ab01d40ea8f7908920ae47ba4449823a01d40ea8f79142e01d40388f1b022a04d476180731ed61fa43bb8779223645a40798041028215dc3ba8f89119a3e042268449013e39fc1598f672722024446484f31f0d233603a802d003a119c26b84fb013e39fa3bac075005a007429984a108d6291a0eaca1700ea01c40ea8775119a07dc7a384a51e91233650b811d032203c4020807500e601c44668fd11e8e3fec08a87e90eee243c3d2865f113e371482248cd942e04740c880f10082239c4664dc98aee05023baca1701e20474020807500e2372447382b90eea3cd2473c65f11cd37b60fb92269b93075403a82b92031354e3f4830d21bd1dd60fb890e85fb1cc43ba85a685d307dc078890e83ab285c08e80dd019601d4039807105d207dc0fa81fb1e4e3c547a58d53280619040ea855309ae0bf26a9c2e903ee01c403a81fb1e9607d478a8d53210201c403a8d5301ba032c2a994190e9d0ba650b811d01ba032c6e4855305d237b483381350e9207c26f6c0dd0196154c03a84fb09fa20d43a74de389fa1d3a174c0dd019637242a984d7142e04740c8807500e60ba438082fd1f7e3edc1598e8c85fb1c040c880f10082036c06c807500e2019403d87770ef21dfc3d291690fde36fc7398e99114a444c186833f072248ec75242e981ba032c6e48553142e04740c880f10082007401584fb09e601ec3bb877d0efe1f143f7822705d20bf41f4828685d31c043d980f1008201d403980650df6378c1748fcf1faa0c4497b42e981e2036c015830d06760b8c0ea82d905d1378e03a8ff90122378a174c405032203c403a8071080e0c3419d8ded1eb23c847ce82e926a537b618680db01b201d417292b524a63fa2174c2c705d1378e03a807300e23edc7978ff51f42045499a93909b93285c08e819101e201046e492390f85372632f8a17023a0644078822894c3166c4764a1780ea01bc08e8e1d14c2285c71e48e78cca239a6e0c08f04a61d926dfc0eb013d36b69af8a32942f37042bb802d003a01d4037857b1c5e119c26b85db00e2378c0c48115026a036c01586291b9236fc0238dad1c1237b40f781fd07d6059416c87a71c1e45a404f80a501da285a6d6c06f00ea36fc09a8df503e203ac6d64e0980de01d46988dd1839a1d3a6e4c02d003a) (q (ReplayFast.packedGroup 6 0x1aa41598f23106e46949d341a980e201cc0b081d5023a056423c849d1e5201bc24d8f4f092e3d1415c8f31052a39d40748041026a06a47a88673035a0acc3e68f22835311e424e807109363d3c24b8f4500e63ca415c8f31052a39d4074804105663c8c3e6807100e611e424e8f29092e3d141598f23049a18ac9af849b1e9e0ae4798830d052a39d407481351b8a3d3421785130122010403281830fd21ddc44581a9040247d4a018f1688f301c403781351bce126424a8de51bc20a5415c8db71bba11e4353935f1bd21664519807100de379c2f6847c8d4f01c40378de71a4a04d43399081035a376415981931bb60bc41f588d288f311e46e7428b8c5207c20d4c06522660a4c23d828b11961d841e88139035111ce3128590889315642be44198ede1d1a1ccc2290f8e214429f42f583ee03dc41642e987224ca214ace4710690a2e508847b143906a64a2847b12a9058608e811502b2075403981a9093a126c0c381611fb20ae480080f30fd20c343bb87a522660acc7d692b5049a0a4c49a9051209d0586145811d0352061c0ea8115026a01c40378399035a106417a81610c8e23b20b0c11d0352061c0ea806f026a01c41cc81ad1182125c24e807300ca11dc0b08fcd1c6e3e146fb80f103ee354a0b0c1d508ee11ec145811d0352061c037813500e20e640d688c1093a125c3e5815900e6019441a82e91d063dbc07482b91eee1fa418687772266222c0b0829485d3197c02082e885eb075424e84970f96047409a90411b8a20d417a44198c5616949af88ec87330e64145867326be04740d4818703aa125c24e80731f9a410471b8ecb1bed0e6608e8135051619cc32f81d50352127424b87cb030e04546e2883505ea081428c85a5126a1ebc408863a85eb075408e8041093a05640398fdb1d5e413470a808b085e1fa43bb939105663eba145c1d505160bd431585a51b590bd60ea828b149a06a424e811d030e126c08a8159026a01cc038806f11f206b410e866d111a206c17a83991fb20f4c4ea82b920021fa43bb87a525c6102a1ccc49d092e1f2c22442f5843a10644ea840b136a0fbc1e68986851707540d4849d092e1f2c06e80cb0732154c1458ebf09f21d3c9de83eb0e8e253448a89a7115a0d7c3f9837904ea290a145c399023a06a40c381d50936125c24e80730e020a2c6fb8fcd0d4e1fa4186851b0d521ddc41e86e8851707540d4849d0e8e22d444480dd01960e642a984d7092e1f2c08e8187093604d406c807300ca20d427c93ff23ea299432e82f508e6169423b8fdb1d5e0a2c33643998352075424d8497093a40fc1cc93d927fd0e660ea81a90936127424b903f023a04d406e80d9005a007417a85a52842413a17ac11d0352061c0ea849b093a04d4038806f145623b43a381ad116a0874444866e8353075408e813500de06a424c84950b3a0bd471883991baa11e6016801d08f24f642334399835204740c4879700de04d4038839911f11e5e0ea81a900de04740c4859d026a01c42f087971cde0e644744797826a01c4037847d91da0e6611d81ac85eb04740d4818903aa167409a82f5043a0e6423e86750ce63a6c9af89c714661784508858d0e3a1e5c20588a587da1d723cbc817115e1d0c3978a2e88fb037406585531baa11e675e8d7f0bb61784526439980ea01c447685bd0ce611e217ac1890b3a04d403a807100de06b447685bd08f218fc17a8e47106a500c1cc447991e6179c47c4399826a079a17ac8ed026a39ec47485e111f106a608e81d5026a01c403781a905ea06b41cc847911ed0e660d4806f023a04d403882f5035a23046fd8159073201bc08e813500e206b46fd81d51c8a124c4738e3311e6371c340439983ee01bc15c8e1901ee1bec3cb42f582b2047408a81a900de0bd472281d50a1a11f445284931c66371c1cc48a582b2075417a811d022a06a40378e450a1a11f406d80d913f638b492988a4839f073c3a748a582b2075417a806f1c8a047408a81a90a1a11f446480d90196229412488c300ca44fc1028a0b079a25da461c07300de382c18688c2919301bc46449fb80de22940398e0b00ca0c641cb8203227e232607d88c385723862452c08b011a370c0e58dee88fb01cc0378e0b00ca106c20a8e191c5a0c3407d8397040644fc46083cb11850bd60d4806f1a6e05640ea82f508fa1064224447d81ba032c08e81d503520bd42a984d700e601bc705811502b218a423e8dc3008e22942ca88c90f4e1eb48b49115013e03b470c86ff1c964f7c15593a71c0523260378d3702ca07f46e88dee914b01bc0ea80cb023a06a417a80dd0aa618a423e8dc30116011c26b8533043a34dc0398e0b022a036c032802b114a39243d485f30e9e07341f58def05b207f486a8e110f6e1ee412991450ed211cc0b248a5823a011c08a81d50b4a24d451589c70f4e45a404f80ed081a19bc40cc889103111f60378d37258d0bd6037867326be39242d2823b11d906a60378d3702b2075408e813501b2032c0c181851bf60bd471984931c8a06a412486750ce6164c9af8e490b4a2844226813b13f64ef44a2444981ba032c9e342f580de04740c28dfb030634dc016801d05ea4f349e042f5823a056403781851bf634dc6e382f508321d3a17acdc703aa01bc08e8135030606146fd82f51c8a0e661cc806f1a6e) (ReplayFast.packedGroup 6 0x2f5a828c35d0e660e6a70ad05118ad2e665cc8b8b1766176c5cf4b99973238542f38b8097332e142f08b98a0a3179c6214be397c617845e8504d95aa411e55a85db15913ab608e88e49c73413471c8ead208d413683190512099418e66e8ceb0baa3232828c5cb0bc23252827c54f0a05413665385c919fd411e67185cf1925410e2f38a7ca08317445c1503b8bd617442f38aaa939f03240698249139d40ce81985d90bda3252819caad0baa2b2a816c0d10cb940ae04a809303dd407e3a28bc58e661cc45e24efb9df6141280bc31f05b5403e071865ca00b050488e8228a00710d42674fff8a6e179c3344fe38c4e3f8a7fdc23d08413fc62aa870f1fe13fe629784909feb04d45134ff1a1e616427f7c1b70bf9218e2d3886310e53c0e781837e9fdb2ffc7f4c6db17bd3f9668186dd16853f8e0a585929fbb1b6c68b4fd98ba2179c64c4fd78dba2c4a7eac347057d02c631280b108c6141a7e8c35d144d3f3e2ea8cfa9f7310d47dbc06108d13ec62b286190b153ebe36b8bdc9f4732dc36d8cec8edf1dbc3a14f5986663d627d0c55719f13e763149106998f331c6884f9b8c4619da663c6db198d3e5e2ed84510af93e56031846a9f1b0d7445190f49f1304ec4e94f878db62eda7c1c5dd17f13e0623d85d51f021d12440c88111553e06459888f0d593dc636a8f709ef70d7439b876a95db1b745764f7987da43f27bbcc590dba2c2a7bacf751eee1b746764f778db23dd659c86d516753dce13a8f099e1241727b8c6d916213dbe1ab87029ed7152c33e4f678db22d727b1cf531ebf2bb436e8bb69eb308742064f5786b248127a9c6d50db22baa7a6cf4716793d2e39787429e8f09d4599c35d06f1110e2208442965f2cbc7a386dd0db62cca7a3cb5b0dbe334a7a2c13513a53d0e38e860e965f1b5c36a86d9165d3d0636b86d51969385e19982fe93a7274c70b4f379e62345c36d8ccc9e631b5c36a8cca9e5f1b5c36a8cd49e5b1b545b24f278dae3c8e36a8c509e43147c29587029e372e4436b8bb69e2f1b6c65b4f158db6314a66dc6db19b53c4e36b8c509e2311548574f0f8db62e4a786c43b0a4e133a785c5590aae33da784c35d23293c1e39d87269e0b465c1bd835d17813a061f18e809e0744043a34eff9dfa32842f68ad29dfb179c2f58aae9df713542a3850693e327c433548cf8c4a118c4674ef78bce175467e4ef587de4d9a779c11d13e926f608e89bc9de304744f9481990321032518c87114613bbe0db930a9ddb00dc01281549dd71564774c0b307d617fa772c03510013b861ae837c9dbf46dc3a24edd8276467a2ffc5dd0bfe1d1a76dc34d060d3b5e11780e48e0b1c143a045ff8c5222b445a8857111217fa76ac10d03d93b3e42387029d9b1a2439781609d9718849874ec58a560cac7624ec78eba1cf45b34ec585c200e426a4ec38bba17846524e178e8a22b43f988571c2d3afe8ca87469d6f3f8c26a4e378bbe38da757c34d0e053ab62e885e719153a9e2b787269d4b431c2064e9ba6ea388a74cc6d518b13a4e36a8c6e9d231c4c3a745858bba1612746c34f060d3a1e02f830684cb4c2c13287ce9d0711448584e8186960c1a73fcedf20b939d610480e49ce70d443814e4b823a24ea724c5db0bba32b2723c11d13bd390e36a8c5c9c83098419382e09c73176c2ee85c7193538de2ed85c71555387e67386d519d1385e877857e9c2b176c2ee8b8a9c2703d49cf48438a2e210a708c6231ead383e2f58f9a9c1b018c9704e0b81d649fa704c21925b9050e14281429c0f07fc8964dfd83fe460a041c0f5010537de076914e919303d44644df581ea4ec26f7c42b24ad37ae2b58a1e9bd303ec19f4de581e247fa6f0c50f2705377610d933e915308144544ddb861648ba409c0ed10251d8e079876291e71cc447948cb8126232a6ecc10b25a920de02488369baf080480f4a3f8c3628fa6eac7291d21121628d84849b9f03bc9394dc986464df26e3c11b237d371607792a89b87064491b42cb862a0b2a6e0c0f922a136fe07b9112917f145c45f48bb8a2622ea45cc2071171229e01f88a69b7b0fa49904dbb808e36fa6dbc629281936b631089948337082c0cd49b18e7626c244cc0e91131234e10a88d2878f05241e34d7f864e418a02dc05b050d26ae53089aa9aa71aa43b64a61811a023c9854a438a620cac0724a2b848239c2509c3f920e51e4e3c9800300264b9a505c73b0eb527ee0c588d0934f1c941de4977a24201f24aac415242125362148482923b05fc94181b4867b0b9419e476da5da1db248ac2531f6123ce2e585570b55239e30f858c906b00fc41a48d38262405a465c06f01fa423a464c4a50cce1502461c7ab02d123061268319052122362b2860e907b10cc83a483581d2471a3f4c213074e04a40c088010ad64cf439d85ba8f9b4b4420147cb8252461a262c691098a1b2a3cbc62320d91ba602093428d4f096414e447d893e139c02580ef0a1a10a423e93a91056456c410884d08b2177c29d447d893e139c02580ef0b9a174c22c891d0a7511e6046811b03fa44aa14ac057010d07560ea8a130ba228420eac5dd0b9628aa0d4c68502c33b443a141598d524e9208ec0dd019601cc038811d03aa05640b08479093a010424b849b1e523d147a78295057239d479880e90352154c37d84d71ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x288c0388029003a23e40aa815d02763aea0d5c3d303564c9442f87f9232e26d20d5c07100de04d411c81aa844f03c4113917d00f951b638993f0a8d7186485e54698c4a162aa33c5e721664412a32c5dd13e1518e11c83d303654ede39f83c5276d518603a80731f7e16947e3539186be1daa96bc04327224b5a0ccc0f501f206624f3c11d13cd517e30c874ea8bb1694973545b86ca0fbc1cd50e985820bfa526d0e91159171e2ca81d51446171c52647d7849a1f5c4604df58a1a37d26f4c3111bd151660c29458a78f02cc9e34e1587d238529a1c3e126853b163648ec49197086c465483781da20da91ec0eb247943be30b90eea76318749d8419b8242066a4d8c61f13614f9603593e4a45b0624916513f80d244fa872c1f521c9031e03480c694c701a453151598d5245640ac545983ee3e12a2bc4a1008a01f2973c18b1bea126c84b889f002e0014973538d811a4e32a2ac05521d93a96752919686830d3c1a080e4a8a7014c043545185020c1aa27c47b203551361f3874ea897018423354498c461a02a23c64d0cf951160869188a6274c4c3a153198de64c62a21c4bf0c1951061929378a87f0ff41fd80e49d8705d40d84ce99d8632442f38ce8a87b3be471181871e713a360548e8ca3c73fcc7d38ea323c63f12a1dc09301321412a1cc0fd016950de1f28241223150d614c826a9a83189c6a04ac1958217b464554338f6a1de2974c3e504824ba2a18c73f02ea1702625c51f0aa52f365e68c4aa85f0824400542d83e207b409191aea85701840aa5429819603742a95427860a0c1c1a182e0a84b052c11d867b03ce234c2c654239c8e04742ee89e6a84317ac65953878de25084381531b8c7e43bc0e6867a988b4e1c2e585e1188943be31f931a9fbf0b942044f99843a43ba4d6cfdf135a3e62772cee505b148ae04c922a9d1f4f7c7474843885e1b043548842a76307149d84e8f8ad63a3aa10c31f064a1b32a0cc31f05b1458e0669162a82f08440bd4dcf8096373aa09c211025205e2a08c213100148ae21a803a984f10d479084cc9823304460a85e1184d30462ee8c109f0b04540b24dfb9bf6379c0c88f1c9bf706140c38dfa9ec311346534f019f0a38cc7fb8f0124563d82a07c32905c12f8e36082cc8883110426643bd877a0eec10b817a979b2f8c2f38bcc8feb1fd41bc540d8a5a427aa05c5a527194c0e2de8e389f4344043094bd1a6063e8467241c38386183a5e6cbcd17a217745eb503b822a07dc4165033a07640ca608c5e7182150261de9403825a1c9a753c73f1d4d4ff636886f105b14fe658e85dd162d4f9e2248b4686df0db41b7803aa7bf0dc49ef523580ba48d29f1cb2516ae176c59e53e18ad64f029efc37300754f762918552a30f461c55485eb1919461e2f285dd1559374e0358dd2a11f088c826c5370cdd31a6847904d230e33aa117c1c3045e07aa553cc69154d280e3138a02a7b7188c3a753cd83e207bc1178800a22705d450f85bd0ada427a884c73f2211418e05989009c2b05241c74c738e4a0eea625d06317d1311e6238c4b18be176c6394c479c2a17842ee8c469c6f38dc889479380da1e4a9e4c125024e1c9a76bc2371dad4f1e3148504a783187430653bf84a637f29dec0a903d94ee698880e5015238429d8c5730c1d4e168c087bea70702a4181508d87d602a41a78302954f2a9c62f4c6998d2172c63485e5153931a662a85d9153517369c293830bc6173464d44bd897a4232553cc690b9a2a9a25ed2f1097a4242538ca710bc217945364a71962e17b453853afa75e17842f28ab2a75f32442f68ac6a74b17842f68ac0a66b00bc99a539fa73e17842e58c98a73f32442ea8ce0a70f310c2ea8c54a70b338c56485d719254e0e55a85c915a1249636a89249793170495185ba954b2f24552815d18cd4dfe08e8906a6fb0bc441a537584da0afa9b0c6770d02192c988534b89b2384a9a3c43309194d0e1e79118a67b057479c532188aa4c8299ac01f02aa40aa990c45119114c3e31185fb0eb1249e36e8926a60715642ad8ce28a8b15342a280e4a5db189c2c652e195a6176467d52dd8ba217ac56652d58db62caa968c34908494afe1f6896aa55321443e35283a1c22e7293fc21d232124ae49588aaa42309d41ae9210a4f7088c0ae8f18a30717448c1526384fe0a1401d5249a492498a939c3d32231499e36c8c76a4c72d7436c8d1ea4af0d747c686991d7d492636e86d516c53e363998f8c968b3d1c5a2501f915a407a8d1c40b2346417a91cc73906ba1c4291bc6f506923fec072522f8f2a21ac31c52118e724924599437b86ba04ec1bd520586ba1ce444951ff8bb6114422451e5833e068c0f551df8a5219728e3c0390ae946fe1118a74a36f10f424851a58aa604340f3519f80b205528cac35d13b1444e8898c8b0ba62aa2565cacb192a173455651878bd2324a8c1c7312605458e0708552a2c3038c195914f941619743af4a31946217da8a3d11b105544b6111866a959717242f18acaa227173c2f48ac0a1c7113429b85db21c61122887c05d03dd441e2ad862d2181440629484cea1fb113485846af9166223c357481f8bca3e2222dc761103e116a87ac62b0eb943ce111840ca1df06dc0f350d582762ad2847d08f2099431e2ee85e10bca2ab2847c5df0bc6329a831cbfb0bb6) (ReplayFast.packedGroup 6 0x285a0d5c1ab1029157e37686cc83331864446415f86664dd2032c0650b3d037639490dc80cb057c725835d0e720e4408e806513ce037406c807300e201bc3198ef3118e239482f815d115a22ac45a8d551bce3ca479c896b0fe6215c86587b107aa0fb49d983e50eba277c315865d23ea16a49e781350abe15747a7837d03324b5a319c5d10ba623e2218c3ed21e90756079807e82bf279c06e80d90196057c315865d086209240ea807100de174c6fd8e4b0ba618cc4ea89b50446465c87887f68c67174c82f8633116a2224896898a8863057c06c80dd0cba279c218892d11b6261c82f88ad10ae4ecc4b6872928d5075646b88f903aa2372218c3c92769057e0af84311d59171e171809c8863279c2e980d901961a6c218892d14d224dc12482230b8d1a6e34d8a6912c11a6e4f385d301b2032c12485c70446262a2e3c07500e21a6a218c9e70ba610c403280d9019601d4038806f0b8e09246fd863313aa088c34dcf1d0b4a3e2a319c731141d171e038806f14d21d744c384150e6237ec50741d58ba21cc412b8a0f115a04d43f9885723ea1f3c47490af0d3a23d20afc9e701b2032c0af88f911ae236c2e8825714d222b445b824911c223743f9881b0b4e1f3c039807127aa3f6c7a88f8f113a4ad41f8840882bf01944f380d9019601c42e9815f27aa3d440c58f8f049210543ae415f80ea01c479d90270b3a4072032c06502be1c7439d89e70bd617440ea8d4111d9057e0af89d500ca1c7439d873d146618cc6a085c68c67261c4f380d9019601c447c824907aa49ea032c0651de510c603a80712036169479c406582be019449b84310c561cb4319935f138e1cf44b28745115a215c1ae8f09144e04d434d91f513851a6e857869d13a118ce31589e700ea01c44e4862d0b7a271a032c43113ce1684032862d0b3d019603292ca8b4318ac9af40658c3a1cb44f3869b0e8a22b440284310c561c7403a80710c1e06dc35081fb0446089403285a10bf216f44ce45f987de24aa2d0c15f08621a6c38e862b0c1e06dc35081fb13ce088c11280650722036c06c85a107aa100c46e83ef0bf116864f384310d361cb438e862b0c1e06dc35081fb04460894032835d144e04d475c406593ce1c74315872d0e8a22b440288c50fe6019436186330e7a236c4bf8d4112c225b42d0835f12561f3c1f8930b0aae04e409e915f049e228c34587668d871cf403a80710b7a25c2350c4310d361cb44f38745116e206c20688b5111219bc07d806508160c3c103850f0e3a18ac4568805118a183408e80dd005a1e3c26b84cf0e5a1d1445b881b08160fb431591d28d3710c431589e70e3a1cf4496905d115a201439d89450c5a251c34d83ef12611a6e30e89310c1e0d9478f45f980ea01c479985a5200d10c639e89e70e5a1d1445a8889023a10c4038806f1c96259c1ae8a27026a1a8433545a7916e206c45a8889044a19b407d840c8b4704542af85a88b431d144568857264a289c1ae896c8863057c218873d07aa16849fb873b11d91686218873d0e5a04d439d89451fa225c2218c73d0e5a279c0af874511561fec1ea80cb01b2092403a85a111ae238447b88db08621d443aa88dd07de516c80686a9200d168639687451156432c3fd88ad0fe604741ea807127763b0409a85a10862465c3a8896106ba0574860837d1e7a0e7c2ae851b049a45622d0c071126e49ec496443180ea01cc038806f1e7640747e38e251efe168c0c588f712b6236a1cdd055051b12bc36542558d92133a0d5c8051255057e0af81ab0e76279c21882550ea21cb43a288b5111219a42998f6e84ab06ac4f38e4b0e7610c40af8713217a0f94396873d0e8a22d444488ab0ff622b440287f3080a16841f687530cd219ac07c828d04aa21c4402872d0e3625c44b0855b20aa0d7c93a88a3095e1b0c16086d31305095608e90cb0ff621c440287f300ca0d741cd839d0d3628bc4d7855b20aa17e48cb87cf24ea169c12a842f0a26013418984788d371a6c0c581f7236a472a34dc07500de38fc3548e4c851b10140378a2912e626841ae919712560e746e1815d051a38922d0c72d0e8a22d4444927f0cd510c64f385d10b3d0a361e988ee82bf392c4f381ab0e7610c42cf872d0e7a17443a288ad10ae1fcc2d0862d02be25fc51c89af10be1f3c50e8f8d215e1a6c528415f8e5a1cf42e88745115a20143f985a10b4a18b4511862b1d762314965885f12da265c1ae815f232e1f3c026828ca59704744f14ebb90ae20142e893251d764fc496588c594c223129f8c71312e642f630e90bca59704f4396835d051b04740c1807500de01941e994611c3a0a3404088a30eee1a2c3b04ebb823e04542bf4a238e7a0f945118ebb12e218b44b94ebb8e5a0f9451187131d7623b45148edd27e2284275dc62d02ba23ba511c713260924ae1af83da88631cec218859f823a2782218c73d1c96279c0d5872d0ba218b4319859f12fe28e41ae825712d622ac3fd839f0862155c42f8a1c88630c64865811d0b5609543b584312595167e4f381ab0ba2392c396859f0e8a22ac3fd90cb0b5624ac1ae839f12b71a947c6492b8e5a174439e87451156432c2d5847b12cd167e4f381ab0ba201d4038859f1e91217e389946a8ff324ac12b41ab92b61ceca36873d130e1fe45198a230356279a3fcca330b8e)) (q (ReplayFast.packedGroup 6 0x28b2374c729273e34220b7c05b010a1ca40b783cd143e210c37480e3068e0ca41968331091e1c0c6bd8d9d1b26152c2328d5c8dd32f34374864b01ca235451686db13f9287e38b8647143d05be02d8bcd188e210c0b74c4781aa100a5e6c749046a086c33d4843823a4b344f0416f80b6021409a816f10864a2c5e6870305720aec0d84bcd8ce6130a421c05b0dd31d24268416f80b61d240b784d1847619ea0b7c05b010a134493e816e89a34a2c38a8529255e4d141a386cd0e06152c268416f80b602140c18729108617e40b7857b1b42367c6c8878f057a0ae44198d2f1b0e1e0437448438e921ca4232854b279d17e62fc8d9f1b22127415e8d2e82df05bc64545f9892a128c6c982bd1a6105be98c920280b7021409a87490e261d2c394872b0e2e38e4966824502de16fc2e0940d262e14b401c80370866130c10e92d701ca0c241a393190ca21d6c1fd88010e060fb419483ff188e154c4e58bcd03de016c42182bd173217e49f18d6d1aea35cc6ab8d6f1a9a34a419b808f009e07f425188c50a2e35e25ccc7332625210e38a86cb0e5235c46c18d951b3a17e43608ce8898706b415e81ae82df1ca471c871302de0bbe32c92b882df1ca471c8173048a4b34042931902de49f4389875882df02143948e39048a05cc96680e5068e04d438987170b760bbc5cc84c30e06154c0b793450eb5130e3948e3902e6357a0b7c0390e2e1ca471c8713048a05cc96680e5068e05bc38a84c3088a3594421832d0eb535963948e3902e609146afd2cd2631210e26b834706121d2c3958703108613ec0d181a1060624c47ea44c38e921d2c26193190e0613cc9e64b998e5238e40b992cd01ca0d1c5cc4d5d9b063d3c6c84b998e2e1ca471c87130b7605cc96680e506124c6432887030eb6154c194832d09ae486c26a8843034606846c98d2d1b0a36746bd80f3093a354a421cd651ad6357c6ae88431acd0bbe3948e3902e604d43a4874b043a19449e242458e261c5c01980d7213e17040ba82ee810b02143a485510489021606880cf0196032476b80848bf31cac3948b9927c609d42edccef1c923462042c5f90e5204d40428e391d862f342ed93e1195f17849e945db810a04d40da872b0e522e643a4874b0bb633ac68c857b03e202a405582b327c6119413a8d728bb717e41ac85db195e04d43a4874b24121c0a657c72919de1bb436a8cf48bf3021409a81ad036a1ca471c8ec3179a1d2ca0b8c470e562e649fb93d5195e1cdc2fc8c18a82f090c9394ec3879a3b0a9fbc72927e332847248c8ea7ab1ca41ac8085026a4f8408693d50e054f86399872b0e522e641ae8713035a055c3a188ab0ff60e741f6875b27ab1bb436a8ce8a4374b3438a87130e2e1b34378909f243603929e9c5e719cd4f3e11d8680a78b071c0f553bb80ae48ca9d9c72924654dd63958a890bc62e2a96bc7130e2e083c10585bea3cb1b6c5f047fd8db62e522fcc3ef06ba1d243a5815723ca0e740db87fd100a17e2815c13520554b36389871700e201d42e0502b8e921d2c81552cb8db634125decba702762b4256fcadf02762ef2959c4651a5d09161228680a54f0d7c16383de9c2f0fbc82c84090582385a944c0a9060d49ee10d865ca1bb1ca41f590dca4c30f8c1fc93069f5349842f0927a9c03380424e8fa8a4d3008c934527f81e6472293dc58b158549be2989440a4c3178481985631585483639d865b0eb9476e2b58440a3b3199411551cf880e0c3c8ec4dfb9bf647228dac563286146ae394945ea2ff1cc431690b6a00b04540fb9004a2b30144a1c51498ac6287a866d0af0aae4332896c2f101da42aa87ac4f300b24c32878c123024e183a860c3c52565409e2a592cca03b1d2c3a481ea98e71c746394d538a36354a806c59d28b1401e074807e9fb707e407c87989fa30cac1704f8f8a42123a7c5d43f0eb93dfe31285929ea31c3c2d544d184321344267863f006e06027a7c4950852094c28d91589e7b1f143f64f3ba7a6065c0c58f389e5300cc2344f1f807e027278ec11b02c93b0608d81be9d770f940f64eb9a72e0b62726c5290c12450a71fc529228538969cb90ba9bf7473c19c4de7807e01f26e1c12d03010f6e1b283da947308640bf47dd849e0b943ee4a338eae1c0a517c1f72356058a514c1851cb9288e7df8397200d285e413878c93ab0414105824893a303e493749c98252505a4e3c05302a9270e0bf817d019a008404349b5a5f212044d7c0131343006445e499d89324a224cbc43522011bae28e86ea931701a4035839e930f0f8c1a582fe93074b7c15f497fa28a1d9c2ae8f8492e7131c97949718c2e1904307496d824205f24b2c21702fd258609d93c492b705d40d949478c4e164a4a2c23907ca49ca49bc50b0a7924c60318286925b14a426648f78e4a1c7c2df48f58c7206fc3da887a8ddf3c8437786ca91df153c8bf486184e61f3a1e1c3c310c123b61f18351084123a6031922a91c319449f048dda13214842dd48db84120254086914891af03ec29e48c580ce476a446c041022e03c40df943300f9217e28c93a88f6314342ce93a88f3b0424037821b24191e3e289842f08fd1ce608b81f5037d1b4e25184e1254d09a616e82d904d21b2a361c66303f63792350c0410f391a6e208874e8c670814930459f80e601bc00e802b06ae) (q (ReplayFast.packedGroup 6 0x84c72991b31c9d51dea3b8e5ea96b52bca59d3751b6952c6435882ea95f39a49b181970416394a8d9d1b31ca152b68e48e5485470a8c72e51c3a386396aa55c59b1cd152a607a88c4a94f085c0c054a5861e0c7472d8e6d021e14948f9521d82164872a51c50b28ff10ac25b53d19cb60ae472e4297840601a41cb93d122be45dc3e98015052d4f46007801127a142a607d8309065a0ca472b8e5928e6395413c90a928fd528618483210646395c72f8253072e0a5c3d59008a93f0c2ca3f54038256500aa4ec5b51ff1526e69e850b0a1a143c7328e631cd63c6424454998306062ca4bc1791c9d06b62ca8e531cd206b433385b51cd6143c0fd863aa4770c2c172923b1bf5445e2ca85a5222d523ea478db4a92b00d41969477053942162879084a927065c8e5529fa53e3972a30ce5d053e3952983c6b505c147f6a308e54a23f01bc08380e482e307e4187888a82db05b40b88d8b834639720bac30d0626396c8fe8e5882db06840ba816d1ccd10f621e907482eb05d4286850b1cc61224732417182ea142469e81b5075a0e8c0b68e670a1a51e20b6c17502da05c488f81091b15447e0ba817100e2060c1c885091cd234f49838db5036a0ea41d683a31cae51e405d80c50a121274289851b1cca39b404c80e5065639641298291223e472aa48c43b20e9523672e83a91cad4cde21c93369d2b08640bd41e9849a0c34286806d01f614c42958e6b1cca02440f48e5303f6457c8ad9483291907a6048850d00da520c74a883122b644548af8291040a08041c88e4f03d23942a47d4831cb603ec021807f0eee20a4a1c8e6d0a6214ac7358e65291b51ec3c7548b820a4d746da94830086522288bc1811c9d1e7628c879d1cd53a5621785130f1e120474a8e6d0d520aa472b4e958b2a522c83c8e4f04163a5283cc59d1cd13a5608281a102f627240bf8e95004239441c8832506620cac19790791cb6397c72c8e571cce03ec1299116a91714c4a3d8e6aa91303d403f54879cb60adc72e548581f61502a41c4991cd15206195852b0d92133c01c82e0a8ff0b9419d547d87523972a3dc5991cd151e68db8e62a8ef0e9472e4eb1811e3ac2a3ace5926523942a39d46d28d551c6354851b22b61f4c240946f80320562a36c0fb0636126c6a9479d8a2614347328e6701321e72a35cdb528c30ac472e51ed9c9e4d8c8f6545f83e61d5c72f81ff040639447278609038d515e3f48e5ca8830a7c72e54399cb60c4407d849b1aa650c672b93f7854e39729f0c21727aa05e40108e690932127473390791b694f5672e93d3834a4f3e6da8955893a39a23f4c1f30fd2394c91481a3025205fc72881ff1cbe10544aa80cf08051fa60fa81fb03f239447358e5f266216d43f453cd8eae39b219fc33f1cb54f160ac8e62a6eb0af472e5307834a3972977c6a90852146c24352e594a624aa90bc3eb2175462e07d85110a7e462c19d518787d602a40f8503f81ca4c6490b92b89c8b3914719849b207d391624984971c8931a663490c7a30e431c2f685e715853ea62f38fa894df29bc53a86df157529be36e86db14dd4b5e2f285eb19cd2f361a68bcc91033d2c44092d69e3316bc2d982629be33df46f8818f1e314b5e34286b08ca7194c0e1517981e245e2947c6db166949ce2dc8726838718740e152638c5213fa926c0f5249a24da90dc0f722dd48260fb859d02d147062868667093215024a1c9431b6145b628e888a8b0703a42c1493789b224da6b5cd6b060943ee0fe90970f721f140b291c1037d411e07a84a50a82475403e502ba35214f27edc05d27653f5621a846a9e9f20b45318ed7802e11fa27ec10309fa4f724c0c559130217da761c5591461368e08494529b3f15ec24a8aa89b2b1b7436d8b149033088c40c866a8717498c1c544f589ea180471f4d8b836a4b940d64d65803e00c41438d6b1ac935e62ab85cb0afd35d682e90d120b125d6049809712e935be0498097251d35ae00f80311ad535b6049809503cd35ae1a682869acf026404985029acb0fac4e04d5f81aa034c01384029abb026404b86d09aaf20cc7ed4d4d87c64c1a674c3c911bd311e1408e14979b0f9c14082fe959319449214ac1a3622262558c10526d129f626086ca943f25e40134943893636aa2bcc0f501e6362a0b3c11502cd10fe399916d16650dde414886680b7250c02d902b143e04ec21f85e1027615e42bd83770bc22ac21bbc377155d10fe3949047087d020604088f9a1f61e3a21fcad115aa23e421f4a2d8db62afa50fd3750e5627f62f085e514f9250e394894313fa250c02d87291592179c55449fd8bd217ac64949438e5227f44a1805b19d62b0c2f6918693fb1ca49668a109287016c815843f0e522b04671443f8e924aac901843f12860cc496b94449087090433d43778d0a1cbc3a181a9115a0ddc448869e8dd34aac901843f12860fec1fe94448c93128c2528da28c8b45a46dd44d18d0a3dea122c0ef0f1e1374977423584063e120b7c0f528ad021626e8e1280b71d2c02d8085048e49ca042c05b010a1d240b792cd048a191411a80e50dd2134211ac749046a192433d46458e9219142a486768dd3016c374874904761bec34046e9868e1c0c0b7805b0c7e04d43a4874b0ce619249e284c282df05bc02d80850e26210c3ae875b0c9a1bb498c86e90daa) (ReplayFast.packedGroup 6 0x142401b8021097612e421584d708d23982165c509006a14bc298852b1cc639ac73285f5085e3a9a0d2d1891cae01ac0948e51011a05d4089803503fe069437587ed0f720b2c284852f0a6214ac3cc8e631cd6399442285f51bae10bc1eb87bb09750b2e01b81a50b721bac0948e51011a05d40ff91891cae01ac095812d005e00a405f80e51172466c3f180350d8e0b8472c825305961b646fe46c780d634f435a87510e4e1b1c51c45b9834a1bac0948e51011a05d40ff91891cae01ac01b812b025a00bc01480bf01ca22e43cc88450fda1ee408980351a7a39ac64a8e650bea375c1eb8e5905c21b1c35a8727097610bc73185b91ff132567288c9522a31354267861b0c1d325603586b50d9228e69df8e58917334f445c8e6b0a3214547318e6513433fe48a8927291735274731850d1cce22e42898e649173153c37691008fdb069437581291ca207fc8c48e5700d602340ba80370f2a22e473587ed0a1a142c7318e650b6a12223f6c037034a04a472881ff011a05d48c48e5700d61bac3ca802f005202fc28480e5117239ac3f68e6726ba483c8e18e52917314648f88e628dd700a401780bf01ce36fc07285251ccd06960948e512312395c014802f017e39b40d280e71b7e039473385210a46147c7318e6b1cca17d4a3d86ea8f771ad41708e588dd74e3ca5888b8834b39b40948e5103fe462472b806b011a05d4099879522be21ac8ad81a50b2a1bac73186a91342121a375c595025239440ff80370b6a39ac7348de1258a399a0d2c1291ca202340ba81ff2312395c0358133233621fc01b81a51cd61bac354848d1cc51bae0ba86eb0d6a47520d2c133006e49e47318e5d2312395c354806b02523944046817503fe457c8bd915b0f7628e40c181a527a632546da47bba312395c35481291ca202340ba81ff0f7547560948e5103fe462472b8175006a0b8472c8eb1026704ac09480370a3a144428d8e6b1cce398c0999074a31351f401a829c9d4f4c1c25d4175861200d40ba829d02ea0a8c72d830f28ed05d672b830d1cb602fc017830923aa447c6da83191cbe00a46e48e5301ca05d473383131cb20c6c73680c5017200dc01a8d3d05c242ec363834f08060dcc7538757231239ac0968ff91c9e517473151d59cae0c6c73683131cb20c2401a86f705c105d618d8e6d017e14940ba51898ea61b1c39351518a561b149c55085840e1fa41d38e5e97c72144a424a63a3aa5212517c6610a1e411a450c1fb21092036288851b0a2e399c7318e65013222821face5303ee0e4407380c91cb602fc03b818b022239741d28e5f294a101c1fa880d22f60a7ca5649fb8a220c748af4977864a462244fc0f1032e01f23d7c31717c50826531847e83e7445448a40bfa96602fc44f8e6702e7129473440bf913e399c6df80bf0a1e39ac0b989fb1b6905ce73493f71cae227c73380bf0a1e39ac10d8e5f0432393c1cb820f1ca6085499d8dbf0cce06349098a2e817f227c7338dbf03e6082472980bf1cbe085c109821b1c9e4cec73591f71cd2166c0b287af10a2454205fc89f1cce36fc0b989771b6a02fc1048e5327ee395c03581f306321e543e292091c9e08647358665242652d41165213880e521a904d3f71cae227c7338dbf017e07cc18c9212a3ef063473440bf913e399c6df93f71cae023405f8e510422084c10a8e4f1cbe39aca55829692ef0824729889f1cce36fc9fb8e5723ee0234001800f1ca208441098e4f1cbe062c4bb92e2a3ef0824729889f1cce36fc0b993f71cae07cc4fd91f71cd60c6472f94c723961e048d9c8511b81082644f8e671b7e05cc9fb8e5703e64dd4104820d1b6a394472f808d063247da6dfc0f5296505cea59817327ee395c18c828f1cbe531ca6491b282e705cc73180e11b7e45b683e8e609b7f0114a614c9580fa002424048b189264a1a0b9c89f1cce22c4727820b1ca6086473586651cd219fca5a84990b322ab40b98c94916322c473448cd857a28a2458c89f1cce14349fb8e570b3a23347299375041208346da8e511cbe03d445848cd913e399c07c88cd0f5e21448e048cd831a4fdc72b9209119a530244fd4b327ee395c03581f31b7e397c10682170426086ca638e531c9e394499d8e6b01e20234a578e6322da52dc84b889f1cba165415c883d1cb639841868045227152de6df8e5f043639aca638213041a394c07894af1cc645b4728808d27ee395c03581f30efa472472a94b70f2945b628e85151cda45b473254b7a7ee395c18694caa95f36fc72f82131ca202341068e5301e2086c73582171c9e4ceca6393f71cae07cc28c85a5126a374c84b8e5b0efa4724a684dbf9b7e4f428b6c43b23e136fea578e4f0416394c07882111ca2023410c8e6b27ee395c18c806b03e61bec6df8e6d22da1f9aa57d4af27ee395c1cb8319299e52dc72980f112424ad4a6654d1855e3952a67c7ad222a4fdc72b839703e6234446080f3299b3954a65c2af1cb5532689091caa98f083410b8e530316393aa61d4af27ee395c03581f32272023472882110426530aa62d39705c127ee9fb8e5703e6086410d820f1c9e27ec72f54c3a3da397aa60c3971cbd27ee4fd8e52a97f4d8c6da54bd81e652caa5dc2e52973415c72c48cd83e6085c109821b1c9e4cec4668e6aa96f082c1048e4f226a39428d9c20d042e)))) (q (q (ReplayFast.packedGroup 6 0xa401780bf064a1bac16580e5223e042c0878db51ca6399c0c5850d281644fc7358397081f1d5c72f42cb855639b40998e4f03fa02343728e6300d205d4284852b0a6214943cc8e651cd6399c41982ca83830aac73681331c9e07f404686e51cc601a40ba8e5b297a1eac3cc8833038214ac29885251cca39ac73382cb885e1694a41847e8383396ca5e81331c9e07f40ba808d00d21eac3cc881127ee395c1658e5d072e397c1c881c1055639b43ab8e6b0dca398c0998e4f0b4a07f401b80bf1a7a18f431d85f30bea39942668403082a103c729874f0cca13c473347ab8266393c9fb8e5705960e5c72f82ab1cda1b9473185190f3b1d5c73542cb9cb607049fb8e570dca398c0998e4f005200bc05f82cb1cbe1eac284850d0f3a03949ae8db5113a394a3d5ce5b297a1eea165c1c1297a4fdc72b87bb0dca398c0998e4f005200bc05f85090a1a0394733810926ba36d44908e52838352f41558e6d27ee395c0998e4f03fa1b947318175022600dc07183310656397c72c839707ae0b2c3dd81c10a2617cc73286f909a90aae9fb8e570266393c0fe86e51cc605d4354851b05561f9c72d94bd0fd20e5c3d58e5e8fcf0aac3728e6327ee395c35481331c9e0c7c72c907929410aae3728e6327ee395c35481331c9e02fc3f382ab297a1f7472d85b9872e4a7c72f42ab8dca398c28d93f71cae1aa40998e4f03fa0234034817523361e6488a88330fd20aac72d85b902b236d400c8007090e057489c42ab8266393c9fb8e571cba1b94731851b03fa05d404680692336445435482ab274e39523f4c6e51cc6146c0998e4f03fa05d404693f71cae1aa48a047e78dca398c28d93f71cae1aa40998e4f03fa02340ba839122821f763728e630266393c0898029005e02fc0738dbf01ca399c291851f1cd622a473247bb8dca398c0998e4f011a07f4089817520f245da3d5c3230652396c72c94bd1d611e560998e4f005200bc05f87948dcb00dc372909e8f2b4a340878e5f23e60e5c72b453d808a36fc926853d1cca135c7f04791a9920592372c1331c9e05d408985090a5a149c2908e6b1cca399c10280911b7e1b94297882c8dcb04cc727852d295639aa363d4bd2395185630a807e8d7f075430ac007052114be9ba94be89171eac48a433f8546395a168c29d09220e442ca900885971edc3e98253034b0e5c148413382ea044c01b8d3d025204ac0968e51011a069419f81331cda0c94198832b065e396c72f8e591cae52f41eb806b0596398ca4e8e6b134239946eb8515225d0b2e0d281331cda0c9472d83311cbe52f40ba8e5d057a36d4165818327a6068c8e587911ca50b2e0d281331cda0cbc72b82cb0656396406783251cb60cc472f92011cba0e440948e5107ae52f405f817f056639543ee8405080e4aac1248e52859706940998e6d065e395c03581291ca20cc472f832b1cb20f5c12983251cb652f419f80e3011a05d408980370fa21f4c8b387b522be0b440e085130d6a0b2a099c52f0fa206940998e5b0642395c18f8e5904a6122c9e2452f825239440d281331cb60c8c72f831f1cb20f5c1908e5704a60cfc0718175022600dc8b387b505a2070435a86c1059717cc26a8e6482670b2c72b93751b6a019c0948e51034a0cb472f83271cb252f408981331c0d0b2ea5e833f034a038c0948e51011a00dc1658e6b0a3a14bc6da85b9213e398a2dcd4bd0d52501c8fe452f867e01ac0948e51011a05d48af915b2336445405f848b1cc61aa40ac91410032001c1c88487227216540c1817e89170694071848a89032314022916c859704cca5e94b3067e01ac0948e51011a05d48af81a501c600dc1658e6312aa51c219fc1a501c6033c0948e5102ea00dc014802f016e08040ff8e6b1cbe4a2c9ba832d1cda36d472b82cb1cc625546a942cb8b6a12420d2c2cb034a122c73141a5867e39b40178029017e0b2c07280e7034a397c8c48e57025239440ba86a90a3614bc72981f5090114be073937526ba12e6a418d531b6912060469141136a0e449f0433f805e00a405f82cb01ca039c0d28e5f2312395c03581291ca20234096812b02ea00dc01a8d3d0ea61d5c3938e6b040212047328515271217d43ca919b0f321f9c4359115108a18f42ca84b905c239649008391080610141a4833e89731ad425d8ff9085e398a240c6c522a10e9e1d38e5c8597462472b85b905963964284806b0252394404681750902398c29685270a5e39ac7328e6d040217d43608799108a12e2240c6151cce462472b85b905963964284806b025239440468175090239b4298852b1cd6399410085f5085e1e6442286bf097512061298509025239440ba81590d521f64758883304021204735842f0a52399230ac5b90596396428480d1034a397c8c48e57025239440ba802f0a4245ac2918e631cda39ac35482011d6116e68c48e57025239440968dbf0dd6399c73685210a46147c7318e6b0c2a399435485f526ea36d4734849d193d0b2e0d28e5f059639741d387e8859714248c48e5700d604a4728808d02ea466c8af8799222a456c42282cb1cda16e4293851f1cc6399c354946f09031424a4184808b7304a4728808d02ea14248c48e5700d61e6442282cb006a0b847328e6d0a1202340ba806b0f3221148cd887f0d6a12e42fa8e6b0a5a398c35486e48973) (ReplayFast.packedGroup 6 0x1bec73641cf88e24f449fb8e57061a4dd46da94bd017e51b40f4849b0a1a39b40ea8e59012e0cac07280711c9e073c46380671116457c46291ef0eee1f4c00391cb02ba0a420ead3f71cae4dd46da93d128da39b423881e903aa397c19883f5039e393c95780951ca208043ce41cf9a7a07f40fb8e511ca607340e743f5a7ee395c129808f0a1a4dd46da849b27a20c34a5e8067026202fc445915f23de1ddc3e9859523960a440c1815d07e907569fb8e5704a6023c28693751b6a126c9e8830d297a019c09880bf03aa222c8af91ef0eee1f4c2ca91cb0522060c1cb83f582f6393a0eac50d26ea36d424d93d127ee395c18694bd026202fc1018e4f07ea0a443ec91330eee07548e58009030605ec2ca92ce87eb080c727839128ad0ea672e9085040a393a1d2c49b29110cbea4c8e52864f0c448af42d18a1a124c92241e99cc6395c1688e5503d239b4a3694b285a30c340368dbf0a1204c405f94731cda14ac2988e651cd60244217948305a2466c445915f222a1ddc8ad847f222e0e4430a946a85a304c405f82051c9e4dd4a3d8db50f1e20c441991150f02472c30a818307e907a619981e9291d07061518e69094a14b40398067017e34f472d83a5092216d478c8e4f26c61b1c3bb917b0f4a0c9c1688e51012a070407243279b7e0cb4193832f1cbe39647368203011e27ea1d2c4331cc2011421d8e651cd2129492641c1897204c405f8e5b1cba05a40c19363075205e20b4c29f1caa1dfc3f78131074a397c0b48e4f075222540e081f91ca505a63bb83a51cbe0a7c72a877f0fde1e940688d3d040607041c883ab074205a42ca859d28f1070607380cf03820a7482b949b1cb24d7419e8e52874b033c14f8e5501ce02fc1d290572476396225cd4610917010c073807e890f0c34a5e8131017e45ec3e991cb0d7e060c9b183f5872205e2190d4bd0a810b2e7308045094a493415bd3171cc90a5e727820323d907ce24e84a31cc641fc73041c180ce415c3538e591caa023c18a8043227105d685d9217060d05ae0fd93888267043c4bb40339ca636d40c58033081e02ec0618073018b234472b4033806202fc0628325241d00c60988031003e00cc04c8e650a26425473140c59ca636d472d81330a1202fc072816b1cae1d5c1fa8e5f080e36d40c580bb018a510472a94bb1bf505ae490840e82670cbc1988e571242397a098cd3d006e1b9473181c11ca204bc09881330a12146c28c85131cda39ac732860909aa1b143a887268267070472881331c9e05d40898029005e02fc15b8e6b0b7205ac0f98e6d0c7a14c407282971cce4d7491081091ca6396c6da818b05e90a5e0b582b71cd607cc736863d090e16e43728e630266393c0ba8113052e394c0fb92e7105a23346da429782d607cc736863d056e39ac24385b90596395c3728e630266393c0348175005200bc9ba926f290636d472d91ef052e20c441991150f021afc0ad91ca852f1b94731948303e639b415b8e6b26ea36d40998e4f02ea01a42dc816b090e18f48f7878f28be39920f9c16b056e39ac01481c11ca207cc72d92211cce1b9473182cb1cae121c0ba9375097107ce3728e630596395c35482b71cd605ac24385b90266393c0ba8029005e0aac0fb8e5326ea42646da946d1ccd05ae2dc82cb1cae1b9473181331c9e05d4190816b091639b435482971cbe0c8c1948e5b1cb242a413c8e670fb220cc9c792ef1cca41dc730416b81c616e41658e57056e39ac3728e630266393c08980b71b7e52f47338e5b0f2a0c9418f816b1cda39643d686a903e5122e2dc82cb1cae04cc727817502260cc41958e5f1cb2080c1cb9206864316e41658e57056e39ac0e08e510266393c0ba81130c1239940488321091639b41988e5f040647a2245c3210382394415b8e6b0c1239942f985b90596395c3728e630266393c0ba86a9052e47ec72f86c106523962190c0e30b720adc73581331c9e044c05b8dbf297a399c72d8795064a0c7c0b58e6d1cb21e9c41f81c11ca21b9473185f30c1222ec73242cb8266393c3728e6320f24dd46da848b0642396ca5e81331c9e0cb472f8203064e396404781750595122e15b8e6b0266393c0ba8113006a121c2dc848b1cda18f414e839122ee080ca4a8e5e8917122c1548db50dca398c15194388b731b94731813320f2393a245c2b71cd6121c3728e630266393c014802f017e399c84c85231ca603940fb81091b6a062c83c82b71cd6070472886e51cc604cc7278175022620b43c98091092e3994730860920ed121e014802f017e039c6df80e50a46399a15bd431090e396c3728e63056e39b4354848b0266393c05f86eb0fba0e442dc448b8dca398c0998e4f02260c7c1918e591cbe0e5c24586328dd71b9473182b71cda1aa40998e4f040a16940ba82aa856f121c72d81331c9e08143728e630b4a05d408980bf064a1bac31e9177056e0e441cb8e5326d6397a31ec035011e024472c863d1cc90ade2438e5b064a1bac0998e4f040a1b9473185a502ea044c416818b14520adc6da4487a96652f40998e4f040a1b9473185a502ea00d415586a91cda121c04780911cb239943d5c32b0c7b1b2417044878266393c0ba82050dca398c2d282cb82264d8c41642aba5f226bc24341c183820aac73693f71cae04cc72781fd011a1b9473181750226)) (q (ReplayFast.packedGroup 6 0x1c2ca91cb052611ec2478e6283d30064727803101ce4dd46da808f011a02f472c8e5105d2448a0d6c0c50032393c01880e726ea36d40858e5303ee448c72e8391082605a4047808d28e905a600c8e4f0062042c72981f7021e399c07393751b6a019c445877702d1031600c8e4f0062039c9ba8db51cbe080c0d68e5b0216394c0c581e9018906b601880e726ea36d403380191c9e397c10181f322be1f4c8a2888b0f7e1ddc0d680d1055639840f48e57072e234435f81a5054601e400a83a51f4a398c2ca925483d306b49ba8db503d2010c72a825984b200c4067829c83d306b400c8e4f1cbe080c9ba8db500ce00c407381f311161ddc1558e61026202fc89c94991ca6397414f81e91ca90aae9ba8db5008a00c407393751b6a04c405f83f500f64d7419741f38032397c01880e726ea36d40f982971cad07ce0d6808f297106b672f81ad1cae07cc1558e610262023c72c82610122399401880cb11d2395400783910032393c10180e726ea36d49b182b683d300c406881e8856f058c89091c8855707cc00780030722006472782030062039c9ba8db50556396c087810b1cce394c250818b273a01f2155c1f3011e396400783910032393c01893751b6a0aac9ae8e53080e46b2155c03101ce0aac3bf87ef06760b8c6bf42aba6ea0fd46da41f38032393c101803101ce4dd46da806711161ddc3df82a303e60fd473042a38032393c101803126ea36d4733935d021e394c72d840722f107ce00c8e4f04064dd46da80670062039c445877701a2032c06481311a7a14cc15181111cba0e841d581cf1caa07a6a45907d1cc5073e12c9336835b00647278e5f040600c407393751b6a23440b6c0190a5d05ae332863a8033006419f816b10f200c400c810b1ca6043c733816d0b2a06b473185b51cd239ac0fd8de0835b05ac41480310032043c733816d0b2a4dd46da849b090a1bf4736416b8eee00c400c810b1ca6043c73380e726ea36d40b4ce69094a524a00cc16d26ea36d472d80191cc616d47348e6b02d21ddc424816b1cce143c2528661064105ae01880e726ea36d40868e53032e07cc8e541699cd24dd46da8169094a05ac733416982da006473185b51cd639a49ba8db51cb605a472b803101ce121c426816b1cce143c330854082d705b400c8e630b6a39ac72d81691cae0c349ba8db50062039c033810d1ca605ac15b40199cb605a472b830d02da16540d68777105244cc0e782ab03d20a4c00c8482855705b42ca81ad0eee20a40e78e5b02d2395c1869375006244cc0988e670222143423f801905220e449148e5c839f4dd49e741ada6ea36d401880e7026202fc0d6817903064f548e541ada6ea36d472d81691cae05b42ca803101ce032c06481311a7a0e4439f81ad1cd616c4734849d091601fc8e58e55008a12e484993371cc106b618693751b6a00c428c81ad03f6394c9ae9483074a1afc00492cf0fb106b601880e726ea36d403382ab03d2399c24d81ac82d304c405f816928fa05e20d6d1ef00060e920b4c1831cb600c407393751b6a397414f8e691caa05a48e4416d826202fc0c0948d039e06b47318131017e05ec018937502da07a411b811082db073c72d830d26ea36d40d68e63026202fc0c0817b02da00c407393d50ed9073e09880bf0302073c1d38e5e839f00c409880bf030205ec0c1839101ce4dd46da81cf1cae0c6495a94d0839f04c405f947d030106b609880bf030205ec01880d126ea34f40d6935d039d06b609880bf030205ec01880d126ea34f40d68e5b0216073e0da83ad074646da0e6c5d10bba31520d6d3750a6604c405f817b00620ccc6c581108063073c7318031035a14b41d48e6a835b073473381cf1cc64dd46da8e6920fa0b2a018c1cd1cce00c40e78e6300ea4f449fb8e57061a4dd46da94bd026202fc2408e590b72398402284a107ea23143bb8091002244cc43c8e6509120a442938391268a397c1cb8e5d1c9e05e491481ac8b73073c7318433039e398c84f81cf1cc612342ca93d127ee395c18694bd26ea36d40338031039e398c2938e6501221e64408852d1cd607347338de11cd112060e68e670062073c73193d127ee395c18693751b6a52f4033808f272a457c43f917b07ea3984219931723e2399473686c10dcd0fd602284a12911073637d81cf1cc6148403a93751b6a4f449fb8e57297a02fc24085b9268a396483f8e61008a0734420917b0fa601ec0ad9200839b073c7318521213e109c7c783f51cca39b405f8075090216e49a28e590d8200c469e84b709ae49ac3198e6b03f608047298e51039a420a319c5b50ce63aca30ac1f71ca512069e893f71cae0c34a5e83f51cca02449ba8db50062073c7318521090207cc73445b99cbe080c1038e4f24fa39aa25cc131017e060c0bc83a31cb90fd60e781d5a62e398a018c1cf1cc600c47368517056d00c61fa8e6b27a24fdc72b830d297a4dd46da81d5052e397c0e78e6300ea00c494543f5a7a24fdc72b830d297a4dd46da81d5052e397c0e78e6300ea02fc287851d0a2a399c7368e650662452a0eac1cf1cc604c405f83f503aa05ea1fac1cf1cc604c405f816d030207562da8e6b0a1e14740ea8e6682b70e4409880bf0306056ca4b41e98d5207520e7d3751b6a25540e78e6727a24fdc72b830d26ea36d4a5e8d5303ab) (q (ReplayFast.packedGroup 6 0x128c24f8e3a90b740dc2528e2e83d307a481c47e7a7ea4062382c43308d1168e56c86dd14ed16165df8705174a1cc43f38bb10ba216142d18b7d13e218ac5b88f910b462df41f683ef1d8d1c162c28bbf0fce2ec42d18b7d0e0a0fb45c485e71f211c1639d8585177e1f9c5d8875d177618aca338b888b0b2e243f38bb1118e2e745db88b9177e3d7c7878451043a0fac99380b3026a0d342c2830710b621741368883116a1c1434f48c7976e437457648bb8cd217dc29984af24c522e62d18b7d0fce2ec41118a87177e17442ee9283174922a61f7887e913b0f2429747dd87ca0d5439bc23d0849168e3f38bb107ca168c315889d174a1f743168bab14d22eec5b38bb70d0a1cdc8d58bbf173a2dc42ab83651da2441244ec95712b222747af45a39ebe25644ab85a3174a22761f2873b05de227445488ed07f650fc7469131211922a639d82ef07ca10541189237141522761a883e5083a4c8c11e943e8b4710143f38bb1177e3d7c86e85a3173922568598256911b096c7e845a98caa4ae22d1c5570e6217743a29465115a22ac45a8857219622246bc90af0b52168c334804f03ee061409f80f90f3e474243fc36512bd210e311884290d708ec73848698a4a02fa3f4c5d926791f9e3f487e71d9520c6394931e901b18847b547ed87fe41ca3f3c7e70a961fa67c38b928fcf1f9c381834d1ebd1f9e311895912ae1a04107823f26311f765df85d517111eee34286ac83d307a482247ad8daa3f5a3cec79d0baa4e923cec79d0bb21794645479d9552172c55547959c6e2b2c6468ac30bae33723c9c08f23091dee2e0812117911db67b48f25031638121ebcfb307ae3eea375c6d5164514be297875c8dcf18ac40c42b794161b341f682b68dcb0d9445146c78ca237aa35fc04b08b2285c04f46a78ba2095a350c3490065190e28692e68c7b07dc114463b831637b2319c19313a118560c9925e8c07064444645b9a87e483498c453d8e5e45c2297c41f083a49bc3ad44d58e6a4e6435840118a2e004225cc0611dda11aa245c09b05ce26b2196c32d2529121e5c38b7f08aa2e02242c6ed142502ee2f7886710d220a43e1847f018602ec11443778a32198c2cc847f06ee17ba241d2470eb9120628f84cc881f145433186388787128c361917d113d0ed60c989d1223a497a1d6c1170d410eae28a935687530e9428693ec874f07b402c81ea87470a64884438b87a2187c0a6858d0e4a159c2b4838a87431bb4505436f8dbe1b6c5a4433f8c86070a197c4c725390c9e1418eda86431bb43ad42e98de24a12165c3e706de0e3215bc2c107b10aae1f581ea85470f9c14090c0853b141c281843509a90a5e04c852926ed098610a91de84b350f412c8eb5032a377a12cc18f0312372a103cab71572177455f41f387ca29220f4ce45094238f20eac08b06160b9c8a941cf9e7637c20e0c72b289906b636d8c1e82eb1b6c61941738f3e05020b6c11b24b505a62e58f1082b70d744b088ad20bd04c6230858e818b143c103888a817f0cc49bd40bd81ee0c9a019c3e5084100c607c92b080330f841e1401188564d52007c4f72735001ea188e5d000e0c3415c8e5a800f006401880e726ea36d4003800f26ba143c28880331cd639b472b8297081d003e0039375017a00c4088800f1cca00440ea400f8032393c9ba85170a2a003a05ec00701860064727803101ce033c9ba8db5017e043c085880d1cce394c736850f0066062c7358e570eae234472f40338022398c9ba8db50a1e070473540118032393c01893750a1a146c28c8e6726ba003e73680331cd5001e0b680191c9e004430a801103e61dfc3f78777105203140038e57001e05a472d80bd075e0ed40ad8e63026239540b98e5904c205d20b9c03101ce527a098c03126ba006472780cb019204c469e81cf1cc21ec4734415b80624d7400c8e4f040a39ac9ba81c11b6902f601880110032393c0fe8e51018a001c72b800f02d2396c07380cf26ea36d405f80bd1cb248eca3040bd847a4ca2008c0c5000e395c00780191c9e00c407393751b6a019c89c8005008644fc72a839104b1003e00c8e4f0062039c06793751b6a04c405f8d3d011e024404680bd0006003c72c8e651ca201ec1308777217620043d2860302c6461c34d9252800f031400c8e4f26ea36d40b9877d0f8a39740038405082a394c0fb9178800f4dd46da80bf000e3954126803101ce033c06281730eee44cc1488391002206b472d923b1cb20a4c00c8e4f03d24ca49f281fd1ca1004600c8e4f000e395412681730eee44cc1488e5d018a00c407393751b6a019c0c5815b1ca6222c20a801082e7001c72a93751b6a010c00c803101ce4d8c03d400780324dd46da9363000d0046047808d0022396472882e90521001e01880e7035a396c0b984050ef600c407393751b6a01ec0f98003000d05ce0d68e5b018a0064727803126ea36d40f48007040a07dc7358e5326ba07cc3c0885102e6398ca3693cc82e700c400c8e4f03ee394c9ae82051cd607f472880d1019603249ba8db5026234f49758173053a14f4730429d80c610cc01d90930b6649520b9c0310032393c0fb8e5326ba4dd40b98db483e700c400c8e4f03ee394c9ae80e726ea36d40b991ca800f06b472d80191c9e00c407380d126ea36d4033888b22be44e46e987770fa6) (ReplayFast.packedGroup 6 0x22d444488ad11221a1412484470d3e1b74136811d005a007423489070b2f0d340af4249823a276c36e89071b6e092408e85330a96279c9e180650bd61684336446f82a23dfa1e3c6851e9622b4448844701971a7c36e826d01960f1445b881b115a201408e89bd12ce241c1f38e17131d0e5e1248eac872707ac9c981e68493032c1e6811d13ea032c124811d12ce04744f583930daa3bc21c9c733137a1d0c4568805087e047435a898f07de41643b7921b173109261e88e4a839f174444a415f87d611ba0a6c0b700f9036e14082be81b307ec11440cb839e036c2238ef3023a26f406c80cb043a0534756824907260e5c4b383c71c96057c2ec881713c10f1e0a883e90b1e1c941c44393843a047472385e50726165c4b3439380e601c41dc83ed1f210536779807100de053472383930b8a508c1e38e4b1e8a06c22e2c07100e60e4c1dc83ed029a08744de8ef3023a17144f08a112629165e08e936707de263a0a6c11d0b2e259c0a68e448b2f036c223807300e2220c50240db937a3bcc08e807500e601c406d83b907da073c2cb8809236a2784398821d262520262cb81cf1de600b400e846b202a08eca114597937a036c0e7821d1de60364065802d003a3ab412483971c8e11ac2f29014872f01c403983b907da047403a8397026a054472588090bb2278439f93d6872f01c403983b907da047473791a313c1073e038806f039d036e08e80db13d5073e0d981cf1d590e4e08e89671de601c403781b1026a053472381490476392ca1189d2829b04d47798733029a3b64725415f8e661d1445687f300e601bc1ae837902be3b7a06dc11d1ca6391c9ec896701b60364201811d13c23bcc03a807300e227fc1cb8f351e4a3ce41c98597035227ba1cbc9ff00ea01cc51183971cab16747e249ff80e227fc799859d2015394e779802d003a15dc23590152846394c508ce550bc217545084e5593c2172c4ef49ff80ea01cc0388e5493f327fc4fc89de9cab288c79f45c580e201cc44180750c8e1712357c6850d5d394e323935e9ca308f49de4a5b80c2443a493c92714b5393ea1f852e9c8b01bc03881b09c7b32ac36c8b1e8da31b2c368832b1d712aae1948aaa9c771b6c60b4c1f8dba2be20bac175183d38de39493c90b0e22f264dc401241916e62dc943f1415050e01b80291936050c8604e3189ba2262717c0951ce915d630b861f0ae9381e3a584249bfb362c9f142099e9e004c10446058c0a14a42204dfb8a16137429d91a90141260625989809be7187c2c94df1a0b616426f6c06d0a36457222ec57b009e11722b9c5731bd90aae11d8623055537b62b8803a9bd714442a04de98d02083c33b48698eba19ec43486769bcf15443814de18f9a1d7a66ec25306260b32461c7392866337216ac69305aa1b323c8c18f0f2109562958254834b080c1cb88c30349290e04b8a429bbf02349114dd78b361f626e5c0f300ce0c4428d91389b7f39dc3a04db58e524a4a6c5c5e10bba2c726bfc05708d9354e3ad926f0eb934f60f381f10c3a504266ec04101e2064403d4c9f811e0c2c8af4ab58b2a40cc65385d315690b468148fa7204a406c1688fc499370f149964c95a0662b4464d85e919fd32366468cd50dbe2d72646c6dd251d322e16a8693286906ae0db81aa98e3173c2ad862d10c909ae349826a98ab1b6c6644c478d0a1d362288962853b1d3414e4bbf8ac6162c8da8bb722912eee41b914d22792ede219940c976317744df4baba7be00ec3498dd4974b1b5c5c84b9d803e3ca2218c885102a088c21890e68cf319e47cb4431886219aa0d5c1ab08152e4e1f7836520ba4d9c4b588ad116e06140fd811528b2201440d914520b20f6c20487c3011e0c2c7cf80f705ea18bc1144b8981260c025bec6d50b092dc62e184410b812d9e0319232964702342fa8515245d2bb613e828300750ce607b83391e7a08b240bc563263920262058815102e1fcc457880891031cbc4404acb900a0f7a564c3ef07b52b0e2f2942095733a4c638431586320c547d94ab78dda2b22555c71f0e321c94a624a878256529a524c6d517d9226e0fa889a90d30434434460383ea180a1e1c0450785069618c81a4947303e48e04a2987ca3fea50bc20f2559235e28888d693ab0f9474649b58c464c6a3cec0df0f3926be289940491631364a5146718a1a22c227ec67109f926b61e88c46934f0f2493049a181d2379a4bbc03f200d25860d089d490bf166442f42ef8e760bba0e3c211038d256603794548bf7188c2fd4957822a48b24aac373281124863988f8088f301a423c41a98e5e06a2468c62328491e761fd91608107065c04145cd8f3a1732117c61d045d09863048260917b017c876489b81d608a23ecc1fd1e390c6e1738f1e85a30c6c1688ea2863709340ac91330eee0c6c02483a51c4644b415d8ff285a309340ac87d910661aa4168901511362454811489b849a05643ec88330d520b4480a805d12421f4c3f588510fa20c6c28d806d085e478444d8e231fe603f496f80fb1bd2462c46888bd043e3df2490c6a909d9245602e843509ee11a2468d09d03423be479c804d022a1d9244dc6a9274e1f64419889b0576388a466c0ed1be5084e1099344918f182484848b986561b2498448838e3a269a0f4c1e910b7391424e8499092a38c20f4c1e910b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c243865111c2070c7868a1b0905121e2328e39090e36924b7c88302c20cfc3cb8b2e92cf007439e875d08024c3a19fc01d1216190438b8713067e4c3a39bc7371905220e0b0861d08ca1ba455b83431c72220c4b384871b4a1d3c1f58d94890f38e41a9848706be26f24b3c72b21f1220e3768cad1906328464b86df163e0fac3a782570e26369445a875909ca220a1a1c6ed0c8204741a191d30e3a1cf42af932912e1236e00e80b3264e36dc9e388db03dd221e20482c10666272a383c73d0e0d1ba660b86db181e1b744778af88d4309b4740416192de05844c78c8e82c300744b7888702c21a843748e391bfa0bbc4ef85dd13ee16e42a7835b0e061bb44b349df803a1ba471c82ef13d216e42a7835b0e061bb436c8ca48dd300742a5862111aa1ba434082470b99259e36c8cb091271c7c391836d0f3b0c8485d855e8d4325bc4498161110e25bc3508cad0dba2c92350c5591d921a8436e86eb15c2121492b8aee8d43007431483e50e9e1c4c85f89ed163e1a8436c8cab0dda157c19087590d961e741fe852901ca3b9486146a1803a0f94314874f0e26152c95d8241145619341a48a330d41221600e897906a21bb44b387032142153c2a384f1287e22143654887910e323c4b7898f8dba2c5a443c96f110e224e64e86dd1635221e0b0888712de224c4c78dfd0dba3924650498f931e156476486dd164a2b841af89db83522c824dec69d1d7d263e00e89ed195a2c7c65086d919561bb44c78c970e760bbc1d08759043618ac7ab87030a6632a439790b6931f156412b862d115a22d442b88711112112422388ba92df23bc0b04967803a25f437687130e2a0d3419087590abe1bbc381821b06524772477d06f0e260d340af89cb04b623bc49dc2e11fa20ca43ad48ef803a0fac837834d1382272c38a87130dda0c8437782d30e0623bc3ac492787d602cc9e381ef095e3fba483c3e70e561bb41a687031bc65142449c161112622bc472ce3d0dd71b7437548af803a2354310854b0dda1c0c457864d0c963d5a457c6ed0cfa474c3ac873d26dd224e4498160913b1bb475748938a9602cc831834d1e424e84978488782c2305c60c8c1f182615644438ee9182917fe05985fe910f152c31081c116d6207c54780b3047621ac3268e108e0f00741fc889c860b02cc18244df803a4aec97f8ece856f0ca413484411c49032e94e80cb0abd058615b8c7d18fe303c641816107131b5464341619912320c2ac8c8502c22f2c39e872f0d0a1bb436e8b1520e61d641f6862b07120d7c1518b7e8713224c95e8807095e0f64160929c82c31cbc342836502c10ade71d83890db61cdc64e86ed195232b42428bd30e660d9464787070ab2137c65091050dbe22b458f8805114639cc3418533056e45fc64b44df803a1bb44f683571ede379c2a4943f23a619cc019438987121b6c26f48858e360c8226fce3b191e312426f87378dae32aa26fccad0dda1c1c26f8ca88e0f32b4724870689bf1bb42ac9105115a201442b88710892137c2fb862b0eb21c6c39e855f1c6a2f4a383c5cb1942480c64b46c5803a14bc1fe8e4f06821cda0dcc1b9037644aa2cfc92d0d9512fe01a91c688831c74220860525410e2636d8c9c86a7324c9908cac8687185c32087210e361834362811c84931c9c0a8c01d21150476320875881b7098436540cb8d2224b203acab5192901ce1fc896e80e3190433d406fa85e07c2032c46128d100b600e80b302be0d0c1a98629264e07bc717854720c6130425f9427006a50ba015c12102f500a6a01817a803b032c1ab80cb00e201bca318ef301960f94014801d005603744c7402b8196241c0329429259a41bc2cf4029803a00a406583e1079e109439590828053032c1f0801d005236d4a14402981960f3c06d801d124e279c06585332686087401580290cdd00ae2f385dd13bd00a644388af110a215c882874113de294450e87071f2d0076014801d0c3e433c065401d8052032c4f3801d023a3bcc1e983c9079e3ab44b380651c9617ac399856306ba3fd408e80cb0792259c1e98ead0bd60f3c725858f005650740af89eb1ee64dfa015c0cb07a63ab42f5811d0792259c1e78e4b04da3c2200ec02900e601bc0a8801d0ac600b415f802b0b1e4374498402d81b60474124401d82a200a4065807500e201bc016801d1c8a019412c83e10712239439281e90b1a189423441519de600a49ec89e70052032c039806f023a278415f85d104da054449d93b51e12259a014cef3131e27d409a8029137a279c08e8a1113be2784398910b264926f648380ca80533bcc4c780cb120e3bcc4c789f5026a279c01489bd13be4edc2ee93ff13d6259c39987410db61b5445689db13e6215c85c8bb113c526f603a806f137900a64c780cb005200740aa83e513f308e4212498f8196047472383d307920f3c756896712761794399813b141e263a4fac07100de06c403a807100de096447289bda7fe07a2483c3e522c9220e31591e6901314cc85b466d8aae1b922e2c5d122fd036e065807300de0d2c06d45a18c2e1d3a1e3c6191cf90e5e286847e849327ac36e937e8197032c08e89ee81973bcc065811d13d5032e1cb8249078e032a237c3ef1fbe4162065cf4b115a2244342846f0b42032a237c11d08de1b6c4ed45a19d9227e2124c6db1e96) (ReplayFast.packedGroup 6 0x1b7475a8b129d8f2ffc57bc6dd15ed0a4e02687fb06ba262c1494eb594ee2bdc5a188a91609362e9fc8d8b0bce2cda54ec5ed15393ace22690fd089233da567c5ed0baa2b3a717c2810b2d2a762ea8a9c919b022c46646598cb238ba4afc15d1ea2257a758cce102ba2b1a757ca0b0cb22c5a3b5c2410c464ba40918eba8d1b111c33d4293826e0a4a18cd2dd25c10a4e3fd815d12be0e7c126831905261f443b2868d0aba1daa717c73b1c5d239e0be896d0ad2239a756c5cb0aae3e32753cb510ba22cfa74ec5230a4a1d62749c7310e662fb2747c65b24853a360e583029d0b1ccc3978bfc9cfb1f3c5998bc09cef30c43168c2c8cdb2ed45b28ba316de2e6c344866c918717d44614e7587d602bc1934e718e7603949578e70941f0f9417785b9019a08f45074e718cb616fa736d20d151e282a5f7c72f17dd39ae56c86d914e9327696b8c9c9cd339a457a86d515ed39a636c86dd17fd399e02f803a97df1cc43998bee9ccb350403a4279a0ba22dc40d88ab0ff61ccc1f78d751dea516c20482c904f208948554e638c4a413a655ccab16a139862ea85e119bd397e1638d74930304ec4c04e5d8e660d747424e5b82be3c4a72cc5ed0bc22b1272bc0df201d394e2ad82fc9ca30dac1c34e4f8c960392056c0ad0a05392e10c83c09c930ffc37a90729c8f15cc3064127824e50aa630c3e927b5315e2ee85cb197907360e68c610b96315a722ce231df206447be4e3d8a9e151c0724e3b8e7a1004326875c9c6f207c5c84dfd96721b7c65a4db78aae4e426cac6d916b1335e36b8aba995b1b6c36a8cd696bf1b7436a8b5e99571b7c6654ca58dbe32fa64ecad30bba2b125a9c6dd16a5323e1f2918e8ca7340c59f8c2d254e2e8a1d3c3a7016a3aea2b5c56b0ca5320e36586cd099a305e01c82d884d309a43674b259fb2329258fc3e527552c6e39485650e4d2c660298590960f0ffc0724ae1992e172c64747ad8f5a2b8257cc21b01c901ce1e5807290d3191c4344aef828a3062570d267162125564aa83bc955f152c0af90631b6e018c7ea4a6d888e04d42c748db8c52236a52dd0db0b09276e0c29004924f08ec45748bba33a1f62457c54b0c421a0244ac3eb0dd702cc31481ec8dd3296c059806e8dcf0904019467b8c52249a1adc35b21a5058633d87ff02c119ee33d8cad02c21b7486e8b248cf738ec0b086e70cf61b7486e8d950dd62b8457c832f06be2c6c8708b190ab6276a33dc6e71c76058460b8b8706be1ba458f86df0db2320c65588af0dda0cbc6508c9d0296438464b867b0ba21cc4353855b0c5a06dc44a88ad116a228c10e887111121a0c0f388bb122a1b2a374d0dd02c11b9e37381610dd2437453646e98dba2aba373ce371c76060c0b090dd0dce1ba46fe86dd164a17ac58e46e995de1b745838b25163a1ba457c4aef989232b46508c170dd3088c77a46e782c243740c186e71bfa01d436e86eb07422c1c59286e916391b9e37386dd0dd62c1c5778b25163a1bb483986e987da383a373cc49195a2f4c6508b87163e305c39e822308621b643f98cab0f9e1ba417986e69c7731fc0b04e3782c21ca43cb8e371b2a22bc37542b786421d6415b80ca9c6f05843948797163e1b7c36c8c83115e32aa71ac9ed060138bea0b8c129c2326f42c6486990d21d626feccad1dfa32826f8c3af057d378e32c80e480df189c8fa858d0ad201ba607c417181d37266e48de309ba136474e4de3a022139c74f4dc99d42408427090129aa70fe46af8b1680df01bc0f74a5b8c4e47d42c685930ad2159c2348a5b00ba01ba654c8011d753256325864d07f6286a644c26d11a1321e6568aaf0bb2325a642cb3321b609b460fc13511a1296e52d846891a34c9c7ac815e860b0fac182467b983e32b21c9c62711a235040a5823b128e1a0433d805d09f6234c1c94c7f8c4e1ca487c45b985de16e260fcca1192e460c64e44878c46121a00ec01d1c6d306600e8df0948700745214c13803a393a2b9c01d0ae521a600e8868975700745d548bd803a22f2607c01d1aa52bb600e8aec84270074109452f803a14ba5e5c01d1ead0e2e00e838a859700741654297803a0a5a174c01d05d116e600e85b8976300748a54b99803a4cda474c01d11d104ce00e8132817f007405f4b7f803a40fa5b5c01d1f150d0600e8340962f0074a1f4ab5803a511246ec01d11b92a3e00e931894a300749374a45803a48aa519c01d1d1d280e00e8a02944700749874545803a151250ec01d27bd286e00e93b89423007491b4a0f803a4b424ffc01d148927de00e91f893eb00749bc49f3803a4d124f7c01d1b91211e00e884693db007497a49eb803a4c422fdc01d0bf527a600e92fe93cf007484c49e3803a4a2a4f0c01d2519277e00e920e869300741a440e5803a039201dc01d007526f600e905a931f136485b496f855e1c0a44ac62d1129121e00e936082c3058424388ef11ca0cbe37684c7065e5054134871b0e6f0ca4190438987121cda243c161090e23841c4873711c300741f2861d0dda25f43a787130e2a16a419087590d9650fc304835b047a40747288ebb21ea1c0a19fc3e50c3a0cfc3a748838dda474c3ac871d0e361cf430793290abd1ba637691d30eb20fb439e936717a50e2636d8388890f220c59781610dd2220c4b787370c3a07041f5874f0e2e)) (q (ReplayFast.packedGroup 6 0x22dc40d88ad100a14dc140815f1c2e25b229bc3eb0e660dfc3a088ad0fe61614599826d0a6d14f61bf8c77069a0fac63d853d0502057c78a453d8b0a14dc1ae826d0a790b1e60382c716150dfe2b6837f0b033b24597437f8e661d0445687f30ada0dfc36a86d91ea60dec53a456d82c61604165c1c105de0fac140834d060e25d4395906f1cea4f6c05481e50596154c736856d0e060cc473845818daa1c241f583d50a6e09b421f858117491c261bf86d50e120a041a68e5a8e131ccc3a088ad0fe62a841bd8b788a6f0f540be437f8a6e3dd41bf828107ce14dc3958e9920ba22dc40d86d5158a1c249ed8ce68e13088c20683330fd51a1e31188688a6f0dfc29b905d115a201486e816325fa1b5438485a31cbe0fbc7078b508a6f43743d6437f86fe14dc7ba465b98b22c2c7a38b748a6f0dfc0b187ad0e661d0445b881b115a20143f986d51ec6436c09a8e6f0e1214dc2d1c6d9160514de72f83ef21ce2d421bfc7330e8222dc40d88ad0fe60dfc74c86d517362ccc86d826d026a23447a0437f86fe14dc36a83eb07aa16063998741115a20141a6817d139609b4160843f20b22dba29bc6d519ae0dfc36a83d50e520fac3998741116a22240be826d087e2e1c5c8908f27b62eb21fbc65b1bc50dfe0b183f706fe2a8436d8a9887ef158c1f587330e8222b43f983d5119e05f46b2826d04fa1b545bc8ee1026a04c4501437f9e460fac1ea817d04da158c3998741116a22244598839115a1fcc36a8c4916f23b8409a858f1cde111c6378537209a0644256417d869a260a0b1c58102c60fdc5ff86db17be38bc57b416397de0fdc0b1817d1eea0dfc2d18bef0e823f9445590cb0ff60574479816108f62b721bfc7410d0e22b20bec58105020f9c5f783f702c61d0445688b7100a206c4af817d1c2e30ba0bec16307ee0dfc5f78741115a215c0be8ab31d062b620bec16307ee16045f7874112be22ac3fd88a902ba05f21bfcbef0e8222ac86587fb1166223c6768ac719c232446788eb108f60dfc3dd417d850225b4182815f02fa0ae479c496d98761b6c611495f915a2fbc62e868798f6319c63b86850aae1b94606458187ee058c2c08ec70b0a1ccc3a088ad0fe62c4c336cced06f62b622c0c3f70b0a058c5f78741115a215c3368be717aa2a345f88bff0276155c22885808cdb0f541a683f70b0a0d7475f826d07d6260a1fbc68717de1d0445683f702c639a41408857069a203c33686d517da43f40af8bdc901f1b545e9468782c60fdc34347d596ca207c54546878cda1b545b28f89151519b636a8be4872b155c399839487ef19b43ea83f720ba22ac86587fb1166223c45688050e66058436a8ad70d0e0a42336c66d07ce0d3414083f720ba22dc40d88ad100a385c0af87d38daa1b5c610466d8faa0fdc82e88ad0e66058c40786d50cda39743e9480f82c60f546cc87d507d6419c1ea8465202a0e2436a844d1c6e2aea0bec17d02fe00d406f82e08fab058c7ba87d502c60a041a687eb82be3d023eac16307aa1b54562836319bd1f4e82e88ad100a1c2653a870915291b8e07c89da87ef0fdc36a8bc687ef2dec0b18bc50e8222ac86588b3111e0fdc54d8aa3152e1a1e2ab83958d123b3423d86b1072a23ca1fbc163178a05743a088ab21961fec1fb88f31de611ec63243f782ba316462d8c430d0e11ec7c0837f92be16b43708c6c86c70d8c4e187e886c71fa41b0c17f12da082c72242938e563182148cb3f0e1230b2110ceb516b5058e0b0829318fe2a941bf8e6907aa2fbc3a08f2d0442058c5e386db11de2f0a110d3470daa513c5f6416385c61a2431388ab219622cc44788ad0fe63fc4451939106c60d84524847b124243dc35885ab0dc6081414887d50fa6425c40787eb02c60fdc3b78f9104420cea1bfcaa5052631fc2c2898517de1d0445687f311223b1c9b28bff0db62f7c73a834d02be09b413e837f0d3e26f45364aa585262ff436a8c028527437447290dd17de1d044558c3f154a31fc1498b0d154a1a245f78f8108f61d044558d010d122fbc3a088ab1ef6155431390eb1cfd340637090cb0ff629ec0ae895f0b5a31b61f6862b0ebd2c3636c8b0c987f31fc6368d010d1243743138bef0e8222ac3fd88ad0fe6341c36a8c3f150a22a45b74d078daa1b6459f4d0198da437436a8d9498db43745f78741162622ac3fd8ad91a0622a461d4c658daa31225bdc6d518c50a4e2768b7b15460a4c6324aa597de1d0445590cb154a319c63d847b0b5616b42aa855b0c5631b49e081c3276212240bd8f48987f436c7bd81350aaa163256bcad71a0222a461c498385fe0c1c82b898295bb341c56e88a9187d0a4e78482931cfd3bf636a8a8a9de71b5463a4ef18bda3ea246ec0e311b91b4e07486d290d31cec434402d87d600b20a1c3e9028537ae07d8dea863703a418d416b8a1e05aa4cec0f913393b3e07c8ece8c8703c432141278b0e049a772c54b210d285e0868a16950f0ec454341318ace04c24bfc11f12fd3b6e186912c8faf01ac3eb4a1187ca28420eac0ed03a93b4608d90fa91bb035c46e46d380961b4a47ac20111e9255e02089568753126c1d4448b8666122a207c1fb081d0eb60ca83ac82e303dc0b8403183f600c20b5c1fb02d52676286899c9d9f07ec8ec4d8b9b164f8a75ac46f18752c4e3a388ab0ff6) (q (ReplayFast.packedGroup 6 0xfc003445781e208b21b3c7e706ce4fa4710444b889617a42e78ad088972b542eb8cfe873b0e7471084991c390e7624e8db887131b54600422f845e40521b3d3ef0926386a18fc6d516a10b2604980990a010aae80a8e9b056a3e3c117ce23092e406a110c5ed0baa2b320b4c5650a7a10d4309416382be0c1418f94c482930b24a00413f8e7a1d72057c0af027e05245ef80af027e23bc7634149815e04fc36d8bfe827f058c057813f124e14da09fc1491d9204fa0a4c169015e088436a8148844305a409f80af0e8e22b445b87f310361b547348bc717f22d945f28ee913a61c3c09a8c8906f105a605790dd1cd105267c18be4827f14dc057c13f0b02052409f80af02c616140c1843f0e661d0c45b881b115a201411087330e8622b440288ab0ff60d74881843f009a262c36e827112462c141f78ac920b2516c3b7839d21ca0c2c16688970fbe1a144bf9390829304fc3d640718c2e01c209fc8ef02c602bc1c487330e8622b43f98149100a04fc15581b71592308c1c487330e8622b44028163027e02bc3f98149055606dc56486db187504fe0b1813f21c2165405783890e661d0c45688ab0ff620141718183045e333465b85dd02d2308a117c0af1fba058c09f90e10b2a1ccc1c4874311561fec456880505c602bc0c18fa30db6177461d816986ca0fbc564905928b625ac45d8cdc829304d40a48a5a827f15ac3998743115a215c0578163030605a45048cd31982315c5038557215e115c22586971d5a04fc1b388a282d31ccc3a188ad10ae15ac05781690db6340c99281350bba42bc45a888907d6058c27285c50cd2331c315861d045e1d3c389848282d333f40b48d168ad702bc86e8fa2871302bc1c488ef18a50e2605786db18ed0db64df8449026a1a32057c6b91d92058c05786b9124e43841b6856b0e661d0c45587fb115a20143f985950daa1b647b18f7516a22c0c1ae90db0bba0fbc5648ef507121c241ce456b91de1ae21b6c7ad02c626b42b5436986da0da2327c56328d115ae3d68163015e1ae487089270ad61b546378c6b1dd631622b5c3eb0f761ccc2b5864f108e057c1368743115a1fcc36a8b3316f11ae659786b9015e1f4c0b147bb812e024c3dd47d387d6188c4b488688f7735ac18146b982c602bc87086b91e6217747a046b98d722cba384c5591f3d1ba61f686e58e761d7235ed0250e023fca35cc163135a0fac793905d116e206c45688050dae1b545c8843f04da385c3e9465b9ade211c94480e487131ccc32d40af815e3b241c4465b9aea1af437243698e3e3f44555875a86cf0da41b392588bff17fc2f085d5172d17fe5c185cb170104fe42b87330aae35e44518369027d0e562ad8f7a85231a2463840af852202bc1c5c6d504f3398457040af84f20a443998743115a215c05786d517463d4c5cd8b8721fa2e441a68aae815f1b6439980af0e8622b43f986d5052222dc40d88ab219622cc4478389190a3dd44728b3f072a2d621c4c6d70e661d0c36a82911156432c459888f1e820e2465f839519a109e636a829104f22eb45d18b9b0aae1b5c7a98ee9172109e636a82910e6602bc3a188b7103622b440287f306ba10fc13686d907163dd45a88b3f0aae2c0c766827887171b5c1f58c851c2e30821bdcbcb0e050b1e1638cfb0bce325a163c5d502c10a46057816307261ccc1638743115a20140b086d50db20a447538b51160635d413c86b90d7a2482163c3eb02961ba20e6d0f718e902be0b181cd047602bc16387330aee31143a088ad10ae0dec9938b0d0e661d0445590cb1166223c63286d5072a31d21bdc5770daa17fa163c13502921ccc3a188ad0fe60dea057c1cd0c46058c11d87330e12196c1f481eb036e02bc1c58c450e82301c16388ad06ca2b2a1c5c3e912d20e2a32dc163039a196c1c98c448cb71ccc38480af0e8222b43f983930cb502be11d93270f7608ec31183eb03e202bc9938d411d12251a3ddc2cb18b11c2639981350296052476c8b74839b073455c45ff98b217966318c4921fa3142165c6db1899073639982cb039a1d0445681631e4e179438483e90daa316463185570bfe3dc2384c7330e8222b43f986d516f22ccc7b8826d0059179642b8135029239fc5ba932516ed14f62b28fa103310b2e86e8f7082c7058c165853d231a2a3229ec2cb02c64ebc38482cb0a7a058c5678ab28a7b058c2f285ed0596324429e870985961ccc2b1862718fe16342c281351db114f60b185ed0bb23264165c2cb1dfa058c2f682cb101d14de36a8fae85970b2c29b86d90daa29d229bc1630bda0b2c472437b8daa436c5bc42cb8a6e0b2c1bd453782c60dec63f90c686f7058c1bd853d0a6e27f454045378a6e0dec3998743115a1fcc45b881b190a1b5466b453d8c4e15b429e466d8daa2a122b6c7290f2d14f629e9043150514f63998743115a1fcc86d813514ca40ca29bc16306f6238c86e8a9b154e17743438a9e86f7058c2f6816082c70dec0b18bff1cd20d341bd81630a6e0a040af8fe88a6f0dec0b18a8d0b0a207c86e8be685971cac3cb416386f639a429b82cb02c514de29b837b1cd114de1bd90dd0daa1f545f243a988520ea21bfd0c51e0d0dee29b85810a6e1ccc1bf8741115a1fcc0b1858521b604d46fc837b1e8e19b21bdca7706f62cea29bc53d07d60d34399837f0e82) (ReplayFast.packedGroup 6 0x4bcca0a82150de20ba471e80ac94231b5458246df88a21b7a507d26912611106390844094171bb49014a0988f640e2503ce3b0e7a0ba43ac90730c962c1a4fed0d11e950f461e8855e851b1a0c146415381be0ca40a9489388a2224a4dfc6dd0db62b8a46dc9ff1c690d161aa8345143e03920b4c61902d11a461f588da8bd71a442f540658ace01920dcc08d03711b161f186c48cb30f4c32c49b99cca38e24d6c143249d26161008b22914303e4450495b8de6284233cc5dd0cf1125e24b8da4920f07c40919410874f040c98683a70042504247fc9b92669238e7a187588fa7355c23f43e187c21f4a45dc3310841228e04a80990c210dbe1b786dd25a9224e2f0941e8ff3291472347d581de37ea3e6cef716491e7639e83208883110436543a78482188c1f283a68ed70904311876b19510f2e6348e3904720f2c4ad452f87f21cf42974795a7ce2cda0d8c1b10bce41023b9cac125350ce6187840706711cde18991ea83632e842ea8b84830306d40d8820b030105661268edb02b11b7e2f084488d9f1b6c36e8af08c032bd436f8bdc871b0e3459f45df806e00d43ea86cd09024e1c16c459f8db62ca22c0c0a91da90c7e18f8b54889b1134866456f8e621fe22a3c401160d0f0674a83c089fb033481643d18d221bb41e8929c89e31494291875e89bf0d4c80a44b399aa344c2598d1e89931d543ab84de888b424c96943e9a72e24ea1f3cccf1972177c55f43c58e660d943b9438d8dba32921c2c6ed253a1b2c38d817c82873b240a1437b8dda25f471e837a83830d646f3417d874a1cdc1b54143838205f40a142a38192021a0bec3e9054605f21c1cce319e611ec6494353889e0d4a1b5c6ed06d60c820a3c14700750dfe2b7837e86d33a3c5e541c186d20f1415982b9070607040f2830686d30e1415983c507ce2f341b4838c888749a421c8694878b0e142c043a5a0ca44443ad4387841a1d721c2c2b90566050c47f838503ca07021c2c14305720acc47f80a90e560f9c9ed838d0e46070437686cb09e21c0a0a1c14319190a0636686cf0d2213320a1c281028600641518907015d0a060a182a30e56006405783e727b60a040e086ed069a2f34381830705a6458c27e84030ebd0dae94a87588687010c1d242938ea2167a142ce3d09fd050e7648143165d09fe323911282a70ba436641478ae611120a1c29306d61cac39e897d028e09fc142814302a5051e0a38e510527006405786ed070e25bc142827f12fa051c3958343052626f41e28db50a8e0e1439d8a0b08e6389483b929c878b0adc4c184430e36238c21a84c90abe4c743ca4293828e006405783c5070e1bb44b78285052613142a5854f08d605843f5936918d208ba149c34304fe1cac15b898308861c6c47184c90abe0a4c3ca434384fe1bb400c872b06860cbc3ce83850e9e1f342af929d0e3618043ac47cd8dda25bc9b890bb019e4f748e9479d91264caa1c3c019015e051c449838688871bb422189830e061c6ca0c855e878b051c70a8019015e051c13f83c51b79151e376854b0a8e1e542af871b064249ec3ac4795a6e242ec06f865d23a5110e4c1848111750f4649684cd0ebe03843e643c58e3e1c8c3ce42d78442321a0a9c1510076110c3ea414780320f1405783d1028e1bb400c872b0686187c3a7897f0706260c38e871b0b22157c36592692832309a0a3c019078a02bc4be83d10e56054c15b81471d79054e0a983c512fa1bb400c872b0f2a36d431283830b261634231871d0ad226f434683210eb20b5c94a47958dda260c38d82b90e061bbc8b185530cba033c6f04381807212020a9d1ab070647d20a3c5630e560e040a3815302a23c1a1e8c019078a02bc1e8872b05660a4c76482b70f2a2fbc3a288ad10ae0fa498289830e3e0e3409a88a2856f1bb439d8ab7056d260e37682b692ff152c9fd496986ca0fbc4b5495f92d2257a4bac6db0dba2cb24b6c6dd0db62cc24b4cf2f19b5257e7978d1e86df0dbc662494b8db61b7458448a39146132a493d41303d523fe1f3830687130e2460248fb85d20dea479c6dd1b151fae98b87eb0072238a475d2c100e9239684e8da30d0105f614089ad02f9176e9f88caf0bb5228e4df8d7906de32ea265cdfd0db61b74593444589961112227c44f114633ba471c6910fa922ee38d87d4915323fc47d48a3889a114466a444f889e114465c48978dba29e2407d0351c5a126c81847eba13e47c498b80e304d11f569fe86ca8d2f28b456d45eb8dee1a5a1e7c5eb0bba23aa155c6dd1a25006615580190faa4d0a155c3cf05561fac4bc8a0e8fd70f3c1558027141d1f560ee894a8fa7339c2268cca87c3113c2288cb2871f29c459e85e314f10aae3e983cf05560f841c782ad0faa10923f3c1af25bd1f5611c8ab08fa70aac84e93428e1334f421046b99c32400424d8ffc8557252c15586270c521192155c94b0d72189c31189450f2a0f3c15581608d730f841e7838f03ba4d0a1cec39d0e11112e35c8e0480eb01d4819844a8f5b3f140c78f248edf52a446280e91d411c2680d8ee71c451ae67df849b1f851a5e26486ca8d1b1b34367809902a1175e7018fad09363eaa2e2c06108d515ae23281e889e313c4625453d81d6449a175cf931d160bac7d9453787f62dfa272d39f1a1233d42e48cb0890742bc56640078082)))) (q (q (ReplayFast.packedGroup 6 0x2cc1f5932703de08740d54927924e23bc4fc8cd8924f249c5b04a0387ca44624fcc6db1a39249e36e8d1c82ef158c0bb8e78901f03c4894456b8ad6058214dc80f124e0a6a4efc6091259271e2918af892eb2a144aac6db14fd1abe39786af1e9524c60479298924f129424e902e854b0aec71386a9054a381247ac1170bea23d2480c14f1379001e24d80068baf175c70084a5093237fa151c01f05451dd608a8774800f001c03e48fb82f628cc0bc412f8e4e424c09788e891e703e42a0485b80da0244289915e8fb70c343b847cb824210e445e4785807a02ba35ec97519550a1e12d8143050d0f4e1e9932289ff12247c7934709fd14662d885b72125137e06780cd080512e60768c9e88d7142c26c915488d316d499843af8f4a20a42d285191dae24d21c1c04500fa05bc0788f6c853738a424c8e2a847f13f49ee422f819e4a5a0eac259041605ec0108037025a11a4235406b853607548198fc507061cf411f81611c463f140358e490da2406c117849b0d7a4094199830d01e61bec15f8759205224c44f3851b0d520b8c7be84ed0f96454a1c1c39125be0aec15a8ea31fe61f6c7d341d58e7a08fc14d838300ea3f1403586d120360ebc96f8da300a6427404381071d4640947be8ff3274214343e5893b03aa3f9a1d7c73d0da2392403a8161045e1e1486e84b887071cf414d80751b323be40a886d120364bb41c1429b8536137c8198d990552388c39e81610da208bc80d849b204a1bec8398759075e100429184391c7a19742328fb723e9137e03a885b21ba23bc26f485b85360a64154878580ea1cf4368901b02c2388c16c8fe7045e126c49886bd204a3e9c172830b246a010c3c28ea28da34cbc9b9875889bf119426f438387061b4456f847b1779210e1b990c8906b2c448df8b5082a31c740a8452f879214ba3e5c1f703ea3ce44e48f5c8f2b021c14a8b188ddf19743ac444d88f61132297c3e50a5d1b7e1868df68da343545c5465981ca0ba479082688c1b0dc4306426b86e20a64849939704d50546390872512a9051e1e3814f028a05440a345e38bc64faa0bbc1771755164e0328a0308c6053c2c94469a4e211a42c7463b8b92155c39a89628c1b09f464545518e7a260a281c4c104d10cfe19f80e4897b154405584bc87470dc41d144c58c4a2efa256c4011c790eeea078e410775129e15d82b502bd12368b18b7e88a71bb49d083210eb2086c71e43bd812e2e2211fc03506e20a641de41a991de06a42a58143007a02bc0b086ed0a6618a4197838520ee13cc11f83d51de240a475186bd202a1b7418884530f0908fe01e80af02fa06a41c284f3065e41dc2a581610dda14cc0c18a05091a1c0411f448d8352152c479417d8e3a1c840be423f8e8e22d444488b3107222b442b88050fe6050c36e860d0dbe29848cb87cf009a1a743ca84a7095a19a4337883503f63a5c6e58eaa836308cc11f84c4835300f405781a911aa4e841a38486835318ec24681a90a0605820d4c14321c235040d88bcf0aaa1b741ae81a9164217545a0463b91e61232262c1df1202026426088fa891b00f405793a10dda0da4262896f057212321b4d3a10dda0bbc4be83688a6f09f41418aef15d9140e2f685e70dba29ca0e2c7290aca131c4678973147607140a894150ea21b4201ec143007911060598e810c520f94421942c88431594209433f81c6130419f826888271954a21433f8982149493141e9937a092201ec7ff03d200f419f885b024718a44bc83e5217e41c405993271d76048c20985030841104ea0894150eae28ea19fc3e50c523a444bc833f181e104a19fc9cb067e057a209c3e50c5202cc9938ebb02461f2c0f5c34b088100f61f281e90c5200f411c9335047a08c41ab8a8f1d2214dc3ad403d93f207a401e83fd068a14241aa84131abe18a41f284050e9e42fc7488d61145a0e9415282bb055e360c6bd8d2d1ae2023c18980432276353c0f58183244e07ec0fa8d9b1ab2196499841eba482249a01ec44103d227e46af83e50c523a441fe83fb0dde10940f5874f007a02ac5bf403d8c520f94202828b1d76048c4e38155007a431c69b8d550c7635a2281ce910eba1d6c10a832513be2004304850293f30f948c8485b87ca18a411c9335108708f411880b306963a044e582d301ca13049e39063156a13147ca47cba85a05540119426892f125c6d546df95fa1b7c57f46ef83d20904406854b06ae3dbc3ab86e6840f2b0c10345df869609044cd88430dce01c464a444187ca0f4c4fc41eba3761f2c0f5433f84b624ea0f4c7ff08820cfc50f894502c211940f485df0dde1ccc5be86d518d21d0445688571e2e114436d93eb15791bbe36a8fec8bbf0d5c52d84c987fa0fec58b8b7f0e361bba220c33f08822cba0f4c35707ca463c51484211cda08c44ad875f27ba4cbc15e81e888830d5c4a288e10dda4e84220816122c6119463487eb09920fec2ef89830e361bbc64145df8e261c5442d87590bbe4a8c85244c989e2453a19fc3570dce0ff41fd899b067e1324421433f867e0ff41d3c76b07f6266c1d3848694b71f74524c2b313a9216e38a8d991b561bbc15e855310b505f60be855e945b0ba453e40bf817e27fc36640ad87c602b2378c4470d3d183657286df15cd123624682d1854a0b42056c61b098e436438b87150c1a) (ReplayFast.packedGroup 6 0x3f0c0648d7b05f23ef402b84b909ae13747e084350c0a265c71f89df0be63d6c0fa87ab0e7206fc76981130236092479285b7033a3a523d5c7bd10a228e225cc01d1f8614340828f6901fa3a2c7e28607019a2674426884b22b645a46dd8ed30756002423f85950b3a3c940ce802a875703f4745834381ce027a17cc1051ed203f4745801d1f86039c273804b133a4d2442541b59f6a3e4c0da91b1106d097e7ad82559c9a3f0205ec0fd1c0a3efc30380e7008a01f43bb878122f6214400e8fc3105219c42ca80ff1ed204047da850d00da181c07389370a823f0432f82611eb602340fa8171017a3eec3ab8fc882d7181c00e8fc301ce4d344bb4003800600747e18fc7025319847e240039f8e097c7df80031d1605ac7b48105002602147e04013820a381401f8013003a3f0c28786071c26042c7da81051c0a022c036801d1f86143c30380e701a203340648d7b09ae139c0c88f2b1f7a3ecc21a91430616133c35a82550fbe459c3f1917b23723fac4d081b504023c940c180631eb604a447d425585ce0c2c03682cd2666092c7c988e914c612e410082051eb604a4792416b811601b400e8fc30c0e2284009801d1f86143c303816b1c0a041c7da830b1f661e64426884b22b620fc8b482551f8210bc26e878f075612d42d282879eb617cc0e38f2484ab00747e180e7019e1b240c888371f264c2417180a28323135c2738255086a3ef20b5c01d1f86143c30380e702d62134274853a82d700fc303917b14e5004e7e480131f6a041c702810b1ed2181c00e8fc3019a3704426884922f621e44d0816b03061db40c8859514d9004e045806d003a3f0c287860701ce03440668d7b062237ac450884d109621247b4917b22d2222c0628ddf020a06d41028fbb1eb638140428f25007e26847e08129013e060c26b84e702f227247de83b723b6424c474400384be3efc7e380031f8203f4702801d1f863f1c303828700263ef2143c50f008a4d2a009cfc1012203fc7b481011f6a01b400e8fc30c0e004c7d9830b1141004e02e80fd003a3f0c00981b505f20a1a0dace0506863e4a001c00300271e044288012800700747e1850f0c0e039c00185408027181c00e8fc30a1e06d2001c0ff1ed203f4702806d003a3f0c287860701ce2134424915b0f5600c40018ddf0026060c3b68f5b08fe16544e447ab82023ed4068831106163f247d986c913ca133c01c87aa93cb03f4702801d14e23f0a12fc01d1f863f1c28789e504be3f0421d8a791d1603f40808e051f6a0c4418587991f923ecc426825522f629c627b8a7094f33f1c00e8fc30a1e29e43c688510f3129e67e389e504be3f0421d80c914f2381408381051f6a3da4188830b1f923ecc12a86c909ae42b441b8dbb0c363e4c76990f104b6399a53cc01d1f86143c3038799109a298e8bd897684bf00747e1850f0c0e298c426884b22f645a412f8fb50202042c0838e8b1ed2381401f8a73913e3f1212fc01d1f860c445398e8b1b9e097c7de4a7381fa38147e4801d1f86492c538c3f51f79298e303801d1f86039c29d84dd1d160404a428fb493cb00747e18fc70a1e003474580fd01fe1e647028f69003a3f0c30380e700061f560cb8fc48007019c426884922f600c4001807c8f33181c00e8fc3036b039c2a0400d803a3f0c7e3850f0c0e039c045800d1e4a01a4102888b0f322124408853b09ae13747e085c30be618e403fc59b1f89003600e8fc31f8e143c30380e701a2033c064800d1ed2041490e8e051f6a00fc531807e810b381401f801d1f86143c3038084801b022c00e8fc31f8e143c30380cf036a16544f2881d0062019c000800d1c0a041c7da84891f8213743ea84b705c60bc417386b51f264c247d949e58c0e00747e180e7109214ec26e891d89123f020dacfc703f6022c00e8fc30a1e181c073891d111648bc42485f30a76135c26e81b4923b0874303801d0cfe2792303c01d1f863f1424f8fbd093214767df825f81a241f20dac5c31f81043e251849d1f7a492c7df401d803a017e37d8fc8803b3f1400e8fbd021e3ed418881091c0a019c0818e8b007e022c0868f6901ce128c44f877700be3f1c28e81fb1115017e073810f0212040c745810d1ed200747de8e05007e128c44f81b50ef245a47da825f1eb60c6c04e83ad1f660b8c769805f050d097e3bc91690eee00747de810f1f6a0c440848e0500ce040c745803f011604347b480e704be222c0fb8f25013e13847e085198c12071a12fc51b0a2e3efc98b8fc0836b1de48b481b51f6900760878fb506220424702806702063a2c01f808b021a3da40738d7b20fe3efc28d8fc5093a227c3bb8779105205c444591691f7607ec0fa81f71f8e3d6c792801d036b46847c9401d8252042408680c9003a06d470489c90e7e0ec428c8b98803b04a4064801d0b2a16dc2d8847f084e22f200ec1290212043406680c9123a2a1c1db8b990872097c849801d0c0e12fa536c02b1da5296e7b48e050eda064491f8ed2910f137c4f941ef83de0b0477746eb86be1d1c4c48ebf110e22da1efd1970fe245cc1af83eb060a057c160833307be3a940db821d0dd522360af888d139517262e493f2946727cc521875a93f3061c3b943bf943a0efa168c2b905a1221e136881b183d06ae0d58135232e1fc43f99173102a221c93a41ab8c52)) (q (ReplayFast.packedGroup 6 0x1f1a062c01d1f8600a47e3850f0006039c06680fd020203fc7028fb51ed2019c3328083017a3eec2118407061e3b3c3df80c50cfe273205ec12b03f62a1c1d8859502f218e40c188110f8e08a2041c01d1f8600a47e380ff1ed2199407e80e71e4a1db431e87c322f604ba014c0291f7a000c04181b51ed20494303801d1f86039c05e810701fa3ed474584e71b9e1e243c687c510a2235c7e487571f76101c11586671f8902f605e8f5b00523ef40018083036a3da40928607003a3f0c0738e0504ce0e0c0228dc50eee1df41138e8b0f661f1408082291f6a197c20384fd1f7617cc54381bf02363c9205ec0291f7a000c04181b51ed2049438f87250c0e00747e180e7019e35ec0648e0504ce019c1c18dc522f63a2c08080bd015202ac7da8eb91fc23ecc7e0850b193d03260148fbd036a3da4303801d1f86039c08380fd1f6a3a2c2738dcf032e1e2c3c687ef10a2235c7e487571f76101c91240299f8a00a40898e0501fa3a2c0018083036a3da4092801d1f8627443e3885102d6032421984351f7e3f0426e899c82d700747e18029036a3da40018083024a199c0898e0501fa3a2c0838fb5032e382a092c1f903ee3eec5438f24819303f474580030e3e1c940648d7b0092011c7c98ed3024a2562014c1b51ed2020c00187230e3e03346bd8183031a00a47924113836a3da400e8fc300ee099c0b58f2503ee044c7e241719f8202440b8416b8006020c5438fbb036a05ac7b44267836a020c00187230e3e03346bd818300521db20dac08300061c8c38f80cd1af6041470281b50192034406789f51f6a03344f68e8b020a38143038197114d08de17182f105ce3e4c7d9825d05b106d60c180290f59065e001871f0e4a033c6bd82e305ce065a041c01d1f8616540418fbd046e099c702816f0eee1df441487a50f8a19c47df85b51f8a3c940da87d91f763d6c11a82031da60be4180c1c91ed10be63338de484cf08dc0418fbd003a3f0c07380fd020a099c7458f691f7e16d47e28f250cce0be43c487c50c7908de11b81051ed2099c7df85b51f8a0634792426781063ef407e8e8b009600747e184e70b2a19c44159169075508de2ca80831f7a00747e18e05046e3efc02283a8846f16d43d641979d723eca089c667022604be70286072399020e00e8fc3010614347df851124963f22041cfc50106000c11b8e05025e065c3d681951ed20ec48928ed2846f000c38f8725003a3f0c0828f690cce08dc5db85c0846f03f474581071f6a015c2ca80030e3e1c94303801d1f86033c0648d7b076204ac2da8bc91f7e06747698047048a3f0421a8a4512b2099c2458301090e2c72097c0830b2a000c00e8fc3019a38140978f69046e3c941d8812b0b6a3efc6fa87c513a207d47ad910d267108de0978f690c0e06d484b877d239906d62ca80030fb237747ad412f8b2a000c30380d1019a033c4f68e8b13421ddc3d2812f1e4a1f6499f8f5a825f000c1d8812b046e4a8a041c59500061c8c38f87250c0e00747e180d1019e03246bd8fbb01063a2c21c8f69020a27d47028fb5061e3f1422b81ff04063d6c79285b51f7e12e44d0877710520e5c3c784271f82277c09784d7036912e60ca81c91da5115e702803f0116181c07388c488733eec10e816b1c0a041c02b84231f8a05ac70281071f6a101c18781f901063a2c04585950006181c00e8fc3019a032433384390306064c0c68ed31e4a16d491f8fbf143a01b421387d28873022c4dd853c82d707e40418e8b0c0e00747e1803f1f8a199c44f81138efa1f146f24083803a3f0c07e810101fe38147da8f69080e07e40418fc4800700747e1800302d63a2c21c8fbd08ae044c6bd85110a1a142c7e48fbf1f8216bc2d984f71ec9044e0b58e8b1f8a044c70280ff1ed2065c00e8fc30cce411c22b859508723ef40b58e8b01fe3da40898e05000600747e180c91af6001402080431da63e4c25c8fbf0c863c942db85b10f9512e622b859502d63a2c07f8f69022638147e280030c0e039c2da8f2503ee1e4222bc16b1d163f140898e0501fe3da40cb8607239a00747e184571f7e14340b58e8b1f8a044c70280ff1ed21e0442888c888af10e47de8003086649e221ccfc5022638140b58e8b01fe3da40cb801d1f86199c0808fb50006181c1c1877d0f021f144288deb1f921e640618457080e09563ab8fba82d7044c7028fc5000600747e180cd02d63ef412a81830f5a065423e8ed31f7e16d4015425582d63ef41a180c901a2000c06782551ed227d47da81131c0a3f14303801d1f8626842c187770f020b8c17882e7103a21447c98fb3243e4c247e486b50d9222c47e0416b868603240688003019e09547b489f51f6a044c7028fc50c0e00747e184391342160c3c082e305e20b9c4288f931f66487c9848fc90d9205ac2858fc088730d0c06480d10006033c12a8f6913ea044c7028fc5003a3f0c0668d7b03061eb40ca8ed3005604842db85b50b6210e445e81b51f7d0d0e00e84e91f8509560898e05007e3f140018607003a3f0c333889f032e1de43be91690f8a226c7ad84b91f7a0d0c26b84dd04a912e60898e051f8a00fc303889f0ef245a417cc01d1b9e3f0a089c0fd1d1600747e181131f7a139c7e281051ed2199c30380e71b9e1e3442885428227147407e8e8b020a3da47e28003003a) (q (ReplayFast.packedGroup 6 0x12744ce884d22b645ec23f8009113d049600184fb09de3a2c03f8fc08227042c7df849d0026000c000944b086a3f0403f878f1d1620bc0ec81d10f8a3da47ad86c303ea3f1c4e893dd1f85028e7e2859502163efc03080130006000484e8087033a3da479285bd03ee028ca2593dd086a3f0c7e0849913a244dc3c740a383ee3f140858fbf0006135c0518fc3133a4aa44e840a38c52135c0fb810b1f7e000c6bd84fb09de3a2c7e080eb01461f647ad81d30e9d028e289842f0f4e451441f916910b612dc05183090d6a0b0c17182dd1f65042e00980fd80c248ca009c00300263f0c7e2812501fa042a07fc5950b3612442968fc681fb03f47df80ff0866004c7e181271c0a3f140898f25024a000c33386611ed23f1c29684910b2a07247ad87d9212e1df4064c9a1019103fe0938e0500263f0c7e280fd1f7e044c79281250aee000c7de8fb102de1ddc3d281290cce00747b4859501fd04a6001816f0f0221443be88530bde11ac2ca891c824f0004029814b010d0496000849f094a3ef470285870b12052c3ca41139f8a004c7e180010226127c2528fbd1c0a161c2c4819d0f29044e7e280131f8603f47df81071f8e1984001810b82962ab2083d2db1f62428a07fc7d903923d6a07ecfc500263f0c032c49902c1007633386611ed23f1c29690888027000400e80651f7a49ac7df80131f8903260ec8e8a80cb0074000926b1f7e01b47e2858900c2000c6bd9163045e154c9ee8bb10a1214947e38fc11f9216643a7870127263ed4745831100fe381484e80c5056a3da47928f9303ee233200ec01d1f7e41fc03240859f26000c70287011f6a0bc43b940659af651a438e87250ac610f200ec0651f8a02147de94690ac60072062c19d243101fe24e807e810b3f1400081610296127404240c1893a167403fc8f91341007683a8fbf002712540b040038002060c00e8f6900063f0c0098e051f8a1eb40ca820b1da6066c892873f00fe4f2c634856311ba36d48eb407f803a3da40018fc3002638147e281951da6076c6bd908280ab14bc0bf4013803a3da40018fc300aa19d47e28183000208cc0098ed303123c941518087004221a40bd405580063f0c0c180551b463b4a02ac0031f86060c90c81351f8a251c6344003800600747b481d91da601fc001818325bd000e02a80031f7a060c00087ad010b0a54702405580063ef400e8f6900aa066c04240bd80020a5202ac01d1ed2082c0c1800100aa05e491f80211da63f140ca80871c0901560018fbd00aa0216769818300020a5403fc07f1c0901562ca801d1ed201540018fbd1d1614cc0c18001052a02840428095012e02647ad8fb31f82381401f80ef0a664d649a787871f92456c9258fbf08961e3a050ce05007e1654299843508663f047df844b0489021603083bf0646121c6ec405580063ef40c18001052a0152041c0ef2056027a02ac0031f7a01540a18e8b01de00747b481831af6381415f803f2912018c3bc91691f8a1eb40ca8ed303364494093873f0b8e26b202ac18300020a54024ce05006312947e240039d1603bc0c1800109ce000c24984a11f7e381415a808705763e4c0128fb505e220dc8f8878b1f921fbc188833a80073a2c273804b088e14cc0248055000600c404c8fc10a0210ac22c81430aee00bc00f8183127e055409d8ed28063381427380ef003a3da4018934d07e9000e0248e051d16209c0014055809238147da8e8b14c6139c3c38841109a226441b88d705c60b9c7c98fc91f66096c45c832b05b63f0435a94a280933a2c041802500aa3e4c27382bb1f6a20dc3c6885111ae3f248f880488107060c000808680933f1423e8fbe806314442878fc914a23f1a014c4e70d7d007600e8ed303263f1200ec7d51c0a004e0c1800128a500360a1815480071e044bb400180023a2c0808fb500523f1c0068f69003a3f0c332850f0c0e000c5f187c680070004745808302023ed407e80291f8e00347b481fb003a3f0c332800301ce03347678229080e060c7dd83b114b500060148fc7001a3da400e8fc30cca143c30380e701160d0c29d884b1092213c8b487c51d9e027c0008049007e00c47c98e05055a3ed419a80a2801b000c06880cd019e27b40858e8b1f6a08dc0098787019a033c06889ed1d160414702803f001a00747e180e725b238c40508fbd1f82135c8a1401380263b4c06680cf01a227b474581051c0a181c8bd89a100ff06547e2401380523f1c0e48f5b0402000c009825d019a033c06889ed1d16022c0828e05007e042c7da801d1f8600a47e3850f0c0e25dc3b78779061e0c4418591691f763f247d98aab05b21b241718e311f81004e06680cf01a227b4745808b020a381401f810b1f6a00747e180291f8e143c30380e71f2625dc3b782f10ef20c4418591691f923ecc71880a103223f02006c5f3003a3f0c0148fc7025202f47b48105018a3a2c0148fc700fe030400680851f7e004c7e0407f803a3f0c30380291f8e143c0628e8b017a3da40828e0502163ed406480030c72165403f8f25150e3eec18784568193298c43e40bd803a3f0c0148fc70a1e000c07380cd0cca07ec0648fbb017a3c9403f863910221f1c114818d1f8901fe014807f1f8d03260148fc7003a3f0c0648ecf080e3ed40838e050d863f12064c0291f8e00747e186072366) (ReplayFast.packedGroup 6 0x27c3c688510a7e1984a068fc680ab4c5c003cfc51f8603bc0028ed3008e026c0018fbf0932143404184d709ba3f0404c843502da3da405e805509ea277c3028e3f1eb616342f980bf1c0a031400340bf886a35fa02acfc31f7e14347e2849900063f1c33090470a82381442483af1e4a3e6c02a40bd9f863f147df850d000a3b4c0238499010613747e0843502da3da400180bf1f8e16f433090471c0a068405e40bf9f8a3efc28680051da6011c24c808309ba3f0421a816d1ed2135c07780010a5213d43028e3f22020a5c1078a650d6a0c247068f9324623ecc4fb80bf02d505b628680051da6011c24c808309ba3f0426b80ef0006199c51c884f0f8a08a444d81fb1eb6277c7e3416b9c0a3e4c001937d1f6902fe9808e8b01de05ac21a8fbf0a1a0014769800100ae021c23384d71f8a02fc0d08f691b7646a44ce40bf8b2a3efc04c80050006000479285bd0d5606bc2948297061208249c682031eb63eec05f88c682d73efc0aac4991f8903160028ed3022e1ddc3bc87b322d206fc000820103fe3f1c7dd852913fe27bc06240558416068402a8960825f001476994590f4e45a42718dba82170014769811700063f14085925f1c0a044c7de412980022ec428f80051da61edc90a81291f6a27dc19183d682530014769811703ea1edc0df85f300022ec40938fc9000603dc1148fc50cbe41dc7de80051da6045c28f80030142497c331879b1f8e20a432e90a30b2a3efc28d93a8824f000c19283311f6a014c7dd4113886a015c523410b800a3b4c0fa86331f86028407886c3075a3f1c7de92db20ee3efc2f9849d0c0502860fa80051da6045c79280a11c0a03c44ab83ad0f6e3ef40df80d98be641da050c21d000a06bc7928ed3022e000c90c8fbd24be1e6c3d2900d0fb201867df85952921014e07b920a8097217c8a3925e801f000c00091cf080e0ce4745822d05c6003c0b887be809316647e2403f800608641078f250c7a3da2004c045113d00166bd8009000a3a2c0008059007e0014745800903c635ec830403f8f2e02d2002c0090cbe012c7de80051c0a01247b4803f1f8600c407480031342014c3be8fc70f8a036201fc0a11eb6074c0248f69000a38140258fbd00c200247e2809501d2197c0018001007e1c147df849d13421de43be91690f8a08a436181f91f8e3eec291821313c203167d9831b1f6900fe01f80e91af6135c04f90810f123f1c3e286c2814301247b480051c0a012c7de80090cbe000c44d87c322f62684a248fc5093a01fe83f8fbe80930014702803f00963ef403080090006072411982411eb60314792912503361654877807f1f86028402480c909ae13747e0809909a638fc0bb944a809301247e1407f847603a4033865f000619cc83b8fc71f8a3f0403f89850bea3efc18488f10a4227aa062c00303fa03143398fc71f8a375c3d387b51d8217cc2fa90771f81031608d81fd1c0a03a4033808b00063f0c08587a5018a0594286850b0b2a24747df410b9f863814001877700622682062c1fd00061e943d9888b226a4d4c18483f30722100c7dd4005821600140048623043a1a02002c04b1f7a48640a5800501fa3efa002c04b1f7a031479280030012197c089909d1ed218f43e091690f8645140fb921902963f142ce8165000a027c26b8464824b3f241888fb4822703bc0758fc31ed208ec90c404b809603a40758e05021742747b4404b9f8a111c00486231af6042c792811300963814006819d102e239c0a8858a80973d6c02580090cbe000c25180c91b8a1b4c4d084d71f863f043be851f0f8a226c7b48673224a066c39f91db21de170c2dd411382163c9422380091af607240e98f6902263efc24a8429024a139c7e181271c0a0f0c8408fc6824f00340ce881713910496025800301921afc70285770019044e0e48f6902163c9402580090cbe000c6bd811309ae027c3c487c5045207ec0fc8fc71f7616d42968469150e0edc8db411383923da404a804b0012197c00180010226027c3c18789103a1f1411480c303f607e47e38fbb0a5a3f8410989e31f822414a3f411389c204947e0410b821616542ce8fbf0012012c311865f000635ec089809f0f121f1431e941b1ed1044e270891c821700240258003022620bc3c4810b013e3efc26b84e11f82170c2f981251eb607f40b641258b8600246bd81d30b41044e004865f0006425c3e287d90c7a0c047ad410b88521254025865f00061ec442f847f0f1e3f0c7e380c30a363f043398fc91ed218f470587c122d21bfc04f8fb509ae0b9ca408fb28193268407492a481471bfc7da405381f2000c01f89a10ef21df48b487c5013e4d6444d84d704bd00360908053033a0032009c69d1f2500267e280091f7a004c70284a302c1004e0098fc50bb6028c7e18001001231a40ce909d1ed203249ee86dd094e362a064cfc518d238e47de80011f8e4c0c47b866324d644242ed81a9194e114467540a39f8a42747b4866700123ef424f801318d2067479280a31f7e1ec4286915b109a23ca051cfc500123ef424f909d1ed2199c2388ca71946220465040098026002471c8fc4801316540858fbf00063f140518e05093a044c26b81251f86143409380f51ed2002441987810191002626b810b1f7e004c001878f08fe3f04004930100fa4a9474541278a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x3eec18e8fc51f8e087400280011af602647df806d013602767e18523246a13ec1f590810aa5026e0fc80131f820244001925c81334b6c3f3401580223eec18e81f91f8a004c7e08091000a3b4c001857b0012381400a800b00da3efc030805f1d1501ee0098fc108560014769804f000611649a0882480c313846c4401580263f040488fc500223eec0fc831d001238140028ed3002a12547df805f1d1603ac27086452371017e7e3821d000a4b7c93e84c2802b004c7e080911f8a00447dd81f9063a0024702801501ee014615d8fb4802b004c7e0809103f20c740048e0508560014769857b009e000c8af91b925ee1e7c41191670f7e116426b84e11d1601448ac82e300a6497c7da801527021ebc7d9400980ce128c07890df001100467e28fc700263f040028ed30002086c030852313e63ecc02f8fbd009e15ec21580111c0a019c25180f100121ddc3bc917b103a208422c84e11d16024c4f18fc9126222fc0fa81f7050d00460028ed31f8a017c7de857b1f8e004c7e08003000200447e488cb13c63a2c04a84e11b12045c7ad4011800a017c7e3821b0002018429189f3043a00446b689e08023004c7e08fb30d823ef40028ed3000235ec7da82b51f26093c9998ddb0fca3a2c422801109ae005c2a9405f9f8e018403d8e050436000429189f31f660ad415d8f931f6a017c07b801326b63f0203dcfc704360004030852313e63ecc7e280131f8202440028ed3000603c403d849d021e3efc7e4883d25b60c5c2ca903b1e4901ee07880051da601047e3821b0002018429189f31f663f1444f877922d201ec745809d06360bac1578fb480f71de488d8777230245ec07880051da60104033821b0002148c4f98fb307da004c7e08003012648d44f189c713c20b8c7e4890506123ed43d78931059e4ccc00a81f522e901867e280051da6000c7e1866700c23814020904680c308740038e8b1f8e3f0c0b0804b9f8a001424f849925be3ef47df8029a5b606ba00bc79722b1004e002807b1d160184028801700263ef427b80288027005c21d852701323d6c0098fc704020014769811700f63a2c7e280030af6497c3cd87a30f6621b40df85f3099a13cc7e1849f0cc217bc2ca8488802f004c7e38fc51f7e01840028ed301323d6c08b800300963ef40898fc3002e0582030c0131f8e01ec74584af1af6381403080f125923da2009c0051da63f1403d8e8b013613dc7de84f31f8602647ad81170006497c3d0877d02de381415a800500f63a2c04d84f71f7a3b4c04c8f5b022e135c2798fc300063f1492f804f093e15ec3d188270026117a04dc529000a3b4c04c8f5b022e01ec7458fc50006000404d8fbd014202d48ac80251c0a497c1d684cd0f3602dc2f992768143026c7de807b1d1602847b481e1017502860028ed31f8a02647ad81170006497c3cf81f5076a3f0c05e8219014102ee1f58d7b0e9d026e302807b1d16001402e843509ea1634236409981323f0c7e2807b1d16026c7e385290c12469c7de80051da615ec02780bb1e4a072c7b486670dc502ee04d85191f8d026e04c8fc300f63a2c7e280030cc2072c7b481fb01f208a43e38851002e370204cc0c50c1601ec745809b038600045d880c500f63a2c04d8fc709e6147c7e28099095e072c9d88f6903f602ec26780c91c0a03c403040c98d6a0c24028915900760b8c169824b05aa3ecc1669385024d02ee33180051da6000c213843508763ef47df857b092a166405d40c580f63a2c04d8fc709e6147c7e280051da6000c8d385c3099a072c7de8fbf084e3da42bd849506ed026e2798609042a277c01b880080f73f140028ed30006011c04d8f6901d601ec0038fc70a3e03147ad860920ee3ef42bd85191e4a04544ed8d890cbe135c130873b16e1031604d8f6900f63f1c0028ed3000e3f1408b81f50142086405e879f0c2a042c7de87c120ee1ed492840bd8f8604a204dcfc5013200147698003017a381407493171f7e12744d0809b1eb60eb4062800701b23ef204dc0bd1c0a000c7e293171f7e12744d0877d10a61de44108777105212bc04d8fc7000a3b4c304800720ee1ea47de85950af610a49d4894d0be2117428d86ae817b02f421d907b000d02f600280bd1f7a044c00340bd9f7e3f1405f8f250b3a00147698429092a02f400393a90a36017a05fcfc5000a3b4c001800104160684043802100ae05ec7de8e7b1b3d02f62bd804710562084275845880f712bc04d80051da6011c7e28003000235ec07581fb0cc64a04003822909ae044c3e18fbd22b6217c03d8fbe81373814074806080f7149c24485c30aa626d42d040639ed235ec96440619f8a3f040028ed31c0a01040018061145e3f0a030cfc51c0a000428f80610aa6001476980410006135c27984ef1d163ef425180c880c3197c7e280051da63814020800300f61ddc3be882910a601547de84a30af6217c03085ee80ab381402a8f9300060004380854b0df63ed47e480f3062249fc3bf87ef227a0cec74582e327350156002800100c615242a5805508ca2e749348e1081073e4c1788fb50e02001a02ac4f90aa6187c2324029886a243c2e1401789324c5c7df40079f8603bc0028ed3008e000c7e280071f7a127c2bd8dcf00521e1c00b8172800f3f147e180ef000a3b4c0238007086601547e084dd0a16) (ReplayFast.packedGroup 6 0x395400580051da63c9408a80131f823efc217851300da00247b4809100221e9c41f9169135e12dc35a80291f8e17d47ad81cb1d16011c04f80ed014a1d947da82e304960b1480b8fb280533c9400580110f4e45a43da802900a2012c7ad405180123da40028ed3012a072c5288e8b1f6a011c076809e809700247b4820f0002290c7d980051da60454948825480533efc0098fc1085e144c00580110f4e20fc25b86b71f9100460098fc11f7e3c94005842f0a2600440028ed3022a01b40048f690122000c6bd8167126a1f6411a83911f8e3d6c7dd82b51f26013401484b710821d9c125824f1f664ca485d841708224b241834029800202544f180131af61ad448288d30eaa0fa2008cf251f7e004c7e080051da6000c70280410052012c008878e809738147df8049893a3f12014cf251caa3efa00ac0131f82000c0b780f50f02214449b4011905e20cc84b8781029a3e12005cf2500163f0c26b8fbf00123da400080151d1600a4702803f1f8e081400880ed00a100fe33993dc80233f142ce80051da604540098fc10a2602440018011105900a60098fc1000603047e240158012018a005c4d7000a3b4c08a80131f823efc217806d00123da404880030002137426c8e8b1f7a4e6c0e58f5b03fa002c07d8fb505ee0bec7e28fb31f26167484d824f24d9002e0fe80051da604547df80091ed2004c7e0800b0f4e45143da885b037e0c242fa8fc7041e27b42988fc906220c5c7da82f71f65002e0fe80051da63efc0018e551f090026001800b03f600247e180f90cca08a43e180150012001c74580291f7a00fc26b805d0e0900fe004800b1f86199407c80131f8214540fd8003073100560048fc31f7e05540098fc1085e456c0048fc3002a0e5a014c00900163f0c33280131f8214540fd800309b200a424f8fc4805303e429d9265109d005e935939327b5003e0248140801300440098fc1001e3ef4005851503f602440028ed31f8a0024702804b1eb6005c2f981c70051005e7e2805310ce001476980131f82002c0078fbd012214540fd8011001238142bd86630856000c0008d7b007e103c2f7887b092a20fc00b403f8b2a166401f405380263f04048800f1f7a002c28a81fb00220024702842b000235ec414881d10be005e25a8fbf09ae138493580171d15012e08b85f50c2a01266e68738807f3e3c7df40158092002a008c7010df60492007c00f1e4a0014769800b002a51648a287c30006004405c863d0cbe004c7e08001025e3a2c27d92350aa60d3429281248023002c0078f25002a0014769811500263f0428a81fb0122000c41682f501d6004200ac5950b4a0052007c00f1c0a00fc7ad8211012a03c40028ed30082004c7e0800b0a2a07ec04880030002471418480e50a4a3f2418887011f6900fe70280051da6004c7e088c30015003e0098fc1001614540028ed31f8a198c01f800f11ea3d6a007c09500fe002c7e2866300263f0428a81fb0122000c000806d056a0aec7c98fb501ee003c8948fbb062245ac7e4403f8b2a166400ac83d1f7d00467458fb5069a48d2005c21d00263f040028ed31f8e3f1400585130a2e3efc7e4801500223814020889f0eee1e9401f8fbd25b610cc79280ff28b100fe10e8fc700263f0400585131f7e145c7e480151f8a001476980111c0a010444f877d0f8a1de441080c30a1200042bd842b08b213842588e8b0c06024c7ad8215024e0392008c21d1f8e004c7e0800b0a263efc2858fc3000a00447de927d005300147698fc50af608740098fc100063c940d7811525be018474540159f8a0014000810f1c0a4dcc8f885b5004a06bc043401180524862005cfc51f8e087400a8fc90016043c70280111f86001c0258e8a802300547e48fc50016043c702809b00223eec0fc8fc7043a004c7e08091000a000401f8fbd243206bc10c92db14863efc7d9831500da466c3f782b505763e4c19e8fb4807f00547e48fc50016043c7028fc700263f0424a8fbf00be4dcc74585950b6a04bc792400b802a3f240088fbb03f23f147e380131f8202440028ed30002002c702804101e2227c04e877d061e0c543e28fb51486020c01f82151d16199c7ad82f71f860eb491a8fbc801700547e480111f76026c0058053061e0142005cfc51f8e08740098fc1000a3b4c005806d1f7e02847e180071d1602647de857b09b201ea050c06d1f7e01a479285b51f8a001476992db20ea3ef4961857b13b9026e07c80f70135014e00a8fc900223eec7e281f900263f04048888b0f7e000c02989d101373ed437f8fc2810707e4001800700a6028a00ac0111f7607e47e28fc7043a004c7e08091000a3b4c00186e1063a00547de809b1d16011c0758007010602747029219035e4b6c7df806d085e37b497b82a50f7e014c7da409d80ce0282041c0051da6026c74580eb002a3ef40088fbb063a07e47e28fc700263f0404880831c0a019c24e915f1f7e255c96d8f248107026c74580051da603ac00a8fbd00223eec18e81f91f8e08740098fc10122000402b8087035e4b6c7df806d237245a415a80832479026e00a8fbd1f8a3f1c10e80011af6026c05a8e050096027205ac05d094a12747e18fbf09f61c1204dc0111f760c740fc8fc500263f0404880051da6026c7028067008203c4050d0df113d026e00a8fbd0022)) (q (ReplayFast.packedGroup 6 0x2e32012c03d0f0a06a4011c6ed05de2adc1d08e8f110e0a0200fc53317964e82003c3e5231e1f740038357003e287c264401f87ca446400387ff286e1ad41ab84050306015463492c91fe63a8c4098fe7012e14ba003c357080a060c0118a03004a007c1c8943707ca463c00383cb04b23fcc71183b107660edc00082bf0ec63f9c12d83ba800f0f948c7835721ba001c6da8947141e37c40764007830614bc0ea80d3000e096200fc1830046280c012943700aa09641f2801f231d0096a1b81dd004a01563948c691b31009634d8c8e803f085c00f89648047280c07a82a90002060c96f82b506ae041414a8087004a427c01186290a0e3b9402a86fb1d463e9c80d8ff302b240a2011c2b503064b7c7408105010e008c16f8025052a03d415484cf25be3a041518357080a50dc8eb80d500ad03d60c182b525be3a0415182a906ae101407180d105ba0a54a1b80d518d2478a05dc0bb002903c68de830681df1b6c68940ed8e7e1ca42218dd481d337e41f5872901d216243a740e9a1c2050c07483731bf203b42b193a281db37e402c83eb064d03ae079830d21561f6a074cdf90e7e05141a683eb0ac61ca44e0814f049102861aa8a288007028439d8b6b00061be41fb40d9807a327202bd1591b92015c8f140d5928e28149d68900819308c401940c5882a08f473640c396a6345205fc2b906cd02f605e80c3072602fa061c38b09c902f605e80c18bce058205ec7cd0daa02f205fc2d70daa2b3c0b040bd9f9e058205dd197005902e62b283c7122a184a05bc64d070e511a05aca8f01ca1d6c1918702815b120c56240a58ac61dea051c7cf0059028606880d70dee000a04fc14307a9026e04d8a94813b0bbc64d8e4901c9026e36e86db14d623bc54840998c4e164a042c9790159020e06a815281030fac2c0403f821a00fa03fc1fd1d8101f630d842080f7186c2094071879a0e8a036c0432389018e38d829280c30f94384405f91461fe202ec3eb0cb5015e10383e680ab23ac63440538ba618b421888190fe60bcc3e740519b7e00b2024c85710e2004200acbaf002a2e3c36d8bac802b2ecc3978743115a2244024894f07d618a40598bad069a0c1c34281a904da0052027c401108d012e1908f7908a50056724873d0d3e1b5422385850dda0c84229801508021304423404995d21b745d6402d982a30cc0ba8c37009200b4549804b182217543128bbf1855012e0168a93028630cc61b817516da012c09a804f18121b743a38b01115a22dc993889110360874468840d04da0ccc75f86d513961c3461a82d30d3e111c348404f84724c9c027404b9e061b741368597160100b660a8c3302862db461b85ed0e8e22b442b804b0dba2c040ba834d005a09b40af402d8c4a1d1c45688910dba2c044d48ebf1e061c3409a869f0262111c29b802c809f1b74580404b801211442f14049835206b2023c0710c2e011c08e871d0e2637444b84047808e083448586410bf5011e48586410ebe1bcc37a89ea80831b7436a8a76802f2a1400b8954806328fc2b283c703a225ca015c35d0c7500a63268e4913d100862a68f9c803f05e4095837e803b1ca4830401b9c921c0c2569072802f006c39e8e49002e2364229866d0b09005e00b801b951206a454240178dfa0ccc00b8a1320e62a0c5448a7b07da410c20c40178e7a236471d92bb17950056724907308020a12009c04f085a1d9400d845b0d1e1e9c23d87750b5500462ac836c801718a41f580b303de0c12004cce719d600240d486db1965002670f8009166e285439e8ce70db63924659834d08a5002636e8ce6800f00ac0bd812d0b1d001652686a680073abc921400182c200047de80031c0a128c7e2400180023f0c0018e0500620582000c003000e0004002805524d500166bd8001000e002c745883d0a4200247b4800509ae00445b380030109002e27d805d002d000e7e28007002a10cc0048f690002015c04381a11e4a03fc0028ed3022a004c7e0800b1f86142c048800324960ad415d8fc91f263ed418880fb105a4d6c10282031f663f1c7dd852d13fd00560028ed31f7a013c0098fc10856002c7e184d91f8a15ec24f8459104a1e840048f690006005455481a11e4a045492f40159f7a004c7e0800b1f863f1424f80051da6013c2bd8def0be613640038e7b1efe37cc00e8c808017001c83f800a80233af473791d68017004c00380091ed200046bd800b047649ac31492c70a09002e0038001010e0094962400780123da47df800b017e3efc7028049000a3b4c020800700263f047df80030101001e0088e050b2a00247b4800b1f7e00147e2849d0b323f1c02580211d2a060411d800718e6011a003c01f00123da400380291d163f0c02e80151f79012e7df8fc50b323f1c0088e050b2a00247b4800b041600146bd804b047605fc0a892ed0b99012e7df8fc5093a00247b4800b0416011c6e1800b025a0014769804100123da40098fc11f7e10bc0368091000631cc0038e8b0126072c0148f5b1f86045c07a801500fa3ef43bb84370ec2092c01d404793723f12014c3ff13cd001e0048f6900263f047df842f0a26000c00080071342148c3d4877713fe17cc3ab881d120a12ea008c59500123da4005820b1f7e35ec0d0817f02f600bc2978fc50b323f1c50b800725923a2a005cfbf1e4a) (q (ReplayFast.packedGroup 6 0xfe41f289a707921c1c20f81f3028208743ff83cf0cd504ee13c92030bb502ee19288ba815b1d6c1ad8b16814f1f3c7848bc080f70f940a1894502ce1c1c03d86570caa0d14053823d162e107401e865111c202f47498741115a1fcc4ad875b0e26436405681351e0a05aa056c6550ca2011c9ee848f057a47d42b540a782860f944a281670e0e00f4056807b0ca2238405e8e930e8222d444488ad0fe6195c32a83450c56011c01987571aa60d6c0b080bb026a2c7c053930d0e0502ee05d8f051ffe2e42056c07b0ca2238405e814307ca25140b38707007a3a4c3a088ad0fe6195c32a83450c3a18ac02380ad0066109458b9187026a02ec4ea80bd1d2602a41588809022102b60a183e5128a059c03d821d0ca2238405e8707007a3a4c3a088b5111222b442b87f30c56011c05681690cd6005400480bb02762b4a0b4c21d0e8222b43f983c7026a27c405d40ad8caa050c1f28167047a2c5c32b821d0e0e0d14328862b008e111c0b6815f015a293c0b440ad8cd602b400a93eb001105b630e816d1d221d6a0b6c28304fa15cc30e86570caa290c44690031d1a184a0b3c61d11fd05661f28033083e33a41a4407b91c201ec0db891102b101ee03d8713217901ee03d816714d21d743ac86f3122218741f6803d162e08f40549187026a4b945e0873306ba1d0c45687f30d420df203dc16714d200f40a1895302da186c85087170e2601ec3ae8759162e0d3c446416d94d200f40b5c1431e35059e5978a69028641ac03d861d07ca009c7b18e691d223b8c5b58135047a02ac0f841598c3a183c47186110e3a15c4295875d099e430c58b413d827a39fa0aac7351b6d028e051801482a71cf42008e4b0eb9054638086fb0035013e839804f0e05034e62c80d302862dd413a8b0b069a05444e28c5f00ae392439e86db189a114c72140d381a6054402b8c5e81a7317c06188ad0fe6301c3e780d282a331647bb834d0db62abc626414f8df608fc3ac40df81be038c1fd86f5229d05362f380088187030c3a387430e5e1cb495d814d1416191c4d8827f02c23b2c6568e5881871d1c061814f001217840b0414f81821d1a061c747018243743a1872f0185053605e86ed12fa07045034141921a245a018c53306d1004e0188012826700c4407406d806201b2097c031225104b601889fa825700c43eb41298062374a093c031227d031e01880c6824b00c43b4411d80621d9208bc0310ec1044e0188766821f00c48a9410b806244ea048c0911b31041640689e3232503fe4f986cd05021c5483740db87d618749828e910e2a036c3ac40f98dba2c3a075c357019103a636c8d1081ab342c36e8b468017002c40188d08123016c6a2408f8ea21b2a028c051002902363af81330cf9022e0238d1881131a5c56d88ef112d021609a800a8063021401888ad022500c608b808f100a0dd4530803112061b74087403186ea2014087808b01aa03fc1718625011220145308085116620e40d4839101d2267c3988031088e26442ea84ed09fe11ec8298881107614cc1a6807701d61ae2018c089100a298431288710fe6023404880311fe203e207fc80514c20dd443887f311220224046809106f21c34387810f0d3e111c01880f98bfa268a06ac80514c20dd44c986db021d022e07f80f9011603540828143021504161368105011f050c04741058112131c40287f311220dd41bc810f0e1a1bc49e340d5900a0352045c805011603564c98a61028624f2045c871011603540a1810481ab0dd4085408b8112024404584c70166057c15c8e9e811f201404480d5011a023c4998ac907ba24bc1f6879c81f3047436e80f9100a2984481411d90e2022404680911432280497d832f146903fe36d811c8113049436a8085024a022436e89231496049c3a380ff1159049e04285dd21ba2882044c0ff115a022207fc143100a03fa092c117115a04764028143021d045e0898084811302143a380bd01121a1a06ac08501aa044e7a584ec81ab03544568143100a043c042803d100a1b5424280fe821f26ac4a8410b90e220140468091020a043c530810a821f21c4402899914c20412085d2fb13450416046809112824bec4a440ff8b0a29844d940d58286021427689fd01a903e60a188fc81eb0bcc87940ed8c5a41542ad873508f6173c43140d5927229844c64085936e02144eb814312ba03e4494808d011e298407a8265100a04d4136881511a20352042c9b7012202340428a3d0ffe289497d88771016298407640f98dba297207aca5314c102160428a670daa2972042ca5d0dba24a404286db141903b60a1895c81ab283436d8a5c80af1b6c36e803d0f0a1ad40d48057162a2bc459687330e8622b445588050ff6179c399890916122bec6ba945b15920fbc77a896904a6337418981f51c1e08943f087931da214d485b4057a1ba00960d48785007a009400486db1902224c0118cbc804b1b6c0b0805708a219e438585dd0e8e22b4448869f04da035445b881b100a156444981a90f0a00f436e80ed07d603d470b802481eb008c5ed4025804a3072076cb29156e2caa02bc0d503521b7436d8c7d17b2179c82e88ad116e206c076826d087e015a076c805164e0fac5ec8e17183503560d4803d059606a401e86db1882224c0128c4e81a7050c5ba40878bb205744b440578286) (ReplayFast.packedGroup 6 0x24c68286db19861884376854b12fe1c0c0b084ff05760e72015cc0100563412049c0330e26024c04a83eb20c1025639e80732491024e39e807312bd02363f88b3280e7000c057405180c201444938033008e339439e8be90e76338c0a18b9f19de1a141ca87f11e99018601987130f2d014602880330e261e5c26540518e7a1cec0d482790e7a000c0d4814317362f94069872d0e8a3c2445688b7100a206c0288c2880ab511c1ac89f680a30fbc23781ab167100ce01980510006015439e80d3004a2f94057871b0abe0b046ba8c2880ab00cc028873d004a0154030873b0e5a01cc3a288ad10ae0234047ccc51d660582046c73d000602bc38d855f05821cb43a288ab21961cec38993050c3a0fac441862b011a30e461685c902c102366ba860080e71cf4001873b203e000c39d88570bc901862ac873d000602bc39d872d0e361d14456885710e215f42bf8061011a1cec38d814300e62e8c376839a80e715643968edd00e502366288c630c5a263c82a40738e7a1cec38d86ed0d9612bc2fe85f720aa18ac5f68b931b8e474c1ae92be80c71bb42af86cb058212bc6ba85fd0bee08040de4061800602bc5fc8c6f0abe0b046ba802c80ab1cf40288025000602bc01981430e761cb438d80550ab21d1445688ab116e215c43887fb103615fc37686cb095e17f42fb82010c56474c1f68061002a34545fc8a4119f631bc784905126ce18d4204828f01ee0bcc0874061a0aa2e8c5f68c63172646541ae8dc712d5015639e8003015e01540b0873b0e363c2c6858d0f19ee31ac5fa847b0abe0bf41608d751ced0146028806100aa1c4c86c83eb24910186030892700661cec38d895f0dda1b2c244846502c20d4c50440618e764b2c661405180a2249c019873d0e761cb45e8806100c6338c5f9835d00e6258c3428d0480e7330c22a8d0480c7018449380330e7a1cb40318be917f62fdc5f0862d089a2f5a031c061011a3154493805100e6018c046cd1300e601441ae80610e762f44493872d0e3618b404686ed0d9612bc0768160811b12cc04792bc80e70144030873b17a2249c019872d0012333c03986851a3101ce1ae8f6112c5018639d8bd100a2249c019873d0e5a01cc0478093011a00245fd8d191a1a01849088b5681272f446718bf319f234141ae8f7b0e22258c3f8885510ea111c2bf81350cf62d12046c92700e6023c39e808d0711023e34286891a3d0236028835d0e762f44493923910ba05846388ce51d06344a03dc47b0e3618b407684af011e4122039c0730e762f44028892700661cf4396871b0dda157c0b086cb20ae12bc244809308f602347e9904b17f601ec68c409397e634141ae8c46811b11ec07690d71fa6344c5fb807b8d4611441ae896280e70144493873d0e7600246718be919ca33bc031c35d0d0a31c40b0406197f6481491c887310ba004202ac71b0e3a50543a88a3a80a3050c5cf8033124e050c5dc86850e762e9c2ab873d16d21cb45b983650e9a0582019c73b1c71009e0138ce9082a00cc120823105d2238406b4033804e106c08693a0804f050c0138003000e0222013c243048e1bb47b7802709e2475a013c97d090a4db4264400380060ff407540038066000c597807b011a00cc01b8073004e037c71e8a8f1edd01260f68f5503e100de1f2823d218602ac7aa828a800700dc31483e50e9e1c4c85f8033011a01cc03d8027000608f405580950141000e00182e9145a1bba01bc03300e6009c01b808d00f6037c1ab8321128a260c32c93a1029e1d2402a80c50206025201bc73b00e600f404689450632050c396807b0e8a22ac86586bd14de1ffc091881f099500ce1f2807b0286018c02480330ffe0fec02887130e363a443a9906f0d9626942408bb10a3e0d0401b823d015201841e98eec80a3012403180331d3a0fec4bc86c514920392024c063011a01cc01e807b028601240f580d900a202ec1fd8e9d012608f49b68b171aca236a049ce9d07f6024c072811113a902ee29981430eba18ac86e90b501750146039808d03d603640a1872d0e8222ac86587fb115a1cec02480630a6600f41f2807b00a209b41a583bd02820fb42788a29151e453a0a0c14117f22b4c016887f19f5050640290b71cee048c874927480a31d0445590cb115a1fcc02890b71cee1f3c091cb6517522e8c883897482230fec74e9131211a2c5a024c0630a6601ec0248239112a3d54993404980e600f4046906f0e2618a486e80b300f603643a388ad116a2224024866f0cd2087431580950eb901266858049001102ee00a8d0b19962b4c68b89810011018e05d807300c608f41f2834b083a237c0884063817623b2019c07b0282024c019812306821bdc2f5875b00c61d7a0a0c7ff011a01cc03d8143047208f46a688df05d2110406bc75b0ebe453c2f58062817702ec039823d01ae287c58b40d7817608f406b811081b3437406c40bb812602ec0688111951e39ca04ac3e5120e3aea049c3e5012a024c4d281ec81770f941a08b17084a02a408882b113a902362ef862313360f9404680cd01c219347488b6a811b01ec05d83a70482188c4cd86e702b2192c04640bb848201ec05d81410ebe192c0ac414193360fec2a2876b145602ac72740bb84820f9405d899b0a8a28ac325875701420392039c0c3116a2224534862b00e6)))) (q (q (ReplayFast.packedGroup 6 0x152c71c804f0b8203f46914067808a058400a87031a6a126424f8d31249634ba022cd37006200543948073008a36346d284651fb610cc96d84d71a8617147ca8d551a9601ac6bb4045802a36340399317006201cc0b084a11b62019c37d8db31b5e145c21584470e92141407980810b6a355418880451b320acc1538d771b02042c1268d6908f2072c6ad4081a65e00c2033c161094200c4039852d00ce18ac389803f1f1e35a437d85b51b663554188818b03ee020432f863f16e236bc28b813281031ca4049844e80e70584394808100e5024e85a83e0811f0584394807388ca01ca040cdab0e521d244ca8161093636c437d8db30062148c3898729000a02b40a8875b065a3604354892680631c4c01886fb0eb101ce2fc8496809f1ca4027406b85e227e202dc0151a561d2c394872b00d6165402d8d230242467c8d78d21060e34a4178838f02c101ae39485cc809f016c2ca8e38806301ac0188db102c20054381807300621c4c38b84a1009e3692039c031002a1c0c9b98d3712860582035cd3700631d2438987290e2e19dc01881570b7e38e2018c01500d600c42bc80fb1a5501ae69a87490cee005438187130e521c5c0b08e390c92013e92585ba80631d2433b80311a7201ac42787c51a4a34b402781a3033e349c69181fb0c6501ae330850f0e52150429f84a5093e135c959404f8e5231a2018c4a502c100a600a8d2b0946361a012cd9109f634fa00ac2bb002900362ca8729001a024200ac2b91a5a1c046cb8161094a3662005c135001500260c18360800b00a4002802500e6000c01586ed06421d6410d862b06d6137c9a880e306524e8494e85331d0a12bc3a188ad116a21c4444801501fe04ec3348009256e035200ac00300520014039802b0dda0c841b583290eb2086c9a893a1253a131c1174005805600a40028031009e1bb43ac862b06420fb406188b7103622d44448003002a0024069840906664e8429980c10cd1013e190840112fa1bb47248ab70c3a16a406d80e50102013a00ac005006223bc015832107da392406188ad100a00a4001814307a20b0403585dd002a49d4016406b800a00c401586ed0eb218ac19084011c92030c45a8889115a1fcc0148143113a14cc291866900ba09b40514031800600a4002802b06421004376875912fa392406188b7103622d444488ad10e200c4069804b099500c64be86ed04d214a407284af0c564adc018832f0d7a1774334853306b24e82018c62b0cba03542ee80310cd1018e37b850280c3211c02040498bc20532002c00507d6030c45a8889115a21c401481430f7623bc02480bd00c2100409f862b0cae3cdc33480631e36023c610835f00d5023e26d86d719da4adc688406b996a33446698f0b1d99018e06188ab0db61b546568cb70b0a3304611868502a90186002814307d61eec724802b00c20174068834d16fd0186002814307d61eec724802b22620d34020c3eb27062dfa002c029018622b4030804110ae1fcc0158f75074a018c18f85dd00d61b5458287cf0d3a00142248b430d8e2d32035cb0316b60d7c06188ab16b21a2476681550ab22cfc3638b4880c7030c45687f300521b7436c8d17187617743e782ed079a3f9a030c1431ec501060a180611ec63dd440f80411cd50186724806100c60bbc64d82b300b9018e03081430052000c1f589cf1c920d341f5802900560acc15e86d102be0c1c2b58103091901860a1802900060fac4e7806b00930d3472483eb013a02a407882e1060500a601580490052392471d802b2576011c0a183eb0f76286a024d2bb008e000c03986ed064225f402887590502193426f8a32805300a446a88a88053392471d802b2576188c0238a2313d603940148055165e4e842a881010e96012202ace491c76011c1bd84bc80a31884376854b232602dc1ac80b480571c4c019879701261c6c2af82c100260144001814300561cf439d85ff137e2de45b28d7516dd01460a180131772004c0a187fd0057024c019871b0c4236b4376854b0d96464c2608bcb0c9a511c4f791d280271c4c030906f00c200ac001873d0e7606a40098b3f17da318c61682791e120bb46ba4013805601442e5873d0066024c030872d0e76011c0d482571156432c456887110ae1fcc78584d70d6a01544bd8af517ea207c4e9857d0272111c0538bc1204e09bc9c884af00264ada02ac02b00a2172c38d873d0066024c030872d0e76011c0d4805504ae22dc40d88ab0ff622b443888051e161ad41ae898b1e123e3409e8e7f04a204e40318d7508de1cdca2d40638b9630e4618868b024a1ee40314055800618845e3815b154208ec376855f070a152c8c984c100a9018601580510e76023c2e58061012a1b742cf40958b960e32047c0330e261e5c015873d011e02547848600812b1cf4015808f1e121b3a047c0930e361bb4365855f00560144019873d0e761cb438986230e9e207c25780470e8a22b442b8871012a023c95b862b14de474c4358381242d02563a288ab04ea1b6c367869912da2ca41ca8b2a8057024c019871b0dda1b2c01586210a9613049c38de906f500ae01980470e76024c38d86ed0d96122439e855f20ae02545e8892700a205841a9846508f63f2c858903d0d4621547bd91e50055028686587fb06ba0e540ae839f0d4a16aa04ac73b0066) (q (ReplayFast.packedGroup 6 0xf6202ec1431772004c30c861f124e003c1488d1880830f8c52f8041019e038c1598c128083297c898835100820ff406440378d6a297c39d82ef0b72033c066806b006e3234030913100b901ae03583eb191a0cbc924408b8cbe022c015803114be2d7436c8d1f2576014403940a3a1ba49240518b5d06be1ffc1d08c7907da088c40c82f30fe9028e315873b007d02863418b1a813f0fac035409b8c3a02e40f3405fa762017a04ac0c3001102163e7919704da0212000c00103d1024e000906c81230004421408f800209aa043c0010aa1020600083e880ff000422240738002260a036c001056d01ae000930480d300040b1406780023892032c0011d71016e00092c880b3000475b40578002098a027c0012141012e0009092808b0004393401580021d3a004c0050012015c1c980010012005402b89b10f2e06a436e86db0d9e29bc57d8087165100c60008796802b0004001800900ae1e5c0d4894a8013000c0b08005028600245e38b790e660d7400a8c6f0bce00c46318a27026a37e2018c00300122f1c3998161002a31bc2f387451156432c4598839000a02bc0188aa10296011400783c7088e31d45f58c5121ba0cba022c5e70c5a156c0e640318b2a060c04f8362802b000c0048bc702862de40028161008e26c41c9800f18c62a8454e8c750ab61ccc05090fe801300040a1800502c2002400a879713622fb4749839315162bd45b285d504ae22ac86588b3111e20e445687f3008e003c2ad897b178239f4782835f27222184137813717fa11ec87b868b0b5618dc089811d2332061c3e893131dbe12ac4608337025a1aca00ac009178200143138161000602bc0a1800916ca43745fc8af502fa0e141af85e70e8e262475f88b7026a206c2c889151d0a0bcc37684091dbe0fb410e83a10ebe09840f340098006001405786b502c21ccc00a800900620fbc02282c70e8a35d44b48ef5115a22ac45b806903ee20143fd881b07b6516c204811b061a094c66e80f70fbe1f843c991450f7201fc025818302ca031c23b8e528097437441a4045a1ba438441a8eff26cd00c6004802d800a005e86e8b02801300543998003000a02bc0b082e3001243840a582c70e8a22b4459880510e220e44be838502fa12bc5028447122a005c616802d187241545f5800f038a308200bc3ef1dea3e641ed4009802a1ccc0a18eff0e8a22b445b88051036002400b8f0908de026a004c015000a189c004873b006229940529241020e1b9201fc6ed0eb100c639d85630c4e299450280a5176e16fa004c7330006050c00a8eff0e8a22dc40d88ad100a027c00487e917463c242378c2c8013270c0044015828600144d88393002a2e8c00b808716dd0056000873302c200144d88797072608843a288ab008e003c00a8a75167e156c0508b58802b058400289b10726088478487330e8a22dc40d88ad100a22ac023800f08de026c616855b014230e2007c015000a43741b78015001e001401f8bf5018622dc40d873d1c9200c463590dd169228dc02580e8807f005400290dd006203e402280150e5e1d0c36d88b71036003c00290dd0dba244c579803f16560126724873d0095011600a800521ba343c36e8b4a801f0054002839121ba003c0d4836e801f005400280310e6643742bb8143175231ac5a48c3106be10fc1f783c5220609cc8ab9313030a0454007403f969a1b545a4403180060052014c5610249005600a80ef1991009600090688017002c1ef401591de0aac5a7400d816e02d406784bd00aa0daa000c04502c201240188029002a1ca46ce8d85062201646cb80011b2612546c882b508ca35c426b8bbb0049000601480591b2e04240278161007e14846c882b51f1e00546c28d7100520aa4000824d030600c438a87130e321d2c39487170b2a442400680911a9e16fc0d381a51c0e363c10d89f30d9a0bfc6c180af05ca2d742288b3c80b305840248499093e364c01f8d90809f012401487490e5231a42e6859511ca0242024c029057a3662018c031008b0af4014403f80521ca49dd40318df6365c6cc803100ca364a018d24b1b22127c0b04029806200fc93e8028807f00fc022816100921274252808f0a9636a2014c031265e01140b0804909461ca401f804f0a9611946a880310ce6358c0fb80290df6369c188818f01e614b438985950c7e2dc46d08517025201b46be82a11ae5013e00a804e807f01140b08049093a00c400a87130e521c5c71c805b0b8200fc027c7032496192201fc713008a1ca471c871700620584024849d00b617042ed8c69009e00fc93581b302061b740398d8a809f01140b080490e261ca471c87170062127402d85c10a46013c251805920fa351a02cc04502c20124018849d00b6128c38987291c721c5c2e085db0dba362c02c93b30102364202dc04f0e5231a471c85b51a92067c6c94049808a019c0248d2500b601ac2a5804f1a46067c696406b80923494022816100621ca42328d2f092a49f46984049808a0584018815700d634bc24a8d31265e00546958067008a055c37d8d3b062201a401885230e26012432f86730c7e152c6938b7101ee06340fb8d330a2e04ba024c04502c2055c0358d2f1a5a1ca42ed8049089e1b746c58081816601ce00a874b214d016600a874b00b23a1a035c067008a1c4c394871708ca) (ReplayFast.packedGroup 6 0x50c012891b15d6246450e87cf06be26240a4804d16b21cbc3448ecd0aaa04640228695049609ec3e49133022e1dc423a86b0802f004401640138006004400d804102c2050c63b85851a2e179c0098b5b0dd630ea009c1610022006c68b85e7028616140018c77002618ac0208005003a11842238009018622dc40d88ad100a30ec4c48135281a346c3978017001e19440148d0307da00ba00bc01b0022000c63b81430b0a058468b85e71876001400480c3115a1fcc3e7826f10c2004c31585a714b2295c020801d08c222dc40d88b5111220141c885f3212219ac33482f305da013c10f853508124c2c04e83f1037606e4681855d0075004e0018011003601040028009018622dc40d801721ba131401e801318ee345c5ad80f515b1004e36c8011000a01040048017098a3bfc86e8037001e000c06188b7103622d444488ad100a05840a18aeb12322c445a88b59160620d4397835f13e219bc20681490c5e18c40094017802e004400d80051a061b6486e8b3e806f005c01a801b000a010400e84630012030c45688050c4e050c00885650332017c0db804b00d2194c01a80050082159400d8627003a118c02f804b00d2004401b8041000a15940048035003a118c00d862700be012c0348199036e030c456880502863d8c374892a802f006c00880431a3634540a18bb50e62001400480c3115a21c44558049001e41542ad86d90d764e4400b4049800a0024020801d08c611840088a55143a006c68d8143176a00d406188ad100a15940cc807f187206dc03492a716b1010e00e81610baa00d400d8041000a118423184470012030c45988390c4e414c2998d67143a005495c813f0eb2151c37080ab1242028414e40358e7a0022017c009018622ac86588b3111e20e41c8816120a611ec87b853309aa12a42d6811f0aba0a2403b815707720acc2eb829b008604aa00dc0090e7a006a010c831115e152c0d8401b800a002401087250082007423187211aba15a400082990c1a1bb400d8e4902a6140c5e54021800a0024020801d08c6023c04c8041000a189c04b802f1ace1bec346401d800a01043278049008200140048a050b2e007416480b1137a0a649d680410592498c7ce80050012281405889bd0532001450285650e4a1c7402080091d8a0e940a987ed067d007600e8005140a159c2b2871d008200243138021006a3bec02984010641014e0108005140a15943138567008200d477d85050a3e1c7432e803e806b010400281e31efd008606e8004803b00147f180410012058431380530a963b94813801d004202c496f81e303be122460c80bf0b1e0414406803505320dc438e83c080a72354020404980820014313943b009214dc2b38a04809309b401e80030022010400286272876002406188b71036050c029804916f1014e0028009018622b43f9800300220104313943b116e206c3e78049181500f60088009018622b43f981430079010600280090082189c02980470126021a029c00521ba014c00280090e7a0104190807312fa1bb4724803f0b5210042b28269179628147dc891504c246949d040538082001486e806c8083001486e8b2e807b00dc3e78f62807717440e7856f0b4e088c09340378b4630ea014c92b081606dc10e809a80230044012d0dd0009006e724873d08a500460088025002200f40a183c9000e251453740138a72043a008c03700221b744924011806e1b7450880370012010400886dd000a05842bb873d0286030c459888f1156004c3f9831f0daa2d7c7b1891f0e5e1a141af87cf232e09dc1389391026a155408c8131119e024450e803b00ae054c02985f300fa2f2c00d86e112421ab423a802880a7058439e800f18e22d0c04e82ef00b2013e0558e6280832cbc01bc97d006e1b7435a8009018622dc40d8013100a22440a1800500da1bb439e8e49010e159483985a904d201941f685470912157c07386830d26051c22386db0d3e2c2457d8ae3081245bc93a403780121bb47249073004f018c200837a803f23540084013915a0252006d1ff02c1002e61e800b001a15b404540118e7a259c71d8e4925760154072400d8016022c3118c8d249220c42a593a103620d1ca23806306f5002e0a18bb906be01ac007800b0112004c63c8d1913b233bc313800d16ba32340b085e92492028c682892709fe01ec029400d801602240a18bb906be01ac0078d1913b24374677400b8016003486e8c8c801b002c4af806b001e00ac677800d1a32002c66a803f0c56438c0b0400d8726022a005c01314be002c023862104760e4c015854b25760034406400b80d630f4007801302862ee463c801f001609b43e787f10fee21bc42e802719de176c008402781660fac0a5806e803f009c0a18bb9187a0d7c0078d190dda007c8708d0502c2249c076828d18e1007e00780131a32297c677802b0ab20c8401f821b0c56176c01b929d095e14a400f8a30806f00ac1908067217605f403884be804f347c4778f668027050c5dc80270ffe004a013c0370dda009c7b78321007e0ff41fd852306f6323201bd249004f0d441f18a5f006e4e844428027264623b42648103214d00de68f89a71802013c0a18bb9187a0d7c01b8d050d6a058402e8041130e0b0449d8081006a00e42aa85751a32249c2e78689240a2194403862b114a))) (q (ReplayFast.packedGroup 4 0x9a422990770e3a51a40194001800e010400487eb0dda002c0be80010e0625bc1b4834706d600cc976814b00ea0b42000c007008200241c284af02fa003c001897d001614cc2a79077002a1cec1d0836b007e020c31587230d26005c23988cf028a000200bc6dd002e006c6c58ec2802b001c020800902fa002c502802b06d6395c01f400780820024003834d2742027c477800b22c6008c1178403047e474a005c003008600c4505800b008e003c0018143002a009400f80870052156c0168275007613440464015804225f401592bb00a200d2003c5df21ba0f8c1a88405128a00f463488ef002a00dc232800700b607940eb92df1e01001e1a88ff70032001c0b0840505c63a0475482b1053e38cc7e680790dbd010e36a800880831b54001400b8db6000e001800a807b000c044403b8006249a01bc00306a500d60018c8c805f000c65c402d80062f82014c003166900960018b94803f000c661401d8006333a00dc0031679005e0018b568027000c61240118006257a004c00300161b745b188ef12bd001692480038012010400f80130db20044001802516a1000e0208009018622b440287f30006050c0088017000a2de40428b10800b005c0b085e70026004401a801b0082001400e846108c6002406188b3111e22b440287f30722) (q (ReplayFast.packedGroup 2 0x1c190803f01960fb41609275100e2164006400791de0042000c0410012001c000832f00690006003804100121bb4000806d00e61c6c2af86cb002a005c01c8481125a133438191d301c24d4200bc00b05b242ec72b91d2802b002c7b780df182e1202000c007008200244be86ed001600041ab8f6f01be) (ReplayFast.packedGroup 1 0x70002000c724873d000a009c1904007806a000e47790dd0006001c36d802e800f027c007800b11de000c0a180010e7a1b6c009801d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36474 : (runProg 6 (evenMask 217) (s36474,get4 s36474 0) p36474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h93 h108 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R Z7723 u108 108),(R u1 Z3 1)⟩,⟨(R u7 Z720 7),(R Z4531 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1598 127),(R (R Z5497 u114 114) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2323,Z6801,Z2323,Z2323⟩⟩,⟨⟨(R Z165 u20 20),Z3756,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z901 84),Z4789,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,(R Z5656 u100 100),Z1788,Z1788⟩,⟨(R (R Z2506 u108 108) u128 128),Z6940,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4196,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),(R Z5228 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1973 u118 118),(R (R Z5802 u114 114) u115 115),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7148 u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z545,(R Z4351 u115 115),Z545,Z545⟩,⟨Z1317,(R Z5353 u100 100),Z1317,Z1317⟩,⟨(R Z2160 u58 58),(R Z6434 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,Z7461,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7754 u28 28),(R u65 Z21 65)⟩,⟨Z775,Z4575,Z775,Z775⟩,⟨(R Z1656 u128 128),(R (R Z5536 u93 93) u114 114),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 Z2388 126),(R Z6843 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4832 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1831,(R (R Z5687 u100 100) u114 114),Z1831,Z1831⟩,⟨Z2625,(R Z6996 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u65 Z415 65),Z4238,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z5253 u100 100) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z5954,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7208,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z577,(R Z4390 u93 93),Z577,Z577⟩,⟨Z1369,Z5383,Z1369,Z1369⟩,⟨Z2202,Z6606,Z2202,Z2202⟩,⟨Z3417,Z7515,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R Z7812 u108 108),(R u1 Z37 1)⟩,⟨(R u78 Z800 78),(R Z4649 u114 114),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1703 65),(R Z5587 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2430 127),Z6868,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3895,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z4859,Z1023,Z1023⟩,⟨Z1900,Z5721,Z1900,Z1900⟩,⟨Z2735,(R Z7072 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z462 u14 14),Z4275,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1210,(R Z5280 u115 115),Z1210,Z1210⟩,⟨(R Z2055 u56 56),Z6078,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7261 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4428,Z625,Z625⟩,⟨Z1393,(R (R Z5425 u93 93) u114 114),Z1393,Z1393⟩,⟨(R Z2239 u108 108),Z6725,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3470,(R Z7591 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z4695 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5618,Z1743,Z1743⟩,⟨Z2459,Z6893,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z331 71),Z3998,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1075 u93 93),(R Z5196 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1931,Z5757,Z1931,Z1931⟩,⟨Z2825,(R Z7108 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z512,(R Z4314 u93 93),Z512,Z512⟩,⟨(R u57 Z1244 57),(R (R Z5305 u115 115) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2105,(R Z6310 u28 28),Z2105,Z2105⟩,⟨Z3317,(R Z7373 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z693 78),(R Z4478 u100 100),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u126 Z1539 126),(R Z5462 u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2256,Z6756,Z2256,Z2256⟩,⟨Z3522,Z7634,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7735 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4539,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5514 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2336,Z6811,Z2336,Z2336⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨Z917,(R Z4797 u124 124),Z917,Z917⟩,⟨(R Z1813 u100 100),(R (R Z5661 u100 100) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2518 57),Z6959,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4209,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5236,Z1129,Z1129⟩,⟨Z1977,(R Z5812 u124 124),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7155,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z550,(R Z4364 u124 124),Z550,Z550⟩,⟨Z1337,(R Z5359 u100 100),Z1337,Z1337⟩,⟨Z2180,Z6506,Z2180,Z2180⟩,⟨Z3376,Z7469,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7765 u28 28) u108 108),(R u65 Z25 65)⟩,⟨(R Z780 u14 14),Z4590,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z5545 u93 93) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6849,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u78 Z287 78),Z3854,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4839 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1842 u52 52),(R (R (R Z5693 u100 100) u114 114) u115 115),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2632,(R Z7012 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),(R Z4247 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5259,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5974,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7223 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z584,(R Z4396 u93 93),Z584,Z584⟩,⟨Z1375,(R Z5391 u114 114),Z1375,Z1375⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,⟨Z3425,Z7547,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7827 u108 108),(R u1 Z41 1)⟩,⟨Z809,(R Z4655 u115 115),Z809,Z809⟩,⟨Z1714,(R (R Z5592 u100 100) u114 114),Z1714,Z1714⟩,⟨Z2434,(R Z6878 u108 108),Z2434,Z2434⟩⟩,⟨⟨(R u71 Z318 71),Z3931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1038,(R Z4866 u124 124),Z1038,Z1038⟩,⟨Z1909,(R Z5730 u124 124),Z1909,Z1909⟩,⟨Z2761,Z7081,Z2761,Z2761⟩⟩,⟨⟨(R u78 Z478 78),Z4283,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u120 Z1217 120),(R Z5286 u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2064 120),Z6142,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3205 126),(R Z7274 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4438,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1425 84),Z5439,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2244,Z6735,Z2244,Z2244⟩,⟨Z3488,(R Z7596 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3727,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z4716 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5623 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6897 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4010,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1080 54),Z5201,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u54 Z1940 54),Z5770,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7121,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z518,(R Z4324 u100 100),Z518,Z518⟩,⟨(R u57 Z1251 57),(R Z5325 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),(R Z6334 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z7413 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z700 78),(R Z4488 u100 100),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5471 u124 124),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2260,Z6761,Z2260,Z2260⟩,⟨Z3546,Z7653,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7742 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4554,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,(R (R Z5522 u93 93) u100 100),Z1635,Z1635⟩,⟨(R Z2345 u125 125),(R Z6825 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3776,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),(R Z4815 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u115 115),(R Z5668 u100 100),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2550 121),Z6973,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z386,Z4220,Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z5241 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z5824 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7167 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z557,(R (R Z4375 u93 93) u100 100),Z557,Z557⟩,⟨Z1341,(R Z5367 u114 114),Z1341,Z1341⟩,⟨Z2187,(R Z6538 u28 28),Z2187,Z2187⟩,⟨Z3384,Z7489,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7778 u108 108),(R u65 Z29 65)⟩,⟨(R u78 Z787 78),(R Z4603 u115 115),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u1 Z1675 1),(R (R Z5560 u93 93) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2405,Z6858,Z2405,Z2405⟩⟩,⟨⟨(R u78 Z291 78),Z3861,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1010 84),(R (R Z4844 u100 100) u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1873,(R (R Z5703 u100 100) u124 124),Z1873,Z1873⟩,⟨(R Z2637 u52 52),Z7037,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4258 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5263 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6002,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R Z7244 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4403 u93 93) u115 115),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1379,Z5399,Z1379,Z1379⟩,⟨Z2228,(R Z6674 u108 108),Z2228,Z2228⟩,⟨Z3437,Z7567,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R Z7845 u108 108),(R u65 Z62 65)⟩,⟨(R u1 Z821 1),(R (R Z4674 u114 114) u115 115),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1726,(R Z5602 u114 114),Z1726,Z1726⟩,⟨(R u127 Z2439 127),Z6885,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3967 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,(R Z4874 u124 124),Z1049,Z1049⟩,⟨Z1921,(R (R Z5738 u114 114) u115 115),Z1921,Z1921⟩,⟨(R (R Z2770 u118 118) u125 125),Z7096,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4291 u114 114),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u120 Z1223 120),(R Z5292 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2076 120),Z6202,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z3254 127),(R Z7287 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4446 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1434 84),(R Z5447 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2248,Z6743,Z2248,Z2248⟩,⟨Z3500,Z7613,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z4774,Z873,Z873⟩,⟨Z1765,Z5634,Z1765,Z1765⟩,⟨Z2482,Z6905,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z339 7),Z4020,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z5211,Z1088,Z1088⟩,⟨Z1952,(R Z5779 u115 115),Z1952,Z1952⟩,⟨(R u120 Z2855 120),(R Z7129 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z525,Z4334,Z525,Z525⟩,⟨(R u121 Z1276 121),(R Z5336 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z6362 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,(R Z7430 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4495 u100 100) u115 115),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1555,Z5477,Z1555,Z1555⟩,⟨Z2266,(R Z6783 u28 28),Z2266,Z2266⟩,⟨Z3563,(R Z7692 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3618,(R Z7749 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4567 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1644,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1644,Z1644⟩,⟨(R u126 Z2380 126),(R Z6835 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),Z4827,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1823,(R Z5676 u100 100),Z1823,Z1823⟩,⟨(R u54 Z2567 54),Z6985,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4229 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),(R Z5249 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z7192 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4383 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1361,Z5375,Z1361,Z1361⟩,⟨Z2194,(R (R Z6554 u28 28) u108 108),Z2194,Z2194⟩,⟨Z3390,(R Z7502 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,(R Z7799 u108 108),(R u65 Z33 65)⟩,⟨(R u78 Z796 78),(R Z4630 u115 115),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1695 65),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z6863,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4852,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1895,(R Z5715 u124 124),Z1895,Z1895⟩,⟨(R u54 Z2723 54),Z7047,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z450,Z4263,Z450,Z450⟩,⟨(R Z1203 u20 20),(R Z5271 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,Z6018,Z2048,Z2048⟩,⟨(R u57 Z3034 57),(R (R Z7253 u28 28) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z615,(R (R Z4416 u93 93) u124 124),Z615,Z615⟩,⟨Z1388,(R (R Z5406 u114 114) u124 124),Z1388,Z1388⟩,⟨Z2235,Z6716,Z2235,Z2235⟩,⟨Z3446,(R Z7584 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R Z4680 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z5611 u114 114),Z1734,Z1734⟩,⟨(R u127 Z2444 127),Z6889,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u93 93),(R Z4890 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1925,(R (R Z5745 u115 115) u124 124),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7101,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z496,Z4300,Z496,Z496⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5298 u114 114) u115 115),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2089 57),(R Z6254 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7313,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4464 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5454,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2252,Z6749,Z2252,Z2252⟩,⟨Z3506,(R Z7623 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z156,Z3750,Z156,Z156⟩,⟨(R Z885 u20 20),(R Z4782 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,(R (R Z5641 u114 114) u124 124),Z1771,Z1771⟩,⟨(R Z2502 u108 108),Z6921,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4042 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,(R (R Z5223 u93 93) u100 100),Z1108,Z1108⟩,⟨Z1961,(R Z5794 u124 124),Z1961,Z1961⟩,⟨(R u127 Z2866 127),(R (R Z7133 u28 28) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z540,Z4344,Z540,Z540⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5346 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2140,Z6398,Z2140,Z2140⟩,⟨Z3352,(R Z7446 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),Z4514,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1586 127),(R Z5488 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6788,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,Z7712,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7727 u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R Z4532 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u93 93),(R Z5499 u115 115),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2330,(R Z6802 u108 108),Z2330,Z2330⟩⟩,⟨⟨(R Z166 u20 20),Z3757,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z902 84),Z4792,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1789,(R (R Z5657 u100 100) u114 114),Z1789,Z1789⟩,⟨Z2507,(R Z6942 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z364 71),(R Z4199 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u118 118),(R (R Z5229 u93 93) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1974 u118 118),(R Z5803 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7151,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z546,Z4354,Z546,Z546⟩,⟨Z1326,(R Z5354 u100 100),Z1326,Z1326⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6454 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z7463,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7755 u28 28) u108 108),(R u65 Z22 65)⟩,⟨Z777,(R Z4582 u124 124),Z777,Z777⟩,⟨(R Z1657 u128 128),(R Z5538 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R Z271 u14 14),Z3835,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1001 84),(R Z4833 u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1833,(R (R Z5688 u100 100) u115 115),Z1833,Z1833⟩,⟨Z2626,(R (R Z6997 u28 28) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z418 65),Z4239,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5254 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5958,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z7211 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z578,(R Z4391 u93 93),Z578,Z578⟩,⟨Z1370,(R Z5384 u114 114),Z1370,Z1370⟩,⟨Z2204,Z6610,Z2204,Z2204⟩,⟨Z3420,(R Z7518 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R Z7814 u108 108),(R u1 Z38 1)⟩,⟨Z801,(R Z4650 u114 114),Z801,Z801⟩,⟨(R u65 Z1704 65),(R Z5588 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,(R Z6870 u108 108),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z315 7),Z3915,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1027,Z4861,Z1027,Z1027⟩,⟨Z1902,(R Z5723 u124 124),Z1902,Z1902⟩,⟨Z2738,Z7075,Z2738,Z2738⟩⟩,⟨⟨(R u78 Z472 78),Z4276,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u120 Z1212 120),Z5281,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2056 u56 56),(R Z6086 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7265,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4430,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1421,Z5432,Z1421,Z1421⟩,⟨(R Z2240 u108 108),(R Z6727 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3471,(R Z7592 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),(R (R Z4702 u115 115) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5619 u114 114),Z1756,Z1756⟩,⟨Z2461,Z6894,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z332 71),Z4000,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5197,Z1076,Z1076⟩,⟨(R u54 Z1934 54),(R Z5759 u124 124),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2838,Z7110,Z2838,Z2838⟩⟩,⟨⟨Z514,(R Z4316 u93 93),Z514,Z514⟩,⟨(R u57 Z1245 57),(R Z5308 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2112 121),Z6318,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,(R Z7379 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z695 78),(R Z4482 u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1541 126),Z5466,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2257,Z6757,Z2257,Z2257⟩,⟨Z3524,(R Z7643 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7737 u28 28) u108 108),(R u1 Z9 1)⟩,⟨(R u71 Z736 71),(R Z4546 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5515 u93 93) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2339,(R Z6814 u108 108),Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,(R Z4807 u114 114),Z928,Z928⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5663 u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z2521 57),(R Z6961 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4212,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5237,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5817 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z7159 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z551,(R Z4370 u93 93),Z551,Z551⟩,⟨Z1338,(R (R Z5361 u100 100) u124 124),Z1338,Z1338⟩,⟨(R Z2183 u108 108),Z6514,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3378,(R Z7470 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7769,(R u65 Z26 65)⟩,⟨(R Z782 u14 14),Z4594,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5552 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6851,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z288 78),Z3858,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1007 84),(R Z4840 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1843 u52 52),(R (R Z5694 u100 100) u114 114),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2633,Z7015,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z427 65),(R Z4248 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5260,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7227,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z593,(R (R Z4399 u93 93) u114 114),Z593,Z593⟩,⟨Z1376,Z5393,Z1376,Z1376⟩,⟨Z2213,(R Z6638 u108 108),Z2213,Z2213⟩,⟨Z3427,(R Z7548 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7829 u108 108),(R u1 Z42 1)⟩,⟨Z811,Z4659,Z811,Z811⟩,⟨Z1720,(R (R Z5596 u100 100) u124 124),Z1720,Z1720⟩,⟨(R u127 Z2435 127),(R Z6880 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z4869,Z1044,Z1044⟩,⟨Z1914,(R Z5732 u114 114),Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),Z7088,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z479 78),Z4284,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1219 84),(R Z5287 u115 115),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2070 120),(R Z6154 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3206 126),Z7275,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4440,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1426,(R Z5443 u100 100),Z1426,Z1426⟩,⟨Z2245,(R Z6738 u28 28),Z2245,Z2245⟩,⟨Z3489,Z7605,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z4770 u93 93),Z859,Z859⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5626 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6898,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4012,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,(R Z5202 u114 114),Z1082,Z1082⟩,⟨(R u54 Z1943 54),(R Z5772 u124 124),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2851 u63 63),Z7122,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z519,Z4328,Z519,Z519⟩,⟨(R u121 Z1265 121),(R (R Z5328 u93 93) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6346,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z7416,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4490 u100 100) u114 114),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5474,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2261,(R Z6769 u28 28),Z2261,Z2261⟩,⟨Z3547,(R Z7674 u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R Z7743 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4562,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R (R Z5524 u93 93) u100 100),Z1637,Z1637⟩,⟨(R Z2346 u125 125),(R Z6829 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),(R Z4819 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R (R Z5670 u100 100) u124 124),Z1819,Z1819⟩,⟨(R u121 Z2551 121),(R Z6982 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z387,Z4224,Z387,Z387⟩,⟨(R u7 Z1141 7),Z5243,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R (R Z5826 u114 114) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z7169 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z559,(R Z4379 u93 93),Z559,Z559⟩,⟨Z1352,Z5369,Z1352,Z1352⟩,⟨(R Z2188 u108 108),(R Z6542 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7783 u108 108),(R u65 Z30 65)⟩,⟨(R u78 Z788 78),(R Z4614 u124 124),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1689 65),(R (R Z5566 u93 93) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2406,(R Z6859 u108 108),Z2406,Z2406⟩⟩,⟨⟨(R u78 Z293 78),Z3862,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4845 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1879,Z5710,Z1879,Z1879⟩,⟨(R Z2638 u52 52),Z7041,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z436,(R Z4259 u93 93),Z436,Z436⟩,⟨Z1182,Z5264,Z1182,Z1182⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z7248 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4407 u93 93),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1384,(R Z5401 u124 124),Z1384,Z1384⟩,⟨Z2232,(R Z6698 u108 108),Z2232,Z2232⟩,⟨Z3441,(R Z7568 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R (R Z4675 u114 114) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1728,Z5604,Z1728,Z1728⟩,⟨Z2440,Z6886,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z324 71),Z3982,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1053,(R Z4883 u114 114),Z1053,Z1053⟩,⟨Z1922,(R Z5739 u114 114),Z1922,Z1922⟩,⟨(R Z2771 u125 125),(R Z7097 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z486,(R Z4292 u114 114),Z486,Z486⟩,⟨(R u120 Z1224 120),(R Z5293 u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2078 u100 100),Z6206,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 Z3255 127),(R Z7289 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z684 78),Z4456,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1437 84),(R (R Z5448 u100 100) u114 114),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2249,(R Z6744 u108 108),Z2249,Z2249⟩,⟨Z3501,(R Z7614 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z881,Z4777,Z881,Z881⟩,⟨Z1767,(R Z5636 u124 124),Z1767,Z1767⟩,⟨Z2489,Z6910,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z340 7),Z4022,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u54 Z1089 54),Z5214,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1954,(R (R Z5781 u115 115) u124 124),Z1954,Z1954⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7130 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z526,Z4338,Z526,Z526⟩,⟨(R u121 Z1277 121),(R (R Z5338 u93 93) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z7434 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4498 u100 100),Z705,Z705⟩,⟨Z1564,(R Z5479 u124 124),Z1564,Z1564⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨Z3564,(R (R Z7693 u28 28) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7750 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4568 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R Z5532 u93 93),Z1649,Z1649⟩,⟨(R u126 Z2382 126),(R Z6840 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u84 Z948 84),Z4828,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,(R (R Z5678 u100 100) u124 124),Z1825,Z1825⟩,⟨Z2570,(R Z6992 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u1 Z398 1),(R Z4232 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5250 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R (R Z5853 u114 114) u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z573,(R Z4384 u93 93),Z573,Z573⟩,⟨(R Z1363 u28 28),(R Z5376 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,(R Z6558 u28 28),Z2196,Z2196⟩,⟨Z3412,Z7503,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,Z7800,(R u65 Z34 65)⟩,⟨(R u78 Z797 78),(R Z4631 u115 115),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1698 65),(R (R Z5573 u93 93) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u63 63),Z6864,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4853 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1897,Z5717,Z1897,Z1897⟩,⟨(R u54 Z2725 54),(R Z7049 u108 108),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z456,(R Z4266 u100 100),Z456,Z456⟩,⟨(R (R Z1205 u20 20) u56 56),Z5273,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2052,Z6026,Z2052,Z2052⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7254 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z618,(R Z4421 u100 100),Z618,Z618⟩,⟨Z1389,(R Z5408 u115 115),Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z6721 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R (R Z4686 u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R Z5612 u115 115),Z1735,Z1735⟩,⟨(R u127 Z2446 127),Z6890,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3990,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1072,(R (R Z4892 u114 114) u124 124),Z1072,Z1072⟩,⟨(R u54 Z1927 54),(R Z5748 u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7103 u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z499,(R Z4306 u124 124),Z499,Z499⟩,⟨(R u120 Z1228 120),(R Z5299 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2095 57),(R Z6278 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7322 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4470 u100 100),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5455,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,Z6750,Z2253,Z2253⟩,⟨Z3517,(R Z7627 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3752,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z887 u20 20),Z4786,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,(R Z5643 u115 115),Z1773,Z1773⟩,⟨(R (R Z2503 u108 108) u128 128),Z6925,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4044 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,(R Z5224 u93 93),Z1114,Z1114⟩,⟨Z1963,(R Z5796 u114 114),Z1963,Z1963⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7136 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z541,(R Z4345 u114 114),Z541,Z541⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5347 u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2151,(R Z6410 u28 28),Z2151,Z2151⟩,⟨Z3353,(R Z7448 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),Z4518,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1588 127),(R Z5492 u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6789 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3572,Z7713,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7729 u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R Z4535 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5504 u124 124),Z1606,Z1606⟩,⟨Z2332,(R Z6808 u28 28),Z2332,Z2332⟩⟩,⟨⟨(R u84 Z184 84),Z3759,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z904 84),(R Z4793 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1790,(R (R Z5658 u100 100) u115 115),Z1790,Z1790⟩,⟨(R u57 Z2509 57),Z6950,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4200 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u118 118),(R Z5231 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1975 u118 118),(R (R Z5805 u114 114) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),Z7153,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z4356,Z547,Z547⟩,⟨Z1331,(R Z5356 u100 100),Z1331,Z1331⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6494 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,(R Z7464 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3637,(R (R Z7759 u28 28) u108 108),(R u65 Z23 65)⟩,⟨Z778,(R Z4583 u124 124),Z778,Z778⟩,⟨(R Z1658 u128 128),(R (R Z5540 u93 93) u124 124),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u126 Z2391 126),(R Z6845 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z272 u14 14),Z3837,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4834,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1836,(R Z5689 u100 100),Z1836,Z1836⟩,⟨Z2629,Z7002,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z421 65),Z4240,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z5256 u100 100) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z5962,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z580,(R Z4392 u93 93),Z580,Z580⟩,⟨Z1372,Z5386,Z1372,Z1372⟩,⟨Z2207,(R Z6614 u108 108),Z2207,Z2207⟩,⟨Z3422,(R Z7522 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7823 u108 108),(R u1 Z39 1)⟩,⟨Z802,(R Z4652 u114 114),Z802,Z802⟩,⟨Z1706,(R Z5589 u100 100),Z1706,Z1706⟩,⟨Z2432,(R Z6874 u108 108),Z2432,Z2432⟩⟩,⟨⟨(R u7 Z316 7),(R Z3919 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1030,(R Z4862 u114 114),Z1030,Z1030⟩,⟨Z1903,(R Z5726 u114 114),Z1903,Z1903⟩,⟨Z2757,Z7076,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z473 78),Z4278,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1213 84),(R Z5283 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,(R Z6130 u28 28),Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7268 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4432,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1422 84),Z5434,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2241,Z6731,Z2241,Z2241⟩,⟨Z3472,(R (R Z7593 u28 28) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R u65 Z853 65),(R (R Z4703 u115 115) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5620 u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2463,Z6895,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z333 71),(R Z4002 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,Z5198,Z1077,Z1077⟩,⟨(R u54 Z1936 54),(R Z5766 u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2848 u56 56),(R Z7114 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z515,Z4318,Z515,Z515⟩,⟨(R u57 Z1248 57),(R Z5321 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6322,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z7384 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z696 78),(R Z4485 u100 100),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5467 u114 114),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2258,Z6759,Z2258,Z2258⟩,⟨Z3525,(R Z7644 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,(R Z7740 u28 28),(R u1 Z11 1)⟩,⟨(R u71 Z739 71),(R Z4547 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5517 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u125 125),(R Z6819 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3764,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z932,Z4809,Z932,Z932⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5665 u100 100),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z2524 57),Z6964,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4216,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5238,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5821 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z7162,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z553,(R Z4371 u93 93),Z553,Z553⟩,⟨Z1339,Z5363,Z1339,Z1339⟩,⟨(R Z2185 u108 108),(R Z6518 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3380,(R Z7479 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7772 u108 108),(R u65 Z27 65)⟩,⟨Z783,(R Z4600 u114 114),Z783,Z783⟩,⟨(R u1 Z1669 1),(R (R Z5553 u93 93) u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2402,(R Z6852 u108 108),Z2402,Z2402⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u84 Z1008 84),(R Z4842 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1844 u52 52),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2634 u52 52),(R Z7018 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4254,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5261,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z5990 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z7234 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4400 u93 93) u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1377,(R Z5397 u114 114),Z1377,Z1377⟩,⟨Z2214,Z6642,Z2214,Z2214⟩,⟨Z3428,(R Z7557 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R Z7837 u108 108),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z4666 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨(R u127 Z2437 127),Z6882,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3947,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R Z4870 u114 114),Z1046,Z1046⟩,⟨Z1919,Z5734,Z1919,Z1919⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7091 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z482,Z4286,Z482,Z482⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5288,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2071,Z6178,Z2071,Z2071⟩,⟨(R u126 Z3209 126),(R Z7279 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z681 78),Z4443,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1428 84),(R Z5444 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2246,Z6740,Z2246,Z2246⟩,⟨Z3491,(R Z7608 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z4772 u100 100),Z864,Z864⟩,⟨(R Z1763 u114 114),Z5628,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2479 u64 64),Z6900,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u54 Z1083 54),Z5204,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1946 u46 46),(R Z5775 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7124 u108 108),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z522,Z4330,Z522,Z522⟩,⟨(R u121 Z1270 121),(R Z5333 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6354,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z7418,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4492 u100 100) u114 114),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1553,(R Z5475 u114 114),Z1553,Z1553⟩,⟨Z2262,Z6772,Z2262,Z2262⟩,⟨Z3548,(R Z7689 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R (R Z7744 u28 28) u108 108),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4564,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R (R Z5525 u93 93) u100 100),Z1638,Z1638⟩,⟨(R Z2347 u125 125),Z6831,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3784,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z4820 u93 93) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1820,(R Z5673 u100 100),Z1820,Z1820⟩,⟨(R (R Z2556 u114 114) u115 115),Z6983,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u1 Z389 1),Z4226,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z5247 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R (R Z5838 u114 114) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z7181,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z561,(R Z4380 u93 93),Z561,Z561⟩,⟨Z1355,(R Z5371 u124 124),Z1355,Z1355⟩,⟨Z2189,(R Z6546 u28 28),Z2189,Z2189⟩,⟨Z3386,Z7494,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R Z7787 u108 108),(R u65 Z31 65)⟩,⟨Z791,(R Z4627 u114 114),Z791,Z791⟩,⟨(R u65 Z1692 65),(R Z5568 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6860,Z2412,Z2412⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4847 u100 100) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1893,(R Z5711 u114 114),Z1893,Z1893⟩,⟨Z2719,(R Z7043 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z440,(R Z4260 u93 93),Z440,Z440⟩,⟨Z1184,(R Z5266 u124 124),Z1184,Z1184⟩,⟨Z2035,Z6010,Z2035,Z2035⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4414 u93 93) u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1385,(R (R Z5403 u114 114) u115 115),Z1385,Z1385⟩,⟨Z2233,Z6713,Z2233,Z2233⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z825 1),(R (R Z4676 u114 114) u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,Z5608,Z1729,Z1729⟩,⟨(R u127 Z2441 127),Z6887,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3984,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1056,(R Z4887 u124 124),Z1056,Z1056⟩,⟨Z1923,(R (R Z5741 u114 114) u124 124),Z1923,Z1923⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7099,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z490,(R Z4294 u115 115),Z490,Z490⟩,⟨(R u84 Z1225 84),Z5294,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z6218 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3256 127),Z7308,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4462 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1443 u124 124),(R Z5450 u100 100),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2250,Z6745,Z2250,Z2250⟩,⟨Z3503,Z7617,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z4778 u114 114),Z882,Z882⟩,⟨Z1768,(R (R Z5638 u114 114) u115 115),Z1768,Z1768⟩,⟨Z2495,(R Z6913 u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z341 7),(R Z4026 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,(R Z5216 u114 114),Z1103,Z1103⟩,⟨Z1955,(R Z5784 u124 124),Z1955,Z1955⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7131 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z529,Z4340,Z529,Z529⟩,⟨Z1288,Z5342,Z1288,Z1288⟩,⟨Z2131,Z6378,Z2131,Z2131⟩,⟨Z3341,Z7437,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4506 u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),(R Z5482 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2310,Z6786,Z2310,Z2310⟩,⟨Z3566,Z7705,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7751 u28 28),(R u65 Z19 65)⟩,⟨Z758,(R Z4570 u115 115),Z758,Z758⟩,⟨(R Z1654 u128 128),(R Z5533 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6841 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R Z268 u14 14),Z3824,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z969 u115 115),Z4829,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1827,(R (R Z5681 u100 100) u114 114),Z1827,Z1827⟩,⟨(R u54 Z2579 54),(R Z6993 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4235 u115 115),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1149 7),(R Z5251 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7198 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z574,(R Z4386 u93 93),Z574,Z574⟩,⟨(R Z1364 u28 28),Z5378,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,(R Z6566 u28 28),Z2198,Z2198⟩,⟨Z3413,Z7505,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7802,Z35⟩,⟨(R u78 Z798 78),(R Z4643 u124 124),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1700 65),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2427 u63 63),(R Z6865 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4855,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1898,Z5718,Z1898,Z1898⟩,⟨(R u54 Z2726 54),Z7052,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z460,Z4271,Z460,Z460⟩,⟨(R Z1206 u56 56),(R Z5275 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2053 u56 56),Z6030,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7256 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4422 u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1391,(R (R Z5410 u115 115) u124 124),Z1391,Z1391⟩,⟨(R Z2237 u108 108),Z6723,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3449,(R Z7589 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R (R Z4687 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z5613,Z1736,Z1736⟩,⟨Z2449,(R Z6891 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z329 71),(R Z3994 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u93 93),(R Z4894 u115 115),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1928,Z5754,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7106,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z503,(R Z4307 u124 124),Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R Z5301 u114 114) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z6298,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7358 u28 28) u108 108),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4473 u100 100),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5458 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2254,Z6753,Z2254,Z2254⟩,⟨Z3519,(R Z7629 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3753,Z163,Z163⟩,⟨(R u84 Z891 84),(R Z4787 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1779,(R Z5653 u100 100),Z1779,Z1779⟩,⟨(R Z2504 u128 128),Z6929,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4191,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R Z5225 u93 93),Z1119,Z1119⟩,⟨Z1965,Z5798,Z1965,Z1965⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7145,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z543,(R Z4348 u114 114),Z543,Z543⟩,⟨(R (R Z1312 u28 28) u58 58),Z5348,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6418,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,(R (R Z7449 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4520,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1589 127),(R (R Z5494 u114 114) u115 115),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R Z7714 u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R Z7734 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4537,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5511 u93 93),Z1614,Z1614⟩,⟨Z2334,Z6810,Z2334,Z2334⟩⟩,⟨⟨(R Z189 u100 100),Z3760,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z915 u114 114),Z4795,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1791,(R Z5659 u100 100),Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z6952,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4206 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u118 118),(R Z5235 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1976 u118 118),(R Z5807 u115 115),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2940 57),(R Z7154 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,(R Z4362 u124 124),Z548,Z548⟩,⟨Z1336,(R (R Z5357 u100 100) u114 114),Z1336,Z1336⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨Z3375,Z7468,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7763 u28 28) u108 108),(R u65 Z24 65)⟩,⟨(R Z779 u14 14),(R Z4584 u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1659,(R Z5544 u93 93),Z1659,Z1659⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6847 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u78 Z284 78),Z3840,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4836 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1839 u52 52),(R (R Z5691 u100 100) u124 124),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2630,Z7009,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z422 65),(R Z4246 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5258,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z5970,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7220,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z583,(R Z4394 u93 93),Z583,Z583⟩,⟨Z1373,(R Z5388 u124 124),Z1373,Z1373⟩,⟨Z2210,Z6626,Z2210,Z2210⟩,⟨Z3424,(R (R Z7527 u28 28) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,Z7824,(R u1 Z40 1)⟩,⟨Z803,(R Z4654 u115 115),Z803,Z803⟩,⟨Z1712,(R Z5591 u100 100),Z1712,Z1712⟩,⟨(R u127 Z2433 127),Z6875,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3927 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z4864,Z1032,Z1032⟩,⟨Z1905,Z5728,Z1905,Z1905⟩,⟨Z2758,(R Z7078 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z476,Z4282,Z476,Z476⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5285,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2059 120),Z6138,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7273,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4434,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1423,(R Z5437 u114 114),Z1423,Z1423⟩,⟨Z2243,Z6733,Z2243,Z2243⟩,⟨Z3475,(R Z7594 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R Z4715 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),Z5621,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2472,Z6896,Z2472,Z2472⟩⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,⟨Z1079,Z5200,Z1079,Z1079⟩,⟨Z1937,(R Z5768 u114 114),Z1937,Z1937⟩,⟨(R (R Z2849 u56 56) u63 63),Z7120,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z517,(R Z4322 u100 100),Z517,Z517⟩,⟨(R u57 Z1250 57),Z5323,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2117 121),Z6326,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z7404,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z699 78),(R Z4486 u100 100),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 Z1544 126),Z5469,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2259,(R Z6760 u108 108),Z2259,Z2259⟩,⟨Z3545,(R (R Z7648 u28 28) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R Z7741 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4548 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1633,(R (R Z5521 u93 93) u100 100),Z1633,Z1633⟩,⟨(R Z2344 u125 125),Z6822,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3773,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R (R Z4814 u93 93) u100 100),Z935,Z935⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5666 u100 100) u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2530,(R Z6972 u28 28),Z2530,Z2530⟩⟩,⟨⟨(R u71 Z370 71),Z4218,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z5239,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R (R Z5823 u114 114) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z7163 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z555,(R (R Z4374 u93 93) u100 100),Z555,Z555⟩,⟨Z1340,Z5366,Z1340,Z1340⟩,⟨(R Z2186 u108 108),(R Z6534 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3382,(R Z7483 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7777,(R u65 Z28 65)⟩,⟨(R u78 Z785 78),(R Z4602 u115 115),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u1 Z1672 1),(R Z5555 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,Z6856,Z2403,Z2403⟩⟩,⟨⟨(R u78 Z290 78),Z3860,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4843 u100 100) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1871,Z1871⟩,⟨(R Z2635 u52 52),(R Z7031 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4255,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z5262 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z5998,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4402 u93 93) u115 115),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1378,(R Z5398 u115 115),Z1378,Z1378⟩,⟨Z2226,(R Z6658 u108 108),Z2226,Z2226⟩,⟨Z3430,(R Z7561 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R Z7843 u108 108),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R Z4668 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z5599,Z1724,Z1724⟩,⟨Z2438,Z6884,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z321 71),(R Z3955 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,Z4872,Z1047,Z1047⟩,⟨Z1920,(R Z5736 u124 124),Z1920,Z1920⟩,⟨(R (R Z2769 u118 118) u125 125),Z7095,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z484 78),Z4288,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1222,(R Z5290 u124 124),Z1222,Z1222⟩,⟨(R u120 Z2072 120),(R Z6194 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7283 u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4444,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u84 Z1431 84),(R Z5445 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2247,Z6741,Z2247,Z2247⟩,⟨Z3498,Z7612,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,Z4773,Z869,Z869⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5632 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6901,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4018,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u54 Z1086 54),(R Z5210 u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1951,(R (R Z5777 u114 114) u124 124),Z1951,Z1951⟩,⟨(R u120 Z2854 120),Z7127,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z523,Z4332,Z523,Z523⟩,⟨(R u121 Z1271 121),(R (R Z5334 u93 93) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3333,(R Z7419 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4494 u100 100) u115 115),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1554,(R Z5476 u115 115),Z1554,Z1554⟩,⟨Z2264,(R Z6775 u108 108),Z2264,Z2264⟩,⟨Z3550,(R Z7690 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R Z7747 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4566 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1640,Z1640⟩,⟨(R u126 Z2377 126),Z6832,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R Z4826 u100 100),Z943,Z943⟩,⟨Z1822,(R (R Z5674 u100 100) u114 114),Z1822,Z1822⟩,⟨(R u54 Z2566 54),Z6984,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z5248 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5839 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z7184 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z564,(R Z4382 u93 93),Z564,Z564⟩,⟨Z1358,Z5373,Z1358,Z1358⟩,⟨Z2191,(R Z6550 u28 28),Z2191,Z2191⟩,⟨Z3388,(R Z7497 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z7798,(R u65 Z32 65)⟩,⟨(R u78 Z795 78),(R Z4628 u114 114),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1694 65),(R (R Z5570 u93 93) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2414,Z6862,Z2414,Z2414⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),Z4849,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1894,Z5713,Z1894,Z1894⟩,⟨(R u54 Z2722 54),Z7046,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z443,Z4262,Z443,Z443⟩,⟨Z1196,Z5270,Z1196,Z1196⟩,⟨Z2041,(R Z6014 u108 108),Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R (R Z4415 u93 93) u124 124),Z599,Z599⟩,⟨Z1386,(R Z5404 u114 114),Z1386,Z1386⟩,⟨Z2234,Z6714,Z2234,Z2234⟩,⟨Z3445,Z7581,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z827 1),(R Z4677 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,Z5610,Z1732,Z1732⟩,⟨(R u127 Z2443 127),Z6888,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3986,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1062,(R (R Z4889 u114 114) u115 115),Z1062,Z1062⟩,⟨Z1924,(R Z5743 u115 115),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7100,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z493,Z4298,Z493,Z493⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5296 u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2086 57),Z6238,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3257 127),Z7309,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4463 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1461,(R (R Z5452 u100 100) u124 124),Z1461,Z1461⟩,⟨Z2251,Z6747,Z2251,Z2251⟩,⟨Z3505,(R Z7619 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨Z884,Z4780,Z884,Z884⟩,⟨Z1770,(R Z5639 u114 114),Z1770,Z1770⟩,⟨(R (R Z2501 u108 108) u128 128),Z6918,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4030 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5218,Z1105,Z1105⟩,⟨Z1957,(R Z5790 u114 114),Z1957,Z1957⟩,⟨(R u127 Z2865 127),(R Z7132 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z535,Z4342,Z535,Z535⟩,⟨Z1296,Z5343,Z1296,Z1296⟩,⟨Z2136,(R Z6386 u108 108),Z2136,Z2136⟩,⟨Z3351,(R Z7440 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4508 u100 100) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u63 63),(R Z5486 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6787,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,(R Z7708 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7753 u28 28),(R u65 Z20 65)⟩,⟨Z768,(R Z4571 u115 115),Z768,Z768⟩,⟨(R Z1655 u128 128),(R Z5535 u93 93),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 Z2386 126),(R Z6842 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R Z269 u14 14),Z3830,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z998 84),Z4831,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1829,(R (R Z5682 u100 100) u115 115),Z1829,Z1829⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6995 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z402 1),Z4237,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R (R Z5252 u100 100) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R (R Z5858 u114 114) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7203,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z575,(R Z4387 u93 93),Z575,Z575⟩,⟨(R Z1365 u28 28),(R Z5380 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2200,Z6602,Z2200,Z2200⟩,⟨Z3415,Z7513,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7808 u108 108),(R u1 Z36 1)⟩,⟨(R u78 Z799 78),(R Z4644 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1701 65),(R (R Z5577 u93 93) u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2428,Z6866,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),(R Z4857 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,(R Z5719 u114 114),Z1899,Z1899⟩,⟨(R u54 Z2729 54),Z7070,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R Z461 u14 14),Z4272,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5279 u114 114),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),(R Z6062 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3060 121),Z7258,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4424 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1392,(R Z5413 u124 124),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6724,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3469,(R Z7590 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R (R Z4688 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1738,(R Z5615 u124 124),Z1738,Z1738⟩,⟨Z2454,Z6892,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z330 71),(R Z3996 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1074 u93 93),(R (R Z4896 u115 115) u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u54 Z1930 54),(R Z5755 u114 114),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7107,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z509,(R Z4308 u124 124),Z509,Z509⟩,⟨(R u57 Z1242 57),(R Z5303 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z6302,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7370,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4474 u100 100),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5460,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2255,(R Z6754 u28 28),Z2255,Z2255⟩,⟨Z3521,(R Z7633 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3754,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z892 84),Z4788,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1787,(R Z5655 u100 100),Z1787,Z1787⟩,⟨(R (R Z2505 u108 108) u128 128),Z6939,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4192,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1124 u118 118),(R Z5227 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1971 u118 118),(R Z5800 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 Z2914 120),Z7146,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z544,(R Z4350 u115 115),Z544,Z544⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5352 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6422,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,(R Z7450 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4530 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1597 127),(R Z5495 u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2321 u61 61),Z6799,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3575,(R Z7719 u108 108),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36474 ok36474)
