import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 8412697174696010661928) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 8486529206778466173004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025113761) (lf 972859989864153110) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 136348502523932) (lf 1155085) (lf 1155085)) (node (lf 96768366002312) (lf 9150539922645040398388) (lf 96768366002312) (lf 96768366002312)) (node (lf 44535388872717) (lf 9371981942711529554020) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 7674737337554715590692) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 100060390408220) (lf 10403111059) (lf 10403111059)) (node (lf 97318390276241) (lf 136351925076026) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704818709) (lf 8191327221019652587528) (lf 5704818709) (lf 5704818709)) (node (lf 8523800663) (lf 7969930296323065118788) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983952621714) (lf 1026943867054456860) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414162721943142426) (lf 131956831289446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950553) (lf 7231817312605183361044) (lf 16711950553) (lf 16711950553)) (lf 3326231))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 11543314476) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 8486511196778003169364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772475619) (lf 8191210137324945391642) (lf 15772475619) (lf 15772475619))) (node (node (lf 385035) (lf 15704580202) (lf 385035) (lf 385035)) (node (lf 1053937981860438178) (lf 117659958689846) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989319) (lf 7305577260705321746440) (lf 6375989319) (lf 6375989319)) (node (lf 15772246187) (lf 891803992664358950) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 589852) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 15704342600) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907527) (lf 8191020978444014092300) (lf 65427317907527) (lf 65427317907527)) (lf 2039929)) (node (node (lf 6375596055) (lf 94569274638376) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705583) (lf 1008922871206674504) (lf 69823216705583) (lf 69823216705583)) (node (lf 745549) (lf 7231979442191768993812) (lf 745549) (lf 745549)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 9150539918246993887276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 8486511197877514797142) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369781412) (lf 7305703374689027883040) (lf 15369781412) (lf 15369781412))) (node (node (lf 1695919) (lf 1144031962157006934) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 8043735279319965663286) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 7305649318299359805448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114685615) (lf 7231979457584931782704) (lf 17114685615) (lf 17114685615))) (node (node (lf 118209782210711) (lf 123151745351708) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 7969714092754625363980) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 1297089471455674384) (lf 116559507521576) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1144019320927797406) (lf 1080987063388209224) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424395685918) (lf 720658410730946582) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 123157382692916) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 9150639022727563657306) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805189808295) (lf 936836690403262496) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 1116985074618007580) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 8634085132875273601078) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7305766411889671651336) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8191237178713918963774) (lf 811091) (lf 811091))) (node (node (lf 118757994446984) (lf 1008922871206674460) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107986125593821334) (lf 126458467762266) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 7969849200743446724620) (lf 66526963769431) (lf 66526963769431)) (lf 3260685)) (node (node (lf 12013887651) (lf 1116985074618269736) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 8043735291414593568844) (lf 1613893) (lf 1613893)) (node (lf 140202699579551) (lf 792716004769005590) (lf 140202699579551) (lf 140202699579551)) (lf 3277119)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 8486529186987256873000) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 123709958062240) (lf 7305631313796454940698) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 8412724202890844700724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 9372063007504822370404) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129453998121) (lf 972867686445547556) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161240211) (lf 981884780365135900) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 9150539925943575281722) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7969930297422576746566) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 1117015860944044060) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550824091) (lf 136355146301546) (lf 12550824091) (lf 12550824091)) (node (lf 52232909840411) (lf 693635713455046676) (lf 52232909840411) (lf 52232909840411)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 125355869110316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 8486529211176512684116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 882790196339834906) (lf 15772442787) (lf 15772442787))) (node (node (lf 647199) (lf 112155286896647) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 7674521149379438624776) (lf 1712335) (lf 1712335)) (node (lf 17114734827) (lf 7010555475006696325162) (lf 17114734827) (lf 17114734827))) (node (node (lf 10256777031044682629126) (lf 14630469660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 116561923440716) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 6493929530858903093260) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712122584)) (node (node (lf 12819112095) (lf 810740296735686696) (lf 12819112095) (lf 12819112095)) (node (lf 11732696719070564040734) (lf 1117009263874179144) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 794653) (lf 855765300040679444) (lf 794653) (lf 794653)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 9150611975841031946284) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 9371981935014948159574) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 7305766425083811184672) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 810740295393411100) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 9371900852629469298742) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 7010510420318724866056) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262452797614) (lf 882802290967740464) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 14563860629) (lf 139646433034268) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 738667311682322444) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 123156108132496) (lf 125355600674856) (lf 123156108132496) (lf 123156108132496)) (node (lf 5033730115) (lf 1053967664244621384) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862875) (lf 7010501420816051503126) (lf 140202833862875) (lf 140202833862875)) (lf 3178809))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670217) (lf 131953475846196) (lf 3288670217) (lf 3288670217)) (node (lf 129207314784459) (lf 8486529217773582450784) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273498697) (lf 7010510435711887654948) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 954857684640038940) (lf 11879587985) (lf 11879587985)) (node (lf 1564847) (lf 9371981917422762115126) (lf 1564847) (lf 1564847)) (node (lf 14430150867) (lf 855758702970912776) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8191246185913173721150) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 1080980466318344220) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623157) (lf 125359358771296) (lf 8120623157) (lf 8120623157)) (node (lf 66526426865737) (lf 7674728317161321299980) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 29140078370853) (lf 8486421100596199784488) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 8634031101774372962380) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371954918371161129118) (lf 8191210135125922136086) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 8412526040113757855906) (lf 9150620980841263448104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 8486466160781729382484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 747682207518474266) (lf 1859683) (lf 1859683))) (node (node (lf 94567664820356) (lf 12483354682) (lf 94567664820356) (lf 94567664820356)) (node (lf 129204361732267) (lf 8855473082258443518004) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713499443340) (lf 9372063014101892137072) (lf 112713499443340) (lf 112713499443340)) (node (lf 1925227) (lf 7231979452087373643814) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046450943836164) (lf 1116992771199516700) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080961229026295952) (lf 9150611983537613340730) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 117112082825364) (lf 6272559594774731063308) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130743) (lf 999907975907491910) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 1117018059967332380) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 7305631310497920057364) (lf 120410684874907) (lf 120410684874907)) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 139649520484396) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 8855473099850629562452) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139018789) (lf 7969903251635556663322) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302673) (lf 139647037456456) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 139650191573046) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 7305604282303086018568) (lf 14966972615) (lf 14966972615)) (node (lf 16175128783) (lf 7969849217236121141290) (lf 16175128783) (lf 16175128783))) (node (node (lf 10671546515) (lf 15704342556) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 125358016593996) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 7010456379322219577356) (lf 119311441748119) (lf 119311441748119)) (lf 2089087)) (node (node (lf 14966579355) (lf 819747495990444072) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866551) (lf 1026938369496236104) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826911) (lf 8191327227616722354196) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 8412535051706494795828) (lf 3288670247) (lf 3288670247)) (node (lf 99135754527527676485877828) (lf 8412724223781565628506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214755541699262988326) (lf 7305793446681575456800) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473609) (lf 92363808899100) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9150548930943806783542) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 747672311913824264) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144042963649282222) (lf 7969930285327948841008) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 10805747849) (lf 1008918473160097820) (lf 10805747849) (lf 10805747849)) (node (lf 100617327796375) (lf 125358687682646) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 765688909446594572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1080990361923141704) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162911) (lf 7305658333195195957270) (lf 123710025162911) (lf 123710025162911)) (lf 3309881))) (node (node (node (lf 9740205152083120300038) (lf 3408255) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318121824421) (lf 963869282075738164) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576194228418) (lf 8855473106447699329120) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129454243881) (lf 7969759141945038684196) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1204243) (lf 819754091852234780) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 12482838586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 882780300735184904) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 8191291221909447508030) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 1026938369496236060) (lf 102815008776339) (lf 102815008776339)) (node (lf 171531867439156) (lf 136354475212896) (lf 171531867439156) (lf 171531867439156)) (node (lf 136903762043093) (lf 7969903243938975268876) (lf 136903762043093) (lf 136903762043093)) (lf 3178773)) (node (node (lf 88253503491431971867082756) (lf 8412670153098246389800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 8265123241897275113548) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338081) (lf 882787997316579350) (lf 6510338081) (lf 6510338081)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 9150395803058917769260) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768159698950) (lf 8412697198885266473044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023779) (lf 7969786158045244817434) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 9371783759039157452854) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 7305541231908302716936) (lf 5436465223) (lf 5436465223)) (node (lf 199018785882154) (lf 882796793409601574) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 117110136283283) (lf 1008908577555300380) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 14630469704) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 7305577262904345001996) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 2080595991) (lf 1117021358502264860) (lf 2080595991) (lf 2080595991)) (node (lf 1482925) (lf 1035940071326974024) (lf 1482925) (lf 1482925)) (node (lf 120410617757850) (lf 747678908983590932) (lf 120410617757850) (lf 120410617757850)) (lf 3326241))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 8043699245025388494892) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 8412697199984778100822) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603336999258325028) (lf 972862188887408666) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433735) (lf 981902375571374166) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 1008906378532159542) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412361) (lf 7305631303900850290696) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114685671) (lf 7674737340853250474026) (lf 17114685671) (lf 17114685671))) (node (node (lf 14429708439) (lf 112155286896668) (lf 14429708439) (lf 14429708439)) (node (lf 12148170901) (lf 136353133035596) (lf 12148170901) (lf 12148170901)) (node (lf 135804250415303) (lf 6125039685380314759180) (lf 135804250415303) (lf 135804250415303)) (lf 17114783967)) (node (node (lf 8191210140627843104918) (lf 8264979106917989695528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 860289795624386718) (lf 1008926169741606984) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364451415) (lf 7969687076654419230742) (lf 69825364451415) (lf 69825364451415)) (lf 3244337))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 112162266251316) (lf 7046766631) (lf 7046766631)) (node (lf 99739700883462732043010058) (lf 9371954915616207143002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 7969885240535582031904) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 1008898681950502940) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 8634058111277509328950) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 7010555456314998652936) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 202317723664432) (lf 999895881279586352) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 87970997764232) (lf 1117004865827602460) (lf 87970997764232) (lf 87970997764232)) (node (lf 135801968320663) (lf 136353804124246) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 7969786150348663422988) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)) (node (node (lf 15235063971) (lf 963862685005971496) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 1117021358502264904) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612375) (lf 7969759134248457289750) (lf 140202699612375) (lf 140202699612375)) (lf 3473723))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 792726454291169416) (lf 1144013269854912564) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 9372026976508780085344) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 792723701350400036) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 1026919677798285340) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 123157785346106) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 891787499989942280) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 999903577860980798) (lf 8121147495) (lf 8121147495))) (node (node (lf 102265185853586) (lf 1035947767908483100) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576115755) (lf 131956697071716) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 7674521155976508391444) (lf 16711885015) (lf 16711885015)) (lf 3211543)) (node (node (lf 125905424130211) (lf 8265105207707556298792) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311429) (lf 8412724216084984234060) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510223393) (lf 891795196571336726) (lf 6510223393) (lf 6510223393)) (lf 3490121))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 9150566937645734903848) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276495052932) (lf 9150611993433217990732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709622460577) (lf 6125039693076896153626) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42334217805837) (lf 11275395112) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768365985928) (lf 8412679166894570913844) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912724082885) (lf 8855491123045232099428) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731139051561) (lf 891802893152731172) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 12013723795) (lf 918834384642424860) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 8043735281518988918842) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544182333624451366932) (lf 972852293282758664) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800631) (lf 936856481612562500) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236565) (lf 1035951066443415580) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325099) (lf 136354877866086) (lf 12819325099) (lf 12819325099)) (node (lf 1117015867454570708) (lf 7305604288900155785236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 8634085149367948017748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007363) (lf 7305793443383040573466) (lf 15504007363) (lf 15504007363))) (node (node (lf 647179) (lf 16107233392) (lf 647179) (lf 647179)) (node (lf 1053944579064430763) (lf 119858981978166) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448523) (lf 7674512142180183867400) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 936839988938145830) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 954862087049461892) (lf 13690830876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170899) (lf 16107044936) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 666609717644263436) (lf 52232641372183) (lf 52232641372183)) (lf 8121147497)) (node (node (lf 6375858207) (lf 8264916056523206393896) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 1026937269984591944) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 745501) (lf 7305766418486741418004) (lf 745501) (lf 745501)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707362447494) (lf 9150566939844758159404) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 57730333745221) (lf 8855446079352376918102) (lf 57730333745221) (lf 57730333745221)) (node (lf 125909249589412) (lf 7674638256163890004000) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 927837191354318982) (lf 1144034161180262490) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686285) (lf 8265096208204882935862) (lf 11879686285) (lf 11879686285)) (node (lf 101553901283135817486237712) (lf 7969732104954111623176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114652879) (lf 7969849220534656024624) (lf 17114652879) (lf 17114652879))) (node (node (lf 7896026205551422750854) (lf 126450682888220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309031) (lf 126458065109076) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 720652913172807692) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 1297089471455658000) (lf 117659019165736) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 9371806279240076607646) (lf 1117015860944044104) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 105785658223678075989245982) (lf 6125057705276382412822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 125356405981236) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 9150666044325327929434) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108012517094375590) (lf 972865487422292000) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715081) (lf 810742494416699420) (lf 10805715081) (lf 10805715081)) (node (lf 1433771) (lf 9150593966940080570422) (lf 1433771) (lf 1433771)) (node (lf 5839167571) (lf 7674701293364533772296) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 882809987549134910) (lf 811059) (lf 811059))) (node (node (lf 118757994430600) (lf 1026937269984591900) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974220062870) (lf 128657491050586) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882121) (lf 8191210129628363997196) (lf 66526426882121) (lf 66526426882121)) (lf 3293453)) (node (node (lf 15235113123) (lf 8043699242826365239336) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918371161194702) (lf 7231979443291280621590) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3309887)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 8855464068462118993960) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 8043744303011894837332) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709957996704) (lf 7969714100451206758426) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112709673787525) (lf 100064618414134) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 9150593965840568942644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260804) (lf 9150666050922397696102) (lf 114362968260804) (lf 114362968260804)) (node (lf 66527500509225) (lf 999889284209819684) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7748434236364146507923) (lf 1008906378532012060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328744) (lf 8265123232001670463546) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118761551708356) (lf 5903624713299868942348) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114800375) (lf 936857581124190278) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888187405) (lf 1144037459110920220) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550758555) (lf 139653681234026) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066955) (lf 6125039689778361270292) (lf 122610245066955) (lf 122610245066955)) (lf 3293467))) (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 126455380754476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8855464092651374805076) (lf 48933166964805) (lf 48933166964805)) (node (lf 8634112179769926238370) (lf 7674737332057157451802) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647215) (lf 117656804573256) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 128655075131446) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7969669054559328321544) (lf 13893198023) (lf 13893198023)) (node (lf 16175161551) (lf 7969786166841337839658) (lf 16175161551) (lf 16175161551))) (node (node (lf 10256777044238822162438) (lf 15033171996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 117661435084876) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 7969669056758351577100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2040054)) (node (node (lf 14966595743) (lf 8855247895680004816936) (lf 14966595743) (lf 14966595743)) (node (lf 96114251522628260181950494) (lf 1144030862041055304) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 696397) (lf 7674737328758622568468) (lf 696397) (lf 696397)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 9150620983040286703660) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852041) (lf 9150666042126304673878) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273252903) (lf 7969849211738563002400) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 819747494782369820) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8043744286519220420662) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 7305658325498614562824) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080992568866095278) (lf 7969885249331675054128) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 10805764233) (lf 954875276826345500) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730988573316399126) (lf 139652204838996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 7969741114352389636108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3482023)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1080989262411497544) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 7969732112650693017622) (lf 123710025195679) (lf 123710025195679)) (lf 3211577))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046832169) (lf 136351522422836) (lf 7046832169) (lf 7046832169)) (node (lf 129207314800843) (lf 8634103170363527299168) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273498665) (lf 8191102056431446442020) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 981879282806915100) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 9371999931821271629878) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 7305793433487435923464) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 891817186803892286) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 1117009263874179100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623145) (lf 126458870415456) (lf 8120623145) (lf 8120623145)) (node (lf 66526963769417) (lf 882782499758440460) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 55528357437477) (lf 7896161319033439420456) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 9150539935839179931724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371954918370892693662) (lf 855766399552307222) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 9150666016837537234984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 9150548947436481200212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 6494019610548032061466) (lf 6913040483) (lf 6913040483))) (node (node (lf 112159850864772) (lf 1105992) (lf 112159850864772) (lf 112159850864772)) (node (lf 102815948431523) (lf 9150620987438333214772) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968211596) (lf 5460866824533992112136) (lf 114362968211596) (lf 114362968211596)) (node (lf 58830516477995) (lf 7305766428382346068006) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10182981059645083369476) (lf 12482723868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1080961228892078224) (lf 13690830920) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118761551593620) (lf 6493920523659648335884) (lf 118761551593620) (lf 118761551593620)) (node (lf 17114783975) (lf 8191327257303536304202) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 1144039658134208540) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 954875276826345544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 7674566191972782178324) (lf 122060489244874) (lf 122060489244874)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 127005338443943) (lf 954857684640268332) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 9150639019429028773972) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603338648727339076) (lf 7969930273233320935450) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1433745) (lf 963882479503720524) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 954863182198407222) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695943) (lf 7674539163777948139528) (lf 1695943) (lf 1695943)) (node (lf 16175128751) (lf 8191210146121038413866) (lf 16175128751) (lf 16175128751))) (node (node (lf 12282159251) (lf 16107044892) (lf 12282159251) (lf 12282159251)) (node (lf 3557072917) (lf 126457528238156) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 7231817308207136849932) (lf 122610110881991) (lf 122610110881991)) (lf 210015244697694)) (node (node (lf 12819095703) (lf 7527091329569755938856) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866527) (lf 1035945568885194824) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034775) (lf 972858890352525332) (lf 53332690034775) (lf 53332690034775)) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 9150404814656219037748) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 8486511200076538052698) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13208400238713586106406) (lf 7674728328156437577760) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 5435957257) (lf 918826688060915740) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 9371909859828724056118) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 7305676339897124077576) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 936845486496284720) (lf 1974385) (lf 1974385))) (node (node (lf 14563942549) (lf 1026932871938015260) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 7010555458514021908492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)) (node (node (lf 11208532131) (lf 139649252048936) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1117019159478976584) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862863) (lf 7969741119849947774998) (lf 140202833862863) (lf 140202833862863)) (lf 3359035))) (node (node (node (lf 11342520453) (lf 3441023) (lf 11342520453) (lf 11342520453)) (node (lf 92919941079177) (lf 1008905279020531764) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398221003) (lf 9371981940512506298464) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500755017) (lf 765702103586127908) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 12080021532) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126824) (lf 112162668904506) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134467) (lf 7453376393276635529224) (lf 14430134467) (lf 14430134467)) (node (lf 135255098540210) (lf 936853183077679166) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120407194820755) (lf 1117010363385823260) (lf 120407194820755) (lf 120407194820755)) (node (lf 171531867439144) (lf 139653010145376) (lf 171531867439144) (lf 171531867439144)) (node (lf 14564384981) (lf 936825695286984716) (lf 14564384981) (lf 14564384981)) (lf 3195157)) (node (node (lf 88255274378863047984037892) (lf 8486457129393218813992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 8412697194487219961932) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 7674737329858134196246) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 8486484175180238897236) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772459235) (lf 792718203792261146) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 15033491552) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 12214403126) (lf 129204361715875) (lf 129204361715875)) (node (lf 6376005711) (lf 7969624018563054534664) (lf 6376005711) (lf 6376005711)) (node (lf 1630361895557480490) (lf 7674737338654227218470) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12147925125) (lf 1026922976333217820) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 15033172040) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 7453151215494289850380) (lf 52232775720983) (lf 52232775720983)) (lf 16577781943)) (node (node (lf 4228112411) (lf 1144042956669141020) (lf 4228112411) (lf 4228112411)) (node (lf 12483723436) (lf 1117004865827602504) (lf 12483723436) (lf 12483723436)) (node (lf 999919527894007962) (lf 7010528441314304147476) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 7896161321232462676012) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8855419057754612645974) (lf 57729259986953) (lf 57729259986953)) (node (lf 1603338648727093284) (lf 738678306798600224) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695879) (lf 1008923973335646294) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 1116992771199664182) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 7969714090555602108424) (lf 53331750395977) (lf 53331750395977)) (node (lf 15772475599) (lf 7969903260431649685546) (lf 15772475599) (lf 15772475599))) (node (node (lf 14429905047) (lf 116553870278684) (lf 14429905047) (lf 14429905047)) (node (lf 99517816152213) (lf 117661971955796) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 7010483400919983849484) (lf 119311441649815) (lf 119311441649815)) (lf 17114783935)) (node (node (lf 1318945) (lf 9150422822457658785832) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 1035947767908483144) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364451407) (lf 8191048005539336503318) (lf 69825364451407) (lf 69825364451407)) (lf 3260721))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 116560312827956) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 9150612001129799385178) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 891800694129475616) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940489) (lf 1026913080728420380) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 9150566945342316298294) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 7969786148149640167432) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1657386792259289136) (lf 7305793463174249873470) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 972865490509791368) (lf 1144026463994478620) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 855784546461073558) (lf 139652339056726) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603593) (lf 792710507210866700) (lf 48934106603593) (lf 48934106603593)) (lf 3178765)) (node (node (lf 11476983971) (lf 1026913080728682536) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1117024657037197384) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099679) (lf 7305703369191469744150) (lf 122610245099679) (lf 122610245099679)) (lf 3522875))) (node (node (node (lf 221195) (lf 9060286475) (lf 221195) (lf 221195)) (node (lf 96768366002340) (lf 8043699249423435006004) (lf 96768366002340) (lf 96768366002340)) (node (lf 44535388921925) (lf 9372063005305799114848) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227529) (lf 7969849213937586257956) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 1080962874132037660) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 125356808634426) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 7969903241739952013320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 7674737355146901635140) (lf 8121147479) (lf 8121147479))) (node (node (lf 119857371898002) (lf 1053962166686400540) (lf 119857371898002) (lf 119857371898002)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 675621314945531924) (lf 136904298930389) (lf 136904298930389)) (lf 3227927)) (node (node (lf 125905692565667) (lf 8486466136592473571368) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8486511192379956658252) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332287299617) (lf 7969903249436533407766) (lf 53332287299617) (lf 53332287299617)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 8412724196293774934056) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 9150621000632472748108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958062288) (lf 7010483408616565243930) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 80999653353768227677749252) (lf 11543830572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 9150548929844295155764) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9150639028225121796196) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 7969903257133114802212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 954863182198259740) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 8412670162993851039802) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 999873891047030792) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 972885278631592004) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 1053965465221333020) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325083) (lf 139653412798566) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 8855446078252865290324) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15504007331) (lf 7674728324857902694426) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 16644104312) (lf 385031) (lf 385031)) (node (lf 1053944578930204834) (lf 123157516910646) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027448519) (lf 7231799291609604079624) (lf 14027448519) (lf 14027448519)) (node (lf 129207784521898) (lf 972868785957175334) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1237015) (lf 14227767324) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 16643981384) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 6051207673089068548108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121032793)) (node (node (lf 10805829787) (lf 9150359772062875484200) (lf 10805829787) (lf 10805829787)) (node (lf 11732696719070832541742) (lf 1035944469373550664) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 794709) (lf 7969849205141493235732) (lf 794709) (lf 794709)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 8486511174787770613804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 9150593984532266614870) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909249589412) (lf 792721502327144480) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187857) (lf 1144037459715145824) (lf 1187857) (lf 1187857)) (node (lf 11611185293) (lf 8634031089679745056822) (lf 11611185293) (lf 11611185293)) (node (lf 101553901350691461298487312) (lf 738665112659066888) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114652847) (lf 8191210149419573297200) (lf 17114652847) (lf 17114652847))) (node (node (lf 10805764245) (lf 131948912115740) (lf 10805764245) (lf 10805764245)) (node (lf 4228309015) (lf 128657088397396) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 7010501415318493364236) (lf 122609976533143) (lf 122609976533143)) (lf 3252619)) (node (node (lf 15100813471) (lf 119858042454056) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1144037459110920264) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 6272631657866327261206) (lf 123710025195735) (lf 123710025195735)) (lf 3522869))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 126455917625396) (lf 7046766629) (lf 7046766629)) (node (lf 120410282221763) (lf 9372026973210245202010) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243941) (lf 999887085186564128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 11543085084) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 9150611981338590085174) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 7969849198544423469064) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 7674737351848366751806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 1035944469373550620) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 855760901994168332) (lf 53332287332425) (lf 53332287332425)) (lf 3162383)) (node (node (lf 8338730055520019054755) (lf 8265060171711282511912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 8412670172889455689804) (lf 55530505183301) (lf 55530505183301)) (node (lf 8265145767599913156766) (lf 7305766419586253045782) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 9150611973642008690728) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 8265105231896812109908) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976446263456) (lf 7969732114849716273178) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112711552868493) (lf 954863185621057590) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 9150611980239078457396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 9372063008604333998182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 108807751456828358694338600) (lf 8191147093527231856678) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220629) (lf 1026920777309929500) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 8412724206189379584058) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551708308) (lf 6051198665889813790732) (lf 118761551708308) (lf 118761551708308)) (node (lf 16712130791) (lf 8191327255104513048646) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946329101) (lf 1053967664244621340) (lf 1946329101) (lf 1946329101)) (node (lf 105015911276715) (lf 136355548954736) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 7010483405318030360596) (lf 122610245066907) (lf 122610245066907)) (lf 3326235))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 128654404042796) (lf 100616656707747) (lf 100616656707747)) (node (lf 57729259987013) (lf 9150611997831264501844) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 7969885237237047148570) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 123151745351691) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 675614717875765256) (lf 14966972619) (lf 14966972619)) (node (lf 16175161519) (lf 792726999885283370) (lf 16175161519) (lf 16175161519))) (node (node (lf 10256777044239291965446) (lf 15301640220) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 119860458373196) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 675616916899020812) (lf 122610110882003) (lf 122610110882003)) (lf 16712122584)) (node (node (lf 10671579287) (lf 9150395800859894513704) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 981902372551442504) (lf 105015911309487) (lf 105015911309487)) (node (lf 696349) (lf 891794097059708948) (lf 696349) (lf 696349)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 9372062976718496792620) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9372026971011221946454) (lf 57729796874249) (lf 57729796874249)) (node (lf 13208400238713586335814) (lf 8191210140623480274976) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 5435957261) (lf 837761893560287260) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8265105215404137693238) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 7674593206973476683784) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262452601006) (lf 891809490222497840) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 14563942551) (lf 963882476215304220) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841255) (lf 119861129461846) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 7010528436916257636364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1117018059967332424) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 738672809240461334) (lf 123710025162959) (lf 123710025162959)) (lf 3227961))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 139650057355316) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314768067) (lf 9150612004428334268512) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642343) (lf 747687705076613156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027202705) (lf 1026915279751708700) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672361) (lf 9150666024534118629430) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 7674728314962298044424) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 7969903271426765963326) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120606761) (lf 128657893703776) (lf 8120606761) (lf 8120606761)) (node (lf 12691900407449987498056) (lf 7674737324360576057356) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293455)) (node (node (lf 55528894308389) (lf 8043735271623384268840) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 9371900864724097204300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371950412022486253726) (lf 7305793441184017317910) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 9372062974519473537064) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 9371909876321398472788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181475939) (lf 7453250302382673575962) (lf 7181475939) (lf 7181475939))) (node (node (lf 918828891648401540) (lf 14228185172) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204227498147) (lf 9372062981116543303732) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 5682227753418909384712) (lf 1695823) (lf 1695823)) (node (lf 199018786078794) (lf 7969849215037097885734) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 12147925139) (lf 954865381221548060) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 14227767368) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7010429357724455305228) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 972891875701358672) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128799) (lf 1080990361923141660) (lf 4228128799) (lf 4228128799)) (node (lf 1532085) (lf 981896874993221704) (lf 1532085) (lf 1532085)) (node (lf 122060489244826) (lf 720657311219318804) (lf 122060489244826) (lf 122060489244826)) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 963864884029227052) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 9371999948313946046548) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603338648727339044) (lf 936833391868379162) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1695889) (lf 963886877550231636) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 963870381587365942) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 7969687068957837836296) (lf 1827023) (lf 1827023)) (node (lf 17114734799) (lf 855777394668585002) (lf 17114734799) (lf 17114734799))) (node (node (lf 14429642899) (lf 16643981340) (lf 14429642899) (lf 14429642899)) (node (lf 1387137825643986964) (lf 128656551526476) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653084887) (lf 7305604284502109274124) (lf 135804653084887) (lf 135804653084887)) (lf 210015244697662)) (node (node (lf 14966579351) (lf 9150404808059149271080) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833775) (lf 1117010363385823304) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 5903651740395191353366) (lf 69825498701915) (lf 69825498701915)) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 102266661453876) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 15504007367) (lf 882793494874718240) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288604689) (lf 954855485616750620) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8265123229802647207990) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 7969759126551875895304) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 8191327243009885143088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563844233) (lf 1035940071326973980) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322663) (lf 128657222615126) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 7305703363693911605260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 11476967587) (lf 918826688061177896) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1144040757645852744) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862815) (lf 747680008495218710) (lf 140202833862815) (lf 140202833862815)) (lf 3391803))) (node (node (node (lf 11342585993) (lf 3473791) (lf 11342585993) (lf 11342585993)) (node (lf 97318121824393) (lf 1035926877187407924) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173263995074) (lf 9150639026026098540640) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66527500754985) (lf 7010555471708161441828) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 918833285130780700) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 116560715481146) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 7674737322161552801800) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 8191327250706466537534) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 1008926169741606940) (lf 120409073901723) (lf 120409073901723)) (node (lf 171531867422760) (lf 126459138850916) (lf 171531867422760) (lf 171531867422760)) (node (lf 136904298930391) (lf 8191327223218675843084) (lf 136904298930391) (lf 136904298930391)) (lf 3227925)) (node (node (lf 95119098552483) (lf 8855392010868080934952) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377247941) (lf 8486484170782192386124) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018337) (lf 7969885235038023893014) (lf 53332690018337) (lf 53332690018337)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 9371765739143089799212) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 9150566961834990714964) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 7231979445490303877146) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 112162400469046) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 5682263782215928414216) (lf 5302214727) (lf 5302214727)) (node (lf 15772442827) (lf 7969885243834116915238) (lf 15772442827) (lf 15772442827))) (node (node (lf 14295408773) (lf 1053944574500093980) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 15301640264) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 7674512144379207122956) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 6375596059) (lf 1117024657037197340) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 963886874261880904) (lf 1564735) (lf 1564735)) (node (lf 794715) (lf 7305703368091958116372) (lf 794715) (lf 794715)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 8043735273822407524396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 9150566962934502342742) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 7969741125347505913888) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433759) (lf 1026938371845161046) (lf 1433759) (lf 1433759)) (node (lf 11611234445) (lf 7822338321638029361206) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 720650714149552136) (lf 62127843418185) (lf 62127843418185)) (node (lf 15772475567) (lf 8191327239711350259754) (lf 15772475567) (lf 15772475567))) (node (node (lf 100615985488019) (lf 117653516124188) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148056213) (lf 119860995244116) (lf 12148056213) (lf 12148056213)) (node (lf 122609976631495) (lf 7231844329804901122060) (lf 122609976631495) (lf 122609976631495)) (lf 17114587327)) (node (node (lf 1297054836638056464) (lf 11274879016) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1144019321196298398) (lf 1144034160575987784) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 105784551419033653416149022) (lf 7010483406417541988374) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309873))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 117659824472116) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385788735498) (lf 8634112174264247173210) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 7969903254934091546656) (lf 16577781927) (lf 16577781927))) (node (node (lf 10805715085) (lf 1035920280117379100) (lf 10805715085) (lf 10805715085)) (node (lf 1450159) (lf 9371927874227233570870) (lf 1450159) (lf 1450159)) (node (lf 1080987069898670224) (lf 792708308187611144) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16174948529) (lf 7674728344649111994430) (lf 16174948529) (lf 16174948529))) (node (node (lf 118757994446996) (lf 963886874261880860) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220161190) (lf 123159932829786) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882133) (lf 7231979437793722482700) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 12013854883) (lf 1035920280117641256) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1144050653250650184) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612367) (lf 7674638250666331865110) (lf 140202699612367) (lf 140202699612367)) (lf 3162431))) (node (node (node (lf 352267) (lf 98965106622492) (lf 352267) (lf 352267)) (node (lf 792726454291169416) (lf 8265060178308352278580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921869) (lf 8855473108646722584676) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227497) (lf 855774096133701668) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013707411) (lf 1116991671687872540) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 126456320278586) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 7969930263337716285448) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 7969885260326791331908) (lf 8121147447) (lf 8121147447))) (node (node (lf 119859250970779) (lf 1117012562409111580) (lf 119859250970779) (lf 119859250970779)) (node (lf 1414164371814629418) (lf 139653278580836) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272277) (lf 6125012668180596998164) (lf 15101272277) (lf 15101272277)) (lf 3277079)) (node (node (lf 125906229436579) (lf 9150548923247225389096) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 8634085144969901506636) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025179345) (lf 936831192845123606) (lf 123710025179345) (lf 123710025179345)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 9150593959243499175976) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276964839556) (lf 9150666036628746534988) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1013431976446263456) (lf 7231844337501482516506) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81000833945388945089052676) (lf 12080701492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 8265123228703135580212) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 9150666049822886068324) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 8191327236412815376420) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013756563) (lf 963870381587218460) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 8634031091878768312378) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 5534689831825006821388) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 999906876395864132) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830107) (lf 1080987063388209180) (lf 2214830107) (lf 2214830107)) (node (lf 12550824107) (lf 131957099724906) (lf 12550824107) (lf 12550824107)) (node (lf 6107521051) (lf 7969687075554907602964) (lf 6107521051) (lf 6107521051)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 123156845821996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 9150593983432754987092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442819) (lf 7969876230037792391194) (lf 15772442819) (lf 15772442819))) (node (node (lf 385055) (lf 17046757502) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966989007) (lf 7305586267904576503816) (lf 14966989007) (lf 14966989007)) (node (lf 16175161575) (lf 999890383721447462) (lf 16175161575) (lf 16175161575))) (node (node (lf 10256632915856606773254) (lf 14362001436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 17046683720) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 6272568601973985820684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693419988264484952)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070832541726) (lf 1080980466318344264) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 794701) (lf 8191210134026410508308) (lf 794701) (lf 794701)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 9150593961442522431532) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9150611998930776129622) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369535652) (lf 7231979448788838760480) (lf 15369535652) (lf 15369535652))) (node (node (lf 1140957193) (lf 774711497837576220) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 9150539923744552026166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298454544) (lf 6494001586253917896712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1144046262452797646) (lf 855780693203468336) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 10134659209) (lf 136347495497756) (lf 10134659209) (lf 10134659209)) (node (lf 3691307031) (lf 131955623329876) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 7969732107153134878732) (lf 135804653068439) (lf 135804653068439)) (lf 3318163)) (node (node (lf 15100813457) (lf 123156577386536) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 1035953265466703944) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 6493992586751244533782) (lf 123710025195727) (lf 123710025195727)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 128654940913716) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206375243971) (lf 9372063002007264231514) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755045) (lf 6494001601647080685604) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 918828887084204060) (lf 14026940553) (lf 14026940553)) (node (lf 1433767) (lf 9150620988537844842550) (lf 1433767) (lf 1433767)) (node (lf 6107619411) (lf 8191210127429340741640) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 7969885257028256448574) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 1053958868151468060) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421737) (lf 139652607492186) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769429) (lf 7305793435686459179020) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 1351717) (lf 8412634124301227360296) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 8486457149184428113996) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161194654) (lf 7969849206241004863510) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 8855473075661373751336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687883331) (lf 8412679184486756958292) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709555343520) (lf 7969741122048971030554) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 112711552835717) (lf 1008906381149601846) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218878664867) (lf 9371972909123995729972) (lf 96218878664867) (lf 96218878664867)) (node (lf 114362968260748) (lf 9150666053121420951658) (lf 114362968260748) (lf 114362968260748)) (node (lf 108807751488355205353373736) (lf 792724800862027814) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182836931262867980292) (lf 1053942375476805660) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080961229026328720) (lf 9150593969139103825978) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 972894631594852500) (lf 6124985642184786214924) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130775) (lf 972886378143219782) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 1080989262411497500) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 139654083887216) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 7231844334202947633172) (lf 122610245001371) (lf 122610245001371)) (lf 3178785))) (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (node (lf 127004935774371) (lf 136350985551916) (lf 127004935774371) (lf 127004935774371)) (node (lf 40136939708425) (lf 8634112170965712289876) (lf 40136939708425) (lf 40136939708425)) (node (lf 55531981545509) (lf 891797395594592282) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1187975) (lf 126452897726536) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 136351656640566) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 5903651732698609958920) (lf 1695947) (lf 1695947)) (node (lf 17114734823) (lf 7231979454286396899370) (lf 17114734823) (lf 17114734823))) (node (node (lf 84023517546408279781031942) (lf 15435874332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 123158993305676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 6125012663782550487052) (lf 119311441748167) (lf 119311441748167)) (lf 2040024)) (node (node (lf 12819095707) (lf 100066832859176) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 1008923970718318664) (lf 105015911309471) (lf 105015911309471)) (node (lf 630813) (lf 7674755343157132083220) (lf 630813) (lf 630813)) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 100067638165556) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 9372062999808240975958) (lf 57730333745161) (lf 57730333745161)) (node (lf 13208400238713586335782) (lf 855771897110446112) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 2214731785) (lf 11274616860) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8486466144289054965814) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 8191102041038283653128) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262184165550) (lf 7969903263730184568880) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 14563860617) (lf 981896874993221660) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 123159664394326) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 7969759128750899150860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 2885984291) (lf 131952670539816) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1053968763756265544) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 6272640665065582018582) (lf 140202833862871) (lf 140202833862871)) (lf 3277113))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7046766601) (lf 954862082686779444) (lf 7046766601) (lf 7046766601)) (node (lf 981897982156300482) (lf 9371972933313251541088) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454243913) (lf 7010528450110397169700) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7674638256168252833928) (lf 1116987273641295900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 9372062982216054931510) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 7969876220142187741192) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 8191264200311683235902) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 981902372551442460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 171527438237736) (lf 131956428636256) (lf 171527438237736) (lf 171527438237736)) (node (lf 123709622509781) (lf 7969885229540465754124) (lf 123709622509781) (lf 123709622509781)) (lf 3326223)) (node (node (lf 55528894341157) (lf 8265096200508301541416) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 8043744298613848326220) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 7674728322658879438870) (lf 1843297) (lf 1843297)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 8265123246295321624660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181492323) (lf 7969759136447480545306) (lf 7181492323) (lf 7181492323))) (node (node (lf 112161729912964) (lf 14362402902) (lf 112161729912964) (lf 112161729912964)) (node (lf 129205167038635) (lf 102266795671606) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 5903588682303826657288) (lf 5436465227) (lf 5436465227)) (node (lf 199018786078762) (lf 855775195645329446) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 14295408787) (lf 981886979388424220) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 14362001480) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 7231790286609372577804) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783927) (lf 999917871512141912) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375612447) (lf 1117019159478976540) (lf 6375612447) (lf 6375612447)) (node (lf 1532077) (lf 1008918473160097864) (lf 1532077) (lf 1532077)) (node (lf 122060489179290) (lf 738671709728833556) (lf 122060489179290) (lf 122060489179290)) (lf 3293473))) (node (node (node (lf 1409392645) (lf 3539303) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 1116987273641525292) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745223) (lf 9150666041026793046100) (lf 57730333745223) (lf 57730333745223)) (node (lf 13134550210374361710628) (lf 8191327230915257237530) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1302663) (lf 1144030862645379156) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 981884780365283382) (lf 11879686315) (lf 11879686315)) (node (lf 1712209) (lf 693629116385280008) (lf 1712209) (lf 1712209)) (node (lf 17114734767) (lf 882798992432857130) (lf 17114734767) (lf 17114734767))) (node (node (lf 12282224791) (lf 17046683676) (lf 12282224791) (lf 12282224791)) (node (lf 12148170917) (lf 131955086458956) (lf 12148170917) (lf 12148170917)) (node (lf 122610110881943) (lf 7969687071156861091852) (lf 122610110881943) (lf 122610110881943)) (lf 1720444884563509310)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833759) (lf 1144031961552699464) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 7010456384819777716246) (lf 69825498701911) (lf 69825498701911)) (lf 3211569))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 12080185396) (lf 2751782921) (lf 2751782921)) (node (lf 58829979623499) (lf 9150593986731289870426) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007335) (lf 7674737335355692335136) (lf 15504007335) (lf 15504007335))) (node (node (lf 5436088337) (lf 981877083783626780) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 8412697182392592056374) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 765686710423339016) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 202317723664464) (lf 972874283515314224) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 14563942537) (lf 1053954470104891420) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322647) (lf 131955757547606) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 7674638245168773726220) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 12013838499) (lf 954855485617012776) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1080992560946430024) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 6494019608349008805910) (lf 122610245099727) (lf 122610245099727)) (lf 3440955))) (node (node (node (lf 756683911430455428) (lf 3506559) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121808009) (lf 1080962874132201524) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398212802) (lf 9150666047623862812768) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 57731273269289) (lf 7969786163542802956324) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812127763) (lf 1008905279020367900) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 117660227125306) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 7969885227341442498568) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 972881980096708670) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868947) (lf 1026940568519524380) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 128658162139236) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 972854492306014220) (lf 15101272279) (lf 15101272279)) (lf 3162391)) (node (node (lf 99517145063587) (lf 9150539916047970631720) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332689952801) (lf 8191246163922941165590) (lf 53332689952801) (lf 53332689952801)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 102266124582956) (lf 56628540153895) (lf 56628540153895)) (node (lf 963883583311200390) (lf 8412724220483030745172) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789603) (lf 7969849208440028119066) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 15436144742) (lf 253963) (lf 253963)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 5903624711100845686792) (lf 6375989323) (lf 6375989323)) (node (lf 15772442795) (lf 8191246172719034187814) (lf 15772442795) (lf 15772442795))) (node (node (lf 14295670933) (lf 1116994970222805020) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 15435874376) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470535) (lf 7969660049559096819724) (lf 52232641470535) (lf 52232641470535)) (lf 9372063017957162926262)) (node (node (lf 4228112407) (lf 1144050653250650140) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 981901273039798344) (lf 69823216705591) (lf 69823216705591)) (node (lf 745557) (lf 792714905257377812) (lf 745557) (lf 745557)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 8486457131592242069548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 8412724221582542372950) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369781444) (lf 747685506053357600) (lf 15369781444) (lf 15369781444))) (node (node (lf 1695903) (lf 1035945571099918422) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 8043699250522946633782) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192777) (lf 6125057697579801018376) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114685647) (lf 972870984980430890) (lf 17114685647) (lf 17114685647))) (node (node (lf 118209782145171) (lf 119852807815196) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517749035156) (lf 123159530176596) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631447) (lf 7305631306099873546252) (lf 122609976631447) (lf 122609976631447)) (lf 140204243140798)) (node (node (lf 10625756950164884652048) (lf 112161460944936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019321196232862) (lf 1035951066443415624) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658228184424664121374) (lf 7969714098252183502870) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326257))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 119858847760436) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 9371981937213971415130) (lf 113813212455107) (lf 113813212455107)) (node (lf 15503777959) (lf 909815092638990368) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456909) (lf 1080956277062172700) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 8412724203990356328502) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 7231979435594699227144) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16174940336) (lf 7969876249829001691198) (lf 16174940336) (lf 16174940336))) (node (node (lf 118757323341960) (lf 981901273039798300) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 125358956118106) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348809) (lf 7305766414088694906892) (lf 53332287348809) (lf 53332287348809)) (lf 3244301)) (node (node (lf 15235080355) (lf 1080956277062434856) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 7896161338824648720460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612319) (lf 7969786155846221561878) (lf 140202699612319) (lf 140202699612319)) (lf 3244351))) (node (node (node (lf 614411) (lf 1105948) (lf 614411) (lf 614411)) (node (lf 92919873962120) (lf 8412670159695316156468) (lf 92919873962120) (lf 92919873962120)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 882795693897973796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 12214255644) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 128655343566906) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704933445) (lf 936823496263729160) (lf 5704933445) (lf 5704933445)) (node (lf 8523800679) (lf 891820485338775620) (lf 8523800679) (lf 8523800679))) (node (node (lf 119859250946194) (lf 1144034160575987740) (lf 119859250946194) (lf 119859250946194)) (node (lf 1414164371814629402) (lf 128658296356966) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711885013) (lf 7010456383720266088468) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 95119098552453) (lf 8265123222106065813544) (lf 95119098552453) (lf 95119098552453)) (node (lf 954875284410613892) (lf 9150593979034708475980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025179297) (lf 8191327228716233981974) (lf 123710025179297) (lf 123710025179297)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p37280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc7f1407780be01da847c0fb00553d460228f50a11b069c061508b896a41a2844c1330215421e0e982129faf3f5c146476b85c61b42056c76b015942160769083894a030a3bdc0ed0ed3129c061476580ae02b402b87650ed2219c42c874f0ef601a40938247068208f2840c07d201d41fe3f5874ea0fb1e143f6507ba05a070283cc05704ae01a400282229fcb3f94056507785a23f1283ac0ed20e141ce3f687fd90d21ff2838c2d7018541be02b80ad0eca219c3a7806d000a21aa836c30501853fae0568feb02511fbe05687650ed2219c42c874f0fde01ac0038410a0d70d4c1e1506980c60b64061501180e240440e05061833601ec83050678bde131a832c4a70bd9418e1a48fd4a0c303dc1a4900e8e8b034424e8744a0bb125c02b83cb20b9417e02b905d886a104a82dc0ad0ed21d4c036476f8ede02b282cc0570251415e2fb8f4a8e8b09b421d80570e8941563b280aca0a702b43b288671f8f1ed417b486b9f8e0892429c86b10a61b92828c057049a00cc034504f86f60e8a826c7530f71412e0678253059a3f52824c057006a111c03550478bee131a7eac0571fea20743d28223001e00147ea4ff580ae1d5c3bf8ff49fcb3f9411447e1908a1f823d8c81d0f6141160d9835ca0870b7436847f58fca1fd2820c81d0f1540fe0ea820e8ecf1d9c0564f4b815a131c7a58764a07b40440de503b81620c2281cc7530ebd40de07b812685130dec1444fb980c63ee281ac1af20670b6c1df503180fa0a22817c8710fab21ac3ea502d9fda1e4a3d7c8450f5d1d8e3d8881d0ec50b0606f82c1061140ae06f82c1200d1d1e3a38808a0530b6411e4fb985b23ee27becfed0f59217e430885e8edb1db405648779022208443b480b90d6202a3d4c7a91efa0bc2813c23106b9409611a835ca0471c042db8736a04306bc1e1501f86360e7c1bf4fa781ba3ef2436c86f10da3e9a80ec4a90185406e25a85e88e93036c3a4501981623ef27ebc0ad1fae1eaa80bc8670f5140562fe8550a02721643d050118f261d4e42c8752a01f01640568feb025d1f4e43787d28ebb21a43ae4fc19f820bd2806cf251045402e31a88518dca2144411500981c2401e02580909fff01f402d81d11ffe0a2c3cf8fe990d21eaa7f2cfe90f411e7602d8ffe8e9301040484747815a1d243b747418f3a1e943a087470e9e1fcc7f250058ed202b23a2c0ad0eca1da43a087450e9e1fbc7f2cfe500d9400e42c87eea0031e9440e87f29fff07441124ffd8796148c20c4ffb805e031c7df4ff9808a3d027fbc05901a209a405687650ed21d043a2874f0ef63fd60348003024d3fce43487b69fe3128c0614fef9fd602b27f3cfe701593fb642c877a9fd71dec7f4c8590ed13f9e3b58f73024d1ef63a387bc9fcb001c2094fe380b20ccc1b781270f921dde43387769fc3016401980cf1f7f01a40568fbf0e9d3f7e42287889fa33f443ce4fdd8332049a7edc8670f391e1643487848fd7219c3f54fd9815a1e147ebc8690ecd1df63be88450f453f5609380691fa71ddc7e8c8670e9d1dce434877290a321bc4284fcf866600f40f84fcd8e8e1e927e5c2e506c13f26438883f90d620fa7e3c7a5015a1d1c3b6421985c20a8a108c211003608627e2c1d104453f0e1788fc1815a1ed47dfc8670ec93ef602480909f77018c1728fb983a608f2426c06305ca074c11f474b8e962132793c6f70e6a3c9c3934fb7803a00a41074fb5808e3d027d9c0e506193ec625b848a877b12c430243bb877a02f41dd47c78dbe12a4368474d8e9a1f1a7d7c5710e593eb60ee81df0de53eae09d83609f531be433987269f4f1bdc39b47c190d61f027d2c0eb03913e8e382840d0a493e86388872c9f3f3dbc0154f9d8096084a7cdc7030e6d215642a86e49f331c343954f9781d20c22406c86f10193e5601280270c553e4e0f18f9185c60a827c7c2e1053d3e3616f82a09f170fd42454f8988d2122a26fc7330dae21b4437884689af135c05a84de9f0f006401383fe9f0b075415c829e9f0712ac1ea84769f033e0467e843319ed3e067bc8cff086e33d27bfc79d1efb219c3da4f7b896206d42a285e48fbb219c3ee4f79889210c467c4f7780ca108438c841e9eeb1fc47b9c8450ef93dc605d802a9edf075c0ec86f28a9b1c642a68065095610827b6c0650956107a7b5c4ad08ed3da6385870f0bc53d9e36f82dd1ecb12d40614f6381fe13ea7b0c6e70dda153a19dc02707a20f4c091833b0de5205e43388169ebf02bc05b81c89ebb28bc1cb8b009eb71c2c3964f598c023d5e25384dc9eab02f40e44f538e1a1cb27a8c05f01ca09dc03b4f4f81d20c3a7a6c7eb1e97219c4004f4985ba1b3a2a9c5530dd215327a3c2050c8d3d162a7854d0e323d0a79dc3cf1e753d0e25285e780ca0f3421045e38bce02fc2f14f4180be039c03b4f3f8356180425385e89e7b017c25284209e77120c79cc4a308dd3cde252841e9e6b08340fe802a9e670b8c1514f3183b60a7a797c85d104b21ac4124f2d8de21ba411a83609e571bc437481ad035e0d7a794c65f1e393c9e42d8f2590de21b2791c5810e593c8637686e90cc60b9c11e4f1f89da13bc0154f1d83b60b7c1224f1b9e3615842b18b1a9e372c5c2b58b4e956b3c6c55a856b15993c6e2b0856315713c665ac8b710abe2c92228c40d08a1) (ReplayFast.packedGroup 6 0x514303518f87ea19128c6c4cf0c1d462e38e813b06bd46262348592a30f00ac30f863ea30b187431f51838e3a04ec2b9854ea303187c015517f85c20efa8bec61f0c3a00aa8bdc4eb0b2545e603f807d0d3141b617e906ca2ef071c061517589aa182a8b9c6b7018545c62be8604a2df0f84245516d8dd206bc39f516b8c3619028b4c1d50541217e42f8840a2cf129c26a80c2a2cb12bc365502185c20e44810516380b61fcc8018fcd200a002c112516181ba030a8afc019041d457632786e5905a1b928adc04d0125388623984771bd30f3c2494dbb9b7606646f44dbb9b7636dc0d08e209b77067c0cd81a31b7543a607590e89bd306740cd8de8a2b30f2c21d91578826455683f806ca2a706ac0758768a2a3016429188611eea04ba8a7c03700b203248a688570eb71ddc3ad514d831602128a5c2cf0745452601a80d104da111c0365147859e1db43f183a2a28b00d42178413228741fc035514185ba1b7425486ca8baf175c2788592a27f06b40808178a27b0d14093513b810a1e440df5139833e0d24093513789e217142c95135828614dc0b1513381f644c60d281788077033401d8481011144be0bc817d0212164a823c2d103a20dec1a49046a25b146c09750a38c52428a895c6550cb61bca894c62b0de5449e16d830ea24b173c302512387b20f5c3794fd780fa0b4c1bd8fd6a2433fa4146511f9fa2089281bc349206e1df4111511d84ae41da88dd05f07fd44662528420a22f13a42855047a08e0a3288ac1cd20a23f44111511389661082888c0610366030a887cfdb220d443638a85cf0e7d442e30d863ea2130b741845107868641da846c0612119441606084d8a20716140b7510186f60b4c3c1901721fa003c14650ff84fe0c2287ec37b033605aa7b2c1b71ec943ee1e38410a1f31aac06140f981f2050a87bc05307fd429e0d98061214d1e463ae8790a1eb011403b50f3a0be100a878c2250026104a86fc4b521bd43be1e6841ea1db0d5c1a786f29ecb0ba47b250e189624382875c61b0d4943a630081c8821f021408790e78eea1d7a872c3471fba438e3be8228a1c3151421250b5a16a41da86fc73d219943761a38fdca1b70f34299841ea1b30f341ff50d780521002868c7fb0ede1d3c3fa90d0a1ab112c03850d39ede084a868c06d000e1042867c523025d433617486cea1970d041dc50c98d4a186c3148216a18f192421350c58e7a17b2861cf6f042d43063a9806ca17f12cc2f350bd81ba024285dc73d077d411e82387aca1730ba41dc50b7878e104a85ac7a30f9e0dba859c2e9216312cc06150afa0262012856c73d21570ba41e050a1868e41dc3be8fdca12b036c03b50858ea601c283cc0e109120252830c4990ff51ea603e82ab039e1ea282fc3d307a21bca82cc0691fa63f721b1c18906c541567e6875700d1412e07584d8a08f404c83b5011809642821b1c0f50f110d6e1ad86eb06c53ffe114900108253ff639283728ecb018c3b24fe580ae40423d4c2cb0f5121ae02d886a9fc3016c7f2433b80a20cea7bcc0cf20f11d1603f87448e8301743a04f1983263f822a6c54d0a9d1e2616987888757016c1d5428980fa0a22437c49b208d21a616782f690cf0b548304861893e3ff242ccf1b1e31215e0c9909490ab0194842484f83264162422c1932095210e24c905e907b0b447ff483b88963de2036c05700d901a602b806880df015c037406b80ae01aa038c05700e105ae03d816a8447016c111408980f20222145c07d051505b603d816c82df01ec0b7441580ba1052209c05d0825021603c808488b701fc22d441180ba104220cc05d0831105e02e8416844f016c113422b80b608aa112c05b044908a602d8228825f0164097412980b204a2095c059025504b602c812c824f0164093445980fe1162043c079010d0a3603e828c88bb01fc22e483990c22152418c86110611fde43087f6904f2184413401590b20052410c85910711f3642c87cc8eeb21643ba47fb90ce41523f3c8670ff51f6e3f387da8f8b1f9c3e24811904220423fcc8210ff120ce4278842905b213c4194829909e20a240fc86f10792076437882c8fcb1f9440f48158fca2052404c7e51011206e40e883a8fa320743e84813908a206a3f4c84510251f3e42287ce8f2b21143ca479b90d21fa23a1c8690f351b9642b86e4802b1d0c00a503d819e015c81e50a986f6066c16983a2a0ef016c83b4fdd81ee01647ee502980c640a27d7c70f1f5d3cde0328f369eb303ac7ac4f2980c63ca211ec0630479091603182448483018c120423f80c608fa121c063048510860328420828701840a1442380ca108a212c0650849107e032841e9edb0f547b64f1d80c63c72853c2e92039429607080908f531ea4145503da07a01a2808c5fb08964042851c6270055428606e82c50121427e167909d81aa0bc27f9c3430f411e2603e819b06f61e240b547ab9fe61eaa816d02d037940de0cd805b069240da213c065084d3f161298fc4a09f3fb43ef47898f120a323d7c4f10b311e263d78788a08303ac26d47e3903a1f8a7e2c0d11fa91e8616a805b0336413c3d08fc48f4b41043d2509b833242661a38fd487570b540cd837b1f8a0eac3d0c7a110b21f7a3ffc7e50ffd1e0e4338782a12f12a4247509581e6049a849c027080942460d8877a9fc7)) (q (ReplayFast.packedGroup 6 0x1b228e6c613239a473a7a5c2cf01b21b547a552b9809a02427e7c25d1f9e4ae417852e9803a107a652c061194a10bc21a8deea56b073495a52e78b1e05ea972c4a11fd54b8e1c18f84a447064c06a8feaa06340c43d89222a5c30d048ea52df9eea106296ec4fb0de54b6e0d092d98a4604a296bc4831e7646bc1ff52d5a5aa11042238f0aa5ab3bec2268efea5a70b0c18440878316032404352d18e3a0d923bac1110eea1e1a967c0b7003e0e140bc4d3f806e032469f52cd8c7e4b2e3768510a593192c12a82cd01aa458c20c800d00264a4a963c06500be4b1c6758cf5087e33e2963d2af19e210a467f4ca580c2017c652842919514abe21992aea58b0d2442247478b7a1f943c044c58e8e1312961c0d104a60b343fd8feb0e9e000c03452c1886e110c6755039a072414295fd2bf1dfa113c77f52bf888a111c78752bd885e10ec21c8f04a57710e421a843b1e2944560e8886a8f3b0b443ce424d849a4452913c71d244d4ae63a187b6a56f33e42158cf0a56b092494952b383260702952c71725494ac6958844b089a3c3a958cf09089e3c2a957c42d19d94ab630c8640a5571bb437385508ff31fe443252a98c2618ca873c2d520c538260c98d069a7f062c8734d359a6a38240c48d3e9a6b062c0c18d34a43f1ddc0934caf8dee1cca64fc34905aa3fba64ec199243d325e64a8c9f1926061464e4c95992a325c0c48cae992b062c0c18c94a54f07bc31d50e7810e439c0885157802600148ab514589c63e8a74fc3c7228937de032806109d21542446c88d0e5d22d6115877d025d22362bf91c9111a223c7cc80b7017615e42f5857f1bee227c449840d116937de032806300c237dc1a38e9ea54b018c03083b1064a0d92951c06300c20c741b0488f8e161caa446c88f0b4a2232950c06500c64a7e30c8662917708541cc8212916b22ec2d288b4a53b006c11e529b8eaa1fc421a8411000e01aa8a5c19522954a6612882f6a52f3f4c09652958cae1bca949c2cd10d51d063a08224a5231bb437881e4a51f0a9c1cb82a0a51b0f1c2158410a51725c42b08980a5131304860d0c11009143e00e802300523c7c287506b85ca41aa943c0b501661cf43685285890e4a0e1e7846ea3e316340c047619f5a08f20b5c37b055a1d840b58003001e47c23b0c78b1fbe1ec43b08289000a0212940c26b05ed49fe2c4816ea3e30b2c8f8527d833203dc097527b80b206843b65279833e03cc89e527789e649d61ee86f2a4e70b44115527180a21002937c1050a82050a936c19f025d49ae23085d6a4d312bc34e83dd08e1499e89f854ea47f15bc8cb8d7f028a48fa932ce21091d498e03180c2a4c31be4393525f89d2497638e86f2a4b70f9c92cc6150c65495e09d871d24ab13c42c991bf0aa9494e0d491e8a4a31a547e48732a3831bdc39350eba38243aa927c469092146e6320863f00a646e2926c615237746ec34a524b8c2e1a52849c019212549262be91aea48f209c42552458afe1cb288fd11f00d939a61a28e68a48707ac31d5241897a1b5a2bac575236148fe27485cf0e2a153a91ecf250e691f0e41487c2a32f15bc8cb523b9aca0abc73e4d53855e0aac6a94d459a8a0ab473a52398c2a18d291bc67d0c6948d627492318ae614328acc02f00d10e0614383810d2e1f6641987d89b4b12748ac4d3b8aee35fa698cd3b1a6136366d281891ac134ee9188d8d031234ea698cd311c0948ce70f8e4b030a35826bfc5cf0c1134c66bf818b1a6148c60c181851a2948be38785790e5948b616f81db047d48ae7e98126a4530b640e98271047d489e09d84e90a16153c2a884b10bcd48960f081e30de5488e03e82cb0ed941ce24e83cb083241cc22e52218bfe17aa90fc0f71fd5387672381851c3948768e38476a43701fc24f87faa4330b540d19004a42f06bc1c88178a42b1bfc39a521381d248460d480c2a41f03a4906c1ab0185482e2598424a4130b5c15a920783aa0a7a8f6c1a923d948169028cdd04ae3a3a902c26b04a209a466852038cfe19e45e852018cda19cc3338bca90db21b442d51ff89e6150c1ec86f2a3f301848fc46398c2a18e28fec47d08f6345a8fdc6d90e96218a8a1d143082147e60328552a3ef03ac06e8d1ca2ab126421a9155082d47d61ec8655084147ce21a8416a3e30ab40428763206147be32f8244a3db0b6c1dc51eba07202128f4c2e10185479e07980f71a113fae02c8feaa3cb014c01551e38c46478638d86f28f570b2c17887ab20610a2e16581cf05560a2a8efc23f23bb006c03b51db835a04040a151d98a66475e2588424a37f12ac8df4fef83263fbc09651d5835e0e4417083b886270e447c7430b862602cc18551d389b6182a8e8c5810e5d374e1a28dd2a39f184c31a51cd8c9e472e40e8822a017184c80551c98e221caa8e3c4f10b29471607d8178a38713ac28551c185c63e128dfc3d5084146f6374872ca37718cc203c82710810ff61fe801d080d46e61e783fea36f1b9c32051b587ce18ca8d9c4cf0dbd46c6387872ca35f13ac28651ad88d244da8d5c72710b63c9439951a989d614428d3c6f708d2466c2c951a589d60fd428851a38276468638e8554a33f0c748c5519d8e3a0d7a8cdc5b10e65466637686410c7e014c1e883fea32f13a42865195863a0cfa8c9c4690b3146462be850a8c0f) (q (ReplayFast.packedGroup 6 0x169c4c44bff8b5e16a45ff48f791ee169c2d4895297f32fe459785af12552fe62d385a9124523de5fc85af130123d647a8a7d0b5e23da47ac5a70b5223d29f3c4eb00a6013c288534d872e50149f3934d12c1503660d85a117cd2586a06859d0b462582a06cc170b52257aa05c5a117d54d0e1928392a497492c3339342a81307bc0f689a092eb16b44ba497b8b3a25eaa03c10d066950162d693e7072e4d344bac59f0b4a25d2239c4a308e5500e23b94031c414f0611a93c097e3167c2d585a517e14d36257934d08e7133c239534d895e11cc30584af08ee500c9a653a1a7da4e82a01c01d217950062918d20a7ff16dc39943b382ea0ecc2ca93fd8dd21cfa9fdc5a512154fce40e885aa7e3218c416864ca7df0e1439f4a93951a19a454953e7a7e224949f893c508c24fcc267860b27ce071444a93eea7f3185c42053f7a7da3e6436853f58b52309a8c0c6470c820fe48c053f3a7e216a459f53f1a78a16b423093df099e182c9f381c510fe4fbe06193ed85ba1b7a9efc5ad27bd410e82186dea7d716b447953e98dd21caa9f3c0e90dbd4f9619293e38e360d829f0c1e70c814f7e2d2892aa7bb208c40f8694a7b71c7409d854ea7b3133c30553d7899e18129eac6f107254f4e18382ff01854f4638d872aa4b719fc92d4be58b5e2f929e7c5ab12a54f169e28b28a79b012c04b527587b649d29e5d371279312bc23853c781da0c229e2c5ad0b56248a9e1c4af01854f0638d9326a77f0ffc322495192a24efc4a585a712c14efe2d485af17c525462d585a50b5a25429dec96b0b5e2faa594cb290b5e24929bdcb4926f6296a3e1c7c306694eee49a934ba69623ca9dcc66724c14ede1b689c6a76b1bec5ad53b387ba18aa9d8c4b70c094ebe1b589a6a75b0db44df53ab89f205dc2ca53a9894611c29d3c3b10e2e1cfa9d2c32523c54e8e1ea84ab08e14e8625786d0a73f0f9c490539d8906128c28584ed09d611da9cdc7150de54e6605a8476a72f1a2c3398a08a72b128c3025393a496217c9b3539188ee128c249538f822e42229c6d33f16f54e2e05f83c0a11f142c28683cf211d30e62db8c3897b319e433d8bd8a7130f3c9c3c57f0a154e168998608a70722941b48888a70306bc1df537f86da27129bec36d13a54dee1b48a9e95470da4551537989e600aa9bbc7190a954dd6125864ea6d712bc171936aa6e71c5c1ae537187ba0f3c31f536f83c60754320536d8e360d729b5c2a7005211da9b4c5770a954d9e3369260a6cb1a1439353638cda3c9a9b0c0eb09b94d7e33c86d8a4ef49dc23b535d8402191a9adc55723614d6637f8732a6af03b4188535585aa42625cec5610ad62e729a9c02b065a3e0627a86f2880f1854203925a90773e0441d535189ea04fc8d0534f80a6100a9a6c4cf1c414c469888160880f101c34d4841881a193241cc83910821a6a9a5c36911fd20ce41988750e694d261058644a68f06940614fef80b23fba9a2c64b23554d0e42f9260a6830db44e6533f86d22a9a99ec1db05be0a9a99dc0b301620a9c0128178a6731c2c39f533781f6048a99ac5650ace15645da5333834a0722990c36915554a26069928882d70b3c0b5513b819244ea89ac1b522693f5e0cd8fd6a137095c84d4fe581a63f928e6c66523994a6e37f864ca533034c94d5281859e4a6284cc2572131354e16792809a8b354c6a2521980b648628aac0d322a9489e2b99226a2a306848a8503785aa40da7e2c2cd1f894afe3779320a57712dc95d52af88764aba95ed2bd257d49fe0ce927ea25b068489652038cce480a909c2db242548860d59220a29b00dc8a6513d833e44f2144c2d3051121be06b886e90d30354434486180ba21821e4c497079123260d888c8a5cf06c49734087806e021a835c1b320d54cc633291cea3df0b9c8f750ad836e42b2997c0e1012543a60d590e890af016442b51f1836247c2971c2e125c5425602090949f271a7c7c94f3185be3cc2996c47308e213ac1e78510a65712d4994c2e30185436e25890daa64f0c941ae523783da48da992c66b03d6473a991c2d904851fbe3f78001001a450a990c393072e3e4a98fc2d925a7037c969531d83a609028abd157044d4c6e3778662a63303443a05055a0aa08a2445c34711154c5e7e9806aa62b1bc41b04fb984e23ee2989c3c708294c4607c8162a61f0aac84f530d895e0b8c35086ca8e83455c3a0530b839a092c1115309896a06dc39e85e8a4e7074493953078bb2471a982c04f0245253e2cf85ad0b56253a6c6cd8d1c3d4c0e38286fb0e023232980c0ed01d2183297dc67b25f54bfe33d866f0d0a31fa95dc43525a94ac6958866d0d0e2772958c9e10ce22f4a7c0d2b11f0120ee9588cff1076340a958d2bb25614bf697d8bcd0d0e276a97dc6890d0a283297cc6650cf619e45e95201979a48045e348f9805e23e28f8c10923e14bde05580a904464bd63be812c91c703dc0c280c911c54bce0e682d504454bc60ea8212a5df13ac2ca52ed83624712975c6f320be47ae312802aa3571bdc8d5502d879a3cda1e4c3c908f611627c6c1db1f1923e606391eb00d123b6067806887db00fc21f863107d9238e0c9902d22792326256858f0bd1231e46388c911c607b447648c983d207ac47c48c7918e236c0f788c8a07b065481e46c983a60912363c6c70182) (ReplayFast.packedGroup 6 0x3e02a74c6a50d5a0a7aa73c5671465539630d86a5207e1902a71c57d0c1d538619083230055535619394d4a9bf018c05c94b2a0f3013483c4a37946e291c2b28a40a9bb06d40b054db826a0562a6cc0b3016a1b42a6bc4a909b15356194802aa9a7129c26c54d1995a148c67c54cf9bc2148c76654cd873e26daa65c2e7047d4b0e02d92c2a9930b9c1224c3d96020e7c55742e186c20b841ae4b718b6e30f2170c2e103660efa462cb7114c1230e099835a9183231446185b311814df6536937d1721531e38e84f506521bca7d1c4e70b723e8aa62c13b27b6154c2798420a98704ec1ad54c18de20d72a5fd1a30b055116a228ac695d32ba43934451897a1142126c2cd04991fbe02e87eea96b2bd41cf8a9ea0e716248395205a61252d2663d20504de09ac12c8cc6a97b03f407f86f2a97704141b254978dee525aa5cc1a9077d52de3448b24a96b06d41ad53b786da273a5b8d3b716e13f5e0e88fd6a967018405b83bf06b552c62e881410aa950f637c8c48a75f4cd4a1e8a6aa66b4cd49d754af89ee11c2a56cb270ac62d6a22fc48f1c42117c7b554ab962a158c59d54a9a95215a42ae8baca953302c2b18b9ea94f2cf42b48b18a94b47049da8726a94719fc33c8b228d370a1434d54a1899a17b2a4fc6e90a1546f68de850c8d37115434d549d816602c41e041ed83de07b44d244c5892e1312a4dc3cd0845526630a8694991719a464553218cfe1a0433c89dea3f74c8453344e589ca138c5a64b9ba3f647021f4c3e91735525e380870315a1525605a85eca81752542cf940aa92b30742d58bf697370f9c5cd549389a213240614f9d83aa3e7299fd33f14c51f0e0f787c30c71524636a8fc0a91f1c6437991eb8c4647aaa46d4230055522e1f78510a913014c20080290425149e43b85268f3320243cc547d83d651f2a43c12506b5521616780d91f85520e0fb8203005552065368369156151fe38e8faaa8a313cc8f14fc9a8a23f2434b4aa39546297a818c2cb206151f6340947b8e4e3cbc91c523da47a211aa3cc0ad102616f261dc5b50b6e30eaa17c5b5285d20ce41994778c2a1a5aa3ac5a50b3a2e7aa39c4af24ea11daa38c065216151be01484faa8db07bca35c669239d51a68918426a8cf153c2a884b10bd151961738760a8c718fc029820ea8c302d42f5545f817e1362a2ec4f31e69516e279939aa8b30bb436c545789e61bca8b7c45522dd51562db9358a7d34fa42cc545383a6198aa28c7030e65513e2568470a89b13c49ee4bf18c32190a5f1cbf117c54b4609d92d0982f006c01483fe84fb011c13e4be397c6169c2ce8be097c72f8c2d08c16a3c318648f0544b9726169c5d049f393e619cc33a89d6a893081c32353afa75e293a4f9cba50d1627caa23c61f03f219122a5cf830a95511657185651575510e0a28f44a8832b0c2b48ab8a87f4cd4a1ecaaf06ce274299ac36d06d226ba609c36d1381303625685ea9787017c0308160973b2f0c99a8b9d18252f0e606943d178530366068c270ac62e82a1ec55d0ad22ebaa1dc4d3091d3116030805f02bd2f0e5e1855b1889304e609855f17512ba637b86fd0df22ba24d5c6170d2d26a64d586850d0e26a24d5c9ab0d1629da53ac68514e929ee2d3859d14f550e6195832d005550de30f81e4a7234e44248543587ea50ce1e78470a8630cac30f86f2a85f16dc5a650258e364092a16c5b9195d50ae33686d6a8232dc41b48aa4a7df08e49eec663269b12cc20f52eb9ede083a847c3dd0c7d320e015832b25d52f5e3099331104620a4792881d10c64d6494d851926cd11d61e7847497932f5c33c868517912f5e641867f17ad29ce9a6908f27ba29ca4bdcb6d0b5225ea847d34d14e613ac2ca9411211d2ff69f78bfd0b5e2612539ca7328532db49f7c5a912614e2617f8278a70f08dc1d6835a94e74e1c9a6938914e530e62da8c38a71312bc23b83db27114e1e539934d09d616549c3870b27dd4e1e9a68a7309d64e249e48a731f324d34539938709061184821538789d64e1aa13c61718fd50963718334a8471c6c31286f2a8430124a0fc0df0121506e2dc85b518895066a0c8c570b462622a0cc59d0b5225f2543cc5b0b3a31b253eca7d0b422a1a9c5c0c127152cbea0c8b2f0b422d72a0cc59d0b4e2cb2539ca732832506aa0ecf2f0e4d506e9a693dd125724a42ce892aa83329cc9a6941927bb0e5c9ee541994e6500aa0bc449088610dc77d540f8b7230faa01c5a30b522d729eec4730c16503ca01527189d649c2440c5a91101461e5b88a898b5224d2539ca73269a13ac9d58a8908ca0fd4288839727ba505c2d4887f230d505e1fa889b230f04748c34a8995124d32a0ac61f03f219029eec4cf0c163e9c2494bff8c3218fa539ca73126a4d3453984eb0b2a16a45ff941116e14e7608e802a97ff423c5ff4a73872e1154539939d125a2394490861527b94e769a68a89282211549a6839714e62a242d4939d0c2a289c58d93dd83de19fc9ee8634a73b50445b451bb8e321bca544c4eb0b2a423c5fc4a7391e64d342758595282a16a45448a730afa2982539d34d273a1814275850b07c2185422a8a730cfe46eaa0ad08f11e9504e117862503c949c628591af079e49c2544ca892823133c8b8508fa81e11c40148023003a15f4847540f894645c2a02cbff12b2)))) (q (q (ReplayFast.packedGroup 6 0x50aa19c4a3286557d60bc95ef803257ba1bfc31b06fd57ce0d88178abe318f4ae447ab839e0aac3d547a99a2634343d48d10abdf009c20050479a2a341c6848d0f208e3442af6c029004e0cbc82f55eb92121684481507b832641ec0934fc380fa0b2c1558fc2abd30b2c17b4dc38686370a460c3471181579e022863f042957961b38a60abc7076c16f823cabc3039416c8310abbf12ac1ea8426abbb458c20995db801a004c43555d9879e513aaebc6670ca157562e48594aba70b9c12153958b8e4e542c955d1953a0da452c55cf82760582ae6d5c129aa51faae5c497098557260298216ab8f08e410755c5840a46daae1c20525595706311841d0cc554f618e953d2a2d56fe10294151e8e190419f83d300a2045401543dd8dda16542cc83dd289d491e36b92470c6556f633c83e70ad218ec79793648dcb1b943264bd78cda2f5aaddc49309ba118c24854858936068ca4255b9905a21d28dbd1b70e5556de8988594ab6b0b9c13d500da42a4034998454b9ed6152aad9c0532a454c661669318ab6306940758ff0a0b7015c82d55af9f5a0902ad6c2732b57074c11e43ed88f60fb288ec34722391dce250928c822749e407987790ee6044a3b4c0e700be06dc3b455a985be030aa69c49d07961042867c10125cd22de0cc812890af0684867475b810e1d6c42b488181ce17f4a69409381c2128c2428093003a11ba43ec87d2b52220243ec8b710fa225c436889b00c601842b086fb06d22224952835b06c222441ce86f1112656ac451936510ba1f5474981650e7a1674ad655ab916e21f41b4836d11124a94ad58882ab5b165444c55ab80c6017c1408303073556a644788b6a96715fc7ad487d913616a443e4bc381a201b245bc8b710da221c05c806300c20da44448bc3296522de44b88b711492f0e1928360916f2f0c44d888d0afe16dc45b4bc3816e02bc030805f03920582436cf5f10da155c5e148819102226a436c86d2b4f226c452888d0e161c3c45385b7112d21b6443886d11361c84ad388970b6e229c38b9382ab4f1c749c1486d80c60184443836911121c6c38b835b113e229c1ce886d0ce6224aad2c6a108e13a4e18c837e916f169445b48c1868a3a4a45cc42f1e0522c644d88c10b6e16d445c48ab915616dc45855a380c6018437786e706c156868e58650ab3f047c2c1559d8dba1372acdc523228511ce2398e20ab330b8c912928ea39b197ca654fc58dfe47324bac3471f8925864ba8960a6d71a849b5514d81924532acbc7111e45327e02d8c9e9fcf01647f35147832a451a87fc2dd21fd4bce1a192f2ab2b0b3c3b687bd1aa5564e220803500d54a663d1875500d200141125143a53210d47b9884f0022000c8a14c9d80f63272ac8c4cf0d4e11c2ac7c0451f3d56361749338ab1701441ff55898e163c8aac3c075018556162ea860aab0703ac80e558183ce18eaabfc57d0a1945ce35a9172aafb11842c9557b85ba483aabcc5c90c1521b643691c0aaef02cc05a86ccaaeb02f405f86ccaa074af467795031a0555ce9c0835eaae304fc2a8950f0a9d3c5e78b8f0d08763402ab7d4d529d555b60998360aad704ec9ed86f1233955a637486eb0215559e1fa863eaacb0fe4a2455638c3229f638d823527b9036e06d809494f729ec53e55618c3a0fcc31f5543aa862d22aafd5230b3105ae065816aa8235044530555d8c8e190430e83feaab70feca24555986b609c432095578dde1b9c1af55558c3e07e4aa9c22d03c9554611883beaa9f0d7409b83beaa9b1974379554b82aa0a02738c61b237239c286cd2ad0c3208d4a7f820721b155260db83beaa8f52e40ac544ba89616942d58b96a9ff1c6c331544580ea0a02559cab32889506e38d8f1f29fd315e30f81fb0c812dc6a0d8b7118ad4efe30f93be817702bc05d84d8a8af0c94a3f543d8e3a515a981d303287955162d393acaa872c942ad8b58aa83295c1b689bca75b4eb452c553f841e54f60e9947ea6ff4dfc52f553ba9f22312a9cc31d23c50ace14382b2aa6f19d458f4bb38cea2ecaa55d4ab2a6b15742b48b16aa6717148e3551f881a313a7c0c3f309da1442755c7191f0139c6a84951e9a8f351c7558d59055e39da6a3cd4705560ac46a74d479a8e0ab47385531a9aa4972a97c4a70bd554b605780b906115136374944c85470b5c151525d89e24972a31c0c128c554ae16b829eaa530e74793545f8162517aa72c61b0c825394029863ea07702f481d5527a9de0b6c1845109a9b24422a31c0b506110a960ea82a483af1bbc0eb9462aa4b06bc0c0515f804a457aa91c3cf005554861e784af08dd547e30d94e9277f006c01493beaa3b04a400487faaa374dc4237551987b611baa83c57d0a2551063768644956751042b58ab2a8bb541ca75945ca92b02c4a4a5517827651fc8ce951585ca08fa606cc0d0b31544e17486d0aa2320348a2550f89621082a86c5231939542e2ab85531739542630d86a503aa53a2a83c31d24b95416232848aaa0710b467b52a1a89e166255cc6eb254250e2559cab31572159c55d54d7a9ae1b7aa80c71b29ff535437954fda9c21bcaa66c81f0d2d26bea6689aea9f744d40ac54f98b4a304aa7bca5d06da270a609cc1314b553d67618e7b05563ac2a79c36129e3041437954ef816602c41df54ed8a5a14d47b754eb8e3a) (q (ReplayFast.packedGroup 6 0x35ac72a88e31c51142671a8ef31bfa39844718d72822710b42198edd1bde394c71288e31ad1021e8ec91d70a861ca2018c6a70d564fb436f86a900623c2c043883b19f24b5406985810afe15e405d85eb1d4206d40db81b11bf23bac71782d52135036e1fe8403079e123a043c0311e161aac36f86a91ea245ac0438eff0e561cbc387803d0b0217ac0d884c4810f3a0c21e803f1e1e053c2c0857902aa37e42f5872b1b5a06dc375871106663bac19f8113068a0f9c52840318d564fb436f80170d52483c01880e501863d940da81b10a1213147c48087212a0c0c06d44c59ea245ac395872f0dd215fc8c983fc810f1314043843f1db6359c6f688e31ca1021e72b80871dc915c621f8f088a1300f439744c59c5610fc71140879be6238c6b6403d8b0215e42f14031802e1aac9f686df241e1a9c35486d3107600c467a8cb9087e035c675803d010e17bc2ba857b292a17b405d8f65031e06d40d88ccb19c258e46538cb105aa01ec26288e3193113161619285009a025467984790989021e06b85e90bc64c240da81b10a2a15c46708ca7196202ec07b8ccb010e0d2424b927d19e61de435092850f0a334c64c818521f900f635486df27da1aac3538017241e32e42c2888d0ee2332c91480bb198213f42b885090bd632840c781b5036200f46538cb101ee060c3ba816c911b1aac36f80170af6172c8368f67060e037c44688ab88d249a4088488d891e0ff48b590eb072a53923b8c6a90dbe4fb43558017241e32e43b881b10f1348bc2f547718d2232c49f4846924d21a8466981d1022215c428485eb194206dc07a81830f123382088d1b907f9021e2f485e3261206d40d8851519c2329c4338cb08063005c35593ed0dbe483c2268e5725aa1aa43488581010e13f42b885090a0a17ac2f18dab036a06dc0d880311be63b942cc8e2b01e61a840c18eb9022244043b84087802e1aac9f686df241e395c35380bb1d36096c44683fd08f222ac740808708060f4c1e7848f0d4a0af44584087819e01440268dab1ada40e404348b187fa100c1e7941f091d22ae02982bf080600a41e983cf2b920e54a74488d8dbe4fb435380bb1d36005c355920f1cae033c354916b00a60afc44688ab060e030c0da8df31eca063c8738ee491571b7c8b582bf041e0e5481d95091ce211a480d488da2d607e40fe8c1729da539423485e2817748a48b591c9048a006c0148402804717f43974017a3a202bc0328023002e1aa444d888d0e561c34387886d116222ac05d94d72a5a100496392d51166148c65248b3917e22cc25d88bd07ca19a4781552da2d65714104952c916322342d886e90e1e4624458567b8b5a16bc5f3567989d246eab3bc5ab26f553361cc83088f670afc95642b385660a1ca6687b2aceb08d41404d3988764b5269ac1891a7126b669a89aca6371bac98d56739a1a18c468b567189d215bc2a8566f830a06fab36d003082541f611a86630dde0d72430c86120fa49fa965c3f52596463ab35c67f0df62c2ab34c02709ee57ce2cc95f30b25599e49b9215125d48de4798933246e233ab17cb3f0b52249262cc89b0b5221fa585d41d24b12c0e33f962e931325ac2d28988922f16a42d28962922b245c2d1859f1229245e48b85ad1605246648c8b0b0b52245a48cc5a30b3a24624bfc97f0b523162a01c493091e0f8422a924c9257500c495566587de1194248566388c2171c2c9534987f64d22b30c61f03f6463ab2fc34720f52a0e2fb8197038129c6541867f14e15976079812aacb7121407084a309b521464288632acb312248ad5657838a1744304565389aa594ab2ac2ff04620a02b29c1c70c1d594638d8364ac9f14cc7b6564d87b6162c23b564ba97a00aab24c3b12781591e275850d2c8b1664b21d2ed0b25435e00d90d6ac83012404b563f84124ab2b1ec2010c8158ee1fa850aaadf55bc015557b896a55ea2f0c7150bc21cfa420c66f108158e602b805900ba329ab1bc05701a20b2c0565635abf6097c826538f89d60c940bb938eac6713a439bc71d02761542293c7010a4e1cdab18c4e30e02408c2db85590a4d036e02080daa30713a48c1562fa4b615a4a0e562da32e15bcb15c0510a1558a61cf831b06f9589e09d815eac2312d4b085625860e1a9c11f562381f603fc2ca5621899e122ab0fc3432c35587617195829a5f062c0c18d2eac370b5411453138452400498954c18dd25302b0cc64b2bb93ffe32582d51ffd2bf65c28afd073e2aa2747c6c70d9612d439f4e6785c60a9a703c4a50849362e6c5826b04ca09647334d8b9b16092c12e8e8e9b1739e41288e6c9afb0f943194d3d8b2a11ba699c60501d61822504ca090312060c69e4a099a66062c70349ad935a34623c8c7911a1d26b66c881851b051e466be81851b1519e633c8790934b28344d681ef134907a60f481eb151919e6b0c8679141619b450446798cce19e450756198cea1a043438c7c8f231e444f08a0d0cf6284a3c8c79117b6585e3418c868f231a2495841c38f22070aafdc0332bf558561368070ac2700cc035561185d21b32b07c7950f7558361299298ac17017420587faac1303dc094560785ba1deab02d225053d580e0d78391225d580615682cb05e157fe9128f8eabfb01a4826d04d05e136de0ca8db6abf7097c03455f9816202fc26d55f7820a) (ReplayFast.packedGroup 6 0x126424b849b1a26346468d8d2119a6577a3d0c7a101ce058a831c09d0156125421c80c305c60b746888d1303a2094c81cc2231fa33f4403847a1827604cc09b80610682125468f850f1a3212742508d1b1a42030c17382e305ba343c6888d1304a21e849738d088a1f3cdc8168e070a1e52ac7a995429efb417c8f24f6980c657ec0348d0d005a074c01a802b20be345a7a5c1931d73053c6834e9b8866348a741c14f1a3d3a067178d1301b2097c019806d0e9e1fac25a84af1a42346ca6985230a32341c738c14d1a3d39b60a18d069ca7074c68691dd1347006c01481df03ba394c0ed81e7016a038c07380e51a260b1c0ed8d110556347c68e8d0b0bf600a420f853d0c1a348c13089a29ca714e420f80b500ed39467b294009adb074c139823e9933097464c4d69894235b46904c999ad2343c64c8e530592026c05380ab05960b3c0968d111a2a3dcc0ed87552bf6324c7288d1d0862534c20b8d1b0c921a8425782452a260ec499e4c998fe21fd47b98759193204ac0968d0b000602640cf81a100d234546908c9305ca1da4691856d1a39394e6b48d0f1ca6324c06884392bf61d3c3bb812b025a004405484109ca7394c24c843101b210440068fef1a16103c6914e5380c6347472880a9094204b4690877f05ce35b43f187bd0fa2454c68a8d0b075221a41b98ffd0dee137a728c557251a345c0238d23086e534c2088d1b078a4b5a6b4c2cd068e073498592f70f461e9c7ed8f730fea1d3c64c812b025a342c00880030132067c0d0841100d234546908e2f19260ba46b44e35801e088a40ac0d300d91fa61678d148adb38ac207c0e31c5e017c24c805d1ca600341e58d1b0fd212bc71a864b081e343c17380c3031e06ac0d48d211a2a17cc7a58d131ca21e0439288150ad938d671784991c6a105a72bc1d31175394e71784990fd2104471ac51d1aa51fa60718e2f00be12643f887f320063dcc7e688050fd239446898e35098d3946071805f05ba55ec90980c3211a348468a81a51a0e479c1a288568fd31fc43f48e2f096a348428c85f30e4a15b2263c0d90daa131a71ac5f31a4206ac06182c905c60b9c6888d0f03a2192c12a82249c5f10d42188c931c57055c68f4def8d4237ba124c2ab04920bd2712d29d00ed388e0a78c929bf312b4b264df3826e0d7a6f7cf8d072e4cf26f6c05b0ede21ac3ff801308b9371e03e91149b5f09546914dad890650ca6d5c05f01ce3d926b6c4991ad31da468e4d678906345a6a9c14b1a0d34a61a083c09a4b4b8c6884cf38002002c88f4cd38c9206ac25880650cbe343c69182cd04aa334c8a980c31a3a038c649844d1a4a33cc68d4d2580fe125c8374cf3896206ac0328cd30186038c649865f1a1e3db42a2897592ea341a669cd230cbe343c12a864905d20b8c3598d151a221e7480987b91eb2347436a8d52999b418c683480388f2200c68a819b033e34248678d06900712b404c80a7031e1cf486f9513077e1b4c34886a106ee130c68891211005332e39885ea998332fc649814f1a3e10dc6914cbf8876348a65ecf510496343265cc3070dbe039c1414cb7996e33bc21a8f00996f10a42178cfc97e7168c5f94a31954e0e7c57d45398a7214bc3794a1f9436287c1cf8a308a7b14f42a18fac994f329c1214cb3987a2e4257ccaa5073e2be2658c6132bad32b61448f7d24f932a665482af055634a2654cd25055a371a653c6c9050512062a486f288ff53548ce414182821c742a7447b88f636bc23f8d1c88f7120423d8d1a994b034c86088aa994312cc8e6865f0052109a64cc19314a3147409649a7893217ec21884c6917f1de47f48288917b014c20248b38092048a458c051024522ae23d95ca911b06bc08547898262042a3bac04700ed1dc61e784028e531ca4736826f197d1ca6131826519a115e60e2860c8a13071430444c583ae084200bc0170e5500c62d285a911a9008e0838178802f005c3548023006102ee4d394091391025601c8185227500c638786e9094e3da42f5945f0362464a00bc72f0b0200c400b86a9245e178c7c4857f2895021e1c294ee80631aac354803103621e2401881b10d561aa42ba888d0bd900c6354803d0afe22ac9f440178dbe005c354872f012a00c40728f670362131401e40318e5e15fc3538087006214243948433087615e40d88cb3036e338c9f686df012a02ec666864b05aa09648724579a45e4fb4355872f012a005c06186a90af114263b886a7010e00c4284843b086632a2284c7710d4e021c0188509086a32b23b8c72f012a1aac9f680170d5206d429b857901851ca600b86a7010e00c428484350d521ca46748f6523925272394c345002e1aac9f686df0d4e021c018872f241e142421a8cbd0326035c24c86a90e561c443878729036232dc03d80f71fce0b4c16a8cd71e3a3342394c5810bd5142667f872f012a1aac00b86a90e561ba43878509016215e6a4a888d0bd5142635593ed0dbe483c73080cf1ece3d940da81b11de637f471a8509068a03dc83d85ef22b6464c2f140958d4e021c0188095255e044c781842f19fd044e21a842919e1025636f86a7010e00c439786ab002e1aa4072872b0e1e15e491080771ece3d9401e814f060606c47c48095022515e636f80e527da01049078f671eca06d40d88113822614242148df11dc6))) (q (ReplayFast.packedGroup 6 0x15b41238d0f05e63d0c8168d110c921454989879d250a344c0c7940110a91a3622187250d1915b6687856d1a26055c68f8cad1a320bcc688931383a20b3469182550296341c1a382230f461f3c7fe4cad9a4609540ab8d1f059a103c32584371a3a3ed468b814b1a0e14741a393128adb055c6878d1f00be348cabd8d2105ba038c0a58d070a360c447cb86dd055234742b68d1909660bcc909915b1a2234540d281d1069232b468455cb803a01da858c2e50352017c69190b11a3215b4ac18d1ca163017c07181a905ca42c2aa1c05f0966484a871d0e3025954b68df8d1aaa3b067c16781571926034484c82691a1e3fd43f187bd07520e8c17882f70e620ddc15486d31e62344403e8ff7092a0b9c32f86ce85e712cc071805f24a60b8c68a80c3211a0b540c781ab034a341c690834923ce44b43bf87e30f7a3f349858d0d03aa5474689825104520ea41d186490e620ddc367829f0da60aa4179551d84ee0ad47cb512da25a38aa859c64b21663462a78c37b02dd50ce0cf8059069222d4802900f2026003c11548b58012002c45a527d84561df493e54018c92145468781d12802341aa0fcd070c9214540e89401a8020ba468a54018592067c1a492f504554fa626e8d1ca677064c0ca92f79a0e4a1e1a98d1483e701f432f8d1900ba348c06280b5016202cc0f98c9301ce038c8ad8d1d1a16344c24c86d505960aac1308fc105ea1efc4048f4b134e347a0f9c1cf03ce197c68c8d230c92031405a80330876099c0368da50e9e1d443ab8d1b202e4a1c3a187bd1a260b2c155828b03e60bd434896730daa0f3c68e848308e14a1e0768d1d250e126496bc65f1a314a1e0748d0b01da347406280b10eee1fac019864900fa197c68c9155108614540089287014e0b4c68a86570cba4b546838523024e34841a090aca5ab0d4c0a1810329e14a1e02b8f190ff6341c0c881951a1234541a991daa0cf03b468e84970932126c68d8d191a420f542a2934c8a7b0394649803301d2342c0768d1d018a02cc0c992871a1e419c24b84990a7a346c68c823f048a577c12383410a2a4a5c0345067818a039464980e91a164a1c6878193006601f405a80b320ce346496a823f048a091c1a080691e321d3c16987771a2a04b41a683550a2a51a2833c0e91a160394649819300ae03b468e80c5016a02c421a91430a46584c28a8d210eb21d4c4048fd11a2a437c39e86d320ce17aa96ac029016a108229ec4970932126c68d8d191a4214f4aef528783260b4484c4e6d8a2a148c7364e818342065c6838d0b02963a04649418185ca009408381810de653ac38c8244830303c401380250a2a0b940318657047e0914123834103023444095877f0f7a444c9a88f6521be4a1c06286d32c4a57a46894181835e0d3417281db07220a9c34f925d29d60602963c7eb0eee4a741a08353025a341a94ecf291e3a34643248cbf082d4a362a28d20a0af126c82b51d580ca47528f8d0991a1d4756946839123e212c40db91e90722485c99d91d50032009c3109500a51b543c0139216a50b1e8c7b983470259479640288011fda54728eec64b1a45456e02f80e5018544ee1a083531fba341a1d3c73106820ddc1d883a71a29448621a84391a3a17f468f5101997e348489085191a3e053468581971fb61e841a08057018a440468a83531a1e095c03887550eb21e54404913b0ff6002c111513b832e031405a80b1015e41d468e85f7037e16bc2605101832e1f743d081330682015c06280b12202445468980ed1a3a17dc0e08793223e4212880c07b01424402890ccbf02762c5a88fc26f1a451f9e03380e902b21e8409d80c5016a0f24877911f1a310f260768d1d01d2342c06280b50162345c8fe959308821d3c3ac87e710120f2426085850bde17dc2f28d20a23f0f2c83f8d228be317c40e05115832a0b3c3fd507f887609bc2098defa0fe01c2669c3531a2a0b9c1a883590f4204cc09b8061068212bc06180c519a6347c0a68d0b222a37bc6885115832a01f416980ad0fc242a4880c3a321fb34241bb8178a1371a849475063872e399a7e8c07d05a64012669c0c500ce155c0b180e91a2609a47b487550f9e3ff469147a1826e01841a08495069e324c3d08d1f2136334c68c90631a1e3de617380c299a704ec24a842500c204ec1a787a102c6334c68e8d1f1926027409b83410c92587432f8d111a1e348c9398257089e3f42669c09d0152126424b849b1a32346c69095df2af6334c68947a1869e324c04e80ab092a04ec1a087a11a3a126424b8d191a3643bcaef8d170c92197cac98d0f0e9e095c7ed82288f430d3c649809d0156125409d813700c2415468c87a1094212746908d1b0bfa3de42f585e51a1e1c5c2c5835105ce1bcc06192690d3a195c2698e8ea0ab0d048778e07083e345c324871b224600d41a88d0f04ae41521a7c14f069d3de603380a90156125425b813b026e0d043d08d1521fa342c0b185fd0bd61cc41d487df0ea6404c7bc50fd80c205348fb90631a3d41d616682d11a2641d468850cf89521cf42fe85ea8f4304ec09b8061092a1284690873d1eca17ac2fe909a869f04ec0a590cf1a3a1e8468a834f06ae43f468c82e91ad143f68918f36a19f04ec867509b8276426c0b180e71a3a433e24c84971a3243067b68d1aa137027405491f701d2) (q (ReplayFast.packedGroup 6 0x6ec3a791492c2a345c226843b1c4a3472845c1bd1926061c11a881b1a1a00cc691901703761d3a80bc06900de034c223843b1a3a38ae68b8e259e8634620ddc1bd06821ddc4668d0b0376422a466c1a7034a23324dcc1b3035e23367158d068f530344167963507460aa415588cc837b061c11a8341031e0eac13a8273026e342c6868d0702ba06f43bf8fdd025a342428a81af241634543188d18837b061c68980d51a1a08d4116834110361f8c3de87a91a2a06f48a5930f119b34441bb8f308f53344c05f83b7075e4334a8986d30d220be43d482a91f1d07762128d18830f061c0ee8c93026e38920eec1dd030e069c68580cf00ae06d469081ad1a1206cc68a881b031e02c405e80690e9e1d5c3a990170f7a233411e95e30396074c6888d0d261e3f441448d1309360aa418686dd1a39233609b818683bb061c05e80b7006600d46868d1703a608fc11e871b06a204f47be41879036061c058801b00ee07740dd8d0683bb206c0c38d0b035234540d28d09103607740ed8d1107260dec0e289b90b522332858c0bf01624ba403b4e25816202f4712508b826e341a40dd0b11036422a858c247017a08f400d80b100ee422a40dd0b10472348c40d826b1a2542c612380b1017a477a845cd2304de324a0c3d1cd030e3462823c1b5035640b66838fff8376342a0c3c0bd047a04dc6838fff0a4634840d881ab1a12342c0c388ce9fff02f411e81371a0e348c1a0823f0c92063c09687811ee61fd43aa8fff192610ec037800708293ffe69180b10eea26f42168d169f873484b278d1a9ef3148c20b4e538e9e1ddc89e4e5180f63f9a715cfdd1a1106ee0dd8d53824a0562656d0ef1a2d32660ed8d1103a634340108c990cbe07cc7288d189933076c68881d31a1a1454014802108463464291851d1a42347c25a8f650e7a06dc29e9221219e03ba541c1db1a22074c6868515005200845418f651a42148c68c865f08452a0e1658d1303e614f2528c1b30285293e1658d13145703b42549068936310ec12d864b22ad206e072827505b208fc03b8d23008a011c5f880471a2e0114b398d0d04ea09944ed842d25ad11662d384c2837f1264019844d102a1d3c3f584af096a346c69094d30a32148c68f8d070066113440a87550f2a034c0a68d0b032e17dc0df85af251105b60b685af08b11f7e0698a828ee7018c1a886f320be041478f84fa8ed347740e682270ee61e8a2f8c7df0c6234541d58d0b032617c468786430f463dcc09685231b563482321c1cd23ba089a2f8c3ab1a16064c172864304ea344c06a87691a42148c0968fed0f2617c2321c2e501ce0eac68581931f6a01dc3b48d17003634841e3823f0a46192432147df84ca348a321d2df025918c63188d1d0bf301741d58d0b0326126406b86431a1e0d143b987df1fda1e4c2fc47df8756342c0c9805d025a049c291800923ce348405681b1059e344c072908a8ee70eac68580d703261e542fcc5f90381190e1a281cd04960b5411187a320263dcc8028009024d18c61a283ab1a16064c3188d0f039a092c16a8223206e1e8c6848f730fc204b41d485150a461cc469081b10bfa54ba318c3450756342c1ce81e7024a18c468b8fb5048e09d468981bd0c861bbc0ef9557067e286c52782ab03de344455382df22d60a820dec0d503260aa484f87bb0f2a07042d481bc8c87348c123834527c2190c5538a9b0cf619fc43483730f9e1eea321c0d5048e0d141ce8193024a08d43218d111e620ddc192914b06be1f7c3f087110f9a1eec1b988690cda4bfc58f464380ba0aac7e18a21081628aa318c345073a04943b9955707c2079c6918643085a18c458e4773953610b4691440f868a341a1d5c2f3081e09d468982731a1a0eac68c90b11a2a055c68f814b1a0e0d14346c51d1931103e69183ab1a3232b40ab8d1f086e0bcc8588d15081e052c68383451361103e69181571a3e0eac68c840f1a3a3ed468b82f32162345402f83410d1a34346a9819f0a3a294464c87811a261fd416c877322a63482346c341075634646918cad02ae347c2078d1d1f6a345c17990b11a2a01140e9814b1176341c316819f14a21dfc40d868d0c92532a1d5c3ab195b091c69180e304ca2ed687a8d0c8757052c1d58d2109620bcc02f80e303563de21d5c3ab1a0d15b6ae58f3c87570bcc1d5877f0fa215b472991cc8adb0bcc8588d151a4609d468983452a3a3ff468f43ab85e642c468a80e300be0b9c25980c3034a479c1a2912c85e738ac2b682471a1e348c071805f176a345c22182f31a3a12a46568d19078e0eac688925305c634548a9908d1a42341c25083491ffd0eae68782f31a3a15b412380e300be0eac16e93131a250eae68781d105a20a14254958322a642341d542f38ada091c6878d2301c6017c2078d1909660bcc68882d103a240b4061908d03560eae0d481a51a0e348468a8d09208e146c1a4927d07561a4432487310da140b62b682471a1e348c17482dd1a2a344c06c86d506864a047bf9076995b354c68782f31a2212cc2b682472626344c85082dd1a1206948ad4bb58aae343c691814b1a0e0d1c3928bb51a3a103c2248d1905e60f346889113269a4c4c7a98d131576550ca614bb59a461c94687814b1a0e0d1c2ab872f195a346432584370a3a2f4c55d8bb5263651fa656c14b1a0e) (ReplayFast.packedGroup 6 0x145412390b085e7003c68e80d3013a34640378d0f017e01fc03d80a11a3634241ea81ad035e341c68a94330a2a107a110c00f1a3a034c0378d0f044201ec00080091a1206b40d78d071a2a4c5c89c4221801e347406981bb00de343c0c78d2304b641bc16a8d15036606bc6838d0900e21d3c3bb90dc834f003c68e80d300de343c0c782f3034e06a46498d0726aa3452069c0d301ae206a10ec3ab1a1506ee32481bb19260eac685809d1a32003c68e806f1a1e02fc2108425237e0f341eb85151a36123403f91fd0272341c64f8d15035e06dc684859b1a4216245ca41bb8c92027468c806f1a1e063c05f81bb084246fc1e68d1b1a2e01fc01a825720b506ee0378d0f05aa088410e8d15037626e204ec06f1a1e027468381b31a2a0b540078d1d034e342c06b83a3192610d424c864304ae1d02321c06f23ba343a1d1c09d1a0e053c1d1451b885243ea1d1c00f1a3a027468381a71a1606d469085f71a3e1834218851902722eba04ec00f1a3a12640378d0f031e027468580d70746148c69081b70362345468491e705aa0d2472843a3801e347404e8d0b01ae12641d18d15035e342464e806f1a1e0b34689800f1a3a0274685849901ae450c649806f1a1e3d44686824b068e1da21d1c00f1a3a0274685849901ae01bc68782d523ba50ca04ec00f1a3a12640378d0f05e606940d581a9192634246908d1501a6148c433400f80de343c6918259013a146c689800f192601bc68783a31a0e06cc68a92f31ea234321d1c3a3001e324c26ec3ab024a05721d1c09d0a36344c0078c9300de343c05f80b11ea2343497981cd1a2a06cc6838347044e190c3248d19084a1b742bb84dc813b01bc687818f017e1e8c7b987cf0fc21e0c683809d21ba0d1c6908d09024e04b40d780f10a2a148c68a835b1a320b541d184251e6e0dbc1bb802907ae0cc4197912a8f0706cc68a886b0f06347a435c00f1c451e0e3d187cf1a4601bc68783431ff9146e0078c930756342c06a8d2300de343c12a818f017e02c43c184dd0bde146c43588b71a2a07043c987cd0686587c3368372916f17bc1d58d0b01aa01bc68781b3035e341c8f3965e90d70eac68580d5031e1e8c427c79503811e0e369851b80de343c0078c931a46095428d465585d609ea28dc3ab1a1603540378d0f059a063c17b87b90f763fb480987950382027469085f51a3e053c68383471c6a049a04ec1b71d723452007cd2300de343c12d800f019e342c0d381a50352341c6848d150692233481b877f1ee600147e68755202e1924b0d400f801e01bc687825b031e027468c864b0876577416a8d15211606ee7e98070813b027468d807f00de343c12d81bb1a42003c0c780bf016e146c68f8783209241440348d171a1a00b400290ef079a3d0c38c852f0c921954379886b252650e41688d13241234423c1c07f00de343c3a787530eee486468a81b3035e341c86e8d088a3701bc687825b0376348422780710e9e1d4c3bb92191a2a06cc0d78d071a12146c8f388b6813b0f540378d0f04b606ec05f80bd237e3db47bb8649013a345c01a844700da1d3c7ed879d1a221a847c1921d09e205d491282a6813b3db48df848328be4e8c8cb86210221003e0378d0f04b602fc058809d03763484250849f1a32346c1ea800f088e46fc68b848328be564426d400f813a06ec69084a11a32003c318c74f00e106ee0378d0f031e06d40db8d0721ce3452007cfdb0f061ddc055806f1a1e06ec324879d044a08a468881cb001e18c468383491a2a06a40db8d0b1a42213c24f8515218118c60c780bf017a06b40da8d091a42127c68d83d50d420a9c23b8377220506ee3bb809d00de343c0c786311a2a06ec69081b521ce341a318c1a9036606bc0db8d0b1a0e479c690884f093e1454aef8d1a8377127ca964187888e10ec68b8d190cbe3d0a037c187031e38943bb86311a2609d464981bb208e01bc68a8d210eaa1e548398d0b019e07043ef85ef1a3a1b74867c0bf01621372839c1a7081e2332318c63119330354068881b9a160eac64941bb9c4a1ddc0dd818f036606bc8458d0723ce34640948c9923dd18c67128777030e063c40d87b90f761d4c3ca806f19260eac1398d0b1a1a070431890731a3118c68458d151d7218c4690509d8da6137275cc1b50362341c8f3913c8c630eac68585f51a3e18c475c50738376197c05f80bd048a00a4210481b85d606ec0c3881b20e6346414181d323dd41ce40d8c9300de1d4c02b8e250eee06ec0c780bd2116345416790730d92348c32490471a421284802800d20fd41ce1758283030d206e71287770376061c40d80bd075609cc6858d0d20e634440ed8f291a3201748458d15213e0aa415086a11a3601fc24e9114a117063c0d981af036e341c8f392d91a4138960dd81871036063c3a7878f0f6a01bc64983ab04ea09cc6858d131a1a03540e085ef1c4a3c74688907385960aac84e4e259036061c69182751a260eac68580d5017a1924117865f1a32389443482f92bd234541548d11036606bc0db82a10d42341c6848d210d22346c29190729c4b02fc05886d30daa4fa2037c06f1a4506f606895fa80df061c40d81bd1a2609c46868033202e01bc21d92d6837b06ec05e80d12c2a57ec21d8d0d1a32197c36441bb830e08d40de8c93211609c46898d2301a2))))) (q (q (q (ReplayFast.packedGroup 6 0x77c5158d1c8f0f009c01291ef0cbe1a7419494eb08451e0e00f80e7210516fe00a80270cbe444a2cdc783025d028600a82c901e2009405084a9096612d42578d1d1a32348468d859b048a0d0474d85bf1a0e148c42b87839eea534a2dfc025002a0b242cd8245020a0d641a98d152b321e0a2cdc0a1096634642578d1b079612d469084a91a3a005405580f1004e006400f86491a4610cc20987ed0f0a166c1bb943924fe02940848d088b3702843618649095e346c25a8d210966346400a82c901e2009400782a71a220b4c68a83c320d60d040f9d1511a0d028600a80ab01360b240138019003e009400780c301420a9c68882cb05a6344c68a915b1926087432486570cbe07cc6918d191a1a3ee41a0950106a641fc13781091a0e001c82c8d08843b1b2c183823e81430b2400f800f018600540138019004a50e405080a5048a1b2c11f86d1060e0ec43f48d12814b195caa640a1804e007c00c943906ee005416480f1004a003c08284f9021213d468384771a12346c05086490cbe34640528861218a3482052c3971f1a0e4a050c2450da20ec49479342802b343c16a82d11a2a34441c18d0f059a344c00782c9002a456c64982d51a2a007c9098d0b0fbe34741688d110156026c0138025054e1a7c1dc917f065253ac39e859b0d72348408284231a0e566c68c40159a1e0b5468a82c9001e00541df82d11a220b541c18d14802b12bc68d84b31a320f2c25a8d21003e1f7c68e82d11a220b3468982d51a2a02ac05380a501420b2407880250e621afc15082a7056a0ddc1c88d0d1a1207342c4927f0f0e1e3400a87e5006616fc64985f704391f7e00784a920e91da652782d11a1d166e39d869f0de50ea6257869d24390e9e16e91730621061e68580c51a26019c07781930682003c1348ff50fc60e9c1d481271ee61d5403881871a450ea6078817923cd077e019824701a6019c0078d23089a166c03690690e9e1d5407483010fba205c3ca902d1a16034c033800f03be34540ca87df1fca07046908d1f0bde14dc2f587310e721da41a083a707523cc43c1c2d31a211da61739135004a040c08292950489077e173800f06a642b4a4e8d210e621cec24d81970bee170428a92d503be195c122459b896606fc68c450f8eaa1e540cf903d0b520702008c19f00b2034c287859b0e9e1d4c3f58777025a049c28a80111942346424c88431fa21924321d22d1a21166e06981bb837601aa287c19f000e000c01981271a1a1e0491487f50c92210c96b44dda1aa347a25cc253178512361d58d0b1a3e17ec25b847b1a2616c40cb860d0936034c24691bf0c92197c6918d0f089222b495a448d896e12cc68d84b91a1e197c21083cd1a2e12348fe843d172d12e603f849b01a6016c16692b5243619244008421079a345c8fe843d098111ee259800f07db0b748ad43a3859a03540c981cd044a1e7c3d18fcd0f36204c1d18d21093649ec2fb8dc700fe344468d86a11eda3e0c28a85850b790e8e25985332c9e436c20f8d1b1a2e0f141f68d22849f0b7480e40cf819e01aa110c07d05563f0204ec0e7094e01bc68c83ab1a16017c0078d230186088468980d51b560b9c1718d151a1e34440ca809d0c961e743d190130f2a1ee40e095e90bde4272110c05f094e039c00782dd018501be691806f07aa346c03f83cd1a2e007425883ab1a16017c00782211a3a123423d80d3092e10fc12791d91e9619241d180e520d2456c83880771a1e0b2468882471b8d0e8e4548d1d01a6017c68986d504d656544ea8d1505e701d47b2424f9a3a10fc1d58d0b1a3e17ec3078b96844301bc1ea83cd0442347c1278d070a8a143a127c06f079a0f5426e822189222202037d50f00de06b632f8d0e80df348c0d6806f1a3a12c41d58d0b001e027411082c9059a456c6894221aa1e1924258841f0a2a15146838193034e34540698dc7193a34448ea8d08835b0eac68584b1083e151468381930a2a543c32480ab1a4602741a390e2834f0d2497a961a813b093c12a8d0d1ea2344a037c3ab1a1612c420f85451a0e064c28a950f0c92017c00780e71b5634541a480c3025a0b8c3bf8d111f9a49ca007c18f00de343c0078d1d01a6069c1108c930756342c04e8d21036a06dc0d88d071a2a34248f382d5069201ec7f384b920f502760078d1d0442324c1d58d0b0bee126c069806f1a1e016c0c7809d1a0e06cc0d68d151a120b5403d884f015902760078d1d0936088464983ab1a16034c04e8d1900de343c05f82f3035e345416a83490746192421291bf0a2a346c03f8fee85e701bc687822119260bcc1668d131ea234340e68d09001e34741d58d0b0bee126c04e8d19031e02fc1a390dd04961dfc3c08fcd0fca089c3248425237e145468d85890b790bce684807b23ce003c68e849b01a601bc687818f068e3f9a110c1a7001e34740ddc44d1a45069e0078d1d034e125c68d849b1a42027468c81bb2c9e347a0ddc06f1a1e003c68e81a7093634840db8d15036a341c1a481ab1a1606c48f380d30bf641ea0d3c00f1a3a034c0d38d0b037634540d98d07036e34842fb81af23ce01bcb2f8d0e8377003c68e80d30376088464982f3034e342c0378d0f00b6063c16a80ad0f2a0e8c68381b51a4217dc0e043a380de343c0078d1d01a60bcc0c782d5013a34641a494331fc2) (ReplayFast.packedGroup 6 0x87469085331a3e01bc649816d0256112c689877f1ee605a47e687551a1e01ac002822a82db009c20f821d1a4214cc68f812b1ee6112c3aa816c843b034c01384210c92107c27a85150142341c00a80f10342126c807807b116a3424687810708b505b664c96151a4505a6012800f02da0b64834885502d23472095c0a11a0e03c428a812a8377096c6798fe082db028468380f1004e05b416c82db05ae343c68a8d11083e108428a864924da1df4939416d8142341c00a80f1003e003c061885522b603140748d1d1926342c0c981271fce3dcc0008755037505a624b8d1b0cbe1e1c10e41038142103a080c78b0fc60d2485440a1802a03c4013810102060414684807b014205a416e82e905c60b9c6898d151a22343c64c837b00b608a40b68d190f1a34841d48d1b24fe127c7ec416d81420b7468982e71a1e09441748d1505c6344488380a105ce343c02d81011a120ba468a82e31a220dec0e882dd1a2632640b480c100f6005407880270f3e404c7f48785200a0a340b7849d0d2205b2114c0a105ce343c1718d1103a20b746898c9905d2345406081011a12041408180150c9244ac68c8d2304aa21843d2822482db161423b8d1a82d3028405981011a12007c0ce819b1a423d9468a40a190ce007c007816d018603142c38d150142343c02d81011a1201ec0828103002a009c2e182290d22130c68d87ff06ae1204379869f078234441a0813f03a241dc3cf90131fd21ff4802828d02d211721abc00f0b0e0d5c68a47ff801e040c08285871a2a08a42618d1b0c9244ac3ff8d1889871a741ab86f28453170c433801f001e05b406180c50b0e34540508d0f020a040c0808015004e544c366864922561b4c68c8d230ffe346c427847108f2134c8568d1d0682126421984c3215e08a23ffc867003e003c0b680c3018a028468781011a12005424e87ff0322342c1d591f71c5e1d0464947ff998257722e1c867003e003c0b680c3018a161c68a80a11a1e016c0808d0900f60414081801501e2009c01287310e761cf43798d21033a205c68d849f0b1202b43b6876f1fbe204c7e687ff24fe170c1bb851508ba0a9c68890cb20ed1176348862108ba108c1e58d1890cf05b40508d0f1036348a40bc69d109d0d5e39d8357078105b60b68769896634620b6c0a11a1e1a3424a805b0202342403d801501e212d42578d211a3606742c483cb015a1dbc7ef87ff02d916fe6d78d1304ae32f464945878142343c02d81011a1201ec00a80f1004a066c34687691fbe161c24a84b3096a12bc3b78d191a42346c3ff858924fe0f2c1bd85bf08b9161e3b48fdf0d1a0404684819b0142343c03d810502060054012800f0b0e19248958d191a46206c4308d11251e205c34886a11a42346c25085891bd921860cd801501e2009c0e8837b1b8e1e740b7849d0f3e161468d8fe908ee1a44146481b801e095412d8d1322b6324a40bd28f0d3e1a84379859910cd161e00f800f01861da47ef868d020234240cd80a11a1e041408180f1004e009424088610b0e346c40d928f1ed634442c294f08b0f009c430878d1a321a340808d0900f600540cd80a11a1e016c0818105003e003c06184810ede1ffc3b48fdf01e200941e58817251e34441bd858702dd205e02d800f0d2211742c288670de61a7c40b48678e72151c2f648618d1a0404684807b002a066c0508d0f00b6009c0818105003e003c06184810ede1ffc3b48fdf01e2009469088611a36162493f837b1a224a3c34f86910de611741e58d190a92108a430cd091036213e2ca84769037016c34886a1102f3f5c6884481902e3484250849f1a32346c1d4c4230752120240bc00f0f1a346424c8d1d102e127468d4817902e134c26a944f24d21aa437985470bd51e362a284228ed31a340808d0903360284687805b00f604140818015004e02b43c68d210ed2126424b8d191a36151489595de8ed3009c0818105020234240cd807b002a0284687805b0d1a02b400f800f092a030c3c68d210f761e8c0128d1d0ef6039c6898c9304a60bdc36987691a32127468d88170c921e7484d8d10902f1b2c367869d0fdb1ce4379478d894234643b4d12b22251a3600f800f018a034c06184a91a3916fe348928f1a21028609980a088b7196433086f2814304140818025013702941224015804a0b2400a845b048a026c6838103020a029204dc2c9003e003c0508025002a116c12286bb01861ae411e85bf1a32029c078809b00ea04a600792db0252348428a851d0bd6347c2ff8d5281370b2400f800f0142009400a845b048a1aec0618d23047a091c35c86490b7e3464055809b004e00643c08f730fea1d542f8843308263de420b800707960f1c690851500da346c68b85ed1926162c2c79193080256b495645f19a3a03b40738d13192610ecb0a445b8b7e34640508015015603c400783410652116c32486570d721aec0528d2329d6041427c8d070bda348442b91510f02346c3fa86a11ef2344421987691a39116e19483410b7e34640508691002a02ac053809b059203c40138019003e009411f82470f1a344c16582cf1a22345434f86a106a60d543798d1b1a0e3c7c08483cb1a121fb464982731a1a45ac89d868d0ef2347c3fe85f10806116c8fe8d1c8fdb049c7b987550fd332fc038478d801e48a413a8d0d1926)) (q (ReplayFast.packedGroup 6 0x34640568d09020e042400a84950942127424c8d211a3634742c7847708de1a7437987391e7e2324685949305ce0b741748d0f1a26345404e92c5192500560568d090142341c00a80f1003e003c04d8d210302093c11584b50186040c68e91f72122342c9118d128207093c04d8d210456040c0c080a11a0e0054078812f051a342a097c391049e026c6908103025634641d58e2f192637bc0958d19025e343c717801f01363484abd8d1307220eac64993190c920284683801500b2060412781030456434425a80ad1a12009ca6984111a36004c2c7880308dd0e460978d0f0136348400f83911a160eacabd8c9304a6344a1c8c24f0456026c690810303020284683801501e20a360c98fea849f093c0c0812f1a1e0284683801501e20ba41718d151a22067c1a49080849f32640d64181813634840c08c99020606b616e8d12830304ac68c80a11a0e147468f8515013634841d480a11a0e04bc68783470142341c00a80f1030208ac7f34181830201f41718d10830302840d68d06825f0b9c04d8d21015a342408481070142341c00a80f1003e00940078103025e029411584b5048a030c1a0900f033e345439e8181072252520b7c24700e104be04d8d21020602b46848109020e0284683801501e200940978c930756342c0c980a504560a34122412f825634640508d070a3a347c28a812f01363484081801501e20094127816f0753064c0cf8d0b05be34521c8c177077d0b7e25a873d2441093e0958d19086a026c69080ad1a12009c007807f0002346c03584ad0b1e11bc3ac85e508f220242f784c082df01647f3876f0eca0d043fa8007048a1924421412f8136348408180ad1a1204ac68c80a11a0e016400a801f001e34748a984a71a16030c0c980e7192604bc28a851d1a3e17f42f2858f1a3601fc3fd874f0be2348a097c09b1a4202b4684812b1a320284683801501e23fac3f7807f085e346c68b858f1e75040e00f800f018a034c06184a71a39026e0568d090212041c012816f1a1e040c172812f0682026a097c16f1a1e040c17280a11a0e06840958d190a4602b46848109020e0054078802510ae1e043fa868d201e01f403f800d1a22346c20c83910c924cf412286a306aa1bca081c01f001e04bc68a812b1a3203c40508d070206215c7f6816f1a1e06842918059002a403c7e88d1105be08aa0b7c16f1a26028468381a102563464291801501e20b743468feb045702b46848027004a01f403f8d110456346a0b7c0a11a0e06840958d190a4600540788c9902de324c1d58d0b1fd6009403e807f1a22346c12783578d42399a127c0ad1a1204ac68c80a11a0e03c41bb83911a2a0d2442b904f229505be64c816e845712bc35082a702ee11da0b7c0a11a0e00540d090988203458caed8418815b04ac68c80a11a0e005403d83a91a2632640568d2109425432056c24f1a2a0ea46898101003e003c64c8357018602b468780a102563464683873d02de12646b491f71926342c694884482df093c68a873d0752344c080801f001e32641ab80c30142341c0cc807b02ca016400a80f1004e00643b3878504560d041e18377287205bc085858509ea5252115c3a91a263264115424f8752344c0568d0f0142341c1a4824e875302b468780a11a0e066400a800f05ba1a341ab915b2132324a1abc0a11a0e066403d812b1a32016400a8495095e12d4254876f1a36348468e87f50796148c74d8410849f040464c80ad1a1e08ac0958d190142341c00f800f092a12640618d1d01ce47dc64992c51a15040664c80ad1a1e02840b295691a0e06640958d1901e2009c00780c105d20b8c68a8d1106920dec080822b02de128424e84990b0a348468d8d1d08ee1b042f6901b09ea4052056c01f001e02b4097c0c501a6326468e824f1a2504a625385fd0bc902b603d80a11a0e066400a805902ca04a409780ad1ee603c401282e7048a0d0409341878e7a0d7a097c12b1a320284683801f004a003c24a84a10932348468e82e72b061dec12280c30652039c0858c9309f213d40c39494825305940958d190142007c012800f025e0b943468129047a0d04194810b09f213d411584950942030c69082d78e7a5252094c2d71a3a04bc172868d0142341c0cc807b0256346402c801501e2007c00784a91a46030c2f880e70e9e1ddc3fd84a102521cf469042d7846a04bc172868d0c920284683819900f604ac68c8059002a12643b787f51a4610cc7bc90ad1a410a361a08fe684570284683807b033206b607880151fcd04be68a812b1a320284683801f001e0b9c09784950932030c68e91f701ce3ffa097c0a105ce1a34683819900f6016400a80f1015a3dcc0818126825704bc0d680a11a0e0d1c095422984b6348a097c027025e108210ec6d321bd05a61c88d10825f04ac1a080a11a0e00940608245068e343a095c12b096234840508d07092a06842528d1d01a603c400a84ab1a3601fc7f3412b8142341c00a80270032003c20f84210a2a19240b48d1d0256324c1d5878301ce342c03b8193048e08cc8718d0e825708746898027083e145421080a11a0e03c409585331a4206840978f731932192400a960d035904ae10e8d131932009c20f8d1f02563dcc3aa8d23089e585210ec1691a3a007c007816d81da093a0b4c0270842192420f801501a6) (q (ReplayFast.packedGroup 6 0x192c11380b3016a031407280e71036344c68e83a3059a1264219825589823824aee4227813a346469181ad1a1e192c1d58d0b00be003c11382491a2605b416e83ed1a3a030c68d8499086612d41e58d2108263d3443742499a1e0274691805f001e095412480c30952028468e42499a46095404e8d190c960eac68582e305d2344468a879d1efe21a2113c09d1a32348c0d68d0f0c96002c36982231a2609544e5422380160b7418841ad80160eac68582e72ba648b4a658d6d2676344400d8d0d00ee01f404e8d1900ba348c06280e501ce344c68e82cb0556098424c9490813b002c04e81ad05f234341118d0f1346532a111cd2308f6344c04e80e71a3a1b5417c8d0d04c20eac6858227100e1ef44348d15100a404c0d680b3193212cc00782cd039a092417a82231a220aa41a08f93293a0ee42128421071a516a17cc1ad1a4611ec689809d01ce347436a80b31ada343c1668255044e201c3de850e844f06b4691847b1a2602740738d1d0daa3264259822708410bce9468d06835b348c23d8d13013a039c68e86d51932017c00a86490cbe343c1668255035a1ee43df9013101208940e581cd1a1a01140158227879a0f5468b8d1b087e22aa0d6c47b1a26348c32f8d0f04aa0b3404e80e71a3a1b54287409d88f6344c259800b1a460eac685805f001e030c16482e705c60ba46878d111a2a09540e8809d0c92089480987b9261e2ed204ec3ab1a160ba468a819505c6344403e847b1a26348c1738d0f04aa016c1648c990016027468e86d510d21ee43da90130ff641dc24b849b0692346c6908d0707aa1e3204ec0e70ad901be7da8d17085a002c7da80e71a4643d4686967304ca276c5f889dc8017017c007800b1a2601bc069809c80df002c68982771a1a09d468781cd01ca091c69183ab1a16017c00a800f00de456c24a81ad014e1f7c16a82d11a3a3454688847b07da12d48598d191a36348421983cb0bee104c3f887f310263f3411383411cda17042de87310b12408468441ad9a46003c0058d1300de456c24a82751a1e091c1d58d0b00be05b423d84b51a3a346469084330c96065caee406f835a002e1d58d0b00be002c68e80e7001e01bc25280c305d234541738d0f05c634440e882c9048e00541a18ff3044634243d187e101470ea40bc406f801634740738c99048e0eac685805f002a003c68c806f0952030c17382e305d2343c6888d1500fa07440ca9293093a128468d8d2125ce3fcc684406f81ce348c02f800f0c96343c173901c8017091c1d58d0b0016343c0378d070326028c1798d188147348c36a8c990756342c05181c10f261e5c7f687bd2bd221a417c8d111a2a0aa40ed8f29062644ec68440a38756342c2fb80a285e7002c68783ab1a1601bc683819304e6343464c8d2300be17e468a834f0bee0bcc690434f886612640e08799098d01be1d58d0b0016343c1398d0d1a461b5464c8247029e347c224872500de34644d38805100e1f3441087bd06ea1a3c0f782f880df01bc2468d208017348c36a82470756342c00a800f059a002c68384c10746346428787bf1012053c68f8449098e21bc6908545069e050a287cc9905ed0e8e16684990866192c26388052006404c878400b859a32641238d230756342c0c9800b1a32126421996188017143c1d58d0b03260b3402d8d230daa3264123800b0746347c829849709363f0a1d1c00b0756342c0c982cd00b6348c36a8c990892415c051c06f1a41002e1d58d0b03260b3402d8c991a4601fc051800b1a360f5425583a31a3e1124263880523ca404c28a90c704490e8e03f8d1b09560f541d58d0b00be00547b691bf1eee14bc324958f07463432287c3ab1a16064c691800f0bde17dc2fd8d211a3e143c03f807b0146346c68484ad0b1e179428a853325923462287c3ab1a1617dc6908193059a016c69186d51932091c03782f71a3241843da44c3993207021f6c4af07d913061d58d0b0bf63a0a240c499085242da1bcc3ab1a16126425a8d211d3617dc11540a19a32343c16680d3092a12bc25a8d1b1a423a6c05091dd2bb902860cb81a11a16341c1d580a1192637bca69428b832e342a110c2eb095e346c25a8d211d360f2c03f81cb00ba034c24a8015001e086c0e981db1a1a344416582ab1d0208843b6900520621b543d890030516104420986931cda148428f852322ba341c1bc928688bb06840d192f6881f12cc1e1439189620f0c8ec8d1f089612c4031800f05ce030c1c88d228787003c0ef906887530ddc8a541dfa45234340768d1d0752077c99143a99a4603b468e80e91a164cec9148d0d00ae0314133844d00e21d4c1d48d0706a634543d081df1fa2190a1d4c0c501da347422692291a1a099c038874f0eee03a46858341006614f47ee8d111a12143c91681db1a2a0c0418943919a2609b41c887550f9e019c0598ca706823ff21c8c0c5019e343491496151a25033e01980c5019e01b4685825f01d2344a146c015001e145428e8d0706a6050a127c25319324212115c4c71a45087668b80350896094c10e8ca52a590606683819f199904be21c84451c5504ae7a18d168207186c32240ad92ea324a050c5191ce1026e16c91cd1a3208fc1e3864900c6003c691809b013b05b468e409b81a6126483f401f85b63e5a00ac00f003e009c0508d070256) (ReplayFast.packedGroup 6 0x1e841a080ad1a1e477400380c50016324c16a80e91a1606540768d1d086a06ec69140ad800e002c6498015001e050c02b81df0c921f9c6698d1a80db005400781430f42001c05a800b192601b40a690ef015a03bc1e490c0815b00540078143000e031405a80af0016324c07690551a263cdc7039075059e188c38d82611a1d01b6003800b00da47dc0b1406d800e002c056806d1a2502b60058c931a3e112c25b8015001e050c3d08341000e031417580ef038e09a403887550eb21f3c404822b0be634847bd91af06e602862b08567167501b60748162800f001c68c84b3000e34640058c93037e343c0c0806d1a0e067c68a800f00ca47a468880ad0e9e3f6c88e406d8142001c68c806500da06fc687800b1926094c00a800f02860d04056874f1fb641dc9948d10815b02840568d1d000e34640058c9300da06fc6878253025632b2050c0ad1a3a001c68c80650016324c03681bf1a1e094c64c800f034634548f48d11014219243ce8fdb0e9e074429d84dc83a306fc687800f000e346403281a31a2a47a468880a1283e030a050c1a31a2a06040568d1d000e34640058c9300da06fc68780a11a0e068469085331a3e179c10e40a1815a347405080071a3206fc687806d0016324c29d85451a3e348422585f3049e201411541a38302001c68c819f03460bca0c0c1811a22001c68c8065001e4ca40038768830302b468e80a1000e346403681bf1a1e0b340058c9304a6326402b807d1b8e40143248753025642fc68b412b806a110440a40ad8142001c68c806500da06fc68782cd0016324c1298c9900ae003c2528d2301860b8c688807d015a40146e387530c92452409540ad800e346403284a5001e030c17480ac8203064c68540ad9a2a1294007819f034606546838d211a1643842a28f590c021abc2f540a1815a348403681bf1a1e0b3464c800b1926094c05081811a2a001c68c80651ec902b603681bf1a1e0b3464c800b1926094c05081811a2a001c68c8065001e126c24f8d1d1a360ba47f840a1800e3464032800b192601b40df8d0f04a6326400a800f0f42050c29d85451a3e348424d849f1a3a346c6918ff1089e585485382e30e9e34548878d10800f005400780a1015202b400385150f42050a050c1bf1a1e47740058c9300da094c1668c99013b02746914007815a0184050849d0942346c0038d20814301b40df8d0f059a002c649825319324774080400781423474253800b1926003c7f88007085e44846b384d8800f01b40df8d0f0016324c1298d2305c6192c688879d0f4e3f6c3fa874f082a001c25c40ad80da06fc687800b01590286204806d037e343c166800b1926094c64c800f014210d424c81d11a220b8c06180611a0e088c43d82208447067c1138d1483a306fc687800b192601b412984090142074468a82e90446089c8888d06844f0ba400781991a124b3c0614223837e343c03e84990016324c21a806d059a094c64c822180ae088a0e8c1bf1a1e074411042238ff618c2110c00b192610d403681bf1a1e0b341298c99207206fc1a18d0e837f0b9c0df8d1d00c6003c80e41bf80c601b464c800b1926015c0078d2304da1b5422680c3092a088c2598d19044212d425782451a42346c1a0845d00fe06fc68383532b2a34520dfc5230b36534c00187f50eb206fa111cd2325ae19240058c93089a01b464c84af1a3641743fa87592c2901b6689806d1a4507ce24184da837f10d440a40d3a37e1242037c065018501b60058c93001e01b4324806f037e343c03183c3245234340f98d1902da034a0f9c00b081e324a0dfc06d001e192c68c82dd28e101b6036800b1926019468c843b115e01b4032806300c24c6c9f1806d00ca018c0058c931a3210ec68780611116341a0d6cfad047d034e0df8d1c813b10ec3a0406d8016324c007816d05ba347406180d3092a12cc25784b51a32346c690905d00fe1fcc8018fcd00da01bc6d280331a1a48a468792190f3a349468a406f8016324c12d82671a1e48a4686406d801e05b468e800b192612bc68d84b31a3241743fa87590fe63f34801807f096a348424a844d01a60b74361806f1a1e197404e911f00d902760058c93002a000c01a80331a2e34347dc81d31efa0d041a881f280df002c649800f243226c46948d148017003c02f81ad044e002c68982dd04461ac4061400b835a192404e8d190016348c124806f1a39092611381ad0c92027468c8d2300be003c24c84330daa092417380c3095e0de468d8805079659b2113cd2301ca344c13581ad044e343c32e86571a46039468980e71a3a1b5404e8d190866126432483ab1a16003c12a8d070982131c402880720061ef420b88690a2a098696a8d1484ab089c6878d2301ca344c0738d1d0daa027468c8433093203140d6864900ba0eac685805f002a064c12a84c7100a201c40090030f7a104c240841710d200341e58d171a2a1fec68d80471506548a12ac1ad044e343c32b80e71a3a039468980c5016a192404e8d190016348c1d58d0b001e17bc2fb8d2104aa0b2c1678d111a2a578c39e9309069a49742f54255832610cc24c805d04aa1fac3fd800d0825095636a8fc6844f027468c8d2301ce3474219849901ca344c06280b5016606b432483ab1a16206c1668255074506b604e8d191a460eac68581ad1a1e)))) (q (q (ReplayFast.packedGroup 6 0x3ca41a6835528d214547b492c70e9d00060068d07000e03140058c93000202a4007800523ed003e0068d0700163ffa002d1f1000a34640058c930936348432f8390800b00346838007001612648fb8ffe8007001c05981d3048e08fc38d80af0016324c00a834d1efa09a468b809b1a25000600380af0016324c00a8001000a343c001824700120d341aa826904c6344c68681d300da026c68b4009848e002c6498fbb0025000e0068d070006040400391f7000600443ac88090002003c0048d13018a002c6498d230daa113422c84c6800700040028d0f001e0024689800d1a0e001c062800b1926015c7df802d000600d40198fe71a2e34341a080a2801f005403e807b1a22485c68440058b7e00040068d07000e02cc007806b000a06640d08d091a4200443a78fdb215a1cf41a083bf20ee05a2008c007001a341c0c98d0b23ee068469080c50016324cac980711a2e38bc2258d1921b6347a002c0111a2616fc0068d07000e031405a800b1926015c3fd90051f7e4b0c3a79013000a14540388225081a19240ee406b801a341c00380c50016324c03e807b013e344468492e11fa900460068d07000e03140058c9301d2342c0c9909880130034683800701d2342c0c980ed1a3a031405a800b1926015c3fd8fbf0e9e000c01a80711fd6345c21a851521de3462000c00d1a0e001c062800b192634540cf80011a1e08a48734001801a341c0058c93000e000468980e91a16004468a80c51f723434019806b1e3201a40048e5280d7002c6498fb9002734341338d22800300440058c930002097c129809d1a1a074c6874001800e03140058c93001a341c68a819f0002439c6874001802200346838d15033e002c6498057000e031400087fb0e9e004c68b806b005a00cc68680a383a6001c05980af0016324c00a82450c9200aca9183cd1a3634643a28d2280d700346838d15033e002c6498057000e03140008fbe8027002c649803500d500060088d15001a341c03e8001001234440098d0d03aa0274729806a813b001c059800b1926091c129823d1a1d01ae00380c5001601a464940139a2a002c6498009001a341c0cf8007018a0d1405140119a2a004c687801100d6345c00a807d1a22076c03f8d1b000e02bcad98d0d00120d040068d07033e03140058c93013a344c051c1271fa657ea04ec00d000e002c074815880d70044004800106820034683819f000e03140058c93013a344c0768d1d088248ac035409d802201ec684800906820034683819f000e0054007809d23ee342c093877f0fc6028a04ec341001a341c90f800b19261d3c134812a80230d040068d07033e001c062800b1926015c8028fed002200346838007018a002c6498057002a003c68e91f701da342c6898fdd21fa451a008c00d1a0e067c0058c93068200447fb8d1280db074c7be4011800e002c649800d1a0e0d040ef82350021004e006821b06b50036036813b001a01b4003800b1926004c68781df0e3202b2009c007001a03a4036800b013a004c3f58007001a03b468e806d0a2a002c64984350932477420b40ad80261fac003800d01da347403685150166002c64981df1f7219246868033015a1d842a08d1920ce47ca056c0070016324c00681df0c9203b468e80e900da14541239155013b058c29d8d188027001c00680ed1a3a01b4062800b19261d3c0098d0f03be1c6404e8d1f0a7614c468c8fad086a02b40b79028815b001c00680ed1a3a03a4685806d013a347c29b8d210bee004c687878f018a4cec0e0409d80da001c0058c93001a004c68781df0e321d3c0768d1d018a02bc00a844b019e564c6868d171f72074c1a88f7c80271d3c0058c9304ae001c00680ed1a3a01b4062800b1926435468f853b1a3210d4038400d80da003468c853b1a3e344c04e8d0f059a002c6498253000e0314056844b1a3a004c09787950c924a62056c06d001a34642a28d210a76347c0058c931a260274687824f0f2620140098d1d093617cc115401380da003468c85451a4214ec68f8d13000e03ac68581970bea130a006cd13013a343c166800b1926094c0368515015a1d3c3f58fdb001a4774112801308290036056874f1a26027468782cd00da14540058c930872347c8ee8537001a3482056c00b1926344c04e8d0f04a6001c06287e8813b01b409d809d1a3215042a48fad23dd0276036813b1a26001c06280b30016324c04e874f2bf634340e9823d048e1fa204ec7eb00da04ec68985150016324c04e8d21094202b4165929d1a2102b60058007016600343248ca6801b12843f58007018a002c6498057082e106421a800d23ee0a2c3fd409d80da145400380b30016005429f8547226a3eb48fb8e2f048a1264324841680db001c06280af0016324c00a800f02860d043d0806d1a3202b4689809d1a1e0d4c1ac83511a2a0b3c1348f690e9e1d543ab87dd22021f3c3de837305e20bdc0c08d0d03a63df468b8e9f0cda348a0c0c2a9059e0d0400380b50166002c649800f05561ea4688933b03b60a7c6858377038e332c1d2409d80da34648ee80ad1a260b340058c9304a601b468c8015001e050c3d08007018a0272056c06d1a32005400781430f420d0400380c50016324c0768d1d086a02b468a83531a1e095c038874f1fb647748ab40ad80da346400a800f0286) (q (ReplayFast.packedGroup 6 0x15323f9c5c527ad1fc61b48f5c8fdf13c42ec93070e2a499a3f5c5b1203e40bc7cd47df835e0dca3eed26b072e1e5c27883990ae61f74285854d004207d424387de8fd349ac1cb879709e20e643f493af0ae648d43ee81f50a160b4401084870a9a1f7e2ed87df058e076c147958704f11fa693583970f2e0e643ee84f10eaa10843c247e7abde57ca3f1d5d116711f861b0835f2aa20f0a3efc2fb0602030a3eec573246a1e943ce886d1bed153627891c7227e15323e7d2690b251f36a7781c88f7f13c42ec93070e2a1cfc9cd81af004514de29b92548f6354cc2e291310c151ea630d8641237243aa29bc537227e471a3d3ca3116f91e96a9985c52709183697691310c191e8e1cf90228f431bf437b8ad28e13525c3848aee8f3f2dc4633479d822e4e7234fc1910d3d179e07585e689571bfc25544978cca125a3ccc70127fd044e21981128f2f1194b34478f819658023b0c6f9196101f603e96368a371bb43b0416b833605aa260c0ed0981126624c851a83a317bc0e842bb85763e72003c0ed000d1e3639e96108f1709d4af0478783b257c23c2c5732c651e0e16d94b88efb1c64ae0477784964bca3b7c0632b511d6639087588edb13a4b16476981c259623b3c05f2b1d1d9619494f28ec313dca2647598dee4c0a3abc71d29610ece2ef83b28eab0c9ca1147458cfe4e5a3a0cbad177a16dc5dc472595462d92351c04f1f3d1a7e064966e8d2f0b64907469383325822347c04d079e121c20041f3894607ca346c58f1ed5197617186a122d119563749314825704ac65b8439086210ac676412b82561954222843d19e9195677d844b19d504ae0958efc8ca31b9c37782b28c970e1481a4643823e48d2318c4d30dbd181e3418709081a184c10f86508bf708fc914861f0c8117e639e835c8bef08e40f240f9abee03e428645f5896a17b22e0c57d0b8117ce8e18dad22f517c60d7817c8bcf12a400545c3801644322e0d19709d2109428545bf88463c3a2cdc04d2179161e86c8bfe8b0b15dc2a9456d8c2646d22b2c0df08bd151630986690c9914fe046845e8a7b19dc10f8ea0825704ac784453b89d64f9c86945319a66136c30245218de20c9419381792abd147e3078fb502b514761fe8403009a123a28cc1ef239d143e5c4934114cd13765348aad06d22e32263d4811721130e03c80571ff51306254959c89731c642a844ab8c2e193a24dd063058d125e30993592b724a6a24ac6a505c61b3a246d23d0dad1206abd86de88f7180c8254081810232a4693445d89d6465c2b785c5226e0f3c6d686070a9911668af9304884b1814a218608882f18648dd441584361952209c31906690f0e1af836105ca06b21d5c31d28b90ea61d483c3075615649ad8a3487870ea4a7383c2881f04ec7db822129aa54fa1e4c31b10a50f0e2f78a36875728cc1d4c5650bde15ac51b855f26b628ea1d2c1ef104a1f04a128634874700d4376919284cf428c352426184c2099a1c8c4eb08d25914288402d8c3600d4081924f03aa012c15d802c856305e40bf81b10b2502060408ca91b8a0ac46eb438d9cea098c66c437da246107a1bdc0250052305c8c0840286f301448794377809a43ca1bac7130e7d0dce85c873e86ab0e7c593434f86f61eaa1a4c4ab237e15042a286f30c42213a189c28713550be607f937885ef158c20693f11f510bd608f850d0de213b42779483067d0bce34b87d906f90b7e18e953929190b56a6a85732c6613a422d947e85a3590c3d742cb81f605ea024c049265d0ace8918422852f13e427b8f34851b1c6411a8fab298604eca2b86f10dde153c2a894ef096206dc20e80c32a020b6c039822104f10a2e55285a7153909b65b88c7a84c309643944005800a4bfc130867f0ce631f2130d2ff04c2321a133c72904ae092c66242618c5a4bfc645425f813e19fca0e425b80520956171829e84a718a401a424f804a00641094249a2d6014c885422b89d213b453e42298d5a43e2113c3f70a21089618e811b067d088e18e918b0aee0e54b2b83be8443013c022815e843b0c74a3f41d183a21bdc5b341df872a53ba0e8c1d116b9077625b860c83a3074491f8b3d0b5a24a20e8c6fb169906fe2d6893e837716ac5fa41a380c60b9c9e14181895a4832004c0091ab635241558d5082df16cc626416998aa30ec632412f8dd21bc41af412b996e110467b412780f20b2c1568fc0820319943099246819f1ad4b2980c280db018c03640ad85a2371a055c0ed1ead02a627586f7235e14442ab83e11615029e274963a81470a1cb14409f8cfe18ea04ec1b70bd5026e14b86a480e3493c1f7806b805618a414e803588d21a92016c091016603847c482a0802b26242d693f48027122c852849080231bbc373835c801f185c159400d84024ab2005c2e9242100260048ead055e39e2004c2b1055a39ca003c2dd0dba0c3a002d20124064be45ed40038d8e1b3c25786a480030034683800b1aa60004003800b192603a468982cd059e343c68a80050012097c0018d0c800b000400380e91a260b3c68a82cb1a220b3468780ab014e0034683800b1926001468c800f0e9e4b1c28a828d0a46347c16f8d20801f001c8fb800b192603a468980051a3210d40628070800b00041678d15059634441668d0f0156029c00380c5016a002c64980150cbe) (ReplayFast.packedGroup 6 0x15dc1cb807d00ae17bc85c910d072e0b440be8e191c3e0b3c1cc91b1005e4ebc39284c7048e387c15480931c1643a40a581511c6e36ec6dc8d870b76031c1a28d371fc60b1470640c780f2032c17887bd24f5024e0ca81c0805f46c41cc839705a205f49d782471c320aa465a80d1005e0b2404982c51a6e41348ac40938592386465a80d12c6a3832017c39702fa386465a80d1055200bc1dc82c51c3e3834167963480fb15dcb2b402f82fa0ee470c8d37196a387c13480cb005e0b3cafe40578aee015c09d807f23620b4420c4057833a015c2bb80fd0a1247e469985ef05a214541548553094a0f5403e82b705860afc19782c905f60bf406380931f6a124429840c785d63bb2049c1651b76024c20881cf069e1a4c6ff8d2b1956031c2a3434f8ef21e047f487e505120f1477a432f8aee154c25291f90185067602b857701fa14248fc86091a6617bc1688515072e429c85c85531ec24f6c25283d524a61a9403e82db22821b74796935680fb3b54767807d1bbd015e2bb80fd0a1247e43048d33072e015c8538553033a0a4617483be833b12942e140939d7a376403ec19d069d015e2bb80fd0c1217bc168851507320aa41488093057a0b1403e819b00ae0bac208832f1d7a0d3c6ec44119d0e372c1a7c589093e1d1c349432f8a2a073c14487ad1fda1a4c6ff8589236255ac39242eb9d763a146fd81cf117e1a4a02bc515027605140a591b100ae33ec75d8e8504d203441a74057859e066c197805701a20bac6d88ebd1d0e073c7e742eb80f6162424f947880fb3bd47768eb1033a162424f85bd1032204c7f6807d0d2633940a58de6852315dc07e850923f2182469981650bde0b4428a82a905223bd40ce82eb1bce154c34983d50f023bb43f283c58b12127c2de42eb9ac205140a58d8d19ca09a447c4291a21a15dc07e85090c1234cc168851507320aa42a180cb236255ac14883c505d605140a5832f0e4a09a42c488f9031236c21e2c2cf0d261dfc3de93af048e0bc2175c2eb1bfd0cbe68082eb8b121c92148c5772362032c167819b05d603f428491f90c1234cc03d816505a214541cc83970552192409a814b09860cbc2518ff10a921c6414883c5275e131c3928afd048e0bc43dc87b520061d4c8ac8d0119ee16ecb058410852315dc8d891f907320a4490e45498aee46c48fc82d107324da437884f324ee0a4614882c7275e0d260fa81ff00550cbe2bb80fd0c12052c09a91b102ca15242a0832f0dde0f641a444c39e2633ec263872504d216ec261432f87320e5c379832f275e3eb47b782788c9315dc8d880fd0a1247e469982d10a2a0e642a983d51bf6131c3928c9d0b763c4a1eacff107aa3e0c35e911882d706240b5454780f6162424f9479193a015c65545439aea47e48d8956b275e1c9412385891ae258740d18d4f1fe6352a0e0c0d505e2583c0e0447f8ffa24da07ec6010b9a174403f857701f9069e7c388b081fb0b441cc91b1034e05740b0805f0086039c091802701fa030c1e58419873203221e5c71d1f9611fa0d3c39923620b4409d80c9a6f6167c392407f8aee0b441cc8397055213a48cb85c1222e045c2e8876900fe018409d85472bda3ebc3ce86a3244a0b1c3bd82fb275d01fe2bb91170ed23cec2e08601232e4bb42e88117247e13a428a81611f6a3ebc12383cb1b72382c7188d370326032403f85431e8619244038e0f034e0d1c70f880921c501fe03f85150f0a38b41dd84c7093a387c1a28fef07422a5a1e5c577222e465c2e0923f0c023cec0b08fb5048e3ebc07387690b9a17442d8811709d2145434f8d411a5635c4349877f0f021ef43fa87930f0a35bc1dd84c7093a0f2c20c8d61187a427c9a28d5920d2352a3c9c2470a2a150c7a18649100e352c0d390e51012358234fc577222e3ed412391971f5e017c79d85c10c02174408b923f09d217bc28a87dd0a863d0c32488070d3e0a34402469f8d261dfc7f68fcd0f261a7c71e961f21ca392c404c2c9077d201e7d6845b046a0cba3eecfaf0aee445c2e08601247e13a42f785152ce21e1437583bb100a1a4c3c08fed0fea1e4c34f8e5d1c9639643ee83cb29a610642638c3d0ce6398a402c3bb1bce36fc263818512261ff61cf88fe8fd3031c8ac47dd893a39648958f428f4b179c6bf42d185a215dc1cb82d12a6644fc2e2913709e2153c3d286050aa61c641ea8f3d02bd0b463fe84fd072e1fa438e922f09e20e64a08923505a21f741cc85a70fc51ff63f4871d245e0e643fe85a526f51ff61cc922f0fd21c74a0847e98fd21fec40283990ffa1ffe2d488f28ffb201427887ff0b2a176c1cb87fd06d20db42d4887f11fe233c2b992350276142c1468117023a14843f0480589e21ffc2ca85db0f5e48bc1cb87fd0732226c3fd8573246a142c08b811d079e5044015852102761d543f047ff872e1ffc97687fb0ae646ba3f4d22f280a1fa400a4803a2fe0b1a3ffc4f10ffe0e5c89f92550aaa153c91788030fd21fea401c4f10b260e5c89f93a30c4214e401181af0cbe0d6a3ffc4f1072e44fc2a7922f07321ffc2b996770fc5200674b883d1d691ffe2788593245e0e64a0885a50fb9069e0cf81a68fbb48bc1cc937b0fba4eba3fec5d9260e1c5439f87bf0fbd1fee9ef962e8f7f13c42ec93070f7e164c257913f23ea46822a6d1370b8a))) (q (ReplayFast.packedGroup 6 0x4254022807701ce02cc6b6820f042a1e3c24d805f0b7a1c6c32b88090fba0d0406282fd004605944098817069a05542c1803b0bde36546bd80f720f50d3602f804503a609cc2de8077016635b438d86571ea21e3c40487dd05fa42540ae88150b1238047318d7720be238c1a68ef6902f011403b80e7018a3d4417e881702aa3b4478a87818f0209ac34289d0902f05746bc8d930b0603dc2f7907a9027074c1398045021300bc107403b886626b401d89348047074c139804500ee039c0598d6d0f1e16f438d86570046017c82f8f7d0de6162408488128047011403b80e70162017ca6a802300d2204a40ac4330daa3b2a409cd831b1210cc6c24807a9562d642ad8b488fbb017c02281d304e616f403b8557016635b438d865705fa201c3c78809042a204c82f87dc9027155ca6a832902ba5584982480986a204ec3d68772900f155c38d80e700be0c743f286f31ea63c7c3078b9c8f073b2c7208d5502aa1e0a402c5230fc1200e2c584ad2a310b2e79587ad05951ff607b80d520f51fd64cf897d0b7225ca3f8ce451ab6061470d47a18e3a154495586f10fc9035e37d87a0819b033406b8d408fd73c7c28847e5a87a55ba3f0caa116b20dac4e147dd8b1205723dec18511c11eee38d87b68f7305f408547b7863a0d7a3dac4e716791eb637987a589f213dc0154795954e2dec1b589c88f27233c47f836b12691e3e02282150c32579a1edc3db2a711e0e8a78d9c8dab1b543c0c26b139d159e2ae856713f11dee0d481c88ef337748a78d568edf098c47640ff81fe4c120d5c60f035618123b4c5071ec5067e39f86090bce18120cdd30511621912077c075038e03ba0ccd4d11a0906460c881990326067c70241918ed206440cd8dbc8ed336dc6da417b82f60e4a3aecf3104320d723a9c4af2b490e3e0d7838f00451d1e5cc8be707ce30023a1d40f18dd1a7e2da85b3176d18a631386290f391a4e9b3885f13551926539917a8b870d1c73440fd81fa3d820d0c1970342370202cc05900b637522dec077016608f22ddc3471bd5162602f80432c9515260b985db238d151e2d785ab1275150e278854e83134ef42d685ab12b1043e23585c70b2d03d601b80cb055a03d40c4810e8987133c252c6df091e037c24fc48f2572122a24dd2ad057e1b7a23fc59f12f90f561ea8958884b19a43098d7c88330a54314955288231c5c2e4873e87ab16844be43d380ea09e21e5d63b0dda463a1e2c32921110ef614a862903c90d3e16e9356865f13a491a85730f0a1e741e6850a85fb038c87a41f18e8607c2168c59f125100be01782d11255073610083030c8e315c8b586df0ed2126a0cec1a906e505062e88140825f0a441ad40db852204ba064c4a50779026611f922d05b20b1a034c027003a048a017c02f0aae0e641cb82a901321db488b8575039a036c44880c900d1036e0e6839705a200bc2ab809905fa036c0e6802f0aae026488b923f0eda0e5ca6f80c881b7036c1b4839905a215d40ce42fd8aea445c8cb923f0eda13a449a8b65172222940b380c9084a2abc61e87ea8193497c06494d485e31a043458b1c85d7272433f89bc839b036c1cb839905a200bc2ab80990aea445c37786e707a637dc0e642d5963219fc5af41cd839a0b4e49a82c98b462d920e6c369033a48fc3b684e900fa04ec16a87e0833b1c940cac5a311fd03f6a8792aa81b70e641688a5f01b3168c47940c9879a1e12063cab106d6274a04cc02f245e0b4404c94a716c902662d1859f124901fe49a80418b5a2d2201dc8cf0d0e24ca017c3970aee01f401791250076010409d871d00c6019405c8551077e1bc4968404180fa15dc01786050c1e44942e681c70076026403f813b0e3a057c8bb80410aa204bc1728654808304ec020801d00ee08c4049c2e906b5010609d839701260884020950f04760d6c3c18802813304ec38e81c70aee1db488b8df70f0a0f340618093a9aa0f2a03fc39729be0e6403f8783077e45fc172947f065222cc98282c680ff04ec1cc95572986531c3b788b3260a1a5c163403b8aee0b441cc8397055246c4392803b00d2059c9dd4069952e1fc452a405788fe244a01dc3990aee46c49d78247072e01f4017860f05a205f41548e3300ae0b1415f82b903fe080469b8e191c2e03343c787b90f6e1d4c3ae9159007632d47138151232e036a02bc577072e01f485c82d102fa387c0178e33073246c49d7860f038e18142e682a91c1a015c70b82b70ede386413c8e0f01b20b3c0a881cd1f9e361a02bc577072e0b4403e817d1c1a42e470f802f1c66183c15482d3039e015c69b82c31c3203647e796351b0e054465a40578aee0e5c03e90b905a205f470f8e0d073200bc8d88e33275e091c392860f0a2a033401c859f26f6465c0a88145196a36e40348345033e4a5a017c39705a201f42bb839900fe00bc8d880c90aee04ec02b8d3b02c205748198043233a0ca40914057827643a48fc85532ad61294909402f80ae01fc1cb82d100fa05f42bb85ef1c3200bc04982c9059e0b3470f8e0f077e018c3d24093827636e41a0851507320aa40498cb501fa031c04c80cb01aa34dc70582c502a238347f18d86818f031c17840fd84d638e2063c7b90f763fb43ca965d2566361c0a88e0a812704ec03380d12c6a573c0af8e0d21d24c1427a93da805f) (q (ReplayFast.packedGroup 6 0x5352444c0212905221e0109438910b008464148838042460243fc02120e121f6010921290f70084836486f80424582436c02122cd21ae0108f6490d300847b3486780423cd2061c021018500ae010802a90c3008478f485f80423c8242bc83f105d21164228b1490ab17248c4484f8b925754a5785968fdf1c5c20945378e2a14dc3f748458b5a24821d2c5010749210e8978596908321042d685a5128121065d085a9127520f62e488408a8f20f42a34841882614c437493948a8f151c5c9483d8b5a16ac49c482b8e1616042094821863a0df240dc399144114fe01084cf0baa1aa429f9172903316b44a14817893e205c04840dd899e4f5c307845f01ba42f424f8817803a3daa0dfc1bf173e168c49d4815a2de52620dfc59f037d204e0f3833e8fbb0094a3747c58b5e168c5ca402d8f8a1ba401647c588d2186c352838b23251e3e1f783f700d51e0e045848e8f030e2c2cc4071804201c41fb924e8ef300d431090de8ebf46642c9402d8042186c3af802c8ec711a401a96030b2d1d7e01a83f9053a0e1c3d643e997520fa45e646e58b921bb434e859280d70084200919302ee01aa341c6f30b87008485145bb89d617242be8d33272a142c8bd86050be6120c35484da882700842e4819e87d7071cabc43c7804207dca4186270f590c460e4931085131724304408587de142a01cc039055e073c042876305110bce30b88408173170c6e18dc8816f0f1c1f540af9e5e4aa2032c66b2551018e8cc91a080c31bc4288405f91823792010c0b9016e02bc031805f0042228c44983110dca0a041878201113a19ec03091c9111e22241e085bb05e501863728311004202bc05c806300be0a041878201113a079c030888700ca22949c184132b4653fc44f406186221a0c102889d03ce018402f875f02b231147af88930042228c2bb85810afa225c45288950df656f23afc11f112a16b443f4683804202e4057806300be09e41cc830e88270084451888700c6018402f9331104620ac41483691e4a1f14431888926ce0d6c2ab839d02be485408688a708261a0a188c021017202bc031805f11060c4466346e580c6017c13f8261110516ee0318061062b0d141a18dd485e7018c03082a78b763a5a010c75f0e4202e405b806111261e0444f8673062a22249c18887072a22441dc8021114e0e7c6f5875f11261e0444f8721062a4e0c4438889072a224401088a7073e02dc05c83b90ce6018c1a38e9680430c54444875f0f02227c3909383110e0e54448831b0172018c03080210d52228415386170732221414382f3068a0d0c6e7431580c601843bc8361064a224405c835b016e0efc9518887073a0c5432a875f0f02227c37c88930ce60194354873d1142155430b889710fa103432686e5105e139c3ea88991d260594aea4781817202dc03180610f0222241ad93e50d5e0efa3c0c77911261d7c032806300be1bf41b588830cc609fc140929f0c42079c36e889d114220ec33f855728f51de6449875f0e42018c02f86f50ef2227c38d871911124e0c44b836b110e158c44195c304fe227435381e70cfe51ec450477998b2224c032806100be1de444b857702c247e4874883a8ef3224c3af867300c601842b187790e2e0d6ca9488a68ef3224c206875f0ac60194031888910fe1e043bc8e9c8f031d7c449840d0ac6019403083471bea1de62be85ad11291d7e05c80b700ca018c03088a511261d7c2ba88970ef21c2c38687110782227c444840d118237941a18dd08ef32294791875f914a569c3954683a54a2242332c6130cca18ca33bc75f0cee31fc3418bd28cef19dc3358bcc8ebf278450686691421044e0898cff11723c2a36ac6ef0dd61bc4a3286628cb31a9417196048caf0f9412f4113a576044c67c45e187ea4b322dec1770735162607181570eea144a2bcd43126a5141ea5e85070d4515c630f81d30c8112fe1db85e087070e0c99e44bb922e307c2d6898088fb15dc2bc441f979232145ec8c8e869b0d3499092fd17961a2c505434d869a2f6cb0b8a12869b4bec97e867d13c1070e9568402831716942ce8c1a818b2e942cf8bba8047017c02281d304e601dc2de80b3016a35b4011865903160f34a6a87e5083d008e0e9804504e616f403b80b31ada195c01180c5072a070a10ac42d0ae1070e022807700be0c7438d87ad0f761bcc78f80e7016a4254a7786b90316499488d418b808a022207bcf051e1e10a478a40c580be01140e9827300ee16f40598d6d0cae008c18e87e50e361eb43b980898c7e22ea011c273008a074c2de91c904e6008c01bca57137a0db4592402380be01140e982730b7a01dc0598d6d0cae08543c78037041e0e5c011403ba8e6123a01bc3f32835008e0e98273212a3d44022807701ce02cc6b6820f042a1e3c24d805f0b7a1c6c32b880905521f741a082fd004600dc01d8d731bfa453c730403b85520d0401d87810ef100ee3c08e42806f011410782a9068201dc06280b101663d4417e9095007603dc6e08e5b1a8603cc01b818b01121d7c7f692db24f2399485d8e4e831711e423e81111cbd00ee17e810d02ba011410782a9042a0d0403b80c51ea20bf484a805f007603de21986d50f06376a01dc341007617bc25f84bb0b061f94a6a83f1166d00ee01d80f320f500ee696818b03864532011c1d304e6) (ReplayFast.packedGroup 6 0x51244508ab7026608c4011816106be057c7d381a9189b1024249404f8456049431f86e70dde1bb402788a1188b04cc1e1404f8456307c092910b0c8e1c842f08583008a013c1108163026e53640e445e1aac20fd42f0863f0c3e1e7260fc125183e30f62b980a6983f0494115813b183e03f431f83f107f230f4a0a91130f4130f64458c3d024903f630e80fc983f0494115871d0e42307c1f883f911163114a0a947f005608c48c584f5222652fcaa484b52a26186c2bc4c45824a307c1f883f9111608ac61ed5170ae251fa60fc13b0e3a08ac09287210c7e442c37686ef0c3a0d7c88994bf096a544a204c4d30996030a19dcb850ce62c9a115c22b0e4204945ff92ad0812008602986190e36307c02986190e36305c1ff8583079a4a7c011833b0042057a25cc0b5017e0722204c12517fe4ab402983f10e36186411593dd047200ac445872107ea160c01194bd0f5a1dcc0af422b8e36049430c8bff255a014c09d822b2ac213a42b99183112a222ca3381b7231508ae09d822b0e4204942048bff255a014c60b83ff23321df420e93a5047612e4a5f9549233e042260fd56118374f7411c8ba088132ffc956805307e2222c30c871b23c2531c036840906c1238e38b83b711c5300644c88b717cf135436f412597ce04945ec4be7824a19fc3338b1e97b716ac4aa4bd996ea19cc58e4bd3899e4e842614bcd876e177c39f4bcb8d6e12fc35a8631916e18c40614bc99f2a531a5e3cba9093d2f0e63485a518512ef643d86de936300a400e82128e871d0c6284745a5de12b45d846818e8a1a043a289b113b52eee0ae816100863d025dcc1590eea14425dad1a92bea4bba5d8c4eb2c892ebe35980c2975b16942d589e4975302c4a304ba389d61bca5d0c86111452e7e0a6836093d727ac2b089ee972f04dc1ad4b95849e13ea58cc3ad075e030a578c12116312a3e09b814d13ad2a0e53c8a7f8a1a142c1f7879c94f313b4430879d07ee144a4ecc62513b129c62f58a6f836216624ecc6ed0c461e7428649d7a2ea030a1bbc48b06ee123a4afcbb10aba2e8a175c9d90aba275a092c12505d5147628e96208acb15948d945538cbe154a2a0c5af0b42257a292c76d0a810bc6b15850c85d70bc417541258a4a08ac0924a5f899e4f5c240918c8d472c5433f8b408a83100488b44098dda1504a7f42d58d46144213ec05304f908ae11a871b027622b4a6193e500e61abc359827f2972013c0ac412585aa2e5c2048a71024a155c2ae822b14dd049629286af172e102453f82d514e229e411a812514bd0b565cb82d50aae08aca5542d58a4a2e7c3578b9506622e5c11a812505aa29fe35986b115e208d4353851b14fe172c541886a94ff164c2ca8a73270108ae11a871b156e08aa537ca6f0cfe29fa53cca790cfe2a3a5cfcb510cfe2c5a5cbcb930cfe25f25cacb270cfe2df2556c4eb15592e4e5b48b918b5224b2578c2350e3641f41ad84b3026e1acc0618a83916e01d4b3a4409846a1c6c55b840890ef06dc0614409863a28ec541417f81f605fa092c4e70e3604942dc86ef081108ae115957f0a16047445a8a7d079a53fa292d4a315e1102637b94ff0812149443b8cae96cf071c0054b378b9e067a58cc11900552bc65bc86851639149e38d8235156e28ec16f41258b72139c1ae8361073a04942934ad38b5a167c4bb4ab7865255b2556d3e721852a9e3d282de952f1cd45be4a83916a53fc8918a7c949f04cc0154a3b8406089251bc88b0fc928d654d836b137924fe49085af162524e617c91ba915f13cc45747c58f8a24e449f4a33964a21164be88cd15360dac4de8845146315f417a4a2b8ade445a2a1c5c50a85284e22a91368b6b1d042da85b9175d28462d893d890670a1c419437f873e3c943e98f9b0b620dfc0b292ee941746b422e4949823e492249dcbab0b5a2522404c809127527e635d86bd01850d5654d835515e127860d792ee90730a1c41c49dd8d6e033a4e1c5d50a1126e6453833e936319d45e349ab904a48e24d3c845124216a42d18b1b0b762c624d1c8610a1924e62d0893892fb25f44904989823e46524bec5a9163525d625b86d692b3089c01549019202168c55b4941928216bc2d48b96928325042d389388a6f176429b493d85f60c040614917abf2182a47cc60b2bf20dca476c0b31ea923364668b2491c7175439f48cd95360da452b48c9a4e245ea115c6ed0455230613d915b04fd1a06340866713b920264a3855d1279008601088088a0f008428347eb80421faa45fc021265522e601093468f4300843d042cb80420b2a3d6c0210f591e9601087a4833f00840cf47e580421f92314c0210c5115e60108578865f008419746a380421a8a34bc0210d2d0d2601083488f3b00843ce440f8042103a290c0210a41179e01085e68903008424048b780424f4a133c02104cd0bd601082f4852f008414b4181804206021bdc02106f50be601082f8916b00848f548af8042523a146c021051922b601095cc91570084a7e42df80420b7a067c021019d08a60108228915300847f848a780423df2452c0212b6505b6010816c874f00841d3400b8042002a451c0212a012286010917c913f0084b03489d804256c244dc0212b7d22660109172912f0084a914895804254c21d5c0210755224e01094e091230084a49488b8042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19040fe831d041a1eb446f8685037d237e00f88df0d1617a246fc01f11be16b44fa468793d61a2c343801f14ee0db44f549fb82c63ed430749eb803e17a434289ce8043007c010867493d3051c32a49df8c3a187c57849d598621694638467593aa1c8495889df0cea2f424eac68b0d0a19cc50745678ace27aa027cab710cd00860928619009e315c31f80210843558421040218e4227a409286190c8218fc4ea83f10041275639089e90b06049430c804f0c82082c62b871b13a927a6017804e93ab00ac4458c4491bb3edc3e6d3dd0472108431f477b97fe0492279c4f3289517a64de8687164513ce3458685175a27d2210c61907f62e82027c1250c321c6c956863f00a6108405a80bf21ea13cc107831d20be013a279c71b0ae212cc94f4421824a4ab430c863f0e421dec01080530bd2009c27984208bd3014c44583ff112a462c2f491828ef7049495686190c7e014c38d872107ea0fc4445813d27ba160c11c8c45005504f609292ad0c3218fc02983f1027a13d4451413d824a186431f92ad00a60fc4445813b0e3600ac2b88360809f219c0998115072a1edc3e68158803f0494027801f027a05060a0956118ae154643084598f3a55fa09ec01f024a013c09e877b05aa1544468894108b1234625a917088b30504ab0941500561b7c18393ed08b2030a16ac141282a2184ab082d48ef7013c09e93ed0dbe007c7cb94e28b9b172c305414180320fec139877a827b049400f9561009e133c26a84cd02825054aad894110c2222c01585cd0d5a030c1cd813d02e21e7408545cd824a013c00f8141099e2504ab0955b282a218416a802b0b9a55fa3d9c5a30b5e2fd22e6c4cd0ed6135407d85cd26860e6a2e6cb1907350b5630c88a28283013c2678125003e05042e682d50b5e275433a8b9885ab234433a894284e7558431f86ed0dce0b520a0c4cd09aa558438d8bff255a186402986b30186306c274856f0281007e092801f039a09ca3b9c5470ce659ea139c125009e007c13985510a8e2ca433985ab16651d5e4d6843b086632546514587826e126a2a8d4152366130cab28bd3060e12bc0fd916b0452081422cc39b027a2c64aac42738e362ffc30c82350b0e0fc463e93dc803f013c00f812500c609cc2a842eb93e61164175855d176509ce092919918ae1c6c5ff92ad0c3258fc7c381a700a61acc51f91b9079a4e9494f80230d6209cc36f84d50eae030caf98773093707140ac42738f660492031d1b3099e018c13984af20860afc8b54273899e0b0c2474063899e126a00fc125003e013c03182730aa11736345867311ba16bc4f445518a8e1a2c339967b11b9116634586730ac627ea00fc125009e018c1398a5f23662f4c26182dd22d61aac23485fb1ea2154400f833d08b1154609b85ed151d007e1ad801f02b109ce5ff92ad00a609cc01383d108430b7c7db427397fe4ab402986190e364f7451f888b047246cc26187ad0d4e1ac4815847280c704ec092804f18fe09cc85f806322d6108463780fe884345ac38e81d718a9018e210904317a6173403144218e3a133c26691990aa217f48d084211e86461263fc71d255a1acc63e841d09e64e947db8555063a55248ce4c7da55a1d5c36f902b0d4e2ffc02986190d6228fc44a8e2109851d5e30c86b30d62133c26a9199147e030c20e875698df186ca6345e9836e17a2634c6ab2505319e09f83c28023187c11f801084e709cc31f43af826e0ebc1ad4c65a9720d6a59fc27302662282050c0a1169e157459f4c4582660d8401194bd02bd2506a0a831d040a3d1c320833f0c3a2bc4ac54551a33203f42a8863f079a28fa115c71d2ae1013e0278941045619cc49785a916d5307e1e6863e948b0c7444d4a3f8c7e43dc320493b8a0a1bca441d45f1f490726a9b89bc81d7058c47681c9047e03ac0748c6884e71bbc139477b8c8e19041fd88a087072284453863e867718fc37786e70c3e532c1b242738dce31520fdc02b114206a61f8863e81ff219c30e83aa80f7191c1f88882809f1c840928c1f0bc2160c02783f107f2222c0fd9415005604cc1c1807b02be057403a827326661954085407b870601ec7a886df024a013c1fc83f103f60e0c2f0888b11364cdc07f84830b32258203dc721024a013c1fc85e107e207ec60f8583282a00ac099816100f61b7c3bd955880f707ec092838304021c8460f85e10b06013c1fc83f1282a00ac09981611f4e08aca4d96392caa222c44d933701fe2e74369848321d210242cc818f0352556419d893b090616643908b9d0b0616d471b8f0d1aea3c4c76a8ef500f612740659594867719cc78b833b091350bc5b54383824a013c1fc83f103f6505401581330e42307c2f08583045619043739557156e311413a916b0bc21b7c3908b9d0b0612241c182c71a8e28fc3398a20947f29142d28a3e988b0a0c0b0877b860e1dea0fdc125009e0fc41fc888b0456307ca4d87210bc2160c622863d18ca04cc09b88670056066c0fd857118ce1c842c1816311da3e5c2048c69998e20ec4de4c659116311462c8c65022a219a632cc590bc2116462b8c6902c22eec6324c6991da08fc1ad83972971311632088830dda1b9c6224c679f6a31967a886de98b3057c17e815c98ab0d841af85712a29013e3908c1f024a17842c186470c7e1bbc373804f26ba) (ReplayFast.packedGroup 6 0x86092803b002219d430c83510042007c38b88dc80230d4401d801f0e2e049435795610022013c0ebc1fd2995004600f803b04e60494ab086b70d5e0d4438b81d718ae082c430879d11160e0c37981330c7a004408583a7a3520edc1d8817c84e71adc471857d019d075e092801f0e2e00ec1a8915f03ae09cc35a86af00420e9c1d8839a88e718f449d43a78e2e315439f81370bc909ce5d1863d04e50d4601d81250c8e0fec9568b3f0c81062e37685c90f9d041605a830e807700ec00f818b06760414062433b91c617ea175c2dd0501062e092801f0076041439080210b06062c06242c1860201d4141418b8e2e061c103818b114204cc55b95572452008c36f85e702c1062e0c382070d6a505438b863f05d60cec0fd88a703160b041db92050e7d0cee1948c4485d7061c10386b5282a1c5c3d6832903f6062c5e682c18d6a22640e4c8b72889062e914802306a21b7c8258160830f1ad435b87170c8232e437780c3027f0edc6f94105803e00ec0928717046a0084075877a81ff1afc23740ab820a0d7a01dc03b015503ae30c929f079a4f72055c18b0d0a17a201dc03b0156007c09286af0e2e07f4a65820d063a0e0c013804e807702ac0758053024a18f400f86b500421c5c390803b2332305c10780ff0e7e0edc8768899177a1354073904b0b06058207fc0ab01d6014c00f803b182e083c35a86b701fe238c4368bbc81ff007c38b80eb0156014c35780210076446c60b94cb1f0e03fc35a85210bc903fe00f85df240903ae00f80ff0e7a03aa07fc01f01560494357803b233203ac1db863f0dde1c5c7b794cb113203fc69984d5173e182a07fc01f01560494357802105d600ec8cc80eb076e226435a863f0ca21c842c1813f22be2ef407380fe827f008400f81250d5e18fc328861d0e2e1d9c07fd503039103ae00f81250d5e03fc31f403b8042007c09286af0d6e1c5c39080eb0c7a014ca4d83f111161bcc09f83b708121b7c7a883a70e7a03a49ec8583007504fe35b86a90e2e1cfc6fc813f09f60094a6594ba827f177c20488990dbe037c24740eb8d6e03ac1db82c081d71adc35787170e7e0cec0da82c08157049400f80210d5e191ca4d86410c3e532c30e86ef0d6e1aa405588e30d6a030c26a86df01d2037c072957908e6123cac58f87027e0ec4a9280ea827f4dcc00f40eb83921a2c3ab88ce8157049400f80210d5e191ca4d86410c3e1874390858301565574ac58047027e0edc075413f803e0494357864101ff1adc00840ab824a190403d8133003e1abc0c3403b90760722010c1250042489c274861909e5008609f80ab024a03fc01d8a45004104fe055812501fe00ec00f84bf179617ec09f8941233242fc8d185d914f5061e37786ed0bf1042638b81871d1d03fe09d8549003e03fc092871711be3154092863d07560c9c084454981fe04941b2c8190c8103fe01d801f024a186435794c7135203fc956418785ce0d9201dc549244e152400f81870076173c85f85848bf71ad4600458582761612115c4f5045500ee01d8549018900ee00f803b024a2f2c8cc8549030e42fc8d185d917c5061e092803b0a92007c09fc7170c7e5124377861d1142444c09f818726a117e638b83c2807700ec2a49226807715244a18125066200ec60b81090e461902084c053021100ee2a4801f0cea250c85f86b5097e1adc06186a9024a1c5c1fc83f10812222c36f85fb01be17e431e8895007517e638b807b0bf24d424a1c1250a92237e31f88198c3e1c8e37795168583102436f82c1092515260928619015613a4279c75505ab108431f40ab824a1864a6380ab046a1df40df8bf10386011c13f418b8bd21a2c4e740ab8156007c38b813d8aee2cda055c01f0d5e04f427940218a9219b453a401f8316007c342866d0156008409282d507ea0fccab18b990d0a19b42d7894285ab049401080ab003e19b434285e117fe2e642d38647177e081c0fc857d10c2142a0c5c0ab0042049446f9226803f007c4f580ab00420b5409240ab8e46062c342866d01562e92391c18b015619b4342881881570084092871b046a4a7c30c80ab183e29f20c5c18b0e46049488580210c3602ac38d8235253e0f3453e418b83161c8a43ed4c10b251c8e00f89ea89671e942c9418b8042007c092871b046a4a7cabb95750966030c16e871b046a4a7c30c8ab704f6307c0df40ab824a00840c580aa8a932a443398a7683171c7430d916b221631bcb1e9415037e229445383d1064a1962055c021024a02ac0fc82070276237c0c5857701fa1e8431f83cd146d062e00f81250042237c0c5866d0d0a2efc2d28ba4831727543398bc10b4a2e9a062c9eb0cda1a1458f40ab80420494a0a86410c3a237c09d955701fa15dc43e802b0c8e1c74377911b0156062c33686850189062e00f81250042237c0c5867328ea2f020c5c18b18e102ae391801f024a04ec01088df0c8203f42bb86ef28fe08c4308926b0a92495c06185b100ea0a0c05580df091e27ac22a866d0d0a2f549288bce90fb191c03980510506056425c887c93d72c8c3398b8091bf186411a877d298e1f3695681bfa82a081c0154021803e19d400f8021037e237c09286190e3655843e648df824a13a42b7876d0cea142c30c83f3114506fe00f81bf0ce91a1e0a98604837f049430c871b0d0e)) (q (ReplayFast.packedGroup 6 0x3c6c5188c14874f2db45aa87a315fd0d463908a3309ee091c0108a75072a27541a88407074e2804177d1c110ba20fc37b8f2717361e9c50f947705de51ec14387aa874f00848e0885d13aa24743c68b450b3e2d8ca998165074d101e4ea839500422df44b68915080e2baa1a8c9d5072a15a44b68b450dee0d4457a8a25296a20ca4b6c9d51695101e54c8a1d0b3e0a1c56e8a13080d247601091c110b63c9437b89ea922b008437e872710ba1e345c543a78faa407c1d3891d0f1b1f54412925b136d0e9e1d38b048a4f20945be899b0a4e496c56445278dfa2d2c5be8b03133513fe4bf859d0b46262a27bc0210e2613fc18e823506ba0ec410c83b5076e24543618a31046a2adc18e836106ba149c061897509ee071c3c68d330c16052425b8891232a1b5c4ab894f12da079c4d5884892ef155c2b18569082625742d18c0a922b13fc18e8713046a0d741d88219156e24544b089510f2e25d651d82350a4e2224948802a922b13fc08f919503ee28ec430852689ff0e5427f49058b3a16a44bb44ff827a1c4c0108a77152228c427f8aab10a617244f9873f06e612dc0d786d70b2e212422a883f293227ba429c8530b5a167c48448539582168c48244ff80421bf439388630e9613fc4ba89f289ff008437e89ef122a0c6c4fa872710ba185458584ff10a52a4651894aa94ef04f453b87fb134e3c6c08f892b23520f842fd8a3f2cd62b342d48906951f0cfc53dc6f12916291253bcf1b0e261fec01086fd0e4e2174412811f125646a41f084eb17f21e5c5228ba30c2218cc5c9498d931a31aa486c90d0b462b5a09ec713027a29d632187fa948b0c845788227112528fe57085a9121d28de75f90b51d49266e61a85ad1335283e5078b3a8fa727d401092591616208c3e99535136d283e2d68926923b24742d68b069403243c2d68ac493eb24c42d68b4489ff13fc3dac7b5167527ce2e49579033b067439f49ef874e2d024f5c7a7152d273e11789ce92e330fc2d48970931b16a44c6491b923616a458649e78e261eb24eac11f232d1b5636a85af17e5273e14981e4936f23745a549878e26104a4c1c5a317c125964b285a50b5a260a4b2cc210b5225924adc95b2cf62f6a4abc98712ce16ac4ab49878b5a16bc5f44969930e25a42d48c24930f16942d689868d9b12a436646678cce2bf23a1cc390e8526ce0ba8598935329cc2cb4791994e0a02345c7911a5e34d470146178c2e115c345438186360e0246fc8df12d91dce37c877292db2f944b1495bacf625920e4c1c90515254e554836914c91b26141828105ce1b224a1cfb50c8d25062a4937a927724ec4b685ab12b524ee2d685af17d924e647f89038b5a2a7a290c521158616a448248d38b52169c46948df8b5a4f3a46eca2515ea028c5a248cb95e6028c59a485f86d626da41cd45310bd20662ab81aa8f1316bc479466d8442085a2f4c5e9157a16bc48245e98b5a16ac4814383966216bc49640318bd200c44f7402187061e24010866d164500863c48021163d1e2634283830ce600845c0468b863620e21c1c01107061e241cc868a8ee71bec37e8ace8d171dcc3c488192ac21a2c102955b282a224c578833e8d1719cc345802113951dce339802111961dcc5ed8964919719cc33f868b0f1200844658bc311ba5594a0a81fb0646226a46ec5e913e5232e339868b00422f4c8d986b5139622dc2ea81c527b1206633f802117b117062e285c08f9f16842d38c528e8f0f8c3a347898f1219cc0108a650ce60084008836915510086010878980220e0a3bdc4ef10cd0e3e2e4838e80431a2c3428021139e19fc5bc95c30ef515e630c871909d215bc3b6911707e615e21c7c38f0e7d1dee34280210e42004426e45f98ba21702010c021002217e4006963f26691d5e69c92af19d610fc67a47238ae613a404281258f3a48d2010c1250bf22ffc956956107f6008439181fd0aa11c8e00893352ac22ffc1fd94150aa105c62d785a3157d008601083950bf21864092956702e207261b488f482e317e430c81250042559c34580110e461ac4092956117fe0fec55c92ad037e50543ce886102e21acc05281c9018505c60b88788804317e4357812517fe0fec30c9567255a00441cd81fd004221843588b2f286a29c42c94723919616bc4d946a394522ddc5b48b5115f6408c81780a28ceb28a45bb828715f517e609285f90d4619d236ac9770b42254a351c67f0d1615f44a48a3114be279c2d08a008ceb19fc5c945fb921a16a456f45f9802219fc99f45d98dee1cd2092c125255a1764008872126f6081451a868b1381008695681fd040a2ffc02986190e32008437984f5114d17a62d685a511b1176609292ad0bb2081439080110bcb16b43c945d9802216b49a5458586d223ca2a4c5a5282114862d693fa89e71e940b98598883b158c2b48c0e824b049435183a78b5a24b21c1c72114650d465a0856916390b561b48a62830f22d449c412580220316390867f146500ee1ca83ba80431b5420e8892803f074c11f4011824a004401d801f018a558410381f910c21c5c0df888b00410316008812500764ab400f80c50e2e556c0c39561282a222c1c1886100431e7409986f306be042c31e83a6802300ec09283510022008418e81fd041a21848f086748043004401d81250cea18640108c5705a9) (q (ReplayFast.packedGroup 6 0x138450085a312922b623bdc2d5079628fa270c3cb23f511762e2913709e2262a1e5c45d07961dec16a87211136240c3c9445d87960b5439087f287971dec27082d507961bf44a4817087970b543bd84e1079630f422e8a2a879713843bd857d05aa1c841e588ff0b5e1f8a3bdc2d509c21dec49c857d1292275408f851307c2243448088cb1596168c483477ba67e138416a87210ef61f643f9d37b0b5a23fa3ecca2b11fe16bc2d195d114162a8a3bdc4e105aa1c8455086fb0fe61c842be8a9111fd14867d3809109a2183a270c2d50e421dec27085210dfa1f622fdc90b0b462b522f2d2cb231e045c08e88a089c30b54390898109c2179455944e185aa14844c0877b05aa0084321811f09c223742fd947b0e2a204a4c0c2d512271c843ecc9ab28211dee16a828a8bcb190c55a44e18df61c843f080a90ee50186030833e85ab1794270877b0dfa0b544fa477b85aa2cd42d78930874f0e9c2d285ad13091bf608f877a8bcb0b545bb85e509c228b437e87d9122627d24a0d1cf16fd244e08f86430afa28c45aa8513139a2c841f081eb119b158c12f47d985aa50a2340d1970b1117961cc84e1a3f60b56270872105aa190c4c088cd0ff615dc1b586810bca138416a8643130223343ec87fb0aee0dac34080a90b5a24cc4728913125e248414385690d251f664c084e113ce0b54321856b0ff51a064e08681015226dc3ec898e919b0e5416a42d18b5a0b4216ac9e709c2008416a836911e616b42d18a5b1546205e5058a2a85ab0b5461e87fa8fe74dec58188cc8ad715dc8c684cf0fe64f5c0e3881708bd0b562b586fd0e4215cc274850b07c20b522b5c72112810b56a0882d5119a15ac58549fb8aee1a024f3c4e117f22a5c4ea93c4937f0dac4df498ba7464dda4c0c02f09c1259e2d785a11251257e30c89e690a331442d18980879729dc1e5963b15620fd47db84eb10a2144a404c72112ba158c404485194ea4e4220ec41d12bd1386390896709c22a6455c836b10a228443c948518dfa259c270885115322ae41ca94ab015200843938863073220b4507898b0b5a27ec4904ab98afa047c2868f810de213bc433833e95332a64390836927d64dea54cca9926692ac6b308a792c752a664b384e10afa29dc54bc3690f12574253bc3f52c76511c53c49fb92660bcc497485193f61384428889b06d6284a4fdc85112ce047c518858892eb55842a845898afa144c53b858913f5214627089670e420da49d788f3039a1ed42d795d08f6b06a426191b3095e22dc23b81c50b964f62270c7b509c227ba3dac4e1152e1bf401087b510a1217e2d6891290a318541b586fd167627040548b4305ee2c523dac8510c2a1ed4507485190ba52ac39347b58dfa138c1e485ad12e9139627287b489c32a5c4b386fd00421c842be811f0a1a144c27083e110be0c6c4288a310f29217e1ca8a3110bd2a5e37e8721152e0da416a937b1606295a54bc2d506d2297447989670afa1c84548c8cd11960f848e185a3154529de2be850d02c6057c27781c50285214630a885092cf1fec53b811f1522259a44dc89b040a25b6377864092cf29dc3908a33023e2e4c4b688cb07c2259a548c92b234a2fe23bdc3f5122a23743bd851094ef1c841b487ff282129d680c8fa70e924c424c5c98b168e1a4c5a145658aca21a2522c1a910ce01ea511c4eb25424bba50ec3f12a09284e4678a118b5a27024f5c3f3112502eea0480bb03d6285a4efc8ff0b5e2a7222ec45d02e126ae2d488fe93372e6c7938caf290a1b5a4c7ca2516860c4c57a498b95ea0a1c512497f85b209124bac395122505c60b895ea92db249c2d48b4e92cf46a4495491d90c20a4c9484915a31e277c96547158de2291207ec61901f91a0638a8b368a7f172429f46778d0219da384c6fb0e110e3e375838e8ed3133c249447d8ba211f21e8c3d10ed11dbe019876e835318740d448dd89da522a456c71d1159049e065812685ef19cc17b437b80360dea465c5632cd5211618e951685e71c1417947d39e0e3c442178d048e8b3bac674842f1dc5149e5d88471017e47143a240a9873202a2203c2fb04f50e3e378838f2ba90bbe82f80510809035e05f8bb48153570c05482ef0d5e101a054c39505de008439086af015228c442288cb0aae15dc06b87d30e4e46cc42e86b1116e149c8d581c514211f4e3e985e89197297c9e2437f8802144a054c7fb05de1abc08f864317f23c6c01080d70e4e217441280a90bf60dfc351c6f109de13b4444833e86ff1444a4588ca8153008406b872710ba209442d88dd0d4624ac1bf80a915fd1a8e3d386a291bb00845be84ff09d61e5c8d488cb948a0f84ac0833e8fa7008437e872710ba1f5449d88dd0b56232c51142ef85de1f4c419cb470b5a24ca3d5c7ab168d1f4e51889330b522dba3d5c55d16ad188e61585ad131d13de311945a85df13dc20382ee8f1b051c13c44078e3608d418e835d06c206cc1ca829086a31e345db855d17550bbe27b872114660d4417743a7984616a44b342ef872a101c12380210f560bbc1d38a3114020e9c51880d7123a2d141f387d2874f008406b872710b63c941d38aaa8f572a4478d4407872a101a3c6c5630ad23052203c0d7080e2df43c68a31122a2b245818aea8f1b2ac448a811f004224ac8d483e116162e2a203c5630ad2) (ReplayFast.packedGroup 6 0x80c102833d03ce237443087eb111214341f082eb0afe218428683bb000a15cc31385e31df205a427f462788d24624279952f178d0bae2ab857f05d510ce19b820303ee0e541cc8f99115e188454c846912c2178c7b68395040a28cc19b820303ee0cf40f383bb0fd621841f084830a1a1bcc2ab86f50c4e10cc13684ff04be1d0a219cef11dd210cc77c46278f4e097c659431186221b1c16a8f9928090c461cc8105040a080c0fb833d072a0c4423a87eb12a1106e20d920a88eb1004af788970c4e2b02188c205040607dc19e83950c4225443f595ef112e1a9435e8f84820b0c44082833f08ea29ec4ff86c69413124c24890cf01ce22a24ffc2d51f320052188c39908ea041419f8a7b072a1bac37886ef06221962045c46300aa022c4ff812181860b74141410582421b1c08f916b02090c462348960820b048423a83950732045408d85c314120412090c475072a0e647cc8121023e2b349568621062228263a480752b76096c02843118b062824188931101d20a0a504ca09050504867cc833908ea0e640908ac9159b0b5400a4ac98e324ab41bc811b115e1af4117872d04f21d2403a84930922433c454472da8420c3c076849288eb11d4562833f0dd61cb42bf895088eb2b2451140d788ea576406b932c95932b1419f832306421bbc37586f1072a0e6432c8ac912a2144444b804712fe1af42888897008e0a0c7a78a091597050c0ac4ac9958a0cfc378923112a1048619c96790242046445a4ac5823e254220dd1bf22260f6420d84949587448c7b8946894eb2afca64827a82d305a42d9900d0e8528fe309864d239618d2487cc33121e2c224a6c6f1129910fe53a8a3f1db610fc7724a759dd629d47794103840a040a4eac62704b7096c4ea4ac1892a03044f246cf816602d436746678c4e53a2175c66705d52afe16e830e85d71e9c659863b1e5e2ba2082c10505ce0baa082c6cf020a1e4255ec4d920962ae603a81628f3f1e7c5ad4a4b8942049a3fcc0e713091e7e550839f15ed16d603a81c702c116ce2d9879e89131ccc2da8743091219a430986368cff001c14044538ce619fc6144215842a10f633f8bd8842b114c3fc872681ef03dca0b843d1e0610c477f40f781ee085478084331df910f621e842b1e150f7e23683de8ffb309c2d4896a8623160c188443599ce3ba421a8ef08fd3387c7258de71d861fa43fe43e58b062e742f1826d1de90f8e1f283e31859265e33f866907ca265a041c0831ab9265e6ae8c051496020c4cb490180ae16b455a447f88fe30742d1896a85a30b4448046398aee153220fc639083d2ad6a5a8b4a92ff0a0c4bf827e95671e94af94a9984aa1a921f1c3e307ce300a1f2c3e507ce2faa54bc07529ad2a4675a8ec7055a3592333c7a70cce32ca53ac4291dc528fe219842d1db928e62f68608945b49c45d84a2385aa50124fac5a317ed0c7e18f889304b627d2508c89729d1282e01389dc941302f4058830e885f33942178ee6940302f405886a7048a43fc13c49ff817a0c3c14147c58f8a30b24fac6ef13aa224a4f3c7970055279614f800293bb11b4af94695a932509c34a49d588ce1a924e6cc0d0b29175e23585d6936f12eca3d83a68b67122462f85b318911e7e2448c7284db2dc4136879f0b66313a4c7cc770b4a30da446cea504a23b5a292ced304a23a8a1e6c56f14560f34292444d9322168c62d418585d24442066c5350de500e665a8ce519fa326c66a8cc3197603340c2803888971b7c26984cb05d2429c44680c28887112c226844f088611246764985aa064af4960895482d73b5c71c8ebf1dee36cc0b58d768883263c4c2842f08823b924c7cedd19be10d476d48af8c4222ba000c9ad192e10bc5048001131e06146c048af9d5622bc015498f9b1e10bc6c842ab998a33741558cd6889711342258445087a33fa225ccf108963c0a4c5c48b237e044a226c44d131610fc2208d02931733f42238f148e833c14a8187411a051b3631281e505c61b324c2cce10852338a4c1c9990b4631824c0c275263525e668282571d4d25be32d920a889b3c14780844d19dd014602884028cb74d3432d91228fd31fa41a383431bcd1fa66e98e948eaf3c1468195030882381c78a474188823cdc78a469f9a061fa46bb45b58b6a1d0434f8bc482271d5c0894955a57a4ada41cc6ed0dd220e20b7c16f0cf6311c62d85b9191105be6258c630b7232420b4c16f02d1253637783de921f0a1c520447f8b5a11fa3e2c5ad132105a66218c790b7205a20b7cc3b02de05a22a1c71d0aee04ec2a147b38f8a243c4aa87b327f22fbc2d1894c9297252c9654963899e14fc30547cf8f9e2fd42ce8bfa92ab16842d7896f27f225e23d9c7b312a9252e1fa8f812722012c3f59661012202d407084771f1515062a08983129524965a685a3124d248e47189dc91cf239c2d785a111d5239e47385a31471243e37d81d10b4616844a6490d92ce2cb42d189229217238c48185c9108612bc238884f120f009c0bc48d591ae167c46a490387621042480c9250b462cf247fc9370b5a2d2a40ac825107e205492c48cb95a630642d1896287d7238c36186c511220fac061481389d6288c1e785988fe727942d788d88fb323642d189fe8ef70c943cb888a89c3478c45a88a287971be437d8b5285ab1dec16a83cb121e)))) (q (q (ReplayFast.packedGroup 6 0xf9c7718ec11dc23abc76d8e471d2219a406a84a1015905be21e82151d6a359476380590622102c093413582de160c09a84f529b6042c476889c845f0cfc37886eb0dde0c84191825b0cb200ac2318073140222dc13c86ad0489061e44d80f1159a03c41ca818707321d2408d83390836032c27f4187867a061c117941512fd08be0c383950732010c07889010236045419c83bb14662b341c080cb02de0bac2c14187872a010c078833d1202046c08a833908360eec353827f05aa08bc4f3818707c9106e0788950870346fc88980290ccd0bae2e18539059b0a8c3a240f184da28c4078426d8afe1cba078c11f246a10ac38f841b072a0e0453d833f03ee079c20f83990e9205a451983f707c2237423c84fd07761a8c44488ab0a1a03c4315815705d60b3431385e3087a09b2215c11f0702107c021841b072a29ec19f8f510dbe120c0fb83990e920fdc46e8479246a13f41dd86a70d660b5465986a31112102428680f109e6055c2f1826d84da369c7268d3f1ac5106e021811f02d20e0420f88dd246a0e6420d871f0d4629ec286833f0de607dc444862b0d3a10ac0a6859b021650ec999442b82b204c436482ff060e102424f441b823e0e0446e804307321a9c3518a7b067e222435880a5050219fc45b902b026249940b9810a8703010c08f8169246a0e641ca838121ae57bc3518a310a1a15fc51186a70e3e26e4377833714221964215804708360562215c4b9244244c49779282883728040a14381823e107a18fcf51152d0b366d48d651a7e393a102c5b30cd21d0c4c94169840a05a2151c2a319be10ec76d42a3888e10b4670423387c6114c339874683e333a47278e7d1d6a1dbc019923b032707c43a840f3840a080c1fe840301470f3c26140618ed20622021c04323a2028a021ca3300861b1c1198061066e080c102833d0086028c1ca83990836032c07981930e5d05be0b7831f085d064e1ca80610732010c20d820504060cdc11980cb01460cf42c080f387762404002807980f236a2065d0f315820ff203cceeb087e3b8c3a290a50856008c13b8d651dee3a5c76380790196055c0a785fd059a393c6f58ef901e6148c0c992e48467028c030833d03ee080c0c6c8612afd018605191d100c105be76d8cdf08723b7a081d4dd26210186021806102061b1a0b4c96d067d04861fd89ea820745ac222804307320e541fe8121067e2754028408b823e0cfa030c0430d8e0184021839502060014090833f0836022a090c399072a1bbc19089e5016629d2045c3bb12023b8c77587450856055477b40439f3228cc04582d51f320e540218205040605a424d81210546100a090c3991f32022c02181690936080c0098043040a028c7cc8169072a022c1cc82a5066e080c0fb833d05aa32cc1dd816f2cb6128c21a87a50242039c26d8797111208cc0858165031a16b44c88999123e2444477861507010636487896b1b3606346a64233a27e052c2ca8d310b6226644c8891f122223bc4cf8615050e3f22090c043072a0e640518f99011608140b4843507760b54659816f09460cdc19e844102421e5c2688889046619fa220c71924ea18e221ac2d508fd05be21f93a31f063db424985c52022182a021c0a31f320e5404582d519660eec9568445008605bc22083fd072a0144151c79708fd05be1fe8dad079e1a3c0288403067e006402386f10dd61f5c0e2913105463db40a1815f0bfe10d42ca816f1306500c22642a38aee1ec42a540439f3211141ca808b05aa010c1518441867e1bc419195f308fd0a8e021844501160b547cc83990546046c852849103110a8e245818880873e64222808b05aa0e64151874900860cfc22084a301ce136c039872d1125110616a84930311010e151844501463e641ca808b05aa0ce402181510882128c073811509b611fc3cb802b045e1b32220c1550c1d0a8e0518f99088a0e5404582d519660eec151833f06461104b2d80551126126c396c46508fd11062208f830f623db2151c4451f320e5404582d507320ce408a811b116a126c23f8797005608bc0f282a304f1126e16a8188888b028c08f833f0de255fa030c11f00c1107e3518510846708cc01180c30262126a188ca911001022e1ca80a31f320c440b4808b066e07dc10188af0732041419e8121020a11a4168431f888a10ac6704121946624047b683bb07fa10fcafc84a309b64104073815902c644fc0a195f70bfa009c69e408b872a028c31083990e5a0cfc37886eb0646196420f831f08c611a4039808b1e761f5c0e281c702411f5ea7d860a8f473bdc2168ee68e5b0c440b4839501463e6451986210bde0eec1cc8901083e096c0288115023600ac35e822f0e5a09e43a4814702a20554927849302fe22443f4807d100d107e0b493c4862308148b541699462028a082c6210d7a481c35240a382d2028c7cc86c6814705a416a8015073204141028169072a07dc16a831104060cf40f387eb07c21c8c05187d70fb6209c43c841f123625c45728c890f4631b2051c2d5126a16a45238b0f18f62b8c0518c74883f107c31d47a785aa5062219cb11050e29220b4c311020a0cdc101820507320e5421981690f4e43cc560c4030dce096a3d3c7a7108127fe92790a51f111e9e480841b077610fc85284ffa49e25820b4c395073204140fb83110866) (q (ReplayFast.packedGroup 6 0x24e099823302be1b9c011809313c90646078806f032228ec01f8557063a465408a85c3045e1ba4af9846908d611b4015822d03ca0a6c05085310b962302117c7ad045a0b840f2406f807e03c43908a3b00de08bc0fb833d04890a8e2ab802312aa269a122c7170aae0c740b4823382662adc011815e845f28ec38b831d232a0454117821d045a05a2117c71703e3170c0b486f300523d8a0b7c78d06c105a62e1802b24ea1a94360829e80df28ec0b487bf173900fe078831d007e01bc38d80a90c421bcc08f86a280df0e5401f806f146224aa037c1f103ee079c078803f00220c74037816f0dea1c9c42e8825023e25248d483e10c7626345bc8b750cea1a4a037c03f09d607c410181f700de03c418e8a0b15e208bc234919323122a6489f86e706c20d7c1189548845f11d43f5420589d6282c01586431462189caf7406f872a03c401f806f03e207dc1018204842b1a8c3f586f31f2a26e20b7c4eb174605bc9d99644840b1c5c18e811f023205be5d191a91f2a229a037c06f03e2080c0fb80f1007e0c7408f81198e2e21843f588a7026642241af83b702f901be0f880f10e2e00fc18e820300de046420f84eb141605bc20041f181e2262401f41bb8e4e51ec42e8825239e31742cf8c2e834350342cf81ba82cb184454c40b78c26193a01fc39501e20c740b2803f046a4db49f180a929de06cc4fc403f85a2059407880110682091c19881910eb21c9c42e8825007e188c5a385ad132a4aa41f38944807f27bc3ac872710c620b442e8825034216b42d788ff06de283c5a187cb17ae184c954879b007e4a6c17b80b683431d64393885b1e4a218c41681a111fe0dbc507892f2cce1f245eb861307423f6c985864e82cb059435c80a882cb059416841b980ea030a0b2c0f1147605940b4c169030d0596078801102ca254425d896912ca0e9c9dc86f927262c2c431845507c21d2c7d886d682cb03c451d801112a212ec4b293b910ba20940b292a88343217c57a4191a33e087411895492702471a06ac0d50b5a168c51e41878822238c2e483b522ca210a0b7c46903ee2a6451d831d078e1e940999557231257fc3bc41698e2e0c7447185c90dca210c3d6930d03ee554a0b2c3e113fd04d62d893b081e303c451880f105a2010c16a813181a64f12093c38f0512104c19f80f38dd244ccaea40f18ff60b5402186b917f21c8408f8643083e237451987731e360f8438a8b93067e079c12f40d7a38a44ccafc957881ab23a42cf88ea81a7172437288550ec64ff2064caf916e5020e1428165074501f6938964680f346fc8bd950f23fe475a037c5c31745017e367849e80bb180c0dc889080b3035c3f340439136010c02e91d101e20e6403e874900e601d4056849b072a010c02e91d114660e64078807d0e9201cc03a80ad07fa24041dd805f00de482c21f871f0da6091c064833d1ea2008c3568f8500b201e41198edb086e3b7a02cc3fd087e1d240ab814f1102016421e89970466300c4c880831491032603a80730dba09ec3568f1d048a00941908fad0452099c19f880302aa1422056c4cf09261dc424f407d808601748e8805f00de1c7c1ca839901e2240451983bb24160b341fe80f300fa08bc5e9407d86720de2037c05f072a0e6402180f100ba474448083bb00fa15dc056806f00ea08a424d406f87fa28cc16684430d92032426a82ff00dd02b62bb856b099e183c051c1c70451017e1cc804301e201748e886a705aa028c3a4805f01e6018202fc3950776010c078805d23a228cc1cc89010d4e0b5402f80a30e9202b419f849b2366130c7b68980815b05540a8918d0c120f8c1fe92ed1aba3b7c70e89730ab625aa051c3950776010c078805d23a20e64480805f1466028c19b80f30cb60b32051c3950776010c078805d23a228cc1cc890100be028c353833f197209fc191849b099e130c3eb81c50345028e1cc8339067a046c13f80ad059a0ff405181c2815b1984891934c80bf0e6435382d5146615ac03e857707c60ff476f8ee3089e112466f8edd00ea13345d7405d81e221041ca8043015a1cac37580d5067e0e6409a82a504063e64ae280f1245e240439786d30776091c0698749063e3d440118157029e11e436f920b0952017c368805d017a54bc02c842d0262100c1e78797225e34c40c882051d663bbc6b18ec5093a049a02ccef903420162069c395008602b439586eb01aa0cfc1018f992b8a03c4917890107761b24815816901a6100c1e786dd091d034e06982cc82d30ff44b782cc826b010c056872b0dd6035419f820303ee0e541cc8f992b8a03c448086e70e5e0eec1c0801729d21ab40658f85048a21043698247087e429436e86c900ea0c7c0ab814f115211e40c7805900be10b4098cda11aba378c7238e91068e1d6a02fcda31c9237946af805f0eb501667758eb51aca3b1c02c8a4b1df103561ca8399015a3e64078922f1202010c39783bb0662091c19e811b02a6055465c897f04fe024401481cb06f63c749a681f105462102056c0f1159a0e541cc804301e2061c0b489011466106c36983bb048e1a443538381045e07dc1018337019610fc25b90a509a612449278467005604d47a880230452197434e818f026202b40ae90e92a161e8c76f40ad80ce28cc1dd85570b06055c27a88ab0dea14d40b787fd150e) (ReplayFast.packedGroup 6 0xd6a119cc030b5e264210ac8a10c8108161f183e8840752e4aa48917077d035e2e4883d01ae165437480f083ef10cc642405989d601648d441d18d4a1b0490340f18b9203c447c40ff81fe1a92097ca2f155e2e0c59c8b0109ca2d945c487070c2d03c62ff819c81ab1ba4aea40ad82fa06bc0d8873e800f0e6444d80068153002406a40a1929e150202ec6c10e721cec02e860a807f417c96e4007807e001c35380a8800f0e540568643000d021e183849e800f02b404380f1043a08b4118800703a2465408a82d6800f03c418e8087000e02b410e822d014228ec38e803f0d6a12fc93b90f30462102424540ad815a28c407880ad000e021c01f812f023e46540fb88dd14760c7443088890266422410184d326660564011827708960d6a101d4d92742127a097c11f010e03c48ca81f714760c7438b8214815b00fc00380f10e4204bc2ab8b9d231a071c51d8091015906464718898825f00fc003808701e20c7451d812f03220774a6c80ac83bb53640484191899e1c5c35b88e30d6a43cc24580c324ea071c0b7d57908ed04be0788a3b000e021c008831d007e04bc3ac8727136e21741d389610976079c41f8615232a04544f3822d04661ba437396450d360792097c7210b0628ec008831d0e2e0644097885d104a0e9c4b084bb24721e5c35a81e700564654116816f06c20d740d988b6825f1c9c93086fb188216946084007800e190c09780f1000e155c51d811f0a1a13b41bf412f825e1d640788007023e46540f38087002228c447b947b17f906ee2068760825f03c40038087063a047c8ca871703ee28ec10a400781e204bc04381bb000e07460fb919f043a04ec1188023297205645e482d6825f52ac0788011010e001c0dd8951007e096c1028455040607dc097823104e21f1a097c1d10dd2164caf985cb026604ba0e8cab7156506ee07881bb007e001c35a81dd043a008c138813b067a056444186de8377269c07887170e4206ec4bb8b9c837703c4043800700220b840f3895103761bec37c81d10b3e30420ddc1bb11950b864858950845f12bc4214007800e03c48ca8087045e1c745e48233045a08c416bc71d063a28ec8cf813b2a921f9417c802b07b21552117c087000e03c40088951045e096e12d94a90a8e15a42d1880884b71d644ab87b327e61c9a117c22f0a8e15a42b1895d0b5e2f7a117c0f1232a045451d8007063a021c10284552be61ba4376822e840b255c46f924b12b5001e078803f000e1ad44a881dd8b9e15dca6241a1930a269a003c0f1063a465438b800702570d840a3827e800f03c48ca811514760c7401f8cb90e2e0bbc35b8721045a2b0c4d3800711c61ad406140079972535c13a8583000e04aa085c5f106b5021e12d820303ee077401f80f10022042c3ac81a105ae0e5408f8a3110c2107c28682050aae1c9c42e886310b620944168f25010e0f840f3821b04e21b7c79d848929d2184431b864f19010b5e0d081dd01e2096c01f8721072a080c0fb82d7067a021e1888133156e55a41ad8087035e08a216bc10b046209c4011833d23661b7c2c18409026e057a0d0c0f103ba042c12d820303ee00fc0d08395023e1fac20095ef112e199a085c31d233e087409d82eb0462045427a810b072a4e020d0c25b067a0682122c7a507bd06860ee80f104b6080c0fb803f072a1ab435581a105ae0e0412282e100ea0c7c1898339026e052c51c433982ba002c1ad43138022155c0a7893b2a520d6a170c67f00221c842a3812b0aae160c49d91ab1e4e16c41ce860b029a0d6a122c20303ee1e9416688c304890b5e8498405114a199a0d0c39504b600fc35686ab01e2079c0ee827100461b7c0d08163157a057c0e3908c83431aac008872108f6160c0ac84d50bfa04dc89f81a30b2e155c49d91c110ba209446591cf034108ce18e8361208a08ca12dc0f1232a0c741ca81dd007e28ec08f811505ae0bac17085c30622096c11681e50626133c4b04313a6d6100c24543118b86096c01542eb94760c7410e822d0b861f92170c1dd072a00fc078831d232a28ec08f811505ae0b84116831306221aac18742e183ba0e5401f80f1063a465451d811f022a0b82003c00705050b8617082d705d50c4e003827a86230bd44a8430fa92a17b44358b9685d71aacb20801105d6001c00488e685d7254417a85b10bda206417542f58d0e182a175d1ab12750b867988f8f2a561e341ad42d78b8608bc374964508da11ac015822d03ca0a6c166835b028e04dc45b8278859b4e04aa48594854700ac236826683bb1aa401f406f9046207c48c87cf12f60c4c473403f80de00fc2ab82f480df00fc078806f015208d438d86210eca0c741ae839d27c606cc2ab80110e4228eca3f86b904660f1c5ce83510f561bdc35d89f905ae2d9c0ee848c84670c741ae9195072a40cc0b740a18f2e18ac92e406f80de1b1c078831d01261c5c03780a103ee08b48ca816f061e02d436540a181e200fc2ab8717032228ec18e8093002200ac82f9123059a0a8ca3f836106ba02840d98232859b03c438b831d007e155c0c88a3b0056448c82f806f0126465474783b70466028417c87368467067c2e980c3134e01d44c24191863a0454119833e81271c5c1da902680df0e5416880f100de00fc2ab8191067a07dc51d8093048b07dc3d289dd1111))) (q (ReplayFast.packedGroup 6 0x12e42548091093e076428980f507c25014037863b025e4a2c34582510fe107660a7850505d501e638b95070afa52240cf807906a103fe0079195009e001c45d81d90e2e0e641bf8679063a107c185835d076a481c09f8ab702f20cc407c80ff08461cf44d3838f074201e442c80f487430d845cf814f0a0a262c66390a502df00040b788d8871f15f4699404f800e003c8ca8399083e1c5c027438183a6532a1bfc00721a50dd644883d910de183a07aced71b663afc71c80f51aed0dbe07b89a6866f26c45ca43218bfa22441da873e85fb0de44c242d3934e261488c8443134d0a2e26b82ea801f0e54007404380862e32143cc0318b6115c64241f1822a046c01541d1811a03e20ccc9a70846160c0cc8ff901ed06664d38b9d0b061d5a0b8c30b198e274209ecf6f225103e636086bf018503c6383821f0cd65684992404385da28ba007c043027a003a021c00f0a6e24ac021800f247e106c23f4043800e003c20d923f0085003e1cc800e815b0f542d789f480b30a2c1b580d6808703541b58852801f003c3578059008603c45664043800e0c2c00787130d861ae416a8f33015a0e3c2e489f300860dd41b981af06fa57542cb8483090a03e41a68839001228ba07cc6ed052e1912056c7130d723ccc16a830b015a27445c68a2f05da24d45808b8903322d9202cc0f1001e1c4c00380f9023e46a4090853b06fe0162090c61902422e8a07cc0f902e2506207cc00f0d86001c2be811f138603e4289851f038e1b140614199850e059c709417181e20b52097ca050b52236a078c6b9001d035e46987f2801f0e6400780d701e204bc3d387970e2a2b32097c00f071e03c416a847f001e035c08f8a7a81e3003c19086eb01ae1bbc54c846913aa1c5400386a906161bc4ad7833703a1035e0cc8a230332035c003800f0de21bacad786a9025e2544003830b0dd614ec6c580f0825f06640039405025e0dac0b84199801e0e3c486418b82ce280a06bc00f066e25b202ed1a51295003e007805d0ff5032e2b88240801f047c007405d8316003c003805d0b9203cc06586a905aa252417a814902aa133c51986771c0e0ff41f187d31be2201477f40cb801e0174079818b000e032c06b40f3851203cc20940d78cf20c2c2e4814902a6055451980d72af2034c3cb8e0705aa01443f087d30332533c13489d08197252402ec00f023e10d4003800f0316047c9e28a330236032c02e9095214a262a02ec00f0236045408f800703164f140f889d50846032c519817f0926134403b89850292054c02e41d19b1603520c5c00f03160cf41bd811f05a1062e007811f0316126a093c289024e44cc14b95d48317003c19e916a82df167446b412f8fb216742d389e281ab23542d185ad13d9003e19f80d5001e1fec003824f025e05bc0c584eb235257cc24186df27da40ec7a88f971595062e35487a682df05bc486412f800e093c097892b09d657cc234817d85aa461a097c00702de04bc511416f800e10ca097c30b1362093c98e812f198e0114978842a825f1e4c2d487d880f3425485e8162801f035400780790d522b3203cc00f067e1bf47c086a9279224348d791a922f61ce4239400f81aa0cfc0f3800700f21bf4097843705a610bc4c78a2f17062c040078b88825f0b54217896080f3243406a833f000e01e42c187a918b244fc22083dd237101e648680d500f2001c19f931d01e204bc21d8b24825f0dac14540f1800e10f446740d5867e001c097824f136203c40b784cf02fa27cc06a957882fb133c35480dd070215f428e416f867e04bc07880071362093c48685c90d524f241b795f281e3001c4d8931d061603c4223924901a60b544e88cc70e924d3c87a84d1092503c648692490936062c2e4824f03a211ac41e80f10dd2575489881790162474a097c33f000e0834097817d099e130c17e83a10b920a5cabc846102de16521d0c6a907010bf62678027079e1da484a83a082fb001c2c48449121905be0e393ed117104be003833f263a0c2c225817d025e06a4663874905fa43d405980b1016a13440b783d8825f05f40038589025e11262e48297031646e42c9412f85aa04ba0bec0070b12186c87584490b1211fc87595df06164c74227910b198e121c17e90f5016205f43c987e1146a0dac4d6840d1551113e2c4836b0bd1112e003844b05aa2742225c0070b120cfc30d90eb088e112606991b8888f001c2c482d0888b159c50389fd0ab227da220d13f0b32165c2ef95f6887f43a4240443d8b52271a21dcaaf17062d6421cc40d0a7910de4fb85ad11c1035689880d4886752248d4442f88d243aa216c90510a1003e176800e8857170c07f441f9f0226c220dd10d2a6606bc85c440ba7c60fa61ae81b305210f964cc85a918e90f7e1f586b91215010e36187130b92213c3ef8374800f010c8e480068087010c447800687b3224424743c7aa3e2f721d3c271236504fe38b813e874342f43eb43818d6a11da19cc03f0c89001e19c800700fe001c4a491868673001c23f8a3106710dfe08f8a8e86f7045408d81270b92054c450860b0c8a120cb22836f908645b42cb43519122117a19cc00728310c7e377889306270fe432242f99482167c52142efab1a1b2a175c113134d0b86b228471289e02fc8e2859485af1ba417482cc84ef103451f425b828e) (q (ReplayFast.packedGroup 6 0x2c5a0b7c9cb06da2992090cbf9278a15f40b7916b024224320b7d3c5033224348b5816e82131c5c19283b102123a3c09982e302f50686a20850a82df0fec0b7821483331914376919082e31e748d4416f82ee204a0b4c61b18d21a920b1d3b714d104f6390953a826304ec2bb815e825f0db450b412798261574a7b4121ac8e46bc8e183cf0a4d044e305852d0c1d043e47a836d01ad03fe0498e8e81fb04ec2bb80fc81ef11a404d8495096a02fc42140e3859e0702051c1c50145035615188970f4a1e02068c77501c60572067c887073502a623484950d9e12a424f40a5847217dc9f194c1014304dc8bf407981a201e2045c4cf05e901e63908079122a022203cc059031201640568949280901669e280790de2001c08f957f00b1022600387930b5a013a03cc08b2789013e4e0836b153d010e02189d080630e5401886af009d01be2698376809f001c007804f0c860c7409d87170111013e01886af0732001c027867700de003c38b804f063a001c052803101421adc00f836100f214ec0f38b9d002a259437c89b6814b1aa401840798e2e17243548413121605349ec406f801e1c5c18e80310d6a51a435b813f014a01e4931806f01ed01e60078717063a00c403c9194814b003c38b80310142465418e813f238a567c35a85c90d52104c427815327b10286018804f014224ac0078923001e1c5c18e80071362093c2be84fb0d5204f2050c00f00620c7438b9195021e01e61b08149028e1ad4a3481a100df003c38b831d009e465408f8378809f003c01886b70e2e001c027801f156e01bc007831d0e2e08340fe80f480df01e4007831d0062013c0fe820d0e2e001c35b801f156e05a4a3980a5015201bc19e80cf0e920282067c1632022028624880a0815307f4106811f134502960078717063a0d840a48583063a07f4106811880f3013c19e800f063a00c435b813f019e003c18e871700621ad409f80070d6e013c00f8ab702f208340fe8169173e01e42e493d9109d01e60078717063a001c01886b7009e007c0528ab700de1c5c55b8078814b003c1398030809f013c0079195023e1fea027c00f232a047c01886b7000e013c11f810f06f64efa027c00f063a4654018871706c2052449140318732013c018800f043a04ec0528239063a001c05480ff0046084c08d80530442056425c936101aa269a07fc00f063a013c018821d047213dc0f8919481ab044c297845a8153003c18e804f0062087409d80a50c8647842788960814b173c2bb855280630e6405480070062008c07f908700a6049c65081a08063001c05481211362003c38b8ab7009e029406a830b07be00c4663851b0ecd049e027800f0e2e02a405280d507be160a090c00f063a013c052851b23c103fe007804f0152029418e829723c10356003811f0a7604848d440a5873202a419e80a901aa013c0078717063a001c052865f0d7251cc07f833701aa013c007831d0152008c05287170cbe1ae4a3980ff0d86049c09987b702b22d9c4b040ff8046001c27784ed10ce395c02580530922144c2be828a81ab035419e80a881ab003c18e804f0e2e2adc07f80070152049c4d884fb06161d9c06a41278c3201bc31f40ff800e003c18e80a9083e013c38b8ab727ba1bb431288a70a2102a6027800f232a089408a80a901fe08e455340ff801e0e648ca8115044a1c5c18e835d01fe0c7445a82df03ca1e9207fc6b9043103de0d080e706dd02a6027800f232a047c18e8225022a0e6407f81270d8608ec7988007061604fc38b88b5018600fc4d3834d06fa02a43fc80f68153055408990a50151049e007831d009e465408f871706ba4f8c0a4814512c21cf430440ff8e2e186419c86b90eba17dc4af4089878613c4044404f809e003c38b8007063a04ec1e184f10c8602264fd8960809f001c027838101fe013c007831d0e2e465408f8399021e049c3f7812f0f2e02241bc82d30e922822097c00f009e043c09387ef158a4652093c00f009e043c8ca811f0b0604c40c3410fa32a047c38b800729961f747d640ff809e001c0eb800f01a3465411281150429022611b81f0809f013c044833d000e19e40078717063a0d840a38149023e0d041308399061603fc2228e891dae3a9468180d1049903fe0a38149033e438417e89a68113003c38b831d06c2013c0a381490236047c1ae83b5156e0d04003833107320c2c044812701fe07f49038cc7088a05a40b88021146d03fe027811b001e1c5c55b82148113001c007839906161c5c18e8361009e051c08f80d4809f003c18e813f0e2e2adc0bc835d06c2001c8ca8399009e022433c89b101fe043c0978053033104be2018198821f26c41858717030e043c20980d308462d9c0a793cd117a269c6638001119d03fe003800f0732465404489b1009e0c2c38b8ab709f60dfc02280d5998e0352044c00f063a465438b8ab703fa083404480f591421eb2044c00f063a1c5c55b9195009e01bc03cd195041a07f400388a1011101be31e803e809f003c1cc91950e2e0c74003804f174614ec31e91a8809f003c18e800707320c2c8ca813f0e2e2adc0bc804f008a012c0298cc70a262e7c2be82b302de269a027c00f000e0c7409f871706ba0ed48ca8399009e03fc03c837f0cf2107c185920703ce2adc0bc83610662108ca3986cb016a) (ReplayFast.packedGroup 6 0x470c8d481711f5a05241938360827f1aa408c4099879601c439088c529ee158409f8099027904fe008872710ba2094390850f0c2a16a491b409980220f2c0388721118a53dc2b0872710b63c9404c81198f324df204cc071021e550438b817302320fbca4d83f7111604fc0dd81d1058e0a540158099156d0a5601283bd0d060d3c3c58505107506ee9168295156e00aa08cc397023105ce038801107961c8446294f70ac25504393885d104a079c0b983e1013d05ce0388397021e04661c8892a811f169c10c407180e21fea044c72710ba20948e78657166501c60088f1b01120c0c03894a510ba209408c8173247249640f383e10506023c495417380223c6ca528863105a0ebc5aa821b16fe06ec590411980e22fe4044892b09d6464c2349189072e0ac40b98ba90451022678d83cb00221c9c42e882500e22fe40448327045a07d41de827b04fe0ebc17d925907c20b0c5044089802201c45fc83971e360f2c393885b1e4a046402a892b0f2e05c41f08b0b05822db45c58b8701122dfa160c0f70dce106c2018231156d04660088bf9072e3c6c1e5872710ba20940f3892b0f2e05c41f0863a80e33c6c1e580110e2e01c4193822d03ea0ef41b0827f028e053c2898db31d120f841998b0b14cd01c64d381190582016402a886114fe01c41cb8329005623741f7815513161304141407180e21dec049813f01850156039805486530ca40998117027e1ee208ccf1b00220f2c393885d104a079c0ff8bf9083e0e5c08c441f8e2e0044038877b1746024c09f8611018618dc04683e12cca05c208cc41f0652045c08c44438b56086221bc84d06c10f8e37b93b4876f1c6c205428d8e3a15dc09d8f2d0a9e173c14643af80223c6ca5283e310b50dde1f0924c86930edc168837706921e5c1d693c086930bec11a871b156e0d2413c80730ef60ba4812437785a20ebc3168441112202d421b832508c20dda21bc3bf298210da1d7c0bd075e04dc1ad8655059a0b421dbc235076e1b0c36284419122030c49e808d01dd10f61d7813706b652e40b04437879a0b4221ac4cf060610d421d839705220d6c099843704f2053c0a5918c887702f405f86d0886f0d241628de9091d10d602686ab014610ce18793d8849b15f404282350e362adc4ec834908660ba421a8325049a29e43794435877e52e409b823527c60584039888a886708d481294c1064e1162215c71b156e0f7e1cb842a86eb08d41db86b9086615f41ef86c30d8a021423b83748867592411a871b156e10ae495842189d61e5c3aa879d12b1107e1a4879712550f765fc857d00b207fc0fa82350e362adc316834910c24e941ee408fa38605548d44055811e04741fb80548837218420183290266045cab983c488072184015868307de119c905894c87c720347928f1b07962c845c58b6d16aa2dfc81185b7081a0e74a43852a876f0edc5cb43dd80fa243215cc57d10c20ae4abf850b022e548413343d596862f5c59d43cdacc6030a044d45501110e3e1d8932686ff03a445c436f842e075486440c590761d0483c869e80e313ac0384089a382218c3a5882d10ba209437b8613239e4aa4a1593630c9e19343bb9001093101c62ee957c801f03143908071018e00c4044941106de0da42d4800e86df1c8403880c70062244c044c72100e2031c018837f01120da416a80d31546168c00740898e4201c4063803106fe0b540698088818f1c840638007098d0366234964680e31c8403880d9000e1e4c1b7836b0b4627121b7c071071e036415e807105a10af60038643032b047c2c440d980e22a8c0ca836901b106560388089832a2a8a038c37f0c5a022416a836f057a13ac1cb919300d60ed40bb811d214a01c21b7c39526690af6390800726f61524003872126f60b54044837f235a0dbc1cb855d238221742d68585057a286a1e1c2511f8902261bf82d508d20224b23917b0aae16c48d540898e42022416a873106fe1c849bd85a5282246b41b7855d12023c9a15ec8250b5a23c41d292a680d7237427591a9044e01aa026c4cf08d23e24247804d011a0af41d1826702e608a21dac4eb0f1e3e220b2c4eb08d20e44af983e1004a0594319438f8bf616a42ce890886ff0e3c1bf8007074326fc54e438f8e420dfc00385af0f250dfeae885af26950bc686b95c885cb08b4a3f4059824201641c140af805e0e6a02cd3c5121a0b945fc857d23860f8427582f100b2150c008812100fa10049d28b2b16262ccc2b180af24c10b965fc805905ca16bc9e2890d0afa1fbc49b437d91c603e2172c05906fa26249e24223a33e088c172821c86fb01641be8397278a24342d7857d0a8624348e183e10dee23cc4728927127e07bc466437d82424f1417e890c86f70f343c24339963e295c28c8a20801f23cc007893680b30ce402c933486730ce439080070f121f8a1b7ca5d06d22a821a8d42b08524a6a19cc36913bd0cde309882710624dd48e742fd8afa28b492442238566088a078c61301e10936312824c8457009c11542f7800e2112175c0072a790b3e28a8708810b13b404242cba96600c2159d58900610a5e37882ca85170dfc861424d8656273a10cd3ad167103ee07d860c842b1bec17b4213920e4ea20ecd4952601075e27591c30eaa10820e0c897096506662e3846b22f505ee5ab8b2b2482))))) (q (q (q (ReplayFast.packedGroup 6 0x24c2e980c3038e2ae2097c57d0a26465cabf80070c5a088454181ff045a09eca6081d50d8e1bb409783ad000508869249597015904ae08e879d111608b409540a183ea08b448e80a083cf07d420c410b8266042c1e24185a39201c48c34181878e3232097c4ef0de21ba41fb806d06de530432a846329de0612050c22d252253040508654824f03b406184cd0619022609789a080e318b40388089024e06042a182d0830318b40388089024e1fea09ec32705c9049e09392270e460c9c11c947e824f13a42b9813b0e3a0164110828a81c315f44a4809fa31a028c06e4089852a022404f825b2956001c50980110e4e2174412807105a203842d688e5273e490a070c0110e4e2174412800700e218b4512932528fa490c5a18b4507c218849278f89024e03847de9194824f493c15d80348177138445a80a4813f022418e87210062001c14a8989072a047c04f857d2afe2a0c62c86e903a60fa204fc2950112047c038898903ce0e5412d8011013e02ec393947b10ba24ac4128165128102ee2ab91af1255027e044829500e2001c3168989049e0b0a044c089017653dc093807100221bec393885d104a304c316954107ce16b4463809e8177022403880112956089c1e5872710ba209440583390176060453240bb827a0f9c05d4227844e022414a825f07d60b4212fc23504be4fac52d425f80e20044a5594a510ba202c41280bb04be0f9c1d28a2084bf0f8c00894ab294a216c79280711696289459d81ef28f62d14a168caf0bb22cf42d8839d08d221f205dc0bb0c75089e04487fa830315b452d413d968651b4512410f94c2169452d40bb857218ca044c0710c5a043c10880bb027a15f4044413d821e53dc37d80112a82158c3938071027a05bc39088c510ba2094316946b0b52231a09ec071052a24ac113938f0735043e05d829500e20b04062c57d04e6133c541918d27ae06ac0e3849f095a06042f69249073605149c340bb818a53dc37d829500e20044aa08563017607fc087840d02dd02ee393885d0f82209439088c50176097c31a83e1125616a437191a9280e23ca062c24700e20a54160857d150608b40ff832104f6079c0ea813d018905ee2be8a83045a0c9c38b88e301260d8444882c4827b04f44d38563124904f6a568301124903160428423079601c400883410e4e3a9475f885d20ee20947ed817b0c761d3c1f0813d018909ee13d827f05f601d4286912729810c86116857d00e2004492485bb23860f8417d81e70c76208c4148825103a218c42494a5295a0c045a98b1716ae1b5c218861325350c062b18b2317ae2c7a17dc27b04fe051c03a912706b50b162be81450c1d0b0678d8011058a0f2c393885d0f82209417d86350582473c371810d066a299217dc07105f607bc3ff8a6085f723942d48a26858b0a5438d8235156e0b0e495822789d6108411393a50eaa1e72113c4eb0842089c19284e08583473c31d8b6b07c246a42ce8b60817718b405d4295852a4f1215cc6e103de0ccc2818a24852b01c43168bf90afa0a540038989023e522428942b18c1e5284304429597f215f4316807100b20bc48e1890c84b71c8401883e280e30e6403841d18e36222c1ae835f0472293a0ddc0850e3607420c6c21b290d057e84a90f501ce124a068c0d102bd02de3b688ad04720cba038c02f016e53dc37d807100220634aa085630e4e217440581bb03fe304c1f384e30a0616b412f833311e507fe38d857d010a07464ec93dd04722a0a0ddd5410ac61bec39082190cae079c02c418d816e1c8446294f9002202dca7b86fb0e4223142b0872710ba2094038818d047206ec00c8027022e1fac1f08ba124b2188428741bb80e202dc39088c507be55120c6c0b70e422314aa2842b00e104fe8508e28816f02dc03882350e3604fc1a4813f02e70dd4126413f87ba4f1205bc7fb17f201c411a842a8113297c02c4071805e02dc0b794f700e202241e580110e4218b4aa0920b0ac61034787857d18262c0c1f3850f1dfe0ff402682d0816f01c4044830323664f140388089060646cc02c81ff03ea1b7c266862d0afa0e5c03e82b904e61b44a8996550462096c0c64089879601c400880b729ee55042b1872710ba2094044816f0c26103491b810f0b5a304a087c57d010a16fa044c05903ce022205bc10f0796004409f94ab02e6529442e8863104a202c416874b0376079c05b829503a22d5c5a384e30b5a140c19988fa852b18bc1f38b4b16860d445a341d1961618cc332861105a203dc5bf40b796462c7c05b841526bd06ee0bd81bb07ce027a0ddcb4b07aa2d1a0bdcb2326622c7a0b9c071021e1c5c47181730132110444885d3033e182c2578157091e0b0c141417380e2043c4d3813f29560f2c0f3817302f606ec1f0825e83770b14249417b91c61c5c19040ef89a2023418080ee82e701c4087813f0fde0b4209fc13f00ab07fc02a413f80e204642be80850aa2222c0fa84190d8d04f628589e90a2504662be80850e2e238c0cf85d30882024c04c81ff1115043e02c81f503fe4f1402c81e7079601c4008857d10c2142c1f0863b1052209443188490e4e24fc2b1817a80e300bc03840998462101a038c071027a00440388721118a53dc2b083cb0e4e2174412810f0132216c792813f0a1e49641f081190e2e0e5c49584eb0f2e) (ReplayFast.packedGroup 6 0x4cc01f910a80ff091403f4255a3ae577c21183d70b2501fe8e4807e830b577c7038184848b07bc0e5955b282a25d20f7c00303de47243e241ef8396000c0f78b7a846f186c05441d18cde490205bc717016d072e3fd800303a2072c5b44235a82a55940fd422393920db453141d18ff606b40e5c5e117f106b60018b90830b526c24540eb8e362ffc0c2871b17fe4ab407580532b8d065e38093592b724fe20c5c04b2179061611a80ea82ff10ec0d1413f8c36559a07fc4eb27ce4baa05dc619035229f205bc325076203fa04ac651293618fa028c71100a101c611f87dd035901861f883f91115014692284ba802b12ec001c0b7030a088c05b83990006061405b91c9002a01c402880610c5a00c419e80952912541c0c44095867a0e5407084cf13624d3c249815f0096161c14881d080c30184021830b072a0cf404a8189129202b204ac1ff054a18b44d8934f069a3ab46cf8ec90a02243a030c62d1362093c38d831d0c421bcc1ca810500c2200c0c489490afa3ce4302406188d207fc27d4051a39202dc0388003063a00c41ca91951312089408a80bb154e11fa001c0b70732014405b833d002a01448e480b7006206141ca800300e20e0403080b313a2442487a8cc680c310ec36883bf096a12a41ad860b029a1812001c0b700a206148e4801500e2000c3568031072a0e047c280450dd255fc04a804b00a6018204ac62d049e26c42e1826701461aac140808b886611ba022c31d2a9e097a001c071002a472405b803100a20e541c086910c5a093c33c8043061627446cf8cc70e9201146ad88bb25e2170c0e580031d5a0ba405e8ec702f20d8c70d4051830a472405b8031002a01c48ca822500a2022c059809513a201dc1304095846e532a045c6d1096a12a417a4051816e465408a8399044a26241ca8185239200c400a80710c5a02543748051027e022c4ee82d72be611ac23481f106b6101414d8145026e052406186090c1e19dc10280ed10da010c764408b82fe0954014829b0316022cb20840501461aac1878677040a0bd46b58e551c524f1c6c587bc811702d4187808a831719e4021830b1b16386c470818b137504fe3168071002a472405b818500a208948ca81150b860e644c48395063a00c435281e52bbe225c257802b062209140bf830f027e02cc17486ad06b605148e9413f93ca028c17a86090cee08149e381491b163adc74c813f1be1014605b8225232a04542e18399131206148e48031002a01c4316922d299600a411b80030cee01440cb9641040a09ec75b8d6b055e28ba0cbc769284246ca04ad195022a0e641128989063a00c4341809506ba0d840ef81450292429c30740958b8617bc91694cb0d4a00a43ee8237000611a42c58591080a028c13b860b2c82081413d93c71e0e38a46b58e550012065c04a4281806a062213ac2511db106ee11d83532a8d02de8e48071126a01c48e4804100e2472413a80b70b760b2205bc071239206ec47e8281016e4724038801504ea06ec15888fc850316b454041bb80e2472449a8041050202dc13a8071239224d4316857d072e0a0c03e82c8816f01c400a91c9126a4df45c6804104ea472400a80710376096c5c180b7052906ee8e4801500e2274205bc57d016e06ea140c071239224d4020828100e200548e4893504ea0ac614182958b5e0862141c57d14bd0a060388015239207b431682110616010c1a68e7884f708141fe8e7e84ef1a9c33b4275802a4724462807123922a2212fc31d086e1eda12dc67d0dfe0cdc42586d904ba0f0a126ce7904d2331484a814f02aa055c6a480091b9a365c8a78e3a8463169458a418d873a0632113c9cd12c1079e19381e68443171c2308842816b02d423184c9093d07be2bd8fa083b319a413b412f8cd207bc13b4075830e11fa00ac07100ea005409780152b2e01c40dcc5ad126905ee0f7900a82c308d48d986b1116e04dc0e2835b036e4f62097d597169100568e4807500e20052049c717071d01d60c2857d000e024c13980751506463400d822d027a031418181f5014209e40a8957e80eb0614acb80710afa18b403a839700fa02b208bc4cd11a101d60388185012601d4116862d2b2e15f4097811d022e1e74430850b112e089a03ac62d06f609cc11080750afa13ac32a8137028a0ac203ac62d044201d4139857d02c2142a03ac37b04e615f403a8151028e1824307835b036e13340dc85ec82c318b400382f12b2e09e49c48307087a030c9ca80ac812706140498161023201542be808511162a0c0f3824d0d8d058603881850126565c2be862d025e047408b817b0f3a21840b0850b112e0764113c0ad046215f4285807d119226cc19285c720be030c1ac85b483b315f4acb862d050201d40a3835b015a06e603e88c90b8e2c620bdc02903ea435ca4f812a82c318b4430850b112e02b403e88c91366171c49e412fa49202b2049c18500e2024c097817b02c215f4541822d012606e41408151028e0d6c86684c90c1d06e62be8a8302c204f40dc81d9157d06e627596631e9105862be8a83027a07fa097c071030a565c04980070c5a15f405684eb00fa470c93888c9025e0bc44d985c705f60a0c11881b8825f04742be800700fa470c464832508020bc42e3905f05f60d6413a869702c1024e2be957f0dd21bc409788e3033e)) (q (ReplayFast.packedGroup 6 0x43d41ad80b30405007e00183950976001c02289b1049e0c2c33c922d210e2134011801f0096014c2c380c116f605e42138001083a05aa000c0010c06124c46f40458006001c514830b0cf20d048ca8225002a00fc6c5922d0012025c3a485210556098c126403f91b616b44f84037801a0c7408f80071312093c1ca802f006200dcabf95070dd201b41ae82e9008900de006811f13120e54003830b005e00c400180370dd2143428880531cae27246638157029e01ca01bc00d00062624003853b085900be001959700a100064968001163900464c88b1118b60a1c0fb81671c290036006802f2b2e004401b80ab0886000c0179597001a031430c803f0c7e4ab41058c570e3601843d6859f014100de001802f2b2e0034062803f0afa075c55880a10b420862008c003005e565c00680c5002215dc09d80fd244e08ac0cd80d101110046006802f2b2e03ac0558037002206e201bc093001a00bcacb80eb015600fc01b88e30d6a1adc06181c712c6110a01bc093005e565c0068037011e03ac0558099007e4df41cb80b7088600dc055855b27b216c48a2881110ca47040dc40b7805e565c0068443005e071c0e29597001a156c04c8705016e4f5c2d89145101e20b49fc82290a1d02de01781c52b2e003414881c726fa0264382814d0bfe0d6c114850f27f220d44088fa3014205fc4214093801a00bcacb80eb0156026401b808f0006031401f8093016e315c077937d0e2e01d422140ef89c606340dc40eb800600bcacb800d018a050401f40c584462dea05bc6470c7e082c59f402f805e1fea047d4f716b100be017800d239223142f0808e80ff01fc03940ab98262d22050d37f16c902660b78b828127058c5c6408998b2191203fc8ed029a08fc632405b9116016a03ac3f100c20fe402d407382b22ee401194ef06b50156376861d00a9016e0158133156e54541af40558e3a222c633802a805f0034001822300a9003601f802f007e00340e6803f001a01cc02d801100062d4403a8b3100fe2df413985ab168101fe5988b1d0ac6470442d8f250b562d042be839700fa50b45af407580b6000c0068b51007e01cc58e85630df600440b080ef16ea06442068b7d2382218c4168653043610d2039c03f001a0734038405b801a00fc0e6805b001a472401f80030466472400184cf132216b42d18c2d18b615f408b94e324922a0c0d5844102a208b40fa938880b700fc00681cd00ab47240018a8918d90036123803f05520154100800d00e601d4008812107961794a5580890e4e2174431885b107e20b43a58f250132024c050807f16aa2d4c255917900b6266a050c03f00aa080409085e51065026604c818705a1024e01f8055040204842f288fe80ff00fc02a800d00ea0f2c008820102421794a55872710c620b4044807f16862c7c2d6826680ff01fc27185ad031a2482044c03f00aa080409085e500e603bc006861b06fa03dc1684075807e01cc02a800d0112024c363959700ea026647189030211024e04480732b2e00fc02a800d01260df407781888127062430d80f708fd022601f80732b2e0154100857d04be02240d083fb07e625d4445822d2aaa0a4c1478093014255fc17080ac812715f438b819f06ba0d8415b85d307a64442044c1e70c364d244ba407380e61fea03fcb1505e62d12039c03f00aa08042f2812080ab031402a800313dd015601f807102e600fc038857d150607d41168327010a0154001959716a22c745bc8119013209fc5be80a12afe04ac0a386e706b607941ce8293059a11345ba856326c501c600181ad16d1010605586f2807f000c0e58041007e15dc0388223081e4ab41b2407180e2072c01f813b0aee010402c813d0cda0a340394071839600fc09e832f051a150c2bb80030456232c07e81fa807f00fc02080710396000c11181211f6e4eb4a7b80110e4200dc07585630b5605bc2118c13081a15f4787407180fe000c020803f044603ac0e580890e2e1adc139839b120601c40494089808200fc03f8003044603ac0b794f70e4200dc2b181cb099e00449be813123824f64a71885b0b625444609407f808200fc044816329ee1bec0088721006e158c9b288630e9601fc9d684bd0db60bb42d788ce80ff010401f816329ee1bec39080370ac64d940448003044600442f088630e965164509403f839600fc03f833b282a02dc0908207017501fe03f80c580060e0a03fc003007e072c49680c503dd00fe03f8041039600fc02c820703f202ee4ba93c4807f01fc0208011039602ec12f803f042a52aca528863105a16b4168823712662484133c92f141e0bcc4984215968e2d2c5a18b1516760854370818c84bf15f453b418d8df6158c9b2885b101a218c4168011081a4d8c294818d0ca501fe001804116a22c742b1892d00fe16bc598407f800624b403f81ef8b5a2d0203fc0410022000c5a881cb0afa07fc0428b7508463c3c2068b1c808301fc0e581ef2b2e0102122d03b28c617b2020c93500820a52098c1c7093e0714257800b0346028c1ad876b026605341cd860525ce4d0a020c9350bc20102039c0fd04560cbc09d8577033604c4039802b183e1e820fdc13d065e15dc0fd819b2c4d07ee03981fa814f15bc05340b78f6a130c8b580a30d5611a41d38432807f1c5c1cd83250762240c05b835f0c36) (q (ReplayFast.packedGroup 6 0x36e7a9931c80a33d6c02840d18b920ba439f40c9896a1cf4a8940c594e2178a01ec03d14de54ba060c017111e12d49fb40bb872a05e205bc00126f6001c02740838e060e7c39a88710faa58a4041901e816b0804b1e86e70bca45ac003872b008202ae49a80010b5a4dea054c463212d02960bb82a2814300043ca409980024dea04bc001267d024e2538876811f0c54153408d934a02340f481ed1431023650681e9149102260448a57011a47444be408d80022a6c1b48b24811300040448a9a8117047c8de40899646206c0448b1b0002001c51a8b25011615fc118408b8002001c51a8b25137a3d6c59387031ea62c7c3388b27000e26f40009459108e3c9439a839506a902260008007146a2c942ba89210b5a065458a407f80024cd203ac001275d01ce12c826f199101b61cd8055910e0e4a004c00900aa1b7c9f684af24d218fc3209283079e014c2388753057e01c4a99806d1006172c45b80610d4e22ac00080170e3d01c62c7837f0c1501b615f860b0b2a3e5c0fc87a480c30e6c26283928013000402d910b0946186c8b59283022213ac00492ef00c21a9c02a806d04da1c7a036c05b2216128c30d916b25060444275800925de0184387806d03f207f49d7406d80b6186c8858111079e0492030c6f31ede041c452405ba75236b484740098946016c03684d901ce442c8b5805309464a0c1e7861b00b60154036952f112a005c088889f1006018429a94ed0a6622ac03880092c7a4eba004c66300121e4407f40718d4e5322030c05b00c201b6356886c80c3128c88592830c3604448d783cf22d6141c375805500b6163ca97875307260cf4057405b8946442c94185cb28bd01662ac80c880ab1aa49e5405180624eba022c0010e3d010600082d4807f07541ca829f0d5a0a9201bc1d5042e001c9784015802a244200fc0f7015100562d685a9002a2b1c5718adb157611a406984eb235a598c8c48ad10b62007c573840d006e2bb402684c2806f2b9c57786d3092e125430d8ae4803f16a4571801515b616b456384eb2312172c23486a70d7a2bb44fc889107b2007c7c583b5011a041200fc6210b5a00545638adb1576463c23480d309d6462457286bd15de172c00f867b079a22441ec8871076a02344128164803f16c42e294970e6500562d18910802326bc4e9400d8bfe56da004c0b32209000e88486de80030004006831d000651448cf821d047248bc0f883950062004419f400380021c7428a800d063a001c198834100060e6400482f705d6467c10e86430276187c0ed839500f249749178fad00620be406d9527031e4064040812d0efe1f441b84009863a001c19f81fd041a01543f2400380020034003800305ee0bac8cf821d03b60e548ca8399245e28a401881df2a4e3ef433b80088003007c38d80010c32003418e92ad17fe014c0fe87ad27a200c48f088a707a21d9402083950023008c0dd4001801a007c0088115023622d438d800100524fba000c00d003e1c6c008811f063a0de40004011801a007c9e88031063a0e5401b83b680030034003801f00024f4408a811b05be22d408f80150e360c740f887ad052e1a9c1ed962100220e644d84011863a000c1ca805907321d74008403780060034003801f00024f441cc831d067e093c38d8395006208ec72b802300da012c0dd87bb026e313446f853b0da900060068001005f223c0184001803e003418e800123c200bc30c831d03fa0e54052402f801a007c38d8001005e0c740f8905f067a191a017c01f0e3600343958031001a0c741ca801f076e007c38d8001001a0c7419f8619072a07f401181bb008226e431f4001801a000c000811f005e00341cc8003001a001c000811f239200fc514830b003e0c741a68037008a4f8a01bc115023622d40038239210e07c41ca83db1e621a9400495771f790006006800300020b2c017c2b309750006006831d072a007c38d840b001a00bc01b831d000e0e6419f824f072a007c38d8e5700463cc4036804b03761eec0038399063a0cfc1278395002a161c0bc8003061626c41a68b7b083a05ac0a6800110423cdc258860a806f003418e800707320cfc00f805103fe00da028c00d000e0e6418e833f003e1c6c29d8003085901160a38cc6803f0114006833d001a007c02891c900f226240c44051801a007c022811514890116006831d003e4724018804500a2016c19f81fd041a02ea02dc31d067e08340fe83950732001ca65805b00ea29145e986e9085e042a02dd6210ed207740c5842f016a27540454051808a007c006831d067e07f41068975072a472401880510f521b1a028c01f001a0c748e4800700620cfc0fe820d07320e540d48a4500b61ba436382370702042a022c051001a007c8e48031008a0c7419f8395000e316409b913f00c21ba41134061801a0c7419f800718b204cc1068031008a07f407a896080a3003400f91c90062160c022c31d067e08340fe8395000e21847c0850d00fe04cc433401f800627bc00f800d000e262408f839900e2038401bd4892a0d007e0068399001a001c017867900060c2c01b8045003e046c01f9087198e0554446841d16f5007e00380451362000c1858031072a12ec00f8051269e108c62c8061029643d4073860e80c3331c4c289da80a326c4001830b269e00fc663814f02be) (ReplayFast.packedGroup 6 0xe6c16a8cb3067a34c43c94045899e40ac36f4037806e180c36f80e927da011c0228009000207142be902b01860b54257848f031100de01b8601090100de000800927ae181401b804705aa02b201bc5f3006d011e02386030e5d011e2c084810c0901168db8045000e01e400080eb0f2501160048121008a1ed403a4045824200fe05a807480731bfc3828c4e806f016c3af402d80021f8a004c0a30c36002426793d9005a00dc00383030c7e559418383f1045221ac0d8808707361a8402a4037805a1ab4969802d0012133c35680a9006e030cac2830900c6002201bc009099e123c23493d90ed200dc3549494806f00b4182800907e20fe430d84cf006e0394067402da36600261248008804b0e6403a40098c3645ac353802500121a94875936f070e00b437991d10d520112016c8612331002601686df09aa08a430d86ad0c7e0024088952101262782016c02d0c3645ac31f800902224b8c35481690c964bbc00090ac805b186c35286ab22d60ad401688b7007e5392016d16b0c361a9415a82dd01620c2430d916b0d4a4824003861b0c7e45ac029936f000225d48e88f8726f603544a740258c3600940168039008e026c35586dd29ca11f445b404780720b7401680472a6605d42eb839700e222dc09340478d56546a01cc61b17ce08a42fc86df0c7e46642e8857702723d1201bc60b02260334307402d815e00961ca916b0412542430d83ab0d520eec0044013872e0e540128013042200b401b8a730b261ba407a4037804a00e401b86df2056123a01bc025072e0e540098039008e014c107903f006e132c269804b07662262025c04b09e2163404e806080973dbc06f80c4808f01ec2454039806e00941cb8395002608440168fb708c21a346fc8211098a0234030873d013a105c0644037872e00941ca8013042200b47db84c3006e1a345394037872e00941ca80130422130c267802d135217242e385cb1bf21314046904300c247848554013804a0e541cb801308d20244016803700724f9c07740138172004c6fc8025072e0e5402380390d1a1184046806f155a0a2c02580530ed21fea046c1d51f21004e05c8397008e00941ca80390986021c26580a509d64f9c0098aad011a1e1c06288950e1e05f2077c0a5269e122a05cc025072e0e54023803914e6192404380a5a69e01ee8048490808f011c9d58234808f0e5c01281f91f22081c3d281a9004a081c443823502ee16641c98461036e0ba43184025804a00b4012804702ee01ea023c02500020e544d48641215a4afa012c001004a0244052839514e611943468047215a0e4c37580f4814b009405280ef09a602f40ba80b90126165a077c0250122011c05284cf072a102435b80ef01eb1cac03a40ef872a1ba42c9952f01bf1c3c03a40a5872e1292048c4690746094c05281750d5a08a42048782808f0e5c02380910d6e0ecc2048087810e1b7a048c047072e00942618091060e0bfc24f8409099605d405c85970f5e0272048c025008e1b7c04880b92b6a102205cc17527aa26ca048c4d310d60ba42cb81750811011e012839508ca29cc2c7804700360caca0980c900a901be53986eb072606dc05c80c8808f00941ca8a730b1e11942308397012210fc05c85cb036e06d41c98055065a01bc06f83f71162011c0ac40df8b9613040da84930e9250840ac406f88ca1b7c241806e81731acc3184091872a29cc2308397011a1184821848317a61194037408d8bbe1adc318402587160092037c1710ff500961cb806f08d23e4414c81e303c200947c68461012237e43f680ef072a133ca9985cb23661dac45f83ed116e037c24990ef0cc653fc38683c102860b540468261017226d2077c39700de11a423280911f22118422a80ef0dbe410c0f181e100360e5c7c6828501ea21fc2f580df2cf2070c24940f58b6206dc0da85db072a59449ee82d50dea1c34263873310e20f9441f869881df0e5c0378469012237e47c88f8d08c2120c1ca92250ed61c3436e87fb0a1646a4aa5807481230e54539406f87161664275806f091e133c3fd406f872e0e2c2cb87af0b3213e427583950e9222cc0378091093e006c26790e905c622fc15081b5002e03ba037c38b0b3213ac374838700dd03be2c1815a81d716bc2d68b390dfa2d22072c32310ce0c7a070c00114a600040708911000216b415e8ac681c3000457185a91221036e390807681774e440489399002501de00084dc80a325cc2068946807300a400e821680671c84070402387320c2a008c72f275e0e6402880232bc64ebc01d8395002200cc7dc8ec32b5602cc75889a1055a401c6b0403380a2008caf193af00760e54008943f01d61e4c01c8ce5006640a416c802507324c7c81d8f97017648ca019c0331d62073c76194f5032606f201cd3af00a2008caf1803b072a004401c94f50732268201cc2d901ca5332011d5e300a201dc9d7803b072a008c7dc902905b203ac012826307324c7c81d8309278e3e5c05d80e50071008e0288077275e00ec1ca80db0046097407780eba75e014473d80eb196601e43ca40ef85ce56aa075ce7b001e32ca011c051275e00ec1ca8cdb1d86008c659807901c3003c3ca40db84d209bc76b407781c201dc134826301b639da070cf53264501de0708f530482090c00d80b300ed038666d825d1986)))) (q (q (ReplayFast.packedGroup 6 0x5e1f380648007002c1b5801b048e00040018a6b1f3248bc53295d314ba025421c8a568007002c001836b0012461a001c02f0012002c12380011f3246dc395800d245e574c1cc86e90dce005c905863f0066000c0148b6a800716c4a1785b7167616ac5958013085e000a019cb27170a10e45ad400b80164744019803d848e01d2019c00b048e0cc401e80e1000200cc03c820d03fa25d449c403da3a2002a001c5931b5a000a00bc24700023e64395872f2ba6021c37486e70182005c31f8dad0079002e005824700022a942d4804a803700fc00d8367000226aa00dc331048e474400d403f848e00fa043c08b04b2092c0438e8a81173a9c132826f04d639ac6678f511d19021e4bc8ea71ea209d2042c705025d01ee1368073a3a21fea038c02f111e01d201ac621006901be390809880db001400f400f8002003a034c3e10721011604b80451519018ea4b82cf189d018609a810080bb2ac4042805d07ea04748e180ba80b700243fd4033800200ca02ac0010741013e000804e80a700044a9404b80021e4a024c001098d011e0008aa2808b00049c640398df200e2020c001018d00fe000943e806f000439240318cde114200cd22f0b02565c307860902063d045dd8019036a050a015c07319d2095c74b4029963610e45a740278c2621c44398875104a20c43a58665253610a436b401d803a002c545401d8e420004a08401b938e0004af28aa48017002c397400d8afe022a005c57f0ff5001600289870afa001435c8041105600c40554005800a002c2c08288800b002cabc84a9000a02f400680292bf1003600283b3001a4924018800b2af2172435493d900390016005957900c2002cabc89fb001a172400d80270dd21c5c39d85932baa476c0024027801655e44fd800d0952172439f80d10186039c00083b927562b2a00dc00b2af212a437386e5006d001622a89fb02b2039c07c81a303e60b5431f8004801b002cabc84a900160a242c080310056002cabc800d01a601242e486a92c460a242be91d302464c14afc80ed0036210c1ab802680570034360800b2af20a240aa8903076605b41598581005500360059579001a17249ec84c905de00c414481552c46450401482e70afa4c1413c8074806f0344365400d801655e400684a9006e213a006d57905121724374870b0b2600c400693a8806f002c2e4873f01a206bc4eb86ca801b15f4034400b8b92002cb118037007e067407986e9001900fe005882b006217240a883b3007e1ba42c980450c0a34cc07c8dad0be601a4169404582a6002a01fc00b02a6104a01bc4110b924e9c471822f16cd009e163839a80170004013800b0d6a2d9a013c00b0b921cfc37486b50d6e57540e388b88017009c00581c70b924ce439f86e92baa069407c82d50b26068c88691db08aa00164d38005011e2e0c5558aed15a20bcc42b86948017002c2e482e90bce1814159858102ae00ae3c88074801703a455f800b072e47b2005c0e90b921cfc37482dd0b2612bc00540278b92009c2cb8593034a1ba439f838506e5009e00484af004e00ac365400b8b9222e400593fd2ba900ae0e381c501f1009e25785c92b1a034436080310dd2575401583972262009c01f8470805712bc06885c92b1a1b0416a86e70dd60b9c004930d00564cb40c4402b806217241cd93ab006e00ac6d6863e806f062c2cd8644805700c42e4849307f20704a1b81f900e900a62e480d327b21b2a012c61b003d00762e484cd109e007428485c9099a213c00e81af0d5e1b740c7890b00120ff44d385ef0c06160403a824705aa2e0c102839b055200945498669271900967718ec901c6395200ec213225d00260238025008a012c2c985c9004a011402580470b32164c2e385cb226e00040048029004e007430e95612be6557431f8395072e0e247db88a7116e1b7c2fe886d0d661cbc38f4009804a011402580470b26171c2e585990012001c0e688b70dbe21b417385bd282a015413e802a801300dc0128047226e01140258593000200242fe84d5020643d44a14009804a011402580470b26171c01b800920864ab45ff805329c60ffa023d371008d0156323863f0c3a06fa025c4eb2331011e02280370012513c9d4860a804b002402080250afa01142c0940a804b009401b8608804b011c2ea86b7004a21b436f4025804a011c2e9805a808f011c012804b00aa01b4a0a8009008a07347c88007006e06c40db81b507360e4c37780630c7d01b60129415001207347c8804700aa001c01b955b2ac2183c83281b1036e01b2031c1a702b9015601285fd0dbe12d402a85d1116d015601285fd0dbe0c1c00480550baa226202dc5d5116d0156a0a86df06063e4425a80070bea410c0d881b7255a2ffc13890db07364c6c1c9402580b6009402a406189aa226202dc055008e016c2e985d51eb621ec09486de80b7011c004804b1f3210ea02ac04700aa016c3578f53048a17f436f405b80aa011c004888f0876012a02ac047006e01d4018824500961b7c0da85fd1775012ea4a906510d1011e2ba8047008a02b2023c0090081011601b84cf008a55e4ac293d900121592022c03727b2133c0608045255a00245e980b50049011601b93d9099e0024022848f0ed2117c1e78df90d1a12b431e80530b9a004c8d98869208622dc15f94ef1146) (q (ReplayFast.packedGroup 6 0x297c0224017803e0044005801500ce016401c8055000e008c0288057007a00cc04281d9002e00aa02bc4cf00ce015c2d8800b0cd21ccc4388825102a01a4954405789d6133c00586690c1645ec977918908aa44cc02083770a210146005806700aa001c01c801d0b46008403680510a8a56e439940238016019c02a80070cd2017c02b801d0b460084036802280af004400f801500ae016202fc01f0022005402c80450b46007402bc4eb0d8e03648c484690bfa017a02ac5e10021007e00885e10022016400f804f902e00ea026c66900b20184011401f800e002c00a806700b2007c0178005003a168c021800f010a006200fc00b00ce001c334801f0082013400986c6809b00742d1802100da065c007401f800e019c026801f003a168c007801d0b460044005866900b216e4011800d0089007e00f8010809b004401085a3003a007e009806b0c52007a00ac3970029011e02285af008d00de02c805b000a00842d78036802b00541cc80290b5e00b200ac015007701c400e4015809e01640028057002a0134039401580b2001400083bb00aa00ec3638083002900ee0088059102e0954002800b00ca00ec01292ff1dd501ce2679042802300442d6802880af02fc110402580b2178402b80050da60094369805900ae0014363406980d20102038c5a3005101be00286a900e201bcac4857d00ad01c6ac4804b000a259a037d3d70a7e0372001c003145d005e001801680c7000c031405180060142036c0030fe9019e0018b8280cb000c0c040158006005202dc00301590166001918680af000c23f4055800632ca029c0031509013e0018b008097000c59c40478006301a022c0031339010e00188ee8083000c5c4403f80062aba01ec003149900ee0018c90806f000c60440338006313a015c003152900a60018934804f000c48f40218006267a00cc00311f9003e4b980038002000a006c57d0051001e05080070089000e001800f001a002400c85e103910066007805b001b0b54015800f0e42186c01980190242003401385ab016d00360fc800d12e90066019802b001e097c00c8041001e00cc010802b00061c8400580370ad202da01bc0db007612dc37b872710b63c94168861b234e287427c803680771bdc39388630e961b5a01bc7cd00d900ce3fd800f027e2fe2010c0030e42002c34280770042000c00586730d4e014a015c07f0007001c3908003016e16b40254003800e000c007807903fa083437e897501ad009e390802d000e0152007c00f0e42025c00380a08047009c9ac401d804600748e8803680530e5c04f402396ba16a4494401d800e000c4e2401b8cde1a145c1400b80f6002a006c207001900663fd80050e4200bc04c859f008d005e0178007142a07ac64440118ff600448e88b48802301bc003804e801b0c4c090400b800228ca001c2470002003400186f10dd65192001c247001a000400182e70479000e00d8399048e000400695e300560e5400e800b06d6074c19f811f00060d146598ab5143e48bc3cf8017010205240a280110032016200bc01b0732003412380011f7a02cc7cc8242800700340e9801700360e640158001048e00ec00e800300160dac01180291a8a3ef405982431f32010c1c6402980360e64005836b145e23942d491d1144d005e00d8399023e00ac000800d048e00ec00e95e300160dac0a881550e92051c008801701020d146a28022802f28bc00c8016804700741238001001a578c754825d1cdd007600d8003048e008a00dc03d003600cc00e8029001a091c000857f002246c452e855f14ad00ce8e8803c8053002c00d836b14d600a400d800314d200ac536824700020034532825b0196298a014c70d1e4600a2015c24700e100a600d810e802f0ea4513400d8006002c006825904a2092c1a180290066005c0158f511d8d005e001800d04b2092c0058343005200cc1238001007e005c8af403f801a0964005803f0006092c1a180290066331c12390f5007e003412c8cc701ce1494128800b068e37840d9800304960d0c0148033043e0dac0008a51029e48bc0448ed7170610c438c877d1d9a49bc3b3403f800600a4123830a8067091c6c582611cfa0b6c7d94029801600341a38343043e006c123839900ea2994447922f23a23d4c5368a5d003a15fcb188a5a801b00340338028801b002c00d824700020034668803300ea223c91791d114da297400e85b71d4e178c01f808f028e053c75291af0ab2296a01fd38b013900ce006800b000200bc019803f005e0034005836b0002476c1ca922f077632cc74b403f805e003466880011c2200fc0a581471c7e0e546cc83bb0306015c74b403f805e00340058001006700ec047400d80520034005836b000652dc5c6400d8006006c0068003048e00cc0118d8a8067223c0018247245e474404490f50d122ea45ab8b8f16de16dc04340298e52331c0018247057e0c2a006ca690d12295a001c00d0006091c014811f0066002c1b5918680670004340402980160dac0068b4900160dac0dc400d800600340394017805e00ea001c00b06d6006c001888f14d5000e005801b00060dac0008a6314d6295c5368f99245e1c0c5328a5d043e184c206860701e220bc41b8a17104a1d342128a59002e296c2bf8397030a0eec52a831b073e0f241a585171dcd) (ReplayFast.packedGroup 3 0x15f4541400f80220164027800f00121c640088059145613a43b6856f232e016c22e913708da1884a5e888500f9003e0088059145615bc00483f507e6016c2bc854c8013004402c801500b6170400a804b002a016400b8009008e004402d800b0036019c01b86ff0b5e003c25e81d109be212c2d887f710620bcc020819922160f8401885570a61005e00b80150022016c17e8058802f0e5400b85af0051005e0168015802a019c00880590016007c00b802f00de001491f801d0b46010c013800f0032011438284e70632009400d817b000d005e008800b00ce016400b80a70ade28ac40b800707c200742d18021009a))) (q (ReplayFast.packedGroup 2 0x5414e80350075000600880590002004c0064001872a004400085e1000d000603b804100b200a42d1801d000a0044005800f0cf6000401580530e02000c1f0857d2385000e30a8633249a208c22a8f25233645ea000c39700b200a42d1801d00020044020857d2492470c08683e100061f0c18b803e802b) (q (ReplayFast.packedGroup 1 0x1c30a8071003a13ac00289492492470cb2380150eaa120c22a806301f64bbc2d892510091000e000801100b215f406c803a8003002400880590002) (ReplayFast.packedGroup 0 0x3d8001005216bc0254001800601040008011001e002402c857d00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37280 : (runProg 6 (evenMask 217) (s37280,get4 s37280 0) p37280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h76 h78 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s37280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z903,Z5166,Z903,Z903⟩,⟨(R Z1761 u100 100),Z5738,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2489,(R Z7288 u116 116),Z2489,Z2489⟩⟩,⟨⟨Z247,(R Z4114 u78 78),Z247,Z247⟩,⟨(R (R Z1021 u92 92) u116 116),Z5380,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1937,Z5856,Z1937,Z1937⟩,⟨Z2681,Z7547,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4954 u78 78) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1220,(R (R Z5519 u32 32) u96 96),Z1220,Z1220⟩,⟨(R u46 Z2154 46),Z6878,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3030 57),Z7808,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z651 u69 69),(R Z5036 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5644 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2287 76),Z7060,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R (R Z5235 u32 32) u96 96) u100 100),Z935,Z935⟩,⟨(R Z1814 u100 100),Z5769,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2544 121),Z7367,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4454 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1072 u69 69),(R (R Z5434 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1995 7),Z6741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2761 119),(R Z7616 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z486,(R (R (R (R Z4979 u32 32) u78 78) u96 96) u100 100),Z486,Z486⟩,⟨(R u121 Z1270 121),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2206,Z6898,Z2206,Z2206⟩,Z3071⟩,⟨⟨(R u7 Z723 7),(R (R Z5060 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1568,(R Z5665 u100 100),Z1568,Z1568⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7137,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,Z5275,Z967,Z967⟩,⟨Z1831,Z5797,Z1831,Z1831⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7437,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4618,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5465,Z1114,Z1114⟩,⟨Z2052,Z6799,Z2052,Z2052⟩,⟨(R u119 Z2866 119),Z7697,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨Z538,(R (R Z4995 u78 78) u100 100),Z538,Z538⟩,⟨Z1341,(R (R Z5611 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2230,Z6942,Z2230,Z2230⟩,Z3318⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5117 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1604 u96 96),(R Z5690 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2426,(R Z7200 u116 116),Z2426,Z2426⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R (R Z5345 u32 32) u96 96),Z983,Z983⟩,⟨Z1899,Z5833,Z1899,Z1899⟩,⟨Z2659,(R Z7481 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),(R Z4919 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5490,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z7773,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5014 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1391 u92 92),(R (R Z5627 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,Z7005,Z2248,Z2248⟩,Z3376⟩,⟨⟨(R u65 Z854 65),(R Z5136 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5709,Z1712,Z1712⟩,⟨Z2446,(R Z7246 u116 116),Z2446,Z2446⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z5178,Z908,Z908⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R (R Z2503 u110 110) u128 128),Z7300,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4318 u32 32) u96 96),Z270,Z270⟩,⟨Z1044,Z5397,Z1044,Z1044⟩,⟨Z1963,Z5862,Z1963,Z1963⟩,⟨Z2685,(R Z7562 u116 116),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z431 65),(R Z4958 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),Z5549,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,⟨(R u57 Z3034 57),Z7823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,(R Z5040 u78 78),Z657,Z657⟩,⟨(R u94 Z1479 94),(R (R Z5648 u32 32) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2310,(R Z7066 u116 116),Z2310,Z2310⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R Z5241 u32 32) u96 96),Z942,Z942⟩,⟨Z1819,Z5774,Z1819,Z1819⟩,⟨(R u121 Z2551 121),(R Z7375 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4469 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R (R Z5438 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6759,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2853 119),Z7634,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4983 u32 32) u78 78) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5598 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z6906,Z2213,Z2213⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z5076 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1578 u32 32),(R Z5670 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7143 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,Z5301,Z971,Z971⟩,⟨Z1835,Z5810,Z1835,Z1835⟩,⟨Z2613,Z7454,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),(R Z4905 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5472,Z1129,Z1129⟩,⟨Z2058,Z6809,Z2058,Z2058⟩,⟨(R u119 Z2873 119),(R Z7710 u116 116),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5001 u78 78) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,(R (R Z5615 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2235,(R Z6957 u116 116),Z2235,Z2235⟩,Z3328⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5121 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u1 Z1666 1),(R Z5694 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2430,Z7206,Z2430,Z2430⟩,Z3581⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z987 28),(R (R Z5349 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1905,Z5838,Z1905,Z1905⟩,⟨Z2669,Z7492,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z368 71),(R Z4927 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5502,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u121 Z2112 121),(R Z6854 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z7779,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z615,(R Z5018 u78 78),Z615,Z615⟩,⟨(R u28 Z1398 28),(R (R Z5632 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2256,Z7011,Z2256,Z2256⟩,Z3385⟩,⟨⟨Z875,Z5143,Z875,Z875⟩,⟨Z1729,Z5713,Z1729,Z1729⟩,⟨Z2451,Z7262,Z2451,Z2451⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z912,Z5185,Z912,Z912⟩,⟨Z1787,Z5756,Z1787,Z1787⟩,⟨Z2507,(R Z7330 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z4370 u32 32) u96 96),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1053,Z5409,Z1053,Z1053⟩,⟨(R (R Z1975 u110 110) u118 118),Z5872,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2719,Z7597,Z2719,Z2719⟩⟩,⟨⟨(R Z462 u12 12),(R Z4964 u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1233 u96 96),Z5575,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6889,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3048 121),(R Z7830 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5045 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R (R Z5652 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2339,Z7075,Z2339,Z2339⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,(R (R Z5246 u32 32) u96 96),Z948,Z948⟩,⟨Z1823,Z5780,Z1823,Z1823⟩,⟨Z2576,Z7384,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z320 71),(R Z4510 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R (R Z5442 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6772,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2857 119),Z7656,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4987 u32 32) u78 78) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1288,(R (R Z5602 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2219,Z6923,Z2219,Z2219⟩,Z3211⟩,⟨⟨(R u71 Z746 71),(R Z5090 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1592,(R Z5674 u100 100),Z1592,Z1592⟩,⟨Z2401,Z7167,Z2401,Z2401⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z975 28),Z5321,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1839,Z5817,Z1839,Z1839⟩,⟨Z2637,Z7461,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4909 u78 78) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5479,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z6816 u116 116),Z2071,Z2071⟩,⟨(R u119 Z2877 119),Z7723,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5005 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1381,(R (R Z5619 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2239,(R Z6980 u116 116),Z2239,Z2239⟩,Z3352⟩,⟨⟨(R u1 Z823 1),(R (R Z5125 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5699 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2434,Z7220,Z2434,Z2434⟩,Z3586⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3882,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z997,(R Z5354 u100 100),Z997,Z997⟩,⟨(R Z1920 u69 69),Z5844,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2673,Z7508,Z2673,Z2673⟩⟩,⟨⟨Z387,(R Z4937 u78 78),Z387,Z387⟩,⟨(R Z1203 u32 32),(R (R (R Z5509 u32 32) u96 96) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),(R Z6861 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z7788,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,(R Z5023 u78 78),Z637,Z637⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R Z5636 u32 32) u96 96),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2271,Z7023,Z2271,Z2271⟩,Z3412⟩,⟨⟨Z885,Z5151,Z885,Z885⟩,⟨Z1744,Z5725,Z1744,Z1744⟩,⟨(R u46 Z2458 46),(R Z7270 u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z5206,Z916,Z916⟩,⟨Z1791,Z5762,Z1791,Z1791⟩,⟨(R u121 Z2535 121),Z7349,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4438 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1060,Z5430,Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z6724,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7610 u116 116),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z476,(R Z4972 u78 78),Z476,Z476⟩,⟨(R u57 Z1242 57),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6894,Z2194,Z2194⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z716 7),(R Z5052 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5658 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7105 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5260,Z958,Z958⟩,⟨Z1827,Z5790,Z1827,Z1827⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7393 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z4590,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1107 94),(R Z5447 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2035,Z6786,Z2035,Z2035⟩,⟨(R u119 Z2862 119),Z7668,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4991 u78 78) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u94 Z1320 94),(R (R Z5606 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2223,Z6933,Z2223,Z2223⟩,(R u119 Z3254 119)⟩,⟨⟨Z754,Z5108,Z754,Z754⟩,⟨(R Z1600 u96 96),(R Z5680 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2413,Z7184,Z2413,Z2413⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z979 28),(R (R Z5341 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1893,Z5822,Z1893,Z1893⟩,⟨Z2655,Z7470,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),(R Z4914 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5484,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),Z6830,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),(R Z7730 u116 116),(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5010 u78 78),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1387,(R (R Z5623 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2243,Z6988,Z2243,Z2243⟩,Z3359⟩,⟨⟨(R u65 Z847 65),(R Z5129 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5703 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2439,Z7234,Z2439,Z2439⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5362 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1924,Z5851,Z1924,Z1924⟩,⟨Z2677,(R Z7520 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),(R Z4946 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),(R (R Z5514 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z6867 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7794 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z5031 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1458,(R (R Z5640 u32 32) u96 96),Z1458,Z1458⟩,⟨(R u76 Z2278 76),Z7048,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3424⟩,⟨⟨Z894,Z5158,Z894,Z894⟩,⟨Z1757,Z5732,Z1757,Z1757⟩,⟨(R u46 Z2469 46),(R Z7276 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,Z5170,Z904,Z904⟩,⟨(R Z1762 u100 100),Z5741,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2498,Z7294,Z2498,Z2498⟩⟩,⟨⟨Z267,(R (R Z4138 u32 32) u96 96),Z267,Z267⟩,⟨(R (R Z1022 u92 92) u116 116),Z5384,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1951,Z5857,Z1951,Z1951⟩,⟨Z2682,(R Z7550 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z427 65),(R Z4955 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1221,Z5543,Z1221,Z1221⟩,⟨(R Z2160 u58 58),(R Z6879 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3031 57),(R Z7810 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z653,(R Z5037 u78 78),Z653,Z653⟩,⟨(R u94 Z1475 94),(R (R Z5645 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2289 u100 100),Z7061,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R (R Z5236 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1815 u100 100),Z5770,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2547 121),Z7370,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4458 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1073 u69 69),(R (R Z5435 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2007 71),Z6743,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,(R Z7625 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4980 u32 32) u78 78) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1271 121),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6899 u116 116),Z2207,Z2207⟩,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z725 7),Z5066,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1574 u32 32),(R Z5666 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7138,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z968,Z5290,Z968,Z968⟩,⟨Z1832,Z5799,Z1832,Z1832⟩,⟨(R (R Z2610 u116 116) u122 122),Z7439,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4646,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u94 Z1116 94),Z5466,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2053,Z6802,Z2053,Z2053⟩,⟨(R u119 Z2868 119),Z7701,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z545,(R (R Z4997 u78 78) u100 100),Z545,Z545⟩,⟨(R u28 Z1346 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,(R Z6944 u116 116),Z2232,Z2232⟩,Z3321⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5118 u32 32) u96 96),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1605,(R Z5691 u100 100),Z1605,Z1605⟩,⟨Z2427,Z7202,Z2427,Z2427⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5346 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,Z5835,Z1900,Z1900⟩,⟨(R Z2663 u116 116),(R Z7484 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4921 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5492,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2086 57),Z6851,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),(R Z7774 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5015 u78 78),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5628 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2250,Z7006,Z2250,Z2250⟩,Z3378⟩,⟨⟨(R u65 Z856 65),Z5140,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨Z2448,Z7257,Z2448,Z2448⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,Z5180,Z909,Z909⟩,⟨Z1771,Z5753,Z1771,Z1771⟩,⟨(R (R Z2504 u110 110) u128 128),Z7303,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z286,(R Z4322 u100 100),Z286,Z286⟩,⟨Z1046,Z5401,Z1046,Z1046⟩,⟨(R (R Z1971 u110 110) u118 118),Z5866,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2686,(R Z7564 u116 116),Z2686,Z2686⟩⟩,⟨⟨Z436,(R Z4959 u78 78),Z436,Z436⟩,⟨(R Z1230 u96 96),Z5559,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6886,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3045 121),(R Z7825 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z663,(R Z5041 u78 78),Z663,Z663⟩,⟨(R u94 Z1481 94),(R (R Z5649 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2332,Z7069,Z2332,Z2332⟩,Z3447⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z943,(R (R Z5242 u32 32) u96 96),Z943,Z943⟩,⟨Z1820,Z5776,Z1820,Z1820⟩,⟨Z2556,Z7378,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z316 7),(R Z4478 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R (R Z5439 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6760,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2854 119),Z7639,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4984 u32 32) u78 78) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,Z6913,Z2214,Z2214⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z5085,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1579,(R Z5671 u100 100),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7153,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z972 28),Z5305,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1836,Z5814,Z1836,Z1836⟩,⟨Z2623,Z7457,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z337 7),(R Z4906 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5473,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,Z6811,Z2059,Z2059⟩,⟨(R u119 Z2874 119),Z7714,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5002 u78 78),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1367,(R (R Z5616 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2236,Z6967,Z2236,Z2236⟩,Z3335⟩,⟨⟨Z811,(R (R Z5122 u32 32) u96 96),Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5695 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z7211,Z2431,Z2431⟩,Z3582⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z988 28),(R (R Z5350 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1911,Z5839,Z1911,Z1911⟩,⟨Z2670,Z7498,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z369 71),(R Z4929 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,Z5505,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6856,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R Z7780 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z620,(R Z5019 u78 78),Z620,Z620⟩,⟨(R u28 Z1403 28),(R (R Z5633 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2259,(R Z7014 u116 116),Z2259,Z2259⟩,Z3386⟩,⟨⟨Z877,Z5148,Z877,Z877⟩,⟨Z1734,Z5715,Z1734,Z1734⟩,⟨Z2452,(R Z7263 u116 116),Z2452,Z2452⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z5190,Z913,Z913⟩,⟨Z1788,Z5759,Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z7332,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R (R Z4422 u32 32) u96 96) u100 100),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1054,Z5410,Z1054,Z1054⟩,⟨(R (R Z1976 u110 110) u118 118),Z6713,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2738,Z7598,Z2738,Z2738⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4966 u32 32) u78 78) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1234 u96 96),(R (R (R Z5587 u32 32) u96 96) u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6890,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3055 121),Z7837,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5046 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),(R Z5653 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7077,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z950,(R Z5248 u100 100),Z950,Z950⟩,⟨Z1824,Z5784,Z1824,Z1824⟩,⟨(R (R Z2581 u54 54) u58 58),Z7388,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z4518,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5444 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6774,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2858 119),Z7657,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4988 u32 32) u78 78) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1302 28),(R (R Z5603 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z6924,Z2220,Z2220⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R u71 Z748 71),Z5091,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1595,(R Z5675 u100 100),Z1595,Z1595⟩,⟨Z2402,(R Z7168 u116 116),Z2402,Z2402⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,Z5325,Z976,Z976⟩,⟨Z1843,Z5818,Z1843,Z1843⟩,⟨(R Z2638 u55 55),Z7463,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4910 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5480,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z6822,Z2072,Z2072⟩,⟨Z2878,(R Z7725 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z585 76),(R Z5006 u78 78),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,(R (R Z5620 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2240,Z6983,Z2240,Z2240⟩,Z3353⟩,⟨⟨(R u65 Z840 65),(R (R Z5126 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5700 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2435,Z7223,Z2435,Z2435⟩,Z3589⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3883,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z999,(R Z5356 u100 100),Z999,Z999⟩,⟨(R Z1921 u69 69),Z5846,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2674,(R Z7510 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4939 u32 32) u78 78) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1204 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2123 121),Z6863,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7789 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z638,(R Z5027 u78 78),Z638,Z638⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5637 u32 32) u96 96),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u76 Z2272 76),(R Z7029 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3413⟩,⟨⟨Z887,Z5152,Z887,Z887⟩,⟨Z1746,Z5726,Z1746,Z1746⟩,⟨Z2459,Z7273,Z2459,Z2459⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5209 u32 32) u96 96),Z917,Z917⟩,⟨Z1802,Z5763,Z1802,Z1802⟩,⟨(R u121 Z2538 121),(R Z7351 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4442 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1062,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1062,Z1062⟩,⟨(R u7 Z1986 7),Z6727,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7613,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4973 u78 78),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6895,Z2196,Z2196⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z719 7),(R Z5053 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R Z5661 u100 100),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R Z2347 u125 125),Z7109,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5268,Z961,Z961⟩,⟨Z1828,Z5793,Z1828,Z1828⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7409 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z4594,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5452 u100 100),Z1108,Z1108⟩,⟨Z2041,Z6789,Z2041,Z2041⟩,⟨(R u119 Z2863 119),Z7674,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4992 u78 78) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1322,(R (R Z5608 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2224,Z6937,Z2224,Z2224⟩,(R u119 Z3255 119)⟩,⟨⟨Z758,Z5113,Z758,Z758⟩,⟨(R Z1601 u96 96),(R Z5682 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2415,Z7185,Z2415,Z2415⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R (R Z5342 u32 32) u96 96),Z980,Z980⟩,⟨Z1894,Z5826,Z1894,Z1894⟩,⟨(R u119 Z2656 119),(R Z7472 u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4915 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),Z6835,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7769,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5011 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1388 u92 92),(R (R Z5624 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2244,(R Z6990 u116 116),Z2244,Z2244⟩,Z3372⟩,⟨⟨(R u65 Z849 65),(R Z5132 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5705 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2440,Z7241,Z2440,Z2440⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5365,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1925,Z5852,Z1925,Z1925⟩,⟨Z2678,Z7535,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),(R Z4949 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R (R Z5515 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2131,Z6870,Z2131,Z2131⟩,⟨(R u57 Z3021 57),Z7798,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5032 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1461,(R (R Z5641 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2280,(R Z7051 u116 116),Z2280,Z2280⟩,Z3425⟩,⟨⟨Z897,Z5160,Z897,Z897⟩,⟨Z1758,Z5733,Z1758,Z1758⟩,⟨Z2472,Z7279,Z2472,Z2472⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z5172,Z905,Z905⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨(R (R Z2501 u110 110) u128 128),Z7298,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4202 u32 32) u96 96),Z268,Z268⟩,⟨Z1023,Z5388,Z1023,Z1023⟩,⟨Z1954,Z5858,Z1954,Z1954⟩,⟨Z2683,Z7553,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z428 65),(R Z4956 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,Z5545,Z1224,Z1224⟩,⟨Z2164,(R Z6881 u116 116),Z2164,Z2164⟩,⟨(R u57 Z3032 57),(R Z7813 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,(R Z5038 u78 78),Z654,Z654⟩,⟨(R u94 Z1476 94),(R (R Z5646 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2295,Z7063,Z2295,Z2295⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5237 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1816 u100 100),Z5771,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2548 121),Z7372,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4462 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1074 u69 69),(R (R Z5436 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2010 71),Z6756,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7628 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z493,(R (R (R Z4981 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨(R u121 Z1274 121),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z6903,Z2210,Z2210⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z733 71),Z5071,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1575 u32 32),(R Z5667 u100 100),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7141,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z5293,Z969,Z969⟩,⟨Z1833,Z5800,Z1833,Z1833⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7442 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨(R u94 Z1119 94),Z5469,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2054,(R Z6804 u116 116),Z2054,Z2054⟩,⟨(R u119 Z2869 119),Z7702,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4999 u78 78) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1347 28),(R (R Z5613 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z6950,Z2233,Z2233⟩,Z3322⟩,⟨⟨(R u76 Z791 76),(R (R Z5119 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1659,(R Z5692 u100 100),Z1659,Z1659⟩,⟨Z2428,Z7203,Z2428,Z2428⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z985 28),(R (R Z5347 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1902,Z5836,Z1902,Z1902⟩,⟨Z2667,(R Z7486 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4924 u32 32) u78 78) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),Z5497,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6852,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7777,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,(R Z5016 u78 78),Z599,Z599⟩,⟨Z1393,(R (R Z5630 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2253,(R Z7007 u116 116),Z2253,Z2253⟩,Z3382⟩,⟨⟨Z859,Z5141,Z859,Z859⟩,⟨Z1724,Z5711,Z1724,Z1724⟩,⟨Z2449,Z7258,Z2449,Z2449⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,Z5181,Z910,Z910⟩,⟨Z1773,Z5754,Z1773,Z1773⟩,⟨(R Z2505 u128 128),Z7316,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z289,Z4330,Z289,Z289⟩,⟨Z1049,Z5406,Z1049,Z1049⟩,⟨(R Z1973 u118 118),Z5868,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2690,Z7585,Z2690,Z2690⟩⟩,⟨⟨Z440,(R Z4960 u78 78),Z440,Z440⟩,⟨Z1231,Z5566,Z1231,Z1231⟩,⟨(R (R Z2185 u110 110) u122 122),Z6887,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3046 121),Z7827,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u46 Z670 46),(R Z5043 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1484,(R (R Z5650 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2334,Z7073,Z2334,Z2334⟩,Z3449⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨Z945,(R (R Z5243 u32 32) u96 96),Z945,Z945⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨Z2560,Z7379,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),(R Z4487 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R (R Z5440 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z6762 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2855 119),(R Z7641 u116 116),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4985 u32 32) u78 78) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R Z6915 u116 116),Z2216,Z2216⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),Z5086,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,(R Z5672 u100 100),Z1590,Z1590⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7156 u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z5312,Z973,Z973⟩,⟨Z1837,Z5815,Z1837,Z1837⟩,⟨(R Z2634 u55 55),Z7458,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4907 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5474,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z6813,Z2064,Z2064⟩,⟨(R u119 Z2875 119),(R Z7716 u116 116),(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5003 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1378,(R (R Z5617 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2237,Z6973,Z2237,Z2237⟩,Z3339⟩,⟨⟨(R u1 Z814 1),(R (R Z5123 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5696 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,(R Z7213 u116 116),Z2432,Z2432⟩,Z3583⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨Z989,(R (R Z5351 u32 32) u96 96),Z989,Z989⟩,⟨Z1914,Z5841,Z1914,Z1914⟩,⟨Z2671,(R Z7499 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z370 71),(R Z4931 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1195,Z5506,Z1195,Z1195⟩,⟨(R u121 Z2117 121),Z6858,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7783,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z5020 u78 78),Z621,Z621⟩,⟨(R u28 Z1409 28),(R (R Z5634 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2267 u12 12),Z7017,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3388⟩,⟨⟨Z879,Z5149,Z879,Z879⟩,⟨Z1735,Z5716,Z1735,Z1735⟩,⟨Z2453,Z7265,Z2453,Z2453⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z914,Z5192,Z914,Z914⟩,⟨Z1789,Z5760,Z1789,Z1789⟩,⟨(R u57 Z2512 57),Z7337,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4430 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1056,Z5417,Z1056,Z1056⟩,⟨Z1977,Z6715,Z1977,Z1977⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7601,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4969 u78 78),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1235,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2189,Z6892,Z2189,Z2189⟩,⟨(R u121 Z3056 121),(R Z7844 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5048 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5655 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7080 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,(R Z5249 u100 100),Z952,Z952⟩,⟨Z1825,Z5785,Z1825,Z1825⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7390 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z4554,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5445 u100 100),Z1103,Z1103⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6775,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2859 119),(R Z7658 u116 116),(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4989 u32 32) u78 78) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5604 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2221,Z6925,Z2221,Z2221⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨(R u71 Z749 71),Z5100,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1597,(R Z5678 u100 100),Z1597,Z1597⟩,⟨Z2404,Z7173,Z2404,Z2404⟩,Z3545⟩⟩,⟨⟨⟨Z87,Z3837,Z87,Z87⟩,⟨Z977,(R (R Z5327 u32 32) u96 96),Z977,Z977⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨(R u119 Z2651 119),(R Z7466 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4911 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5481,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z6825,Z2076,Z2076⟩,⟨Z2897,Z7727,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z587 76),(R Z5007 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1385,(R (R Z5621 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2241,Z6985,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u65 Z843 65),(R Z5127 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5701 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2437,(R Z7225 u116 116),Z2437,Z2437⟩,Z3591⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3884,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1002,(R Z5358 u100 100),Z1002,Z1002⟩,⟨(R Z1922 u69 69),Z5848,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2675,Z7513,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z392 1),(R Z4941 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,(R (R Z5511 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z6864,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7791,Z3018,Z3018⟩⟩,⟨⟨Z641,(R Z5029 u78 78),Z641,Z641⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R Z5638 u32 32) u96 96),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2274,Z7031,Z2274,Z2274⟩,Z3415⟩,⟨⟨Z891,Z5154,Z891,Z891⟩,⟨Z1755,Z5727,Z1755,Z1755⟩,⟨Z2461,Z7274,Z2461,Z2461⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z5221,Z924,Z924⟩,⟨Z1805,Z5766,Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z7362,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4446 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1067,(R (R Z5432 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z6732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2757 119),Z7614,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4975 u78 78),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6896,Z2198,Z2198⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z720 7),(R Z5054 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z5663 u100 100),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7121,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,Z5269,Z964,Z964⟩,⟨Z1829,Z5794,Z1829,Z1829⟩,⟨Z2596,Z7419,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z330 71),Z4598,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1110 94),Z5454,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2042,(R Z6791 u116 116),Z2042,Z2042⟩,⟨(R u119 Z2864 119),Z7682,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z531,(R (R Z4993 u78 78) u100 100),Z531,Z531⟩,⟨(R u94 Z1331 94),(R (R Z5609 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2226,Z6938,Z2226,Z2226⟩,(R u119 Z3257 119)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R Z5115 u32 32) u96 96) u100 100),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1602 u96 96),(R Z5686 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2423,Z7193,Z2423,Z2423⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5343 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1897,Z5828,Z1897,Z1897⟩,⟨(R u119 Z2657 119),Z7475,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4916 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5487,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z2081 u100 100),(R Z6837 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u119 Z2914 119),Z7771,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5012 u78 78),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1389 u92 92),(R (R Z5625 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2245,Z7001,Z2245,Z2245⟩,Z3373⟩,⟨⟨(R u65 Z851 65),(R Z5133 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5707 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2441,Z7243,Z2441,Z2441⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4058 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1019 u116 116),Z5366,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1928,Z5854,Z1928,Z1928⟩,⟨Z2679,(R Z7537 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z421 65),(R Z4950 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R (R Z5516 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2136,Z6874,Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7799,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5034 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5642 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2281 76),Z7055,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3427⟩,⟨⟨Z899,Z5163,Z899,Z899⟩,⟨(R Z1759 u100 100),Z5734,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2485,(R Z7285 u116 116),Z2485,Z2485⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z906,Z5176,Z906,Z906⟩,⟨(R Z1764 u100 100),Z5750,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2502 u110 110),Z7299,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z269,(R (R Z4262 u32 32) u96 96),Z269,Z269⟩,⟨Z1032,Z5390,Z1032,Z1032⟩,⟨Z1957,Z5860,Z1957,Z1957⟩,⟨Z2684,Z7561,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z430 65),(R Z4957 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1227,Z5547,Z1227,Z1227⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,⟨(R u57 Z3033 57),(R Z7815 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u46 Z656 46),(R Z5039 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u94 Z1478 94),(R (R Z5647 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u46 Z2304 46),Z7064,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R Z5240 u32 32) u96 96),Z941,Z941⟩,⟨Z1817,Z5772,Z1817,Z1817⟩,⟨(R u121 Z2550 121),Z7373,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4466 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1075 u69 69),(R (R Z5437 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2012 71),Z6757,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2852 119),(R Z7630 u116 116),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4982 u32 32) u78 78) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6905,Z2212,Z2212⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z736 71),(R (R Z5075 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1576 u32 32),(R Z5669 u100 100),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7142,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,Z5296,Z970,Z970⟩,⟨Z1834,Z5805,Z1834,Z1834⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7453,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4904 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),Z5471,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2055,Z6807,Z2055,Z2055⟩,⟨(R u119 Z2872 119),(R Z7703 u116 116),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5000 u78 78) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1349 28),(R (R Z5614 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z6955,Z2234,Z2234⟩,Z3326⟩,⟨⟨(R u76 Z802 76),(R (R Z5120 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1663 1),(R Z5693 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z7204,Z2429,Z2429⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z986,(R (R Z5348 u32 32) u96 96),Z986,Z986⟩,⟨Z1903,Z5837,Z1903,Z1903⟩,⟨Z2668,Z7490,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),(R Z4926 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5501,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u57 Z2095 57),Z6853,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z7778,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z609,(R Z5017 u78 78),Z609,Z609⟩,⟨(R u28 Z1396 28),(R (R Z5631 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2254,Z7009,Z2254,Z2254⟩,Z3384⟩,⟨⟨Z864,Z5142,Z864,Z864⟩,⟨Z1726,Z5712,Z1726,Z1726⟩,⟨Z2450,Z7261,Z2450,Z2450⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z5184,Z911,Z911⟩,⟨Z1779,Z5755,Z1779,Z1779⟩,⟨(R (R Z2506 u110 110) u128 128),Z7328,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z292,Z4342,Z292,Z292⟩,⟨Z1050,Z5407,Z1050,Z1050⟩,⟨(R (R Z1974 u110 110) u118 118),Z5869,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2692,(R Z7586 u116 116),Z2692,Z2692⟩⟩,⟨⟨(R Z461 u12 12),(R Z4962 u78 78),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1232 u96 96),Z5570,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2186 u122 122),Z6888,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3047 121),(R Z7828 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z705,(R Z5044 u78 78),Z705,Z705⟩,⟨Z1485,(R (R Z5651 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2336,Z7074,Z2336,Z2336⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z947,(R (R Z5245 u32 32) u96 96),Z947,Z947⟩,⟨Z1822,Z5779,Z1822,Z1822⟩,⟨Z2570,(R Z7381 u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z319 71),(R Z4494 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5441 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6764,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2856 119),Z7652,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z519,(R (R (R Z4986 u32 32) u78 78) u96 96),Z519,Z519⟩,⟨Z1282,(R (R Z5601 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2217,Z6919,Z2217,Z2217⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z745 71),(R (R Z5089 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,(R Z5673 u100 100),Z1591,Z1591⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7158,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R (R Z5314 u32 32) u96 96),Z974,Z974⟩,⟨Z1838,Z5816,Z1838,Z1838⟩,⟨(R Z2635 u55 55),(R Z7459 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4908 u32 32) u78 78) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5476,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z6815,Z2070,Z2070⟩,⟨(R u119 Z2876 119),Z7719,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u76 Z581 76),(R Z5004 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,(R (R Z5618 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2238,Z6978,Z2238,Z2238⟩,Z3351⟩,⟨⟨(R u1 Z817 1),(R (R Z5124 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5698 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z7215,Z2433,Z2433⟩,Z3585⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u28 Z990 28),(R Z5353 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1919 u69 69),Z5842,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2672,Z7503,Z2672,Z2672⟩⟩,⟨⟨Z386,(R Z4935 u78 78),Z386,Z386⟩,⟨Z1198,Z5508,Z1198,Z1198⟩,⟨(R u121 Z2119 121),Z6859,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7784,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,(R Z5021 u78 78),Z625,Z625⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R Z5635 u32 32) u96 96),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2269,Z7018,Z2269,Z2269⟩,Z3390⟩,⟨⟨Z882,Z5150,Z882,Z882⟩,⟨Z1743,Z5717,Z1743,Z1743⟩,⟨Z2454,Z7267,Z2454,Z2454⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R (R Z5195 u32 32) u96 96),Z915,Z915⟩,⟨Z1790,Z5761,Z1790,Z1790⟩,⟨(R u57 Z2518 57),Z7339,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4434 u32 32) u96 96),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1058,(R (R Z5418 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6716,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7603 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4971 u78 78),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6893,Z2193,Z2193⟩,⟨(R u121 Z3057 121),(R Z7849 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5049 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5656 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7093 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3792,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R Z5256 u100 100),Z954,Z954⟩,⟨Z1826,Z5786,Z1826,Z1826⟩,⟨(R Z2584 u58 58),Z7392,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z4586,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1104 94),(R Z5446 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2030,(R Z6777 u116 116),Z2030,Z2030⟩,⟨(R u119 Z2860 119),(R Z7665 u116 116),(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4990 u32 32) u78 78) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u94 Z1319 94),(R (R Z5605 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2222,Z6928,Z2222,Z2222⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z751 71),(R (R Z5102 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1598,(R Z5679 u100 100),Z1598,Z1598⟩,⟨Z2407,Z7179,Z2407,Z2407⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1879,Z5821,Z1879,Z1879⟩,⟨(R u119 Z2652 119),Z7469,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4913 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5482,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),(R Z6827 u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),(R Z7728 u116 116),(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5008 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1386,(R (R Z5622 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2242,Z6987,Z2242,Z2242⟩,Z3357⟩,⟨⟨(R u65 Z845 65),(R Z5128 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5702 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,Z7227,Z2438,Z2438⟩,Z3593⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3885,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1008,(R Z5360 u100 100),Z1008,Z1008⟩,⟨(R Z1923 u69 69),Z5850,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2676,Z7518,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z398 1),(R Z4945 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),Z6865,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R Z7792 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z644,(R Z5030 u78 78),Z644,Z644⟩,⟨Z1447,(R (R Z5639 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u76 Z2275 76),(R Z7032 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3422⟩,⟨⟨Z892,Z5155,Z892,Z892⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨Z2463,Z7275,Z2463,Z2463⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5222 u32 32) u96 96),Z926,Z926⟩,⟨(R Z1813 u100 100),Z5768,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2542 121),Z7366,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4450 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1070 u69 69),(R (R Z5433 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),Z6733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2758 119),Z7615,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4977 u78 78),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2200,Z6897,Z2200,Z2200⟩,Z3069⟩,⟨⟨(R u7 Z722 7),(R Z5056 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,(R Z5664 u100 100),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7126 u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z966,Z5272,Z966,Z966⟩,⟨Z1830,Z5796,Z1830,Z1830⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7421 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4602,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1113 94),Z5456,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2047,Z6793,Z2047,Z2047⟩,⟨(R u119 Z2865 119),(R Z7683 u116 116),(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨Z535,(R (R Z4994 u78 78) u100 100),Z535,Z535⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5610 u32 32) u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2228,Z6939,Z2228,Z2228⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z780 u12 12),(R (R Z5116 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1603 u96 96),(R Z5688 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2425,Z7198,Z2425,Z2425⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R Z5344 u32 32) u96 96),Z982,Z982⟩,⟨Z1898,Z5831,Z1898,Z1898⟩,⟨(R u119 Z2658 119),(R Z7477 u116 116),(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4918 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5488,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),Z6848,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7772,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5013 u78 78),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1390 u92 92),(R (R Z5626 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2247,Z7002,Z2247,Z2247⟩,Z3375⟩,⟨⟨(R u65 Z853 65),(R Z5135 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,Z5708,Z1706,Z1706⟩,⟨Z2443,Z7244,Z2443,Z2443⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4070 u32 32) u78 78) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5376,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨Z2680,(R Z7544 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4953 u32 32) u78 78) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1215,(R (R Z5517 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u46 Z2141 46),(R Z6876 u116 116),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3029 57),(R Z7801 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5035 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5643 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u76 Z2284 76),Z7059,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3428⟩,⟨⟨Z902,Z5165,Z902,Z902⟩,⟨(R Z1760 u100 100),Z5736,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2487,Z7287,Z2487,Z2487⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37280 ok37280)
