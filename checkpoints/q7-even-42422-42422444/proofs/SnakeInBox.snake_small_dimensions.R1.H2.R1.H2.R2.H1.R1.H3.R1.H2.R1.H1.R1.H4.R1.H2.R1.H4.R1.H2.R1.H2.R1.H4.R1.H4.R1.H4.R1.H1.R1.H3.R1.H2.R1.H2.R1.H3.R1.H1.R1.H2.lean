import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643424267) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 1035944469373550632) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 126458871152742) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 6789149493632830849036) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 136352864723016) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 1008922876306948140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085524113) (lf 136354475966548) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195173) (lf 7674638249566820237332) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 7822194192156302082076) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 136354072313908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765570287405265141786) (lf 7305577260705321746440) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375445) (lf 6789122479731647971354) (lf 3375445) (lf 3375445))) (node (node (lf 120409073885339) (lf 123156845396008) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 17047683126) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 8191183105831576469512) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 954848892238331932) (lf 7231952430489609371686) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1204363) (lf 128649974431751) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 128657893703720) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478159274122) (lf 7896161336625625464904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204310388927) (lf 6124994653782087483412) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112711552835717) (lf 981902375839809622) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 109955995058228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 1117018066275565654) (lf 14698602707) (lf 14698602707)) (node (lf 3457325) (lf 6272586621870053474326) (lf 3457325) (lf 3457325))) (node (node (lf 46732801187861) (lf 900805692213346332) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 123157785034806) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 675614716802023432) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342687) (lf 6789149504627947126816) (lf 3342687) (lf 3342687))) (node (node (lf 10805813403) (lf 128649974415400) (lf 10805813403) (lf 10805813403)) (node (lf 117111478853765) (lf 1117004870256787514) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711983305) (lf 1071931485487562760) (lf 16711983305) (lf 16711983305)) (node (lf 9328574504) (lf 7453277332776530870314) (lf 9328574504) (lf 9328574504)))) (node (node (node (lf 9463472261) (lf 136351924568075) (lf 9463472261) (lf 9463472261)) (node (lf 95668720124038) (lf 123156845461548) (lf 95668720124038) (lf 95668720124038)) (node (lf 112713499443340) (lf 8412697192288196706376) (lf 112713499443340) (lf 112713499443340)) (node (lf 3211529) (lf 6051252713483388846100) (lf 3211529) (lf 3211529))) (node (node (lf 1302667) (lf 16644833415) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 117660629778484) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 17047683296) (lf 117112082825364) (lf 117112082825364)) (node (lf 3391803) (lf 7674593214670058078230) (lf 3391803) (lf 3391803))) (node (node (lf 117658348609670) (lf 7527172387765978988572) (lf 117658348609670) (lf 117658348609670)) (node (lf 140200686117039) (lf 1035937872303685686) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101313232) (lf 6493992579054663139336) (lf 15101313232) (lf 15101313232)) (node (lf 3539307) (lf 7305658340891777351716) (lf 3539307) (lf 3539307))) (node (node (lf 6375596055) (lf 963872580610506792) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 981894682815184968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139946) (lf 8781316788803793485836) (lf 130857656139946) (lf 130857656139946)) (node (lf 16643325963) (lf 7305793459875714990136) (lf 16643325963) (lf 16643325963)))) (node (node (node (lf 1237127) (lf 16644571143) (lf 1237127) (lf 1237127)) (node (lf 10920724715757726105608) (lf 963875884916981804) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040730831) (lf 139654621364296) (lf 16040730831) (lf 16040730831)) (node (lf 3490073) (lf 7674584206371291693076) (lf 3490073) (lf 3490073))) (node (node (lf 3288473609) (lf 774704900767809564) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 139651399090228) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 6493884492663606050824) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293511) (lf 8781478923887937257494) (lf 3293511) (lf 3293511))) (node (node (lf 5973155861) (lf 1117010365801742364) (lf 5973155861) (lf 5973155861)) (node (lf 12953526433) (lf 136353803845686) (lf 12953526433) (lf 12953526433)) (node (lf 8634112179769926238370) (lf 747672310840082440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3219847) (lf 8781478931584518651940) (lf 3219847) (lf 3219847))) (node (node (lf 123705863954589) (lf 1026930672914726952) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 1053958873923010644) (lf 48933166964745) (lf 48933166964745)) (node (lf 9372022478413690945710) (lf 7231817308207136849932) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 12885327883) (lf 936857580050448454) (lf 12885327883) (lf 12885327883))))) (node (node (node (node (lf 286731) (lf 12886007862) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 981902372551442472) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 136354744238180) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 7305703363693911605260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 136353132675083) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 8486466138791496826924) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322158224) (lf 1117019165652992084) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260711) (lf 828743701202665492) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 8633850931400998748188) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 16644833332) (lf 3825655849) (lf 3825655849)) (node (lf 122060489244874) (lf 8191020976244990836744) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490133) (lf 720660608680460314) (lf 3490133) (lf 3490133))) (node (node (lf 8043492070650799079562) (lf 139649519812648) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 981890284366020666) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 7305793433487435923464) (lf 15504007335) (lf 15504007335)) (node (lf 1026906486276390940) (lf 828753596807315494) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1597587) (lf 16644104246) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 136354743484456) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 8486457146985404858440) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204243140798) (lf 7010438369321756573716) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7527046286980976582794) (lf 1035945571099918422) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 125351036895284) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 139654621478998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211569) (lf 6789122477532624715798) (lf 3211569) (lf 3211569))) (node (node (lf 116558702747794) (lf 1053928081825644572) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 116561118134326) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862815) (lf 693629115311538184) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424613) (lf 7674638256163890004000) (lf 3424613) (lf 3424613))) (node (node (lf 10805813389) (lf 12885344296) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182341) (lf 1117012566838296634) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644882632) (lf 6051198665889813790732) (lf 16644882632) (lf 16644882632)) (node (lf 109960223064104) (lf 7453313364872084783152) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 10000375941) (lf 109964048785480) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 900814488306368556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 1026943873765376072) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 7010483405318030360596) (lf 3244301) (lf 3244301))) (node (node (lf 1433735) (lf 1035953267681312868) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 128655746220084) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1144042963514245220) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522875) (lf 765694405930991638) (lf 3522875) (lf 3522875))) (node (node (lf 5972877333) (lf 1008916278163341340) (lf 5972877333) (lf 5972877333)) (node (lf 864796144299262110) (lf 123158993141814) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101198496) (lf 7305649318299359805448) (lf 15101198496) (lf 15101198496)) (node (lf 3342703) (lf 6789167521225479897124) (lf 3342703) (lf 3342703))) (node (node (lf 12819112095) (lf 116561118134312) (lf 12819112095) (lf 12819112095)) (node (lf 127008023044291) (lf 1053952276853243976) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 6272568601973985820684) (lf 1957999) (lf 1957999)) (node (lf 105564659351563) (lf 891813887195267128) (lf 105564659351563) (lf 105564659351563)))) (node (node (node (lf 2751602697) (lf 17047224455) (lf 2751602697) (lf 2751602697)) (node (lf 58826892337187) (lf 139650863038508) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972615) (lf 1035951073288568908) (lf 14966972615) (lf 14966972615)) (node (lf 3277083) (lf 7010510426915794632724) (lf 3277083) (lf 3277083))) (node (node (lf 5436219409) (lf 918820090991149084) (lf 5436219409) (lf 5436219409)) (node (lf 102266595197074) (lf 123159530078260) (lf 102266595197074) (lf 102266595197074)) (node (lf 1108003719927611542) (lf 7674476113383164837896) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162443) (lf 7453367393773962166294) (lf 3162443) (lf 3162443))) (node (node (lf 5973155849) (lf 1117018062383251484) (lf 5973155849) (lf 5973155849)) (node (lf 1597507) (lf 125359358771254) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 765686709349597192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 16644104203) (lf 7674737337554715590692) (lf 16644104203) (lf 16644104203))) (node (node (lf 123708011454609) (lf 954875276826345512) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852041) (lf 123159665180758) (lf 48933703852041) (lf 48933703852041)) (node (lf 663601) (lf 693631314334793740) (lf 663601) (lf 663601)) (lf 116557561364532)))) (node (node (node (node (lf 1106053) (lf 116557561364534) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 136353803845672) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 17047683264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 8781532961585907662860) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143965709) (lf 123159530496084) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351106279510458404) (lf 1026943871886327852) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107603027) (lf 139654621462612) (lf 6107603027) (lf 6107603027)) (node (lf 3408169) (lf 7674728321559367811092) (lf 3408169) (lf 3408169))) (node (node (lf 14161207443) (lf 900805692213329948) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 1053968763756265524) (lf 16644571321) (lf 16644571321)) (node (lf 999919527894007962) (lf 6124994647185017716744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440987) (lf 7305658335394219212826) (lf 3440987) (lf 3440987))) (node (node (lf 18143888236565) (lf 109955995041832) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 7822320309438543102010) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959)) (node (lf 136349911965724) (lf 7674728331454972461094) (lf 136349911965724) (lf 136349911965724)))) (node (node (node (lf 872488965) (lf 918836587893719098) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 136355146186792) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495237412451287052) (lf 8043744296414825070664) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 139652339163222) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 900822184887795764) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 1117021365078933594) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3424565) (lf 6272631657866327261206) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 1144016570402947100) (lf 1237015) (lf 1237015)) (node (lf 1532061) (lf 16644571190) (lf 1532061) (lf 1532061)) (node (lf 140202699579599) (lf 6789122469836043321352) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359079) (lf 7305766425083811184672) (lf 3359079) (lf 3359079))) (node (node (lf 2214846491) (lf 117653515976744) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 1117018064396517434) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098570) (lf 6789068428839538032652) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 117657073008680) (lf 7305793455477668479024) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 13221666949) (lf 117660630179926) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 1053936877918666796) (lf 31339370061863) (lf 31339370061863)) (node (lf 6375989323) (lf 139653010751560) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 720657310145576980) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 136354878021734) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 954873077803057204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 139654621642858) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178821) (lf 7305703369191469744150) (lf 3178821) (lf 3178821))) (node (node (lf 3825393673) (lf 7822338307344378200092) (lf 3825393673) (lf 3825393673)) (node (lf 1144019321196232862) (lf 963886874261880886) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7181492323) (lf 8191093033839028895752) (lf 7181492323) (lf 7181492323)) (node (lf 3359091) (lf 7231916400593078714404) (lf 3359091) (lf 3359091))) (node (node (lf 14966579355) (lf 125357211287592) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489772093574) (lf 963882483328925772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140203773485263) (lf 7674521151578461880332) (lf 140203773485263) (lf 140203773485263)) (node (lf 136350984929291) (lf 8781587028970692018232) (lf 136350984929291) (lf 136350984929291)))) (node (node (node (lf 79174032212100) (lf 963880280480464968) (lf 79174032212100) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 1008916279237083180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448841) (lf 1008923978502946900) (lf 5436448841) (lf 5436448841)) (node (lf 3440925) (lf 7674593213570546450452) (lf 3440925) (lf 3440925))) (node (node (lf 14026940557) (lf 123155771621404) (lf 14026940557) (lf 14026940557)) (node (lf 1387137825643986964) (lf 136353669611572) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401673) (lf 5903624711100845686792) (lf 5973401673) (lf 5973401673)) (node (lf 3342667) (lf 891795195497594902) (lf 3342667) (lf 3342667))) (node (node (lf 1269787) (lf 94561490010152) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1053967664244621366) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 7453277314084833198088) (lf 15369789605) (lf 15369789605)) (node (lf 85770967089180) (lf 999889283538681892) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 1008911880453079184) (lf 1026932871938015272) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 110514274869385) (lf 136353804714070) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 6789122472035066576908) (lf 811091) (lf 811091)) (lf 119856096297012)))) (node (node (node (node (lf 1597573) (lf 15033491510) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 1053962166686400552) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 8486421118188385828936) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781975) (lf 8781650055176219508748) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 136353670062164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 1117019162968637484) (lf 11611234469) (lf 11611234469)) (node (lf 14430150867) (lf 1035951073959657558) (lf 14430150867) (lf 14430150867)) (node (lf 3260715) (lf 7674755343157132083220) (lf 3260715) (lf 3260715))) (node (node (lf 1220629) (lf 1035913683047710748) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 139653681070132) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 7010438362724686807048) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211615) (lf 6125057710773940551712) (lf 3211615) (lf 3211615))) (node (node (lf 1279039888305635348) (lf 119852807651368) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182403) (lf 8412616119798322495546) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 909801897425715208) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9060122664) (lf 909818390100131878) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 2483134469) (lf 981886982677020730) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 105564659417132) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 8634040106774604464200) (lf 114912724033677) (lf 114912724033677)) (node (lf 3482023) (lf 7231817312605183361044) (lf 3482023) (lf 3482023))) (node (node (lf 1187975) (lf 136354072715354) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 136351924568116) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 139653279383652) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359031) (lf 6494001593950499291158) (lf 3359031) (lf 3359031))) (node (node (lf 84023517546408279781031942) (lf 981890282352754716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565599924380) (lf 963880277192015926) (lf 105565599924380) (lf 105565599924380)) (node (lf 9371954918371161194654) (lf 720650713075810312) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3391851) (lf 936836689329520672) (lf 3391851) (lf 3391851))) (node (node (lf 2080595991) (lf 128649974431784) (lf 2080595991) (lf 2080595991)) (node (lf 47834058006599) (lf 139654621249594) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 7453151215494289850380) (lf 131407411962059) (lf 131407411962059)) (node (lf 125351036780555) (lf 891809489148756016) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 188423) (lf 15033958535) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 1008908582655574060) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1117019164847685704) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 6789140490831622602772) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 136355146457194) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 1026930672914726964) (lf 105564995960976) (lf 105564995960976)) (node (lf 122609976631447) (lf 5903588682303826657288) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162439) (lf 7305739397988488773654) (lf 3162439) (lf 3162439))) (node (node (lf 3825475605) (lf 1117009266290098204) (lf 3825475605) (lf 3825475605)) (node (lf 106115691389105) (lf 123159664312374) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 7010510420318724866056) (lf 15369789603) (lf 15369789603)) (node (lf 3539315) (lf 792723700276658212) (lf 3539315) (lf 3539315))) (node (node (lf 1318945) (lf 954873077803057192) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 981901279884951636) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712696983758) (lf 6125012663782550487052) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 9060139060) (lf 7674737355146901635140) (lf 9060139060) (lf 9060139060)))) (node (node (node (lf 109960827576454) (lf 1026930675263766600) (lf 109960827576454) (lf 109960827576454)) (node (lf 129204227498147) (lf 1117002670293975084) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085573321) (lf 1117012568583127124) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178785) (lf 765693306419363860) (lf 3178785) (lf 3178785))) (node (node (lf 11879587985) (lf 139648446038044) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 1053959967663112244) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275530) (lf 6493920521460625080328) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211601) (lf 999881586957287446) (lf 3211601) (lf 3211601))) (node (node (lf 50031738724379) (lf 900814488306286632) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 136354877718582) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (node (lf 837755301926486044) (lf 6789194543922755797030) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 2885984291) (lf 963886874261880872) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 1035947773948379226) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 720652912099065868) (lf 2023651) (lf 2023651)) (lf 126453166161972))))) (node (node (node (node (node (lf 286725) (lf 16644137012) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1053958868151468072) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 128657894408298) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 6789167508031340363788) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 136352864755784) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 1117009267363840044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1008921229322191048) (lf 139653010849876) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162407) (lf 792714904183635988) (lf 3162407) (lf 3162407))) (node (node (lf 1812127763) (lf 7895981168451274506268) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 125359358771252) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 7453151213295266594824) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391829) (lf 7231844337501482516506) (lf 3391829) (lf 3391829))) (node (node (lf 120409073901723) (lf 1026915279751708712) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 900825491073204282) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 8781478916191355863048) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 963856091493089308) (lf 7305739406784581795878) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1335435) (lf 128651921014838) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 16644833320) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 8043735289215570313288) (lf 1679437) (lf 1679437)) (node (lf 140203773386943) (lf 6272568606372032331796) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6346382602072256233604) (lf 123159664713814) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 116553870131252) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1117019165787209814) (lf 14430134467) (lf 14430134467)) (node (lf 3506477) (lf 693636811892932630) (lf 3506477) (lf 3506477))) (node (node (lf 117108525670547) (lf 954848888547098652) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819325099) (lf 1053944574500094006) (lf 12819325099) (lf 12819325099)) (node (lf 140202833862875) (lf 8191029983444245594120) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 747685504979615776) (lf 3514795) (lf 3514795))) (node (node (lf 10537361557) (lf 16643424296) (lf 10537361557) (lf 10537361557)) (node (lf 125908377247941) (lf 1117009268303364154) (lf 125908377247941) (lf 125908377247941)) (node (lf 136354878750920) (lf 5534689831825006821388) (lf 136354878750920) (lf 136354878750920)) (node (lf 102263909990440) (lf 792726998811541546) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 10000343173) (lf 136351925231674) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 136350984994860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968211596) (lf 8486484168583169130568) (lf 114362968211596) (lf 114362968211596)) (node (lf 3227913) (lf 6125039689778361270292) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 16644833419) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 119859653066804) (lf 12819226791) (lf 12819226791)) (node (lf 14295793812) (lf 8634112179761805312100) (lf 14295793812) (lf 14295793812)) (node (lf 3440955) (lf 747680007421476886) (lf 3440955) (lf 3440955))) (node (node (lf 2214780949) (lf 7822320292945868685340) (lf 2214780949) (lf 2214780949)) (node (lf 140200686117023) (lf 1053952271081603126) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101313184) (lf 6789140484234552836104) (lf 15101313184) (lf 15101313184)) (node (lf 3260783) (lf 7453232293481722200100) (lf 3260783) (lf 3260783))) (node (node (lf 6375858207) (lf 123157785034792) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 123158725656648) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857655943338) (lf 5682272791614206427148) (lf 130857655943338) (lf 130857655943338)) (node (lf 94567060111404) (lf 882806687940509752) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 1368199) (lf 16644571271) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145800) (lf 981890283426496556) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893198023) (lf 1117009269511323724) (lf 13893198023) (lf 13893198023)) (node (lf 3522841) (lf 738671708655091732) (lf 3522841) (lf 3522841))) (node (node (lf 5435957257) (lf 85765396955164) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 954875276826345524) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951430) (lf 7231754255613330292744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3342663) (lf 7305766419586253045782) (lf 3342663) (lf 3342663))) (node (node (lf 3825475593) (lf 1144031963565965340) (lf 3825475593) (lf 3825475593)) (node (lf 12953460897) (lf 139652338729014) (lf 12953460897) (lf 12953460897)) (node (lf 1876069) (lf 8191102041038283653128) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 855774095059959844) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454623) (lf 1035937872303685672) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852101) (lf 136353670496340) (lf 48933703852101) (lf 48933703852101)) (node (lf 909393) (lf 7305604284502109274124) (lf 909393) (lf 909393)) (node (lf 109960223064116) (lf 8191291226307494019142) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 548875) (lf 109960223064118) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 123159664312360) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 136354878455910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 792710506137124876) (lf 7986798647) (lf 7986798647))) (node (node (lf 1400971) (lf 136353133191244) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1117010366875484204) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 1144040763417215060) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3309863) (lf 855765298966937620) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 1116987276057215004) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 17047486516) (lf 3825639465) (lf 3825639465)) (node (lf 122060489244826) (lf 5682272789415183171592) (lf 122060489244826) (lf 122060489244826)) (node (lf 3539285) (lf 6493992588950267789338) (lf 3539285) (lf 3539285))) (node (node (lf 8043618172539944263818) (lf 3624304680) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042086981) (lf 123158188736570) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 7453367386077380771848) (lf 16577847527) (lf 16577847527)) (node (lf 1035913685531148316) (lf 8191183122324250886182) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1597603) (lf 16644137014) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 139653278367784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 8634031099575349706824) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203706269886) (lf 7305586274501646270484) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7527046286980775231620) (lf 1035945571368353878) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 128649974431796) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1026943874973335642) (lf 1744981) (lf 1744981)) (node (lf 3309873) (lf 7674566193072293806102) (lf 3309873) (lf 3309873))) (node (node (lf 116558232961156) (lf 136349911269404) (lf 116558232961156) (lf 116558232961156)) (node (lf 855786745484361882) (lf 117660629778486) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245099727) (lf 6051252706886319079432) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457381) (lf 792721501253402656) (lf 3457381) (lf 3457381))) (node (node (lf 10537312397) (lf 109955995058216) (lf 10537312397) (lf 10537312397)) (node (lf 8412670172896167502018) (lf 1026943872825851962) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16644866248) (lf 6124985642184786214924) (lf 16644866248) (lf 16644866248)) (node (lf 116557292929064) (lf 7674674293757002055728) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 11074117765) (lf 109964048818248) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 963864884029079596) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 1035951073020133448) (lf 6376005711) (lf 6376005711)) (node (lf 3260685) (lf 7231844334202947633172) (lf 3260685) (lf 3260685))) (node (node (lf 1695879) (lf 136354743771236) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 16644571188) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775720983) (lf 139654621593700) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277119) (lf 8781415873493153955862) (lf 3277119) (lf 3277119))) (node (node (lf 2214780937) (lf 8412616103305648078876) (lf 2214780937) (lf 2214780937)) (node (lf 1144019871287689390) (lf 1035940071326974006) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1859683) (lf 7453223270889304653832) (lf 1859683) (lf 1859683)) (node (lf 3408241) (lf 765702102512386084) (lf 3408241) (lf 3408241))) (node (node (lf 14966595743) (lf 117660629778472) (lf 14966595743) (lf 14966595743)) (node (lf 7896134315035445444742) (lf 136352865189960) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960551) (lf 6493929530858903093260) (lf 7449960551) (lf 7449960551)) (node (lf 963864884028997643) (lf 8781541992974418231352) (lf 963864884028997643) (lf 963864884028997643)))) (node (node (node (lf 4899086345) (lf 17047224331) (lf 4899086345) (lf 4899086345)) (node (lf 58827831877675) (lf 7822320301741961707564) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1117018065604477004) (lf 16040714439) (lf 16040714439)) (node (lf 3293467) (lf 7231871355800711905300) (lf 3293467) (lf 3293467))) (node (node (lf 9731940489) (lf 954848888546983964) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112869924) (lf 1026937269984591924) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1108007568553853078) (lf 630578720528236552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195211) (lf 7674728322658879438870) (lf 3195211) (lf 3195211))) (node (node (lf 10330428900450144256008) (lf 1117019161894895644) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 4765294659) (lf 126458870415414) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 6789194527430081380360) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 85771235426332) (lf 891802892078989348) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 864779649745649808) (lf 963882476215304232) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12101460473106039078920) (lf 1026938375670366294) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 202317522141232) (lf 6051252709085342334988) (lf 202317522141232) (lf 202317522141232)) (lf 117656804573236)))) (node (node (node (node (lf 1138821) (lf 117656804573238) (lf 1138821) (lf 1138821)) (node (lf 55528357404707) (lf 139652338729000) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416455883) (lf 7822338331533634011208) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130775) (lf 891789697939456012) (lf 16712130775) (lf 16712130775))) (node (node (lf 42333143932933) (lf 1035944471588290644) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351106279510458380) (lf 136354475638828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 1117012568717344854) (lf 6107619411) (lf 6107619411)) (node (lf 3424553) (lf 882786896731209748) (lf 3424553) (lf 3424553))) (node (node (lf 12013756563) (lf 963856087936040988) (lf 12013756563) (lf 12013756563)) (node (lf 2031801) (lf 136354877718580) (lf 2031801) (lf 2031801)) (node (lf 1826911) (lf 6272568599774962565128) (lf 1826911) (lf 1826911)) (node (lf 3473755) (lf 6789167515727921758234) (lf 3473755) (lf 3473755))) (node (node (lf 18143888236557) (lf 112155286732840) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 7896107285733515526202) (lf 125907571876035) (lf 125907571876035)) (node (lf 15503777959) (lf 891787498916200456) (lf 15503777959) (lf 15503777959)) (node (lf 139648446849052) (lf 882796792335859750) (lf 139648446849052) (lf 139648446849052)))) (node (node (node (lf 2483101701) (lf 954865384912748602) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 139653681070120) (lf 1368103) (lf 1368103)) (node (lf 1495239061920055308) (lf 1008923977697640520) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3195139) (lf 6125012668180596998164) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 123159933182042) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 954865381221548084) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 139654621511770) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3473717) (lf 6493992586751244533782) (lf 3473717) (lf 3473717))) (node (node (lf 5838659603) (lf 900825489059938332) (lf 5838659603) (lf 5838659603)) (node (lf 1581229) (lf 17047224374) (lf 1581229) (lf 1581229)) (node (lf 140202699579551) (lf 7231844327605877866504) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408231) (lf 7305793446681575456800) (lf 3408231) (lf 3408231))) (node (node (lf 2214846487) (lf 15032827944) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1144039662160740410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 7010429357724455305228) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 119856096297000) (lf 7453367408067613327408) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 13221798021) (lf 117660630212694) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 136350985011244) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 8634103157169387765832) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 6125057704176870785044) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 139653412872294) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 963880277192015924) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511405016791359471638) (lf 5460866824533992112136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195205) (lf 7674638250666331865110) (lf 3195205) (lf 3195205))) (node (node (lf 5972877321) (lf 1117004868243521564) (lf 5972877321) (lf 5972877321)) (node (lf 12953575609) (lf 123159530078262) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779)) (node (lf 3391859) (lf 7305703376888051138596) (lf 3391859) (lf 3391859))) (node (node (lf 12819095703) (lf 16644571176) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489704943750) (lf 123158994092108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773485231) (lf 675616915825278988) (lf 140203773485231) (lf 140203773485231)) (node (lf 136350985707564) (lf 999900278654959672) (lf 136350985707564) (lf 136350985707564)))) (node (node (node (lf 900799099506311300) (lf 981894678989979720) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 8412616112101741101100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 8486466160781729382484) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3473693) (lf 747678907909849108) (lf 3473693) (lf 3473693))) (node (node (lf 10805715081) (lf 1026906483658653724) (lf 10805715081) (lf 10805715081)) (node (lf 1387139475112755220) (lf 139652204494900) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5973385289) (lf 6051198663690790535176) (lf 5973385289) (lf 5973385289)) (node (lf 3457357) (lf 7674755344256643710998) (lf 3457357) (lf 3457357))) (node (node (lf 32437673631771) (lf 94561624227880) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 136354743484470) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 7674638242969750470664) (lf 125909316706469) (lf 125909316706469)) (node (lf 85771235524636) (lf 1071946878650351652) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 1008911880453062800) (lf 1035940071326973992) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027399367) (lf 139652339597398) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 7231844329804901122060) (lf 811059) (lf 811059)) (lf 15033491508)))) (node (node (node (node (lf 1204359) (lf 15033524278) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 136354072313896) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 8633995070778330677320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130745) (lf 5682272796012252938260) (lf 16712130745) (lf 16712130745))) (node (node (lf 81000834017446539126980612) (lf 139652204912724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1117021361991925804) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 136354475982934) (lf 14698586323) (lf 14698586323)) (node (lf 3309867) (lf 936830092259754004) (lf 3309867) (lf 3309867))) (node (node (lf 3557007381) (lf 1053928081825628188) (lf 3557007381) (lf 3557007381)) (node (lf 34638576050203) (lf 17047683124) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102153994270) (lf 7231799291609604079624) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244383) (lf 6493992592248802672672) (lf 3244383) (lf 3244383))) (node (node (lf 1279038238836817932) (lf 15032811560) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 8486403096093294919738) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999717) (lf 936823495189987336) (lf 16711999717) (lf 16711999717)) (node (lf 3489988619) (lf 936839987864404006) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 4630618117) (lf 123157785665594) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 900814488306352172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968260804) (lf 1117010368754532424) (lf 114362968260804) (lf 114362968260804)) (node (lf 3514795) (lf 7305604288900155785236) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 139652607598682) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 139650459451444) (lf 16040468655) (lf 16040468655)) (node (lf 14295908548) (lf 136354878718054) (lf 14295908548) (lf 14295908548)) (node (lf 3408183) (lf 6789149499130388987926) (lf 3408183) (lf 3408183))) (node (node (lf 86871553228934) (lf 123158188490780) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 981894675969933366) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 8191075019440519381000) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3441003) (lf 999887084515426336) (lf 3441003) (lf 3441003))) (node (node (lf 4228112411) (lf 16643440680) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 918844288031883336) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 7674512144379207122956) (lf 131407411962027) (lf 131407411962027)) (node (lf 125353654517800) (lf 909823887658270768) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 319495) (lf 15033958411) (lf 319495) (lf 319495)) (node (lf 31338833158153) (lf 1116994973712465964) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448523) (lf 1144040762611908680) (lf 14027448523) (lf 14027448523)) (node (lf 3326223) (lf 7010501419716539875348) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 139653681340522) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944592) (lf 1035937872303685684) (lf 105564995944592) (lf 105564995944592)) (node (lf 118211661586583) (lf 6051162634893771505672) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211591) (lf 7674674279463350894614) (lf 3211591) (lf 3211591))) (node (node (lf 5972959253) (lf 1144030864054321180) (lf 5972959253) (lf 5972959253)) (node (lf 106115691389089) (lf 1026938369496236086) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 7231871349203642138632) (lf 15772475619) (lf 15772475619)) (node (lf 3252619) (lf 8191147092427720228900) (lf 3252619) (lf 3252619))) (node (node (lf 2214846493) (lf 963880277192015912) (lf 2214846493) (lf 2214846493)) (node (lf 40136939708425) (lf 123159530963028) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 6272586616372495335436) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 9328574516) (lf 891820484265033796) (lf 9328574516) (lf 9328574516)))) (node (node (node (lf 109960827576452) (lf 1026930675532202056) (lf 109960827576452) (lf 109960827576452)) (node (lf 129205167038635) (lf 1144024268058198060) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556937) (lf 1026943874570682452) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211553) (lf 8781415872393642328084) (lf 3211553) (lf 3211553))) (node (node (lf 14027071633) (lf 774704901304713244) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 136353803845684) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 6789068426640514777096) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244369) (lf 1071939182068957206) (lf 3244369) (lf 3244369))) (node (node (lf 85231410240267290920763402) (lf 954857684640038952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 139653412601910) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 7305739390291907379208) (lf 56631493189671) (lf 56631493189671)) (node (lf 105563585478667) (lf 7305703377987562766374) (lf 105563585478667) (lf 105563585478667))) (node (node (lf 2886000675) (lf 981901273039798312) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 136354073149530) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 738667310608580620) (lf 2023635) (lf 2023635)) (lf 128651921014836))))) (node (node (node (node (node (lf 548869) (lf 17046757428) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 136353669611560) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 16644833472) (lf 58829174317131) (lf 58829174317131)) (node (lf 135255098540210) (lf 7010528436916257636364) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 614411) (lf 139651399606344) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 1144030865128063020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 941365585509941392) (lf 1117018066141347924) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211559) (lf 8781442893991406600212) (lf 3211559) (lf 3211559))) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 126458870415412) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 7674512142180183867400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424597) (lf 7305631313796454940698) (lf 3424597) (lf 3424597))) (node (node (lf 120409073868947) (lf 1035922479140667432) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 954868686601748538) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911075) (lf 855758701897170952) (lf 16040911075) (lf 16040911075)) (node (lf 981870486713761803) (lf 7453313359374526644262) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1597579) (lf 128649974431755) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 17047486504) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1008922878185996360) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204243271902) (lf 6493929535256949604372) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 7526974222789667537028) (lf 123159664746582) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 117653515976756) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1144040763551432790) (lf 14430134419) (lf 14430134419)) (node (lf 3522861) (lf 6051252714582900473878) (lf 3522861) (lf 3522861))) (node (node (lf 85771907383428) (lf 963856087936057372) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 136351924568118) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862871) (lf 5903651732698609958920) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375461) (lf 7231916398394055458848) (lf 3375461) (lf 3375461))) (node (node (lf 88521223348365) (lf 17046077480) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 1144030866067587130) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644882660) (lf 5682263784414951669772) (lf 16644882660) (lf 16644882660)) (node (lf 12886007848) (lf 7231952435987167510576) (lf 12886007848) (lf 12886007848)))) (node (node (node (lf 11074084997) (lf 139650460115002) (lf 11074084997) (lf 11074084997)) (node (lf 126455045701766) (lf 139649519878188) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 8634058121173113978952) (lf 1695823) (lf 1695823)) (node (lf 3178765) (lf 6493974571253223391252) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 17047486599) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 15033958452) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1117019166726733924) (lf 1761367) (lf 1761367)) (node (lf 3473723) (lf 8191102048734865047574) (lf 3473723) (lf 3473723))) (node (node (lf 1543675913) (lf 7896107269240841109532) (lf 1543675913) (lf 1543675913)) (node (lf 140200551866543) (lf 136352864206902) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709957996704) (lf 7010501413119470108680) (lf 123709957996704) (lf 123709957996704)) (node (lf 3285391) (lf 747687704002871332) (lf 3285391) (lf 3285391))) (node (node (lf 10805829787) (lf 136351924568104) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 1026930679088971848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207784521898) (lf 6051207673089068548108) (lf 129207784521898) (lf 129207784521898)) (node (lf 837764097751072812) (lf 8781532985775163473976) (lf 837764097751072812) (lf 837764097751072812)))) (node (node (node (lf 1630343) (lf 16644571147) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 1026926279700283436) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14966972619) (lf 8486466156383682871372) (lf 14966972619) (lf 14966972619)) (node (lf 3162395) (lf 6494001592850987663380) (lf 3162395) (lf 3162395))) (node (node (lf 3288604689) (lf 85765531172892) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 136353132675124) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 7305541231908302716936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408201) (lf 855766398478565398) (lf 3408201) (lf 3408201))) (node (node (lf 5972959241) (lf 136354475507740) (lf 5972959241) (lf 5972959241)) (node (lf 106115288670369) (lf 1053962166686400566) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542276) (lf 6494019600652427411464) (lf 195719848542276) (lf 195719848542276)) (node (lf 3383707) (lf 882795692824231972) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 136352864206888) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120437257) (lf 139652205379668) (lf 44535120437257) (lf 44535120437257)) (node (lf 909361) (lf 7453178237092054122508) (lf 909361) (lf 909361)) (node (lf 109960491499572) (lf 999907975236354118) (lf 109960491499572) (lf 109960491499572))))) (node (node (node (node (lf 548899) (lf 109960491499574) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1026938369496236072) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 139653413339238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 8781442889593360089100) (lf 7986667575) (lf 7986667575))) (node (node (lf 1663115) (lf 963886877550231636) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1144031964639707180) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1117021364676280404) (lf 1728595) (lf 1728595)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247))) (node (node (lf 10403111059) (lf 85765531271196) (lf 10403111059) (lf 10403111059)) (node (lf 1573049) (lf 1053967664244621364) (lf 1573049) (lf 1573049)) (node (lf 122060489179290) (lf 5903633718300100444168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359063) (lf 6272640667264605274138) (lf 3359063) (lf 3359063))) (node (node (lf 8043618172539877081226) (lf 102258474123304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926090784102505085681668) (lf 136352328269882) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047)) (node (lf 136349911932956) (lf 8781478932684030279718) (lf 136349911932956) (lf 136349911932956)))) (node (node (node (lf 7158066364012550996100) (lf 17046790198) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 136354877718568) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104516) (lf 1117009269242888264) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1148553160883421374) (lf 675621313871790100) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 253969) (lf 136353804247126) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 16643440692) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 1117018066544001114) (lf 48933972369477) (lf 48933972369477)) (node (lf 3375413) (lf 720658409657204758) (lf 3375413) (lf 3375413))) (node (node (lf 954848892909928580) (lf 7379535384781250838556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581243) (lf 15033958454) (lf 1581243) (lf 1581243)) (node (lf 140202699612375) (lf 6125039683181291503624) (lf 140202699612375) (lf 140202699612375)) (node (lf 3506533) (lf 7674674284960909033504) (lf 3506533) (lf 3506533))) (node (node (lf 720662262378037388) (lf 112155286749224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7822338331541218279556) (lf 1035951072080609338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 6272559594774731063308) (lf 1925227) (lf 1925227)) (node (lf 116557561364520) (lf 828759094365454384) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 13221601413) (lf 116561118134283) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 123156845477932) (lf 31338833174565) (lf 31338833174565)) (node (lf 7449747535) (lf 1053965471529648200) (lf 7449747535) (lf 7449747535)) (node (lf 3293453) (lf 7305631310497920057364) (lf 3293453) (lf 3293453))) (node (node (lf 1433759) (lf 136354743484427) (lf 1433759) (lf 1433759)) (node (lf 3288703017) (lf 17047224372) (lf 3288703017) (lf 3288703017)) (node (lf 48934106488855) (lf 1117021365884239974) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 6789194535126662774806) (lf 3350935) (lf 3350935))) (node (node (lf 3825475607) (lf 8633977032190565351452) (lf 3825475607) (lf 3825475607)) (node (lf 1144019871287689374) (lf 1053954470104891446) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483)) (node (lf 3457393) (lf 6789194542823244169252) (lf 3457393) (lf 3457393))) (node (node (lf 10671579287) (lf 119859653066792) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 139651400073288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 7231799293808627335180) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 981879282806915083) (lf 909828285704781880) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 4899282953) (lf 954873081225707592) (lf 4899282953) (lf 4899282953)) (node (lf 58827831894059) (lf 7896107278036934131756) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 1117019165116121164) (lf 16040845519) (lf 16040845519)) (node (lf 3326235) (lf 7305658332095684329492) (lf 3326235) (lf 3326235))) (node (node (lf 10805715085) (lf 963856087935942684) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112869908) (lf 1035944469373550644) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106603593) (lf 5534689829625983565832) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244363) (lf 882787996242837526) (lf 3244363) (lf 3244363))) (node (node (lf 10330573028833030750228) (lf 1117021360918183964) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 5033730115) (lf 16644833334) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 7010555456314998652936) (lf 195719848296484) (lf 195719848296484)) (node (lf 774704906874748956) (lf 8781541981979301953572) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 1008894837821505680) (lf 981896874993221672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455614661) (lf 1035945574925123670) (lf 114912455614661) (lf 114912455614661)) (node (lf 974947) (lf 6125039685380314759180) (lf 974947) (lf 974947)) (lf 117657073008692)))) (node (node (node (node (lf 1204357) (lf 117657073008694) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 123159932780584) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206509478091) (lf 7896125307828606435400) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114783975) (lf 8781541968785162420236) (lf 17114783975) (lf 17114783975))) (node (node (lf 42334217805837) (lf 136353670029396) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 8634103141776224976940) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107586627) (lf 1144034166481567830) (lf 6107586627) (lf 6107586627)) (node (lf 3457321) (lf 7674737328758622568468) (lf 3457321) (lf 3457321))) (node (node (lf 14161240211) (lf 123155771719708) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 139653412601908) (lf 16644571321) (lf 16644571321)) (node (lf 52232909938767) (lf 6493929528659879837704) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490139) (lf 7010528444612839030810) (lf 3490139) (lf 3490139))) (node (node (lf 15944730714125) (lf 116553870114856) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 8043681238323460374586) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599)) (node (lf 94567060045864) (lf 7674737338654227218470) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 4630585349) (lf 963872584167505978) (lf 4630585349) (lf 4630585349)) (node (lf 56627600613411) (lf 17047683112) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724082885) (lf 8412679177889687191624) (lf 114912724082885) (lf 114912724082885)) (node (lf 3318163) (lf 6272586620770541846548) (lf 3318163) (lf 3318163))) (node (node (lf 81605370723245044590002182) (lf 1035947770123173978) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 123157785034804) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 1035953273654001764) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3506485) (lf 6789140491931134230550) (lf 3506485) (lf 3506485))) (node (node (lf 5838725143) (lf 954868684588482588) (lf 5838725143) (lf 5838725143)) (node (lf 1581213) (lf 918844280247222326) (lf 1581213) (lf 1581213)) (node (lf 9371954918371161194702) (lf 7305631303900850290696) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3424615) (lf 882793493800976416) (lf 3424615) (lf 3424615))) (node (node (lf 4228128799) (lf 125351036895272) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 1117019163908161594) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545428901930) (lf 7231790286609372577804) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 15033491496) (lf 882802289893998640) (lf 15033491496) (lf 15033491496)))) (node (node (node (lf 1105927) (lf 119859653435482) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 7379535393577343860780) (lf 31338833174537) (lf 31338833174537)) (node (lf 6375989319) (lf 1117018065336041544) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 6272631656766815633428) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 136355146424426) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 981894675969933364) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038389123694614) (lf 5534653800828964536328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227973) (lf 792716003695263766) (lf 3227973) (lf 3227973))) (node (node (lf 5973155863) (lf 8412670146501176623132) (lf 5973155863) (lf 5973155863)) (node (lf 12953575601) (lf 136353669611574) (lf 12953575601) (lf 12953575601)) (node (lf 15772459235) (lf 6494001586253917896712) (lf 15772459235) (lf 15772459235)) (node (lf 3424627) (lf 7453277329477995986980) (lf 3424627) (lf 3424627))) (node (node (lf 14966579351) (lf 17047224360) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 136353133625420) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 8781325796003048243212) (lf 140203773452495) (lf 140203773452495)) (node (lf 139649519812619) (lf 1071957873766629432) (lf 139649519812619) (lf 139649519812619)))) (node (node (node (lf 900799099506311300) (lf 123158724673543) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 8486403088396713525292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858317001) (lf 1117010369559838804) (lf 114912858317001) (lf 114912858317001)) (node (lf 3490077) (lf 8191102047635353419796) (lf 3490077) (lf 3490077))) (node (node (lf 11879456905) (lf 1035913683047612444) (lf 11879456905) (lf 11879456905)) (node (lf 34638441930791) (lf 1026938369496236084) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139)) (node (lf 3490125) (lf 936831191771381782) (lf 3490125) (lf 3490125))) (node (node (lf 50029859676187) (lf 837764092583575592) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161584323) (lf 139653278367798) (lf 14161584323) (lf 14161584323)) (node (lf 15369543845) (lf 792708307113869320) (lf 15369543845) (lf 15369543845)) (node (lf 85770967105564) (lf 8781650068370359042084) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 1335331) (lf 136353132675112) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 123159933616218) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 7305631306099873546252) (lf 679987) (lf 679987)) (lf 125353386082356)))) (node (node (node (node (lf 1335431) (lf 125353386082358) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 125359358771240) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 1117004871196311624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712122552) (lf 5903633724897170210836) (lf 16712122552) (lf 16712122552))) (node (node (lf 81000834017453136398098442) (lf 139652204945492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686309) (lf 139654621134892) (lf 11879686309) (lf 11879686309)) (node (lf 14295916739) (lf 139653010866262) (lf 14295916739) (lf 14295916739)) (node (lf 3391789) (lf 999880487445659668) (lf 3391789) (lf 3391789))) (node (node (lf 5704491029) (lf 136349911253020) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629418) (lf 900822184887795766) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913148743045081579550) (lf 7305586267904576503816) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277151) (lf 738678305724858400) (lf 3277151) (lf 3277151))) (node (node (lf 1279039888305586188) (lf 125351036878888) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840344261) (lf 8633977048683239768122) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023753) (lf 8191291192222633558024) (lf 15504023753) (lf 15504023753)) (node (lf 9328558120) (lf 999890383050309670) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 4630683653) (lf 123157785698362) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 954857684640104492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936861435992506508) (lf 1144031966518755400) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3383707) (lf 7674539170375017906196) (lf 3383707) (lf 3383707))) (node (node (lf 1433745) (lf 125359359058020) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 109964048269364) (lf 11745452199) (lf 11745452199)) (node (lf 14295908500) (lf 139653413601382) (lf 14295908500) (lf 14295908500)) (node (lf 3424567) (lf 7231871356900223533078) (lf 3424567) (lf 3424567))) (node (node (lf 963857191810515078) (lf 136352328024092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1432179320012783646) (lf 123158724673590) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9371950412022486253726) (lf 6125057697579801018376) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457387) (lf 6494001601647080685604) (lf 3457387) (lf 3457387))) (node (node (lf 6375596059) (lf 17046093864) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 954873085050912840) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 666609716570521612) (lf 131407411765419) (lf 131407411765419)) (node (lf 126452897726504) (lf 936845485422542896) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 581639) (lf 125357211574372) (lf 581639) (lf 581639)) (node (lf 31339370061833) (lf 900825490133680172) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027448519) (lf 1117021363870974024) (lf 14027448519) (lf 14027448519)) (node (lf 3227927) (lf 7231862348601457147924) (lf 3227927) (lf 3227927))) (node (node (lf 5435957261) (lf 17047683207) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1053952271081603124) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 6124949611188743929864) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227975) (lf 828744800714293270) (lf 3227975) (lf 3227975))) (node (node (lf 3825377289) (lf 8412679153700431380508) (lf 3825377289) (lf 3825377289)) (node (lf 106115691323553) (lf 1035945568885194806) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 7305658325498614562824) (lf 15772442819) (lf 15772442819)) (node (lf 3449251) (lf 8781442902787499622436) (lf 3449251) (lf 3449251))) (node (node (lf 2214830097) (lf 981894675969933352) (lf 2214830097) (lf 2214830097)) (node (lf 48933703852103) (lf 1026937276158738516) (lf 48933703852103) (lf 48933703852103)) (node (lf 1076488969238724782) (lf 6789095450437302304780) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 102263909990452) (lf 936856480538820676) (lf 102263909990452) (lf 102263909990452)))) (node (node (node (lf 1138699) (lf 1035937874518523976) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1117004869317263404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724066449) (lf 1035951073825439828) (lf 114912724066449) (lf 114912724066449)) (node (lf 3277089) (lf 6789194534027151147028) (lf 3277089) (lf 3277089))) (node (node (lf 14027202705) (lf 774704901438930972) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 139652338729012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224209946) (lf 7010429355525432049672) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260753) (lf 6051252716781923729434) (lf 3260753) (lf 3260753))) (node (node (lf 85232590831888008332066826) (lf 963864884028997672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 136355146186806) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7674674271766769500168) (lf 61029808136231) (lf 61029808136231)) (node (lf 900805696709787676) (lf 792724799788285990) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 11208532131) (lf 123159530078248) (lf 11208532131) (lf 11208532131)) (node (lf 14027399305) (lf 139652608032858) (lf 14027399305) (lf 14027399305)) (node (lf 2023603) (lf 8781388846397831544844) (lf 2023603) (lf 2023603)) (lf 128652189450292))))) (node (node (node (node (node (lf 548871) (lf 102263909990454) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 139652204494888) (lf 12013854883) (lf 12013854883)) (node (lf 58829040083011) (lf 17047486656) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023543) (lf 765688908372852748) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 136353133158476) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 8412679162496524402732) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 1144039663905570900) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227943) (lf 7674674278363839266836) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 8486276978811053899804) (lf 10403094675) (lf 10403094675)) (node (lf 3825655861) (lf 128657893703732) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 666607517547266056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473749) (lf 7674566195271317061658) (lf 3473749) (lf 3473749))) (node (node (lf 6862900449933387776138) (lf 136350984929320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 963875885856505914) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007367) (lf 8191210127429340741640) (lf 15504007367) (lf 15504007367)) (node (lf 981870490002604060) (lf 7674674288259443916838) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1335443) (lf 128652189450294) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 8412670170690432434248) (lf 44535388921869) (lf 44535388921869)) (node (lf 140204243271870) (lf 6789077440436839301140) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7527046280383705464964) (lf 1026938371845161046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 15032827956) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1117021364810498134) (lf 14698569875) (lf 14698569875)) (node (lf 3178801) (lf 6125039690877872898070) (lf 3178801) (lf 3178801))) (node (node (lf 954848892909928580) (lf 123155771736092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 109964048269366) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862863) (lf 6493947543058389352456) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391845) (lf 7305703374689027883040) (lf 3391845) (lf 3391845))) (node (node (lf 10805813397) (lf 102258474139688) (lf 10805813397) (lf 10805813397)) (node (lf 125907840311429) (lf 1117010367815008314) (lf 125907840311429) (lf 125907840311429)) (node (lf 15436906696) (lf 5903624713299868942348) (lf 15436906696) (lf 15436906696)) (node (lf 12885229579) (lf 7305739412282139934768) (lf 12885229579) (lf 12885229579)))) (node (node (node (lf 13221568645) (lf 109964048269319) (lf 13221568645) (lf 13221568645)) (node (lf 126455515504774) (lf 837764092583657516) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465227) (lf 1117012567777820744) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 6789122476433113088020) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 17047486603) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 125357211287604) (lf 16040583343) (lf 16040583343)) (node (lf 48934106587159) (lf 1144040764490956900) (lf 48934106587159) (lf 48934106587159)) (node (lf 3506491) (lf 6494019608349008805910) (lf 3506491) (lf 3506491))) (node (node (lf 3825393685) (lf 8043681221830785957916) (lf 3825393685) (lf 3825393685)) (node (lf 140200551866527) (lf 139651399090230) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709957996704) (lf 7231862342004387381256) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309935) (lf 8191102056431446442020) (lf 3309935) (lf 3309935))) (node (node (lf 10805829783) (lf 109964048269352) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 1035937878343729224) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071985919098699946) (lf 6124994649384040972300) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 837764092583575563) (lf 7674737348549831868472) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 1122313) (lf 16644571275) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 136352328155180) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1117010369022967884) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 6789149498030877360148) (lf 3195163) (lf 3195163))) (node (node (lf 5436088337) (lf 900805692213231644) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 963886874261880884) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 7453115184498247565320) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3457353) (lf 7305793441184017317910) (lf 3457353) (lf 3457353))) (node (node (lf 5973155873) (lf 139653010391068) (lf 5973155873) (lf 5973155873)) (node (lf 869299194036617376) (lf 136354072313910) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848542244) (lf 6789167505832317108232) (lf 195719848542244) (lf 195719848542244)) (node (lf 94567060045835) (lf 8781532974780047196196) (lf 94567060045835) (lf 94567060045835))) (node (node (lf 123708011454621) (lf 139651399090216) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166948361) (lf 981902379396579414) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449747505) (lf 7674539165976971395084) (lf 7449747505) (lf 7449747505)) (node (lf 116557292929076) (lf 999913472794493008) (lf 116557292929076) (lf 116557292929076))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929078) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1035945568885194792) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 136355146891370) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114800375) (lf 7674674273965792755724) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155085) (lf 963886877818667092) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1117012565898772524) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1144042962440503380) (lf 5839167571) (lf 5839167571)) (node (lf 3375401) (lf 7453367392674450538516) (lf 3375401) (lf 3375401))) (node (node (lf 12013723795) (lf 837755296490618908) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 136354743484468) (lf 16644571321) (lf 16644571321)) (node (lf 120410617757850) (lf 6051207670890045292552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359067) (lf 6789149501329412243482) (lf 3359067) (lf 3359067))) (node (node (lf 1286173) (lf 12885327912) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 139650863153210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 882780299661443080) (lf 16040911015) (lf 16040911015)) (node (lf 136349911056395) (lf 7305793449980110340134) (lf 136349911056395) (lf 136349911056395)))) (node (node (node (lf 1089541) (lf 105565598990347) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 139653412601896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 1144030867007111240) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3162371) (lf 5903651739295679725588) (lf 3162371) (lf 3162371))) (node (node (lf 647185) (lf 139652339130454) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 17046093876) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1117019166055645274) (lf 48933972254741) (lf 48933972254741)) (node (lf 3391797) (lf 6125057705276382412822) (lf 3391797) (lf 3391797))) (node (node (lf 116558702747780) (lf 1116994972638724124) (lf 116558702747780) (lf 116558702747780)) (node (lf 1532077) (lf 128655746220086) (lf 1532077) (lf 1532077)) (node (lf 140202699612319) (lf 6493974564656153624584) (lf 140202699612319) (lf 140202699612319)) (node (lf 3539301) (lf 828750298272432160) (lf 3539301) (lf 3539301))) (node (node (lf 1302559) (lf 116553870131240) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 136354475753530) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 6493920523659648335884) (lf 61030076604459) (lf 61030076604459)) (node (lf 117656804573224) (lf 8781478938181588418608) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 11074183301) (lf 116561118584916) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1026915279751790636) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 136354475868232) (lf 5302214727) (lf 5302214727)) (node (lf 3326221) (lf 7674566191972782178324) (lf 3326221) (lf 3326221))) (node (node (lf 1695903) (lf 136354877988966) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 918844280247222324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 139654621610086) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567))) (node (node (lf 5972959255) (lf 1117002669220233244) (lf 5972959255) (lf 5972959255)) (node (lf 1144019871287591070) (lf 136353132675126) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7181475939) (lf 738665111585325064) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 7010555471708161441828) (lf 3482023) (lf 3482023))) (node (node (lf 12819095707) (lf 15033958440) (lf 12819095707) (lf 12819095707)) (node (lf 8486466154191170060422) (lf 954875284074168396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485287) (lf 7453160222693544607756) (lf 140203773485287) (lf 140203773485287)) (node (lf 136350984929287) (lf 936849883469054008) (lf 136350984929287) (lf 136350984929287)))) (node (node (node (lf 79791760605864921497911300) (lf 954873081494143048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 8043681230626878980140) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 139654621397068) (lf 1712209) (lf 1712209)) (node (lf 3375389) (lf 7453232284685629177876) (lf 3375389) (lf 3375389))) (node (node (lf 11879456909) (lf 981870486713860124) (lf 11879456909) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 1053958868151468084) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5973401685) (lf 5682263782215928414216) (lf 5973401685) (lf 5973401685)) (node (lf 3260747) (lf 7674737329858134196246) (lf 3260747) (lf 3260747))) (node (node (lf 10330573028833030733832) (lf 139654621003804) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 5033746499) (lf 17047486518) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 7305703361494888349704) (lf 15369789637) (lf 15369789637)) (node (lf 774704907143184412) (lf 936838888352776228) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 1008911880453079196) (lf 123158993141800) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512069) (lf 1053959973434638422) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 6493974566855176880140) (lf 974931) (lf 974931)) (lf 119852807651339)))) (node (node (node (node (lf 1335429) (lf 119856096297014) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 1026940568519524392) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206375243971) (lf 8412634141893413404744) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114783959) (lf 936825694213242892) (lf 17114783959) (lf 17114783959))) (node (node (lf 80999653353768227677749252) (lf 136353669611531) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 1117018063456993324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107586579) (lf 1026943874704900182) (lf 6107586579) (lf 6107586579)) (node (lf 3195179) (lf 891794095985967124) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 1026906483658752028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 136355146186804) (lf 16644571321) (lf 16644571321)) (node (lf 12913148743045081579550) (lf 6789077433839769534472) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3539291) (lf 828746999737548826) (lf 3539291) (lf 3539291))) (node (node (lf 18143888187405) (lf 117653515960360) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 1008916280176607290) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 7674755336560062316552) (lf 135805726941383) (lf 135805726941383)) (node (lf 94560953106443) (lf 891803991590617126) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1409392645) (lf 981886979388424203) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 94561624293420) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 8486466154184659615816) (lf 112713566560397) (lf 112713566560397)) (node (lf 3350935) (lf 6789095454835348815892) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 136354072682586) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1053944574500094004) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 136354744500324) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522869) (lf 738672808166719510) (lf 3522869) (lf 3522869))) (node (node (lf 5838921751) (lf 963875883843239964) (lf 5838921751) (lf 5838921751)) (node (lf 1417373) (lf 954873077803057206) (lf 1417373) (lf 1417373)) (node (lf 8265145767599913156766) (lf 7674566185375712411656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359083) (lf 891800693055733792) (lf 3359083) (lf 3359083))) (node (node (lf 6375612447) (lf 126450682740776) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1117021362931449914) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 7305577262904345001996) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 125353386082344) (lf 7674737344151785357360) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 73735) (lf 119859653066763) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 7822257251347178405932) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449731143) (lf 1144039663100264520) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 136355146186763) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 123158724673588) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631495) (lf 5682227753418909384712) (lf 122609976631495) (lf 122609976631495)) (node (lf 3342661) (lf 8191147084731138834454) (lf 3342661) (lf 3342661))) (node (node (lf 2214764553) (lf 8486457122796149047324) (lf 2214764553) (lf 2214764553)) (node (lf 12953575585) (lf 139652204494902) (lf 12953575585) (lf 12953575585)) (node (lf 15369789635) (lf 6789149491433807593480) (lf 15369789635) (lf 15369789635)) (node (lf 3473779) (lf 7674638258362913259556) (lf 3473779) (lf 3473779))) (node (node (lf 14966841503) (lf 918844280247222312) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 963886881375436884) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 6051225687487578062860) (lf 140203773452463) (lf 140203773452463)) (node (lf 139649520590892) (lf 891817185730150462) (lf 139649520590892) (lf 139649520590892)))) (node (node (node (lf 109960357789828) (lf 123158725189704) (lf 109960357789828) (lf 109960357789828)) (node (lf 129204361732267) (lf 8633977040986658373676) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573325) (lf 1144031967324061780) (lf 123709085573325) (lf 123709085573325)) (node (lf 3522845) (lf 6494019607249497178132) (lf 3522845) (lf 3522845))) (node (node (lf 14026940553) (lf 136349911154716) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930775) (lf 1035945568885194804) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909840411) (lf 6272559592575707807752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178833) (lf 8191291199919214952470) (lf 3178833) (lf 3178833))) (node (node (lf 32437539397651) (lf 105564659351592) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 1053968763756265526) (lf 15235326147) (lf 15235326147)) (node (lf 125909249589412) (lf 7010591485112017682440) (lf 125909249589412) (lf 125909249589412)) (node (lf 85771235541020) (lf 6789167522324991524902) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 2617548835) (lf 139651667558440) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 1026940574693621850) (lf 14027399365) (lf 14027399365)) (node (lf 1666396739890462770) (lf 7674566187574735667212) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126452897726516)))) (node (node (node (node (lf 1597575) (lf 126452897726518) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 126458870415400) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058124478226456714) (lf 1144026468960534600) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140204310388959) (lf 6051207677487115059220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 112711552868493) (lf 981902375571374166) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 12885344308) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 8486529212276024311894) (lf 14295916691) (lf 14295916691)) (node (lf 3440941) (lf 6125012669280108625942) (lf 3440941) (lf 3440941))) (node (node (lf 5704687637) (lf 139648446136348) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629402) (lf 963872580610506806) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 7674521149379438624776) (lf 123710025195735) (lf 123710025195735)) (node (lf 3318163) (lf 6494001599448057430048) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 126450682724392) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377215173) (lf 1117002671233499194) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711999689) (lf 999873890375893000) (lf 16711999689) (lf 16711999689)) (node (lf 9060139048) (lf 6789194546121779052586) (lf 9060139048) (lf 9060139048)))) (node (node (node (lf 4630814725) (lf 136351925198906) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 963864884029063212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968260748) (lf 1008926176720928840) (lf 114362968260748) (lf 114362968260748)) (node (lf 3178761) (lf 693635712381304852) (lf 3178761) (lf 3178761))) (node (node (lf 1695889) (lf 126458870685798) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 116561118134324) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 136355147153514) (lf 117112082825364) (lf 117112082825364)) (node (lf 3359035) (lf 7305658333195195957270) (lf 3359035) (lf 3359035))) (node (node (lf 117657878806662) (lf 139650862907420) (lf 117657878806662) (lf 117657878806662)) (node (lf 140200686117051) (lf 1026930672914726966) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025113761) (lf 6272631650169745866760) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506539) (lf 6789149506826970382372) (lf 3506539) (lf 3506539))) (node (node (lf 4228112407) (lf 900822184887795752) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 963880284305670216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139978) (lf 8191020978444014092300) (lf 130857656139978) (lf 130857656139978)) (node (lf 16644104232) (lf 999895880608448560) (lf 16644104232) (lf 16644104232)))) (node (node (node (lf 1122439) (lf 126456723202150) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145828) (lf 954868685662224428) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14966989007) (lf 1144042961635197000) (lf 14966989007) (lf 14966989007)) (node (lf 3408153) (lf 7305649324896429572116) (lf 3408153) (lf 3408153))) (node (node (lf 2214731785) (lf 17047683211) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 136352864206900) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 6272523563778688778248) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260743) (lf 8191183113528157863958) (lf 3260743) (lf 3260743))) (node (node (lf 5972860937) (lf 8486466129995403804700) (lf 5972860937) (lf 5972860937)) (node (lf 12953526449) (lf 1053959967663112246) (lf 12953526449) (lf 12953526449)) (node (lf 15772442787) (lf 7674593206973476683784) (lf 15772442787) (lf 15772442787)) (node (lf 3187075) (lf 828752497295687716) (lf 3187075) (lf 3187075))) (node (node (lf 1297054836638056464) (lf 123158724673576) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535120453641) (lf 1035944475413495892) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712428351662) (lf 7010456379322219577356) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 12886007860) (lf 999906875724726340) (lf 12886007860) (lf 12886007860)))) (node (node (node (lf 106507) (lf 1053952273028038728) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 8043735273822407524396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085556881) (lf 1053965472334954580) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293473) (lf 7231916391796985692180) (lf 3293473) (lf 3293473))) (node (node (lf 1204243) (lf 7379472334386467536924) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1053962166686400564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558295504352788506) (lf 7231790284410349322248) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342673) (lf 6125039693076896153626) (lf 3342673) (lf 3342673))) (node (node (lf 85232590957989897410068490) (lf 981879282806915112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 139653681070134) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 828737104132898824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 954848891969896476) (lf 7010591501604692099110) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 11476967587) (lf 1026937269984591912) (lf 11476967587) (lf 11476967587)) (node (lf 936859236700815496) (lf 125359359524964) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859795) (lf 6272640659568023879692) (lf 1859795) (lf 1859795)) (lf 16644104244))))))
set_option maxRecDepth 524288 in
private def p26255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c33a473d8e9e1cf2379c74f0de51b9e3a786e68e571d3c395462f8eca18ba39bc7650e6d1cc63b287308d9b1b343a447218d9a1c8237fc6cd0dfd1b5e36686d68e3f1c7c3a3471d8e8a1c7233ec7450cf91b4e3b086d28d031d8434045f78eb217da3a8c7570bed18be3a885f6801f18bc00750b588ba42d2120c0630481436e309861ca06f022c81b502d809e40b2818c08b2061402e07d900a8837023420d40ab810e02aa053c087014d1076046841c848b018c122424380c6090a123c063048d0a16045828484fb022c13e427f811609fa140c08b05013fd60458ff48507022c14143cd80ca0f3209dc06102750506030814080f3017c03c40a5810e0292051c087014502a604380a8827f018409f413d80c204f203ac05f00e93fb60448fec831302240c441878112061a1e7c065079d0f4603283d0879701941e5501d86f24072801c0452005403e07b900e8493018c12450d9858e424286bc1c720cf018483350d58aba00b2869c6b30d431d3c35050cd83520a7e0768087053e028a83fc061219919a604181bb063619a40bd4697a0fe1a5a82cc061038e41621e9c06507a519a63348274a14712842874669a14619a2868c5fb0c511bc636686f08ccb1d7c33250cf80fe036c1478039012d43360e3813aa197071c069508da11a09d27fbc08b1fed195e02f804500e902d632b80b4a0d3010402f9068a1930114809502f808a40ba863c0fd08be034a038c01d002e01c231bc6370135416682c813aa18b018409e9059802a416203dc04700f518fe36c863ea187015c0428635216d42d603183f3216942c61b790b08dd71d84375441f811a107a328c057016a19443af863f00de000c8304421811a1082860c3e508e504e60dd8081027142fe05f80d105a904e608182fb027142f6018809aa17702fc16c50b7888e015c1b790b6a173015c85bc3df0781195605a86550c8601ba85ac59307a1196e32d80b4a16702ec06682d4a16316bc208506b8ca202d2830d06104791d4e3b187530bed1d6e02781248d971d143654633801e02d483586328d371c7c34d46d58eb61b52857c105211d1b8e36686e2a15b0d6416c46378c6e02d2855c04b053642a60ff82268ca7194c05a506d863602d4836817aa14f190c3244271863609c2852c08304e11b063b186c0a1471d1434c50a180be010c82c509f81f20b6284ec6ff0d9a193a120c2b70481426e35986958e9e1a5284cc3f30909196632c80b48e071d8c381509785c20bb284ac2e1063d424e17082eaa0bf03b482f509188c2034a847c06103a604ea845c2e12115423605a906b0d2d1a1e02f80f707fa01e232ec75b0d0d190e3ad86428273016405a865d0271422e1759051063d1afe3b286be8c8f1d8432350658bee419439250858106016c0fd908504e61a1483cc7610d2d1a2e02d90848d0706c40c980b5013218de328875f0c8918d637180b50c6e196a318c6830d1618c431a863f0dc241e2844c655016941e683c806e8dbb1d6c36e50878d161c7c370508583f608f2841c1a503d5403e022900ea103025c167864720ff1d84354507d808601c2039c04300e541ee22d80d28cbb19743ad86548d5718d43555079800a0f0282fc087034a417a83bc2c320eb018c12050738e8a19a264bc21b192d41c61ad81ea8ccf1d8433346d98ebe1b62837c0b520db199c835c7610ca5062e044818aa0d303ac0385067820a04ea832c7650ea108c60458230a037023480d50638c6a1a2a39cc7630e71418634580b50c6a1962118c2bf050108a6114801704610636044810d03191a9e16780b50d4e1d7c328505f8092028a82ec0bb017a0d423a6c063058607f4120407780be01da31cc6390e99416e00c802b044d3fee0238ffaa0b303cc038434d811206321a5c34d019a0d2a82bc39b0975414682886be840f081c1048604a0ab05e40cc46af8ec61aba829c20300591ae63b286b8a0a31d94356504f892212ca826c13705fd1d563aa85f68ce319c4382c75d0e09198630786268c7718ec330470f80da13c4690463d8c7a1c3c27c504b8eca1c3a824c1790641411e0f38548a08b13ec2fb87110eba1d52821c7010e1b1d94386504182360bb281fc2ed207b19c4358c75d0d6140ee24984faa073009c0148560a06f0afc13e5035874610ea245c4190875120e24180bf091540ce00a8029075940c60ff829904f9045e26e84d7022d40be02f80f500e140b6084812489d70de4275502b811a118c1bc8420a053041409250278b0e1812812c125004e08b2811c0bf019e07b2810c065079a18641e5407380be03cc039501f879a16462c385910c09080e10082030c09407603284630795406e2328420a033183c3098534a02f11b406950158bf217fc273501381e6404602f807083e7041409341ef83e602ec0f7500f80be0ff403a500d8c1e1872805c53f2013117c24450078b56169c802c6110c39400e02f80f500e9400602f83fb00e93ffe07c836505b13ff615d85de89d70234231841a89cb13ac2fd84e49ff3139c272861907d914e604683731ff10fb622e806507da0dc41e645358a72033c29a4ffb80be03dc1fc80729ff310d422d841a9fef0b041404ff5840a09f27f9c4090b691c9e3b187269fe3102427f4fef88f212040694fed822a06227f5c49d093e00b2124c205057a09227f4c49309f1) (q (ReplayFast.packedGroup 6 0x7641b2835b209a228471082531c492286450815305f639ca826c16b19fa0bec67a4839811a021c0448e1b026e20d48a28839092222ce259814f02a633c2452c0210026049405b9011224603040438089114a1fb40f68e1b209a05e4459504d811233bc0a991ce9c37386c6d181931c391fb689183030186008c83a87ed016e004c80880c5004a413488e90b10a4a0d6c27285470b1a47ae1f983cca09b448c06180c1011602241a8904d23d3388c714504d8112228417d91e91175228667e81531d151fb6171808b01121fb417686ad209a388c09b82fb114247a60bc8e329c47388c18d8e1a8fdb02243f887ed02f204dc70d504d85c61ae435f831f02f222846fcc60d2099229604680891bf214342878513091a229429184d11161229626888a4a3cf123c821c4ef09651346306813709de047426890430965479625991e385da478635b870aa3bf126c28751238182448a8eec5130c51476e2c28604a3b309ac19085b323af1cf436251d5843246728e9c54f0acd47460468089094214b428851cf810e022471f8f09032e37a2851c5250a8537e604680892145379e0cb81911bcd27a60ca8df893b327fc4f4838713b1082e105820d0c09473605383370149449e1b89126878715f41e151cba32e10828e4c0db01ca33628e3c0f9238b072406951c386ca0b4a8e0c0f9237f072c06951bd9f860f947e751bb88d60f428dcc1ff04f946ce03091b286eb014c1ba5117884e10946da434b862a184c1a581c9222d46de6de81531b4546d668a8cf9029235d28d9c06509c946c607d80ed1b7546a630991a8a35f13dc20551ad87d20f947764dff854a0a9c6ff51ab809e04aa8d4c52509cd0d2e0e48349069602f40f851a78372040c0bd51a581160afc069508782260d321a5c34906960b1c8434697854a0b3c34b90a4a3470a940fc828904e546860e6810d0279467e23483d0a31f118c8c742db839e0c9c15f834885a70b6c05e82d2a33b15342b3519b8e621c928ccc7270acd465e250850a825f041c0c34129825e005409451958736130a8c9c49b20ad464624d84baa31f0de41e6518d8d62425a1dac5650e461cea1d5c3ab00320ed2053c0f1014d462e35b82eaa313126c25e5187883245128c2c49b0981460e24c84bea3030e7c261517f893212f28bec3a30aed45ee8289096a2f315542df5177883214228bac1810a1545ce3888705096545c636986f8a2df0e0c2b2516d893614220f0c1e503c2034a280c4930a0145ae090819a84f709ec2e051698de61c4a8b3c2e1064145960ff827ea2c70214041854f0b6d458624884fe8013016c37086dd20c64224004823ca2bf021c07680d2a2bb0054113515b809a02928acc04f0459455e32386da8c7f0f0431f806ea2ab156c2df4fb19f6a3ee41f38fb09f6b0f6c1f08fb4a2a70aec23085dca2a30224293852301a6006c0c4452b8a561284284514f839a04340c3514d8a0a3fb28a5c6170c4d452607a9001808e40028a3c1cd02750ece2ba84bd07654516250851f0a11450e08381c5033e061a8a0c0dd007610ac04d513f830e062c08a8508a27b0b540688484a26303d4898513b838e0d740f850d581fa0d7c16c45978abe43522cac5950b2e181289cc5250a8144de1be837b0c0944d60d381eaa0db020c157906ca11b020c157831b211943ae875831ca26711741e6513187fa01e2897c499097544b615d8626a25703f416c512988d20f4a893c3ef0799449622586e8a247008409d51218a7e07c288fc0270249447630b85250c51446e0ea813aa23317443125117866207aa88ad08f002a4042889c1d305720d641a4511185760b52865c0612195443e07e8484a21b0d74883c0f9220d442e27a817ea213075c1a4510785720b62882c2b903ae431a80bc1d7202d440e24c9056a2030dac1df50ff820a04f286cc1d300c243621bac3750761405e1639016a1fb15542e250fb88d20f2a87cc5710c0943de170831ca1eb10ac04c50f381ee4042878c45d079543be1f783caa1db00ac1d750eb8d9217da874c351065a0d3a873c1ab0145437686e8348a1cb190c03750e388d643861b883cca1bf18bc35650dd858e1892866c6170c49430e1b883ef0761430602590cca17b15d41d8437787de1d8a1bac37706ea181285cc1bd0dd142c630b90878a4a1892842c6b90d5942060219010a0fb0a9c125901f81b600e4147901ea0d70fd432b50618352028a812d0870781407e03f90808c6f01fc31b476580b64182341c0d90d051d8e032901e8ec3113c861463180ba18c2334c2af0cd109c604182708ebf038c860475d810a42c23acc4590a3904e615881388eaf013c8124755889242e23a7c07f21791d2615690848e8f013c113406f80ae01ba0bdc08102f508ee02d823a813701fc04d4273810609ca0bec08102f905fe040817e878301741e0409780fe025a206c08508190efe02e83be878b01741e243c380ba0f0a11fc05b047d08f602d823c88170214205440f810a103a04cc07f0131027603f809c84eb020c13a4411810a10423a2c06120f91cd63ae87548e531d7439a46bd8eba1af2349c75d0d251c8e3ae87288d3b1d8c34e46e98ebe41aa007c75f001d1b3e3af86e88d931b3c36446b78d9e1ada352c6cf0d4919de36786768cc71b3c33147158e461c52384c7230e111bd639186f48ceb) (ReplayFast.packedGroup 6 0x3bac30786291b3a3f8c06480b904a60b640308ed69fc7018403284e506b21ebc1298ed79f7e054c76b4d9d80c20194272805f1b3a25542cf8f149def018403284e5019602e42448fe71dee3f8c1f084cd10e13c56454881304721eba789c0cb018e3c4a775c0cb018e01847758f152082054c7898edea0833c5406580c71e263f4a78aceeb0196031c030815102d23be4789c61d21b63c36307853a9dd7032c063806100be187486d860f0a76367c6c081551a453a7e74f806100be34e4750cd0d02aa34c274fc06100be3a7c6bf814f1a2d3a7e030805f02ce05346904e49829a33b2723c1431a2d391672281630296055c7134e459c8a391c0a88e1c9c8b05140ae8ea89c6f031c05c81f1066a07b26c3c06100be348c17d8d869c5f085c6a04e23823e425c35a870923cd38168f090969bbf1ebc09b879e9bb7094c1278f4c9ba3202c11c887c9b9b373418383090f3137363cf830b0fb1370e3d2830b0fbd2bae008801d0459255606580b90911236e06480b911b30ccc16a48c7802e41d2461c2a70ec918c6318823c91770a14197827e91730dac1ec83be91670acc11e48b1897604aa41ec47321ca1bea020c0411079009600c801f004a00ac452cfeb097d227623583cc911f0dcc20d45058a0a0d32445c20720e9211627b817e908701640e086588a570e043024413882614aa41ec0eb00e920e61d4804f0aed20d60d1812e8fcf07a43f3483388ce16e41c0841c8fd345fc85190d70fd120b639e87128fcf11fc2a2477f8efe046c08f89548eff245c08e8aea8ee31f9c3b8811f0efd1f9e08e811b0fcd1fd641687b7042e1fd2416c21d04321e62415ce5f1cc6133470f481b80c204f401080d2902f0b8c0bc9044902b18543124807808601da3fcc54f0ac91fc610d82ef0d661ad439587090ace17c425947e5883211023ebc42d0fa71bd439643b58a9e0ed42d847b38b9615442d84793809a02aa3c5c54f05f3159c17ad18b0e5d008e011884300460bfc30e860f1089008e17f87f1100e008c17a861d0c1e1f5a17ac2ff066a0bd430e860f0f250bd617f87f90186030417c81790c3a183c3c5835105ea09ac46d42f5811602247898f0d05ea3c523d1c08d010e10fa17cc2ff05f11e2e06280c3011a022c2fc86110c1e1e2a17cc7a305f2436c04680890ee6143428788b10fca22723d1c7a305f3403445d42f7823a479a011c807066a1fc417f91230fa61e4417b8023102e22e2011c7d3066a1e44061808b004602240bc87b311b209ac7898ea105f241d478647b3811a021c04590fd087e171423d855b0b450bde89180c301820234043808b004602244458095102a09ac46c8817117205e43d98ddd1b86090c17b855b1bbe171c2e78350902f1dcc46f4815a246030c0608087011602247018ddb1b9205e417b88b91c0a1dcc1a84807900e230a408c8111ba210946e64811884e10a47754807900e183c463480785fe18723fcc0c3004641d23f8c82b05fe1874307882c8fdb17ec30e47e98932149430b84e68fcb144c24684d08fbb173c2e147db88f615223d9cddd1b860be46ec478b8bbe171a3c4ce471c6e064c6d847878ace1e0e39586b28efb0b7c820477985be0bb23bbce41032636a217fc2ff06251dce04680890a46143217fc33505fd17be20485b086ef102427c42ff8186008c83a91230bde0bfc1bb877302361f6a3b9c013016e40443d1808902361f743ce87f102f21dcc0a481451a511dce0448e9f1a1608e403687f90b3e1f921bbc02100260494061802320ea02dc80887770ee61dac8bf8783026e1c3c3be91810b3e1e24116878b043608e475742ff8bde0084009812500460ba41819123018a009404580890f0e1ddc3bc877305c60bb435686b905fe1e0c24c861323060ddc27442ff85c60bfa3d1c08d0112477a3c3c7870bde008400981250186008c83a80b72022448c04380890f661e8c8bf8835026e38846768e1b04a60d9471247b38f0e17bc0108013024a030c0119075016e404489180c1010e022c04487e90fda07b441c8e2f114a05e48c487b28fdb1e1c2f78021002604948c487ec8f0f17bc0108013024a02dc80883032246021c0458089100e1f6c3f482e105da1ad433a88150f0e204240ac14f102346240cc8179102d17be0108013024a02dc80883032246021c04580890f0217bc40387770fb6204417082ed0d6a19d438487e9106622cc8f38815011a124440b9145103520ce3bb80c1016e023404481d903da06640bc8817228a143c40a848d20851fa67118e1b06b638a23c0c781023a046c3f447818ee6047c3c045ef8bde008400981250186008c83a83032246030405b808d0116022441987810fd20b8c17686ad0d7220f40f687ed228a223c17fc60d026e388c17f483d8f5a02dc0099011010e022470d88a51073053c3c3c14b1a0d17be0108013024a030c0119075016e404418191230182022c04488390ef21dcc3b582e305da1ab435a86b90e1220f445285ef19ea33b417d8137029e33f43c184b306a212448e887868bdf0b8c0a581651c460bfc2f784b2914b390c6788e1d05f6094c72483591c8920f617183030ee60bb435a863b0042004c09280b72022022c04481d906b6413445091e89073008400981250186008c83a80b720220c0c89188a50fba1e8c16f82ed0d6a18ec384883d1072))) (q (ReplayFast.packedGroup 6 0x204c29280c92256007474683830a7e11bc02f8d3b0f8a09f43738d8121591f1600d80110f870cdc09246e790a21f143e190970d6613c437383eaa15b018402f8ceb19b2053c66a4d8185160a3c69f4d638b9e189a69dc06100be35d4697814f1a29204e02f8d8100be367c69d91b300c6358c06380b90a86204c89a4d97819202e416c4ce99b2e10a46744fe58ee223026f1c0c7017201940f6818f034a41f47094d8780ca018c7cb8d871f2934267b583e91ed11a0e74a83e91d2d0d3602f8065069a34040308e2b02a63a5a1a6c34d07aa1a0c4aa83db07be3a446848e6115d715d45754d0980c6448c7384683869a0f841ef8e9d1d36018429f8e2d029639421a6c05f19f6342485e86830ee2341c1ee83d9215a34141a68cfe8d0742f402f8d0900be33ec87283dd07b2341467f90ad11820d3602f83d500aa007c008851f22fe3f9429c8de3075a33c46818cf3084610e41a68085089e334c3418ceea1cb017c68350bd80be34241ea90bd1dee341a85ec05f00c233b47f28cf1029e341a856c05f00c633d406480b905620a9c67e90ad19f13f9629f8fd79a0e0f746824f3987aa2552789c33502493c16359869504c11a0e01c86829dd717fc2fc84e89c2f018c7cd82a7049e018477a80c70172052c79c81ed031e069480f8e169d1b15d48ac4df58d5e0bca6f1c01f002242f26efcddf1e0a06546fa4ddf832e06446f14d2586de102a1a6c0c700360624198834c99af22846788cd311b7064c67748a1914233640ca8d249143065c0c88cd68c7f08742b64003801a000c31f48938a9a1592448c3df07ca3a323facd0107ae33fa3d5c8930f551dc63da8ddf0fea1dc4448806300c2017c00d80111fae202c7758f130c36236c7918ec306b6051409b88a1231621c27ebc5a11e271ed46ef87f51122018c008801d1dd608b47898f231e8a0d9412c8f7c9e27093c12990e506ca3d6276bc11f096d377e3da80c7017207c43fa8891019202e403082d91e46094c76a8d3782963caa3fac7711122032405c806300be004400e8d9f1ac23c4c3fa8d3710ee168416c8d75045a353c12587b49a6f018402f8d210036004469b8ddf0f323b5c09587ab023e341a69bc06300be35840308d210022007469b822d1a9e092c6ba83591b0a0bec3ec821b10391dc602f88910ee2018c008801d1fca3c4c42c8fd71ac21ed446d822d1a9e092c1af8d749faf0194031806107be47447788f9706b63f5c03682fb0f3d3f96032805f1b3e0f7c7f251d180ca01841ef8ef1239f052c79b518b9dae04aa7f1cd11029e34b26cac06300c2054c0b28ea69123224430d8eea912322446ca8fe2a28b053c69548db8b36236a7bdc4cd1d5d3d063ef821b10b93c36032806300be3574755cf4104b23dea6e8c6131dad361e032806300be0f741f48d5c9ae7086c17a4d378b3616846e848af8496093c6ba42f585ea4672448cef71dae22423b8c0c70ee202e40f8806100be22bc6b98eab1a6e053c6c38d1e9a6f3aac02f8d871a6d3aae030815302ca361c7554d739ae63c346c38f389e1b01840a58d871de935ce02f8d871b3522be3b880c7017207c445780c900be004400e822d1e1a35cc87291231b361ed4125912b1ae9448e12787b4a1cb018402f90459d6e353c0a58f1c9ae7031c05c81f11e1a004400e822d0192018402f801b0f6a35cc822812b05b2413467981491a1d4136129815f1cad41163fa80cb0192031c05c805f1dae14dc77b849b20ae0b642438f5704a635326b9c0c90172018402f801b0022093c1258d7302560b64821cd15029233e26b9c7f50196032406380b900be3b5c29b8ef70936415c16c84871ae53c36008801d045a3c8c78687b50fe6086c45e4f2380c6018402f8d611d86052c7914771915e1fd4775806300c2017c00d8011003a1dc47f18d611f363b0c6c3822d1e8a05140a58e731e4604ac1b28ed71efa09646ef4d87819602e46c34fe3803600447f18ed702564106031806100be4104688815f1c414106031805f02a6052467a4f0d80c6018402f8f0c9fcf0b7c10d854d233a182c8324fe39dee16847f18011003a08b4031806110321ed43f988bd026e086c7574fe380220074116806300c2017c3d787eb114e086c786cd3d1d8b054c7574771915e1fd43b88ec51dae3bdc6cac59f1b293bde45184f110ed3b5e0328061093213a2762cd950b3e224644884f310ed224e4498239101d236e40c8239117d1fd606580c70c263c323b8c0cb0172018402f8011003a1fd46908d9b0ee2377c46d8d750496353c1168d878b4212223b8c06100be019400d80110c2613a424c812b1a0e0cd43b847f59dd60194030801b00221fd477a8d870c2613a424c812b028a3a6a6c3c0611dea377c1298fbd06ca052c79c47f580c21fd446d8ed504a61ed23fac0cb0172122406580c70172006c008801d0b4208b424381450296361c881812b1ca2398c0f687f5049e367619b87949b0f377c46d8253049e3d62457c06500c60184008801d09ca22bc69d8d871df23e746ef824f1ee208b42d08ef69b0f018c0308d871d8a22bc69d8d950b3e3bda6cac819117e08e43da4d87915e054c69dc06500c2017c6cf8d23099a3652409c06100be348c409814f1b0e0d6c69d48af80c2019427288af00c2018c02f8d9d1f3a358c0a98ec49b3b018403284e50f5e) (q (ReplayFast.packedGroup 6 0x3bde0e8914c9ddf0af47fa4ee78afa000a755c1810a193a7e040808322cd38de23682c101a535c66b88d4b04a63d526b8c24b049e35c270bc21d052937fe0f385449bd307f483a4de3823e479a6cfc21b0acd367604280830bca16d26cbc33f0c4d361e15b82469b030864130919d1ad31c9c3484d53804e00541164d3b820a0054014917f076134de07690609a6b07f41224d33a26e44ca693c41b21f90d2e1ad834a9a4703c4054463188ce0b042de85dc8007000c3184d1f8c2e128429684e298bf14b48cb49e9809e04b20d4c1a913d23c220b0c16119d9316e62d85cb18bd34761c5838913ad1416644838b18d9045608a850483e7010c0f94d1b8936142a684c1d1025d33ae1b890f099b30db4212840a95d7163444e49559d56094c66c4917838e03b484149058aba105c2df45db8bb6245c47d821b1209245e10b8219122d176e47088f3043a238a2ecc5d901a2176a459cd0702a238b2451c3e308560374224836b114622e436e86fb08e5228e1f1842b00760374277838d22e211ca0dcc081020606e4319463589de320209cc08100ba13240de86351171040603c8077017e00641e540c78afa22ca00fc06107aa04e4451801f02020f841ef8ef512aa018400f88a30272347408083e107be3bd40638ef90a7e1d9e0ab8eac818f144c2a1810107c201841ef8ef507b63bb428987c500c63b0c3b38ed504a634246e980c701722bac75b828f1b3a07aa080c06100be018c6908d1107ba0f6468f8d1b0ece34540808ceb2366348c2648aeb1a1e092c3d74ceb80c2017c690853f106b056c68646e783ee1b9a326c507031107c619190308353065c0c88de8803f04e40a2801e8203040441a401f8272052400f410180ca018427285131fc9007e02f8d1d114604e408c80c70172050c69c801f1b1e0f5c6cd836103e214fc26191b31b3e133c446811f0fd5007e09c8d1d00be050c69c836107aa228c02f8139023234740a18d39003e366c06380b903d6063c224805f020203240638055003a06a40d08337066233ac694827d01ba06e46b4906d0692361200fc05f018e02e400f8d991c6e14fc8d98d9f0f8a133c0f581a10c9a34a268ec13900be34740a281491afd3476451806100be345c1f08edc9a1302e400884392399228e09c88a3028a342200fc01f002210d429c918907593426032806102be3bc2680c333014533661278f5291b3065c06c8098914704e402f806500c234740a48d92913f17fc2604813851e026a341c1a103d5193628684f7113d0b5e16b8d7b07ce3f0216bc3e107b235e209cc1390a261934409868311b2228c66c854105ad336628991b307aa150477b48a380ca017c28991b300c2364c68e84cb0a82228a46cc5132366019403088d91b0e33641f48eef1f6e132c6804cd980ca361c2898061003a3f847dc8ef107ca3f6c7468d090a82378c8e748d98a2600741ed83e107be3f747de8e8d1ede150470b48138272144c03088131e72349c1f088d919b238b246cc1391a4e133c32688131e720f846998513236623646808e829a67144c0318cd91ce5349e09c8f390a2601940308d2719b238aa693c13910263ce4289806502a6336474b4d0184a61eba409cf39102604e446cc51319b1204e09c851323660f54032806100be340467d8ced1a0e133c4098850906b0f5477b4813a3663bdc3e2c3610a851d9e06480b911b244aa341c0650ece1a0c1f083df1d351d9e032805f1fae3402326c1390ece19341af8d968ecf144c1ea80cb019202e4244854306c644aa326c0650c9a1d9c1f087c387be3f3a3b3cfc9069b0fa47e342d78a2646cc030805f1a42133c4514139869a04e406480b9003600443e28f1305ad04e61a681390f860f841ed806110261d9c79a814b1dd91e560fd87648ecf0d3409c87c307c2018c030801d106a3b547618e8d04a63adc3e287671ba60a3c3ca4835869a04e43e183e1102634dc1a681390f860f844098f230272094c41a834c99cb087417988c38f0615b23e1c34d1fca1f0c461468b855a1a2a3e1c13900c201943e18ef11fca0d3466c853f239d1f0e09c83e71fca0d3466c853f00ca1f0c799806500c2052c77347c3869a04e400e8e8d19ca1f0c3d282c904a63c32672c01b00223c4c03280611b2e054c7684cd99026150a09ccfe5069a04e4461c5491027006c00881a702491936032805f1af635fc1ee8d7c82730d347f288130a7e3a7c09c864c8d531a04354464d81720f54065848482733f941a68813027219323b3c0b90022439a326c64d0ece017c6a780631ac2032486a8d75049620d63d287c38036004478947678a7e0194030805f0ece34740a78d348ecf018402f83d91a36053c69946e78496230a353c01b00220492326c01b002200743e18746827310e421a84231fca0d34409853f018e0194031806100be007474686e7065a19341a9835f106a35b46b78d551aea34bc68a8d7119c2349c266844f01b204e2326c3331a76017c8e480c900c2007413e87670d4e33643268cdd9a1e45146a7464d80c6018402f80390136193435582cf04963f8c6b04cd980c6017c15382a51aa51a9e02f91c900ca018c030805519ca336466d8ce719ba33546ff81b30496113c3534d3b8192017c00e828704fa360466d828919bd1b9e1a6801b00221b9c19881248dcf10e44348fe5069a) (ReplayFast.packedGroup 6 0xccc1968335155629441148b231252062c10d82cd02f23c2a366d2d5104e208c5be86610d9a1204410d2c1165d1b3685891cd0a5205045af92d508464b145a184f10d9a15e45af8b43090a0f441de80f71e6e364c0a58ef08d9b473485885290282108c96a8523083e2d9441388230cc244145af882510422ddc2cf8b43090a26e406a80f700da1c3c6d08d751b3204d415584030cb61b342e652d58a4e11848e68b7ca5a718542eb8626a5a3124c0bc84faa59f048484b43ad80a20eb2966c5290a89424607d9090a58b2df4962861d06c22cba965d055207a425a964c1e925814b1e291862aa58b183c5be467189220474259867120a94b0e15d91c0a5830d0c1a080d2a57f148c2a2522382ba488a95ec5c11dde166295dc087011a1102959c491096942f628985429f4701440954f9f84d60a420d0c51f1c8e06842a14e478a3e465a698ce451a62391c67d4f4b862e3d327a4c3990049382e30c90bc9c073e7c7a4828f1c05381e04692b29bf737ec7d18e0b051a3d626fdcdfb05120a3c7034dfb9bf60a2c7a552b9856a09f295bc26b06394ad602380769e6b00ec79a515d83fe0a0a459c30906162ab20aec8b302ba051c6904fbb804e45727cccf991b32094c7dd52b386e600b23b3c7671ca2341c0a58e2c8ecf4ac43b38d20a563050c0a28d38a54f4a9c52152af86fe106a939c0bb24e5178616385e0a55b11a41e6529fa456143a649d271192631e26edc4cf186535ae94f8e8a9a8735ac6a18ddb1e7d097e10b825ea557085c84952a982221812953cab904d62c5a950c0cf079935ae9508d6aa54b007c3d452a3858a090a950c2590496355a94fcee5028a36126b5cf791bb635aa94ec2e90c094a6e4d4898ea53304240858604a52f0b8416f8b20a52b043c2744fbd83f63ef2949ca23047232ea948c23904c131de63b928d89e64a3263bcc7709e230ba947d29109e64a3a948cbd709e22ef2947c4ef177d4a362778c3ca5174a2c27984ef18754a2e63a84f118594a2646182eaa50f13a488d84e2a50b143c29e434f817a02ec1a75283953208745895281843a086c4c3527f86e20f3a440c01f110149e629292792239420e2e59082a4fb0cfc88e527b861a436a93cd0db0a8607941a5527785be479293ac6eb0df149ce05f853ca4e312442498c749093007c424526f88fe11dc069482d905a3fc2936c30b144549ae1ca84c0a4d300ac115518ba3162b2a933c2cd04c9499684e8472a4c714c43125147a28e495a8f0d1e1096948be91786aca4c3437c178525f85be0c1c8ef51e5823e13cc8f242f98c1e187418182f8a2d345a4216463d8c7a1c928f3c0b50e3a145a3e9c7d323cd497609b84f1077a3bc292dc11922fd480610d92008fa71f4c3835259828a3b5292bc54f0b65495686982f2a4a708743c5525186122a82927c2391b01197e357865ea49b154430585cb224708e42c0447588ea448a925c82d0b61492601584a8a48f12d488a87f8a48b10242165243843a47b2920c60f243148fe88a856ca47b0b7c24891e4a47713cc2778c328a7702fc29d52398b92144c8e65237822204fa91ac6150c4d48ce19d8660a4630b344e6522fa09613ea8fbc2df042e47da916c33b1f8d477e08f91dea457119420e522989223fc2913c01700560eb2912c2cd05213fe686b8ff88fc7007c3f152239dba35fc0a28e88a443107c90fc46508ce473290ec5510b9616ca90dc0bf0a6d0b9617282e7005926a6183830b1351462e8c58b30a29b45342205219861a187290bc46d0c4d48560688536a4270cfc314521186e61072907c21705d5483624684baa41701240515209812a40fa8e7c21d239d481e2f982f0a40b00a400c8124a40703bc0515201843a25fa81fc2df02360c1c81f819aa3ff01441d751fd8c3218123c3c78705e547ee07286e69ad335a412f4c93891e324a4bbc21d043625da8fcc38b0712306a8fbc30505d5474602983b08963474438384b0a3eb03b405151e3a3c612da8f9c38b0ac915fe39d87290afd060e0c1834721a2142a8f8c6b30e5646728f7c2df0c1618ba436c01f10d947b616f82eaa3d3153c3c351dfa3c6378a8e6c60f0c491f4e2a791cc886310c43e9856aa3a31cac3fc452b86fe14aa8e7c21b130147363958566a393025421851bd8e5a1cbc35b8709237a0bc28e3c45b0a8146f62fa84b4a31b03c4052518b860a274a0c2c4a7030a142a8b8c21b2339456630b8604a2a318442cc514d8842116c22151478e761c8c3fc5145820e049289dd1430a8544d60148019025544ae08c82eca24711f406950f7894600b2828d05121ed4456384872ca1eb18542cc50eb841e15da873c54f1b3d439630984e2a1ab04dc38750bd894a1812856d1bd1afd42368b390512125420e1de857ea0db0ef474b506185c218242a690ea9feb0e742bb43a7874e3f9611285769fc70c0c8c64fd7838a034a7e3c60f0c5120f6071883c8767014c1d94fbd8376423209cc45502713ee607980788a37112c28d4fb783a245423b0c0e30ec13ce607c913a902700e44094ddb84aa376a422c1bd10890f0e22b83c29e6b037487a4f338572471a268c48f09a109c615782708ebb113c3ae475983861d6266cc44719b13c8e0e8864c91b300dc46c4f0d838e04f2784c10d228d1d3e07a9114857f035c3a7411583a204520f8c2bf03e1)))) (q (q (ReplayFast.packedGroup 6 0x41f60bc8ad4887310e48ad50778a9a47ba257c959023e247201ec03d095d40b6170902984d60c82810c55b0b81407e30591229ed3426c12f4f138e621ab2781c55b0a6f173c2e041d783ae14da2c2c5850b1a181494a92869e03086c18282df0f153b9e103859886ff0dfc28184209c9b4a640164d098a1e34242844207840e41da725cd4d07c23da271dc01721d938e602480aa824701240168123015537ce1d184ba9be311b496146a98b9e473217ec46d08ca4552167c23905c60bf2019c0e1054a07e4019828904b20b3c35482209bc312648bf84bb1bbb0144814463d8922153c1c58565081218f26ecd17f1b0b014425d437789260dda6b3c05102490d566b38355032a3c026bbc1070216142a6b3c19706a9352e0cb81911bb134a665184ef1911344e22b8ee69a17035c0374aa9836a039c32d4a4f85820a1251bc45d07a1261e960862890b3150407d85429047208c0ca81911be5208e6f081971e051dbe33d8db68c97192c6d5476d803201d2355cdbd1c7e064c728467f9c72064c725467b9c9a064c71d464b9c66064c72145939b6a36ac6db845703ee0dac1ec882286ab37c40c88ddc83670f641b581fb08ae208a0bdca29134608744c34167842e0864587414d829a2aa410b8a4e829b086c10c8a3680730cd419991dd1e2600e41aa882481b34bec06c814f029a35fa06cd2fb1a2e059c690403982f63c4c0ec92e90a86152469491dd00720364146805106be0cb4092802725724bec68940d981b21db43b78097220a192c33e81df036a06cc68c81651dc905ee0bd8f1303b2152469491dd0ae60d54412828f07ee23fa1aad2e900a24be20bdc1d901b247749748f130a92150c22f84b91a520f5442c817b0cfe0dc481085730b2606cc0ef867b06aa191c86788248b270f541b890210d560d54412907d0b263442355c06d0d560d5441245738ae605940a58ed48ae7352c68a4355a05a080c2b9860482f7014406c835f06aa0cb40928d09004e03fc68581b103be19ec333817b25f64ae4689831b1aee34640aa8d849a27359c0a68d1290b3076406c91dd25d23c4c2a1854900a234a429c84f50a0e342c0d881df024a19ec07f866702f919fe97b81d90cfe150a412d2ff02ca2162355c0d9219e407c32580b10cfa077a33fc3d500a203641968d09024a342c01380290362077c33d867f0cf2191c35590cf2602209497092fca5ef4bdc0a58d4b829e35d2412c27d0506209415182c11a9645e404c8423075d4bf697e816502963b22980c06d1f764bfe6a7814f1a1d4bf65be8d3ea5f705940b1814b1db94be67dd81249a9701fc00080310dd235242278d4aa5ef3b5468a83e11da14bd61fb8548a5e74a640924f13a5d204140288f12a5d7082c13e52e9a3ba0764974815b25d6150a978c1cf064e44fa977c32d04f94bb6232888ea5d347740ec92e90a86052c97281651c594ba60ec854325ca4ba2975d2e50ecd4ba668392e7829e33b2972d17f03aa12f424f813ca5c707642a152e185160a941674b7d8aea2df296fc20b206d4b762c48604a5b30ebc01481249a53076496c854300a2063c8ee832d1a12064c0c78125020a342e6858d289d470dbc22783c09a1705940a78d0a9a5334a40a58ea2a5b34b6425e52db8176033c24252d983b247740cb8193031e150c77b8cef02ca38fa908c45b24214b5e0ec8548a5ab0b8c18f52c583a2061a724c1d5028105660ac8e48a45727cc04a89849c9307647228e491a6115ce2b98b7c8d2f07e41448696a3bb076436bcffb0a910af636b864e840b081415e9074a2bb29441238111019a04ea8a9c6110c26439612380cd0281002e231837907a5002600483c1001600343b2507b8932139a7fec2bb21763ff2826c3dd08e540961b9922a9f3311642e64f238832143a785c5230a153b2e082813e9c0f0b141234dd583a605026d0c521238e14226ccc1210ef12df6029822e96ef119420d4b718c0617f42734b659d960a346ea4b5f9fd612ea5a6c0531c0d2cbe0e2808901f641ea591c1c5030d195602b865494a3081c12245938b26449a462c4551171230622484cd117122fe227836f077d0836140827d041a16fa45ec10d1e4512be1b583d9095e0e32381c5550b811b9638186e490b3052c75b483b8676477240cc0e100dd09ee2ad827a8fe716f420e47b58f6a230440c801f10ee167c3f98819861220623f9c8bf1182231406580c90bbe007c43b87710a263f1c3f985a1117a153410d8d9f0e5e1adc849883b067e2162462c8c10ee2144c8e688c493730e7c8c8481381b6204a494c1051e19209e127904c904b0a64818915d045e0b048bc48238afa4094063440388064b142a4440388062cba410c60f0c4a0b1c7e3440396fa183c2018b4d08f62d0c4108b5f09e211fc23b882710464b043138fc70a52034c2eb8b7707a226e403c83bd00da364a410c403169a11fc23b88271046208488e4403a5aa100c88e852521620b1c2ee8b7d0b1a139487284a5211d1b36021807488071b344948b5f25aa108c2378485017a02ec06a80fd01ee17740a08b4316fa13c430a85790846209452886290a462d9420f858f0b362dc44dc838700da1c3c7cc8d751ac20fac09a84030dce1b94393856c94a34b14311854292532df496a860f0b3e16845b886cd1372454c2ee80cd058e18a42918b65165e) (q (ReplayFast.packedGroup 6 0x1114069851b1b7e1a240138dbb218e03dc6d78cd304a614646db844f1b72164c2bc868b1b5a16f445d45938bba177c2dc861f0c09146e22584551b6e14662ca85931139088600d80210272035497c80d308c236ea057c10d1b4a06ec1538dab0166006c01080270272370411080d525f2034c6dd845d08be116c6db8dbf1b7215f427b80af0e861bbc7cc875d078716b445d8dac815f4be46dd845f1b7e116c6dc84f7015e0c8e38e8518844337040868da503760a9c6d5805b010202cc191866d016a422438e86dd0d32131428d8db70afa08841e183c51b6a0f540068765256a01b4669451b898a04346d281bb0052006c010813909ba36fc3ac851b09ea13dc6dd8db9226611d4275469982720502336c10f021a116422b84531b7e36dc6dc811700150c8e09c83230c320502191c5791b8204346d281bb06760a9c6d5805b0102044408780b301fe00a400a80270c0a156c2a988bb1b5a0cac0fd831b064609c413a82870b5e36e433680b50f2a41cc0bf822b09ea36a480d82190c5a2eca336c10f021a00a400d80210272111422c844d08ae10746df8dbb1b6e11d408b90f08647020405980ff0d3241e4839865302fe115c22984f51b6e40ac6dc423b88220c6411d42b38272050430c92dc816702cc15182a7804e41d2059cdab056236cc1538daf0272008415180b303ee334c00d8f33055b369c0b28dbc816736ac1588db3054604e40598351055a36b415883231b6502ce1598dc108ce36e42368dbf055a36b41588db3016602c415180ff004e17441428319064e369427b88450cda1c8428c481988ce16e48e541f980ae112c97c81390dd21bdc3af81f9236e108c27584f503aa479a3a4c3f321e10d760b28da6853b094c40c41f9a5f211bc6dc8e45088e11ca0d9c02f19a636ac0d98255049e36c46d4829d238506ce2e48dab0af200bc66981691b623ffc8e182b5050e40846d68749036616bc6da834f1b710756262814082c70d741ac8da702c636c20e9c0f700f104e68ed8da7027236cc0e981f91b4504e68ed8da703f2368c0ea81391b7d476e01791daa5f3038c07392f8a5ff449c6da52fd806a36d2880c3d72201442e14284210632442a97dc0e501c24be66d3802f19a54aa68178da292eb36b46d48daf05420a244ba51dba3b6334a908c1d10c5140be017902e827302ec06691db19a6404400b813920ea36aa09ccdbd23b6334c0178da7029e368c0e68da501760ac40b28cd3200236d403c83f507fa36dc6dd80e70271476e6de91b702ca071c6d3437b86f61302883c0e30ca9432e8088cd2a19311ac1e950c581f2432a11fc44706da1032017c0f3218a36dc11f8dc1005e36bc15d911106660b62017c02f20b2368a862c3f51f7140be0fc8da691730c6c0bf46e1a36e334a340c10f2551164e1f98dba847716b414241f9829e36f20fbc05f01ea034a0dcc3e11b7903a60ea813c80e30fec95a402f80e236ac15380f300ba40046de8db506d605546d890c9202601e46d4802f07fa07dc1258dbb089203a446081b90db61b846d290790d02418c11d82fb1b6607e41ad82db1b5901c611f8dc101e60b142c78071048508fe82c8da3047e476c6d7423fa29236d422b90c51b7a22e43709063205e36a411f82b71ffe05546d8423f876e36ac2c982b30afa07dc126823f1b620bec1b291071b65476e079807907fa179c6dd50c5898a476c6d181c72189476e2668dbc80df038c03750a587ba36f21bfc46506fd1e560418794a01f092c1298da919a63f762f3900f1b752aa62be84570dba19741e0800d018d0d3e21a921086970a9c3b286e703f636a40f88dac83df074c09d80151b7a0f741f08dbb21e6334a0d7c1af1552369c83f810d028236940de81bb1b7e36cc1ad834b017a0d3c1a48525066207ba554c1b11e1236923a7d2e907ea36dc8a48db501ea020c159805b0afa115c1b590591b4e1d3c6d9807907aa0ff41e08aa91b7508862be836b08ae0f120fcc1f9051208848528ea9a2f64252750c58b23b5363e1f78aea8f131e246c783df1fb91e261eb83db1b350d561aa87889a733a8469c8f2f02a23ab2750cea102a605a47544e1d82a6057c0b28e1ca2e702ec8085117a22e0a341448dcaa22f37141458eb29203138430248fba22e240408f88faa22f046c08e8a3c9d33445c7484e459c8a3a642148dba9c8b10ac2128db892af00641e6412d80a204b248cc957023e246248fc11f023a247a698c49122e613e24e8c113030d1b3607b86cc9143057c450498f931e25dc4e84159866a04a20a3ce451a62056467881471a194bde07a807aa5d303d403c45ef8aa217ba355c17923b106a60d486aaa4970e8c95d4efd873e44ba6f6c409249613e26f5c28d0516395a6efc49323dd1dde3bb8e309acb37ac77e81951c8105de95590d31f3d05ce0b981770c6533860ca8dec91b7236c678476f9bbe1dba66fccdf1aca336c1448ce09acb0a2c1468d409a7f030c060802306912aa63718aa899bf337c69f828f1ac93c1678282ee85d300ac01482e8913f0e8c44f917ca5c3022c04690fc9fcb0ea47f252c381de02928eec559044645f2891c52d219944160798656a1db266c581821914812a468e78a91042e287264bcc9714150bae2f982eaa117086c84550cf83ce150a832d0650ac9424688e90b12272428c1a083432121) (ReplayFast.packedGroup 6 0x4346d28111021e00a407080091b6e000c0de8dbf015f13742c883d28007008400d813901c2034c0018da7236206bc6e090c51b5e11340b180d5015e36cc1538dab021a369404081170695000e0048db7035e3704014800308b211346df8dbb03df13743a44003821a36940d88117000636e40d78dc102c6008400d813901c2034c06a82a71b56016c04080b301fe00a401380b50cb241cc38f87950b9a36b42d6910a822f00246db80031b7203840868da50102043c05980290af2002c1e6811707aa449c1f983f51b7e36d46dd81f919a500260d78dc102c6008400d813901c2034c06a80af1b660a9c6d5810d1b4a02cc2be84570011000e0d78dc102c6008400d813901c2034c06a80af1b660a9c6d5810d1b4a02cc22980031b6e15f4004c1ef1b4e06c400441ef81aa00bc8d890a51a26334a001c00301c20444087802903de0f4c30a902683df06bc6e084530042006c09c80e101a603541538dab00b604346d28081021e02cc26281171b7e06f427b91e6800706bc6e084530042006c09c80e101a603540578db3054e36ac02d810d1b4a020408780b301fe000c6db81ef022e0d446df8319037a41bc42241ef835e370422984010042006c09c80e101a603540578db3054e36ac0868da5022202cc07f8221250a36fa001c1af1b820a9c6d5857d000506be0fb80e10bbe04e40878111015e36cc0f781af1b7215e42ca80031b6d06be2dc81af0c0907be0fb80e1015e36cc088810f1d421782001c1630042006c09c80e101a603540578db3054e36ac0868da50166113c00481b11b4e00bc8d890a50006334a004c1ef0011088602d8081037a02d48398351063221120fbc1630042006c09c80e101a603540578db3054e36ac02d810d1b4a0204088810f016603fc01480270c42188c3028dbf037a08846dc845109ee02d432d90730e3a1bc4422851d063213140fb82851b5a1e542bc85dc83ef16b42ad841121920dbc6db41638042006c07080af1b660a9c6d58111021e00a40b18db70ec60fd46698dbd04a636bc799835c82c7008400d813901c2034c06a80af1b660a9c6d5805b021a369404080b301fe00a40b18dc10afa403c22b8daf03ee3ccc07e8cd31b4e36ec12a81b11b6202d432c8761222641cc38f8db9063205fc27a85cd0b5a10820b1c029021a043c08880e10042006c09c80d3054e36ac750859301aa02bc6d9805b1b4a020405981af0c0a177c3118dbf037a196c37881631b7208862dc86ee835f1884874416386de13dc20885ad0bb903860578db3054e36ac02d810d1b4a020405980bf088a03840b181af047636b48078daf0e9e334c12a8db122260d6419782d0835f0a9c6d580e102c636b40868da5022206bc6db846908c611ac6df85111b7237040de84f70b5e0f0c50c41af835e36ec1538dab01c2058c6d6844500b604346d280810166088411dcdc108da119c6df8db9037a13dc19180b4844307ec222810d1b4a02cc00a80c70afa1a343ca86e3037a103c6df836f08ca36e20d7c0e102c636b422280bf015e36cc1538dab021a3694059802108ba436422f8db71b8236fc2be81bd0f2903860578db3054e36ac0868da502224be41108dbb1b82117422f845b1b6e36fc2888db90afa13dc0d78cd301c2037c6d78da71b7a0f840d98c4308f23ce20d7d2f91b7600bc6d380e5226236ba0b1c445054e36ac0868da50166058c0de81b11b7e369c236846908be00bc6e08db71b76334c2be90a5000609540d78db082c7111405f80af1b660a9c6d5805b021a369404080b3002a02d432c90890cb641cc83186dd0de208ec6e084e108c6116c6db8dbb0afa103c006836b018e36d48078daf22920b640b18cd2881f111405f83c10eaa103a270c10d1b4a02040598445054e36ac02d80b520e6196c378823b1b82422436e80bf01fe00540138db907860a1418c88451b7e11a422f8db71b7615f41b790b70782103e66983d500e90f0e6dc8dc1088a0204059805b0cb61bc484486dd0b5a45e41e184f71b7e11a422f8db71b7615f41b783c108e210321e1c44500520054208840f06de0db42118db71b6a0fbc1d7423b888a03fc013846b08da119c6db8dbf1b7213dc422836f047502be1538dab00b604346d28081016603fc01381bb015e088428c907309c21114235846d08ce196c6db8dbf1b721bc427b884506de0c6c1e1841089c302bc088810f1d42146483980af044204346d281bb054e36ac088810f01fe00a4013859309c21a2c6dc86991176406c6d684f511711a2e01480af09c2146c6db8221021a369404080b303760a9c6d5805b021e04442c9865b0de21464365802706de1a2c45d8dad06360cf2345c05b027216b420884f50e8618142dd868a8e87187c26f853c89c302bc110810d1b4a020405981bb054e36ac02d8029021e04442c9865b0de2146483980ff004e36fc3a18db909ee211418d8dad117616ec2d6860508220dbc6db84e121911d0e6d286990ddf142c210469980b616b42de868b9f7a36b22c9c5931b7e11542288db71b721a2686488191201164e28d8db70b26113c6dc451b89ba432228cc0af044204346d281bb054e36ac02d80810222043c0598029016a146c6df85190892111c6db8db909ba165400545198052043c08880af021a36940dd808101660a9c6d5805b044202d4010801b0272))) (q (q (ReplayFast.packedGroup 6 0x2bbc3ac870f088a4ad4261476395f21d862928b188ebb2c5c3078b188eb32b7458886f115f21d248cf925c8eab0b8c6fc474f866a2b223a4ce490de11d0e2a9917c8e3f04dc2778e2c869f46441a7916c8de31bc458c471d8a9a407a378c7fb0ffa21642a185410de21bbc8e68b168de33f1c58b46ef88c204e2373d11d027242c2342c685097507e60fc8fe08dc7148c8e646e190b212142a046d38242066231ac5670f0618d234ccccf0b96334234bc5cf22a91a362e285bf0582177a345d23b184a13c4638446b88d6445c6e446858a823fe42a146518aa647f22e6ca5d0ca228ec08c8a49060e425c35686b905be1a14536860d026e37e4180833b14f619844bc823914ea17342e7821b0f1629da342ca7b0d0a1264094927914e11a163098651100e0c6433686850d130ba489b468592f2403451d8aeb0cc2473410390af06b20d6c956829d0b9a086c412466d89d20414943466b9a3e448c02d91908ca3194452a465f847204dc180465d867e19662e786608ca30cb452e463585c20bc2310d1f105e5052e7908ebb0296355a2fbc409105a16c22f0c49922fe12ec02883af00520dc494345cd8b36167c5394595a296170419d82848b2714b42509176876f0edc274451da40e159a28dc21d0e4e1abc17585668a33153430485f685370b8494441618aaa05fc05687e503fe012c14d81608a23163c70344e18c2a149c245c5d50c4911e66c684271b15114e4088ee888a3114422989f088d7023c88b8eb1051e3b1a231d1370795115e00b8027024d114e4ec8451070a2782228cd1d13b111162cf88068823246408e811b15d902a607680a8881f185431443c5a1ba18a21e1c4eb07860ffa072c0e506361a5a1e1c45b08350eee22891ae86fb09ac90e435d8716491a1a8c10b21ed0d2e22e84e4865716cc8eb831c8313041c0c4432380924632168c107038a062215cc0ed056f012405242b382360c1c0b6865f0ef10ab610d8786854f00ac13e82830582241214ec29d054e34bc1278f1e854f09641258d2c853b3c6c69582531e310a16133831c84eb086c3c54271823a047c48a423d811a11948df423b80b20174715422b8c6a326a110c47b0885055691181550442389c0af8d168443054c0a48cfa83f31e241f28d9283ef10248b4837683df03f480440d981b234e20eac2e1043a40b41358e17032a0bc20dcc4991be506ce0908e05096d06be16f91de82ff10642e24161814602f4078848b04fd057607880a282ab05740aa816902c1058e22581c30dd104e616391c4822f039c89240e18bb2177c23385c481bf0dc487740c786e20f2a037c03507ca01ba059c58d237500be22d80b28007000c01740b580a615d411640b387ee10d42424003a552000c09c813a815f011403b40ad8aaa15da034c37d0aed00be66982ad005e334c001907f236d016e1b88d8e801316f452740038006368c81786e0800702cc07f8029021a043c0888da50102000c00480691b820aec16382c1058a36bc6d98dad1b564bec18d805b015a02bc6db851b1b7e1a246dc884508a241ba057c1390282000c0348dc1058a36ac1608dad03f602cc00a80bd057636bc063805b021a36941638db306364bec087832b0012020408880ff004e25d4057817f0cd641cc34d80b504e211541438dbf0456137c87c40af802a000c05e80691b820b146d582bb1b5e031c1608dad015e07ec059823d2022334c02d92fb001204346d2808109ea037c3208653089e11241dd8db91b760a7429c92fc81bf13d400180691b820aec163810f021a0b041958da51b6636b418d8015017a36bc1628dab018e25d40fd80b32022334c0688029004e41e4369827104ea0a1c2d6822b0842158c2ba8db91b6a0dbc20483db006a0e3a063c253219502be00180691b820b146d5805b021a36941638db3058236b418d81fb057636bc97d800901a2020405980ff00521a1432e90790cce422413a817f089e16b405740ad80d23704088810f1d4101a60048003021a36940408111021e02cc0568daf056a0adc6d68dab01c201a43a78cd3018e16446db40c79b56016c22b865325f2037c6dd8da7036636f2034c0e10d0a000c0568daf056e36ac02d810d1b4a0ad46d681fb00120204059866d0ca6045c6db80c70e9e01a46694117800602b46d782b71b56016c004810d1b4a020405980e10cda194c97c8dbb01a200a48f540e1821a369400180ad1b5e0ae46d982b51b5a0c6c15b8dab03f6002406880b301fe00a483c866704ea05fc2d685af015f13d42108db8815b02b46d5810f0222009c1598244815b403c97d8009000603440868da5010200a40568dbf08b202bc66980e11b6e045c2bc83f50799045e0708db725f602f4373906b1b51038697d857d0dce3f746d440af8012016c0868da5010202cc84486dd0cb2418c09c80af1b6e15f4063800d03aa0f12057c009021a369404080b300060344088810f005202bc1ea8762815f194432a8579006a4bfa056c029015a113422b8dbb03de36da056d2fb002a02b466985e721e636ea056c00900b604346d280810166422400180d1005202b46db81b9155102b626e83d3079615e41ea86508013000c06880bd021a3694088810f016600a400d8021015a06f40d881bb1b7e369c6d99017005e3ccc1618dc119a636bc6d58253015e36dc0dc8d128007) (ReplayFast.packedGroup 6 0x32443884930f6a221443986e30a4617748bb86e080ab1ed402a88ad1012237202ac8dd00aa22040b981f7112a0b64196883f1c461ffa0fbc8cf03ee0cd416c41f79052032405c8fb70f1a148c45b84930a261824030805f002204dc0fb847b0a7e02943538e1b11421d9a0fbc2d900ca017c1ff839f1196153440b832d107d05ce16c8829026e1f1426440559102237463887b511aa202445680550b3a232c2a0805f00ca0ffc1c187f90e4a412c40488ad0a26148c45b849306ee221c1cd889509de12c202ac8dd18e2235444087b50b3a232c2a783f7003e1ea423d888708de185402a838b112a130c08c82ad0ffd01562a787b50ed20b6402a81f70aca1894867862924261c943968727105217243c6833b107e1afc37a874b076a451c96a84330bd6101420382a504de0244049817290ff496474148699a22092c687486382be054c7124573853a15cc0b2814f104a092c688485f80c60184759885d849e3ae242accdf1bf6054c235485189ea106a3dfc4cf1d851ea63df859f0f5107de289852303ee22da424c06100be3874686814919e11f7e2e5844485d71c9c35782eb1b3d1e964428c7110fd1dc6031805f002200746ba8f7d049e3d642d0822c899301940308ed91dba132476f42d985b2370c424425184a2350216cc8630ee2032405c806300be004400e87a505b216841168dc31a851dc63d2886319a621a43b887df10a2202629291b28fbf21a4181884919a61dc42d0885d0b3e217c06480b905b2342c291885509261f7c2a68d9f0e4a47bc4044d0b860621242d0806300be004400e822d1e823d6c6a882531e8d334e181884910c61e9466985a110b9334e669885f0a9a144c4318869239a17243ef8d9f0e4a1cc480f880899a70c0c424859f10c531c6032806318bf156c2e790f4980f04642614c0384b235820eac7250e5e1afc35286b703a9300624d8fec97ff119c3124bd38b7e171416092ea976708cc1804ba5a10a0c025afc427057d1dde54890ec832b2d7c3bb4191832206540c98e4e8323000c0c88df6971f02247eb4b5f9aca065c0c88dd696331a947cf4b1780fe02146f245038a06119495745af8b5e1e22588c447084e11cc84e809a9467050c74148118b9628ca229c81108a6373c2158ef2961b189c29e49e99f4e133476646ef8c52150c3778540825b27a40968576960f157c13c85c08fe7119c3f94aff8f0e455c8a04af9811638da4e8c08121710c960e7832513a12bbe59e8b6b077a2d62244c0bb019e12222b4c54d043615a249fc93f20292bb602f80431c992b761838e22959337ac00145218a42143255dc6271be218a255bc2d31f552aae04182a5211129ee07e8488949f087417a49cfa136099249dc337066624f245cc0bf019e07aa231c4630b31206624f81248ffb37cc2ff917c8cb30e742d440c1956e19640608819066e0cbc1998b8b17ea24ec6028c0102f21ff45ed8121149e2ffc2d088b9259e0c2c4e748b98242124435686b5209619d4384916122d612d4200808f0706110445c47fd893245fc89787fd14f648141f792ac94f7184c24c8aba8cb30ccc32c80c11809196653d80c106662aac55b8ac90b36436c181817915ba425c35986ad0e561afc84a833b139e2ffc8738c070cb2300a56ec119024245fc5ed4ac981820cbc1998b8a957737842734ab7866603045624ab38b362c0a555c0c110320ccc5fa4a7b866e0ccc53d4aa984ce3c0a53dd27b1279293e2a686350436273a50cc3712559240606e890093c3119c20d49d982f2422a4d0ccfd02a638a248fc91f12b6046c579493180420492060c33301820cdc49889758fd2304249fd2ad1dd524c6897917f039a126430987fd1bc20fbc1b884e7255a246e2c392f28183246c8d9854310b20cdc19988c50182033c373927b18211b4e0bc92cf207a1b4a48dc819066e0cbc19985130a4a2ff45f2893f0922247c5c78acd02f2304427d90db1fc61c4214dc21b0535246655d893102422e9248ac0530aea430a480c4271201241608d811d156524062238636918b21640f5854291771494312862922721bbc851482d83b242f240cc32f066620b440c8c10895f12bc08e811b15e120662968c5f0c2e2062416c337065e0ccc309882d117614b462f8819903218a2416c6130942391c28f882c91770ccc60348b997a60e145e1427585c209d2422c3ef0aed20b68a784e68f171e543c54819839e0f123fec6131bc213a23fdc2b1055e3dda3f2c3371fca4bca3cac8330a111e2e250852d18be185c3149159039e2742377c0fb0ddd072e0e59120889f113c6924789884a08fa3c3c44922011d8e0188d0a8573132446241a5834a0ae2168c19f05a1073624c8dd8831b07340c6443981e210e2297c1492561060e297818286f70dc41bd476181da456a3aec04f20a51d66092812900a24642117c04f005a46ac117839916bd1d3e16085bd22c907e60fc878907c20f741ec8d8c83f307e43a783e707c636423a7cfd907d236220fcc1f91fb51d2623d839d08750b0e1618246888b111458342cf8c160b3a387c6a1052d1bc677b84e8888b1bc43b18b1915562c5c3ae844515ba1874186859f162218242d08b0d0a9a1d3c48d86f10a26148c57f8493102e0cb455b44459556111457c87610de11116262874913420f543a7891b162e1bc428984d1026e)) (q (ReplayFast.packedGroup 6 0xc0c1da821f0c7a16e228ec51d0a3204542fb83350c69145628a8b3c8c7b0e2c14d8ad68c6b12843c591cc8bef17dc28c852104e23f1c8e683ab0d16375480685a70b1a18d41c585b98b72305231aceed1fbe376c7ed45f78a4231222ddd13f0a1916e61818e23159d14de2868335227d147608a851d17851466138811518aa14dc5e585190a46313a28ccc4f00222d1417188830fce146462c85b90a9a11dc9608987066618ac2fd8a790b923c2c8bb817123b231722dcc5230a8114de6278521822a147629183770dc217ec6d0451980221854270898684e32e7c1388114855f0044307852310423f1c3f38343130e49bc90f85211bfe44fa138c395172d087e4c88add13b5077619d909483a3156c95e411583a204545c88c2715a2308c1998a6b184a0874170886f0a3a30842498335128605e408d82f10d5a1adc35f8519205a0c7c6148c2b0676165a08ac1dd0b56074410f82af022a2b5453782e1023e087417886b30e561a848ce8c4313ba439c6cf9225188a152c0eac2670a6d04562d5900d0b5607440ee821f055e0c0c1148023066a04a40ea8949167a05e456b91cf04e214543108e31022a312a0eac3030a3a07541a986610b9e169a0eac5b91c4629b44a28c3913b6075487345b9922228ec4c8844515a6047410c87d28a3b0044848451595ae277c7808c4c876b2a847118b38855f2b64624900d002221ec1818e23212230d210fcb9914aa2ac41578b9d023e087c806435d8e0e1c2c39586b70a39087e10e8303043e0bcc31089bf0a961acc5cd82cd0d42173c14882670b810abe2a7811f201a087e18182ad137d077619981d1977a16ac0e88b8303ba2f145e18a5d157a0874170811f05e218d435a854f0a9a1c245e48bc71bc61aa42928bbe83bb2f045e28491050e108c1ae8179108e2af4170812101822efc9478de30ce21c0438581db03ba412c35f86770d6e13ec8b3909522d60bc428a82af043e18da1aec3371265081e8e98b190e5d074610381d106ba306c6098c170a9e2eec4eb8335128204748068303055a2b3a1aec20703a216ec1da8c23188a30fc5e085a7066a251c08e835d091a123c618911d235242c4750810f211d0ed62dd820703a216e4307863d0a9e0ed45de8c250b4e0cd44a181790bee12342498c21216214942c684e28bef17dc7f885c90e2e1984364833b25aa2cda31ec5bb040e07442dc8c2b23f212445e4863d066a253408e84b50e0e1c04395904b0d7e47cc27d85f30a2648b418f463d82f20cd44a645bb840e07442dc8c41184e314c5e285bb24521c5c364863d0b92198419d92d5167d18f691487130e7a10242da826b066629ca2ddc179066a252a2dccb9d17322e445ca83b58716102431e92390769074660e8c2d188e081c62a838b18ba10243fc83b50bc61f5a08ac60f0d52156c08a81d1210e1812103c20704161a5c2d344c9804e49221c0c179012a066a105c5fb255e140c88c4207841613ac2d5921f08360e0410385a685bb08740908634840f183c2e79151040e1982105c20b0fba169a105c4c90b2e16e430786610416174c2dd827d0c0a0ccc06082dd17762f045e28bbd09220e2c5e3854d20ca18245df45b98992168c2cbc6151ac51326133833b0992183c96f83330d2e03045e08bc5177a12445c18abd178e41845df44c98d2e168a260c0ab0f26012426044b181561e4c02580ac82ff10640bf92f10a1911e629185ff0bf214242dc82d8880f15bc3024405871a1812173c2e702490e563078376871b00442cb43778022148c3b986ef05b109ee2e7827a85b3148c31241f78a46150a0d7c5cf102904ae1ca84ba824f0c9c0c540cb8d0204f2064c47919c502e61ed8f9080cb1544841406386d60e32030cfc91f1215f47ea405f85be0bba02ace6519f2093c72b401f823a388200ec3bd1f2900466e680108037025414b401180aa007400f82d900c2017c00d80110f6a055406c81e7024d007e00e801f00ca018c438886d101606bc3f1406380ca00743da859f0172018c3f587f70f321f6411c81f681731eac44681f7101d018e00e82d900ca167c008801b0256018402f811f00c63c548ef84ef05be1d9c683879f06ca094c3b8406380c641047394065803a1ed4008801b0256019403088090c2646cc274848d0172168444d88050196032408f879f103a05ce2f982ac81970b7c064c06500c2017c08f82ed0d6a1c2425a84b307060ffc29f8e1d25ce212205cc7b51012007c442401d8f6a05cc2d082d90b3e374406480b900c2017c008801d045a032c454881f0f7a23243fb81f7043604dc687833304a60b5442f40cb82e616840658dd106ee1edc3d7879f0f32153430482df23de41943568383180e0bb21bbc2d902e616840658dd106ee20743ec854d055a046408d84c30eea0fdc8234377847207dc4538fe70fd507de16c806300c2006c00881371d8641040fb806300c2017c09b8d951a2105ce6e8801f05b2018c030805f00360044438817310fa21dc4058137254a08e47618d11208207dc6ca4173803e166c43c92a510161f8c78087a48197374400f82d9019605cc43884930f6a2214439900d0a461f120b9c48d1ba2167c45484930f6a234c45a84bb0a4605ca065c7b5091a12f400f8579019612ec16c801b00220fdc2a481f783ce04920b9c3f70a81032e2468dd10196) (ReplayFast.packedGroup 6 0x12ec925851882a305447c481531d7505460b481511d8523566ae83d91ab5035e883865501ae383a469c8d31abe0f9c7c848d387d20f8c6ad48cf9f2e3e4c1eb8f9a919700641e747c39f921f0c6bf40e181c217022e1c2c104f90e362e085c3011a0e32464c2390c9522be46488af1a9e094c7ac48c99efa300c7a248bb9a9e3dbc1ef8f6a90ff22ec129887e917739cc0a28ec2916f35847c983e51f3522b62ba88ac914f229c6af83dd1ab9229e1f083e91f2922964538d60817302e445248b58432351a456d269076122a67d88253114f3e4c1ed8f9683db02f406681ec84ab097412d82551e7922966af8d5b07ae357205cc0b907ca0f7c7c740b981723e52450c4f11421227e22f8542913703f489e434d869a35f41ee8d7a869b0f841a64895890607e2446d19f23764732443cdd51c9218a2442c9f50812286a25bc4b71f85220e4d7813713f1081e16682068dcb09ac541448781f6121a25bcd7f07b63f22078c47100da03c21f5c49922fe184c89783ef0cd903c61c2811d07d61b9425b4011913e492c1d18f49229a012c00891dd014602fc0788421206921c624d887106e6143a440c11515c121f62a590ea90f7083c14a4879a0be028c23f854890ef17c425a4805900a10f2439c3a3230921c624d929f1a3521be10d91ec90db0b34530485f848a005c03b47a992ee263c10c8a388a6714cc3d447eb823a047c488478d822a30ba2eac6170ba91dc619f878c81cf039c3f5468581ce1a12251c5fd094512e625c87708efb0c1c3be4127839e049a0e5c0fb0395212e08a8c569093020458b4847893a49aa2f0c6130bc1045e0db81168247021c09147eb88924132342c1b703bd0196304806485bb17ec16e412f8cba1074067812f0d09128e30187eb1e150f2601483c9094514c68a585310dc520fe1719028905304fc765849f0979207e292911d06b6151a40ed2950c09203e30a8376901b0e6c221464b8c96352c6708efe90170b8c8ec44a389464a1a404c04f0059201600c80a28333147c0cc47ff8242478a3cac5f90f291fe632e91888fef09ac0bc908c8fd7148c19286288fc704a400147dda23a14943f386e28fb3033490a47958bfe148c3ca82d88c4b432489486248f571c0c87e85d108351dd623b85448ee3042c7d146df84924a8c2e046cb8aa237b2342cd1b08ca1972106c20d0b85197624d8d088a7702ec29d45d79b0a12f22eac5250ddd16e63ec90968b0b1274894451d8a52148228ac5d70baa034a19ed17f225e046401c431f8922478484b419989321a148bf4039833200e40cd42078432081a14dc11518c1087e10f9154850305e481f417585be0bd208ac1150b5605d41408c490c1e0a6c5cb831f0932436c33585a706060cf419d85850cc10cf656b8c3f13b2277a18fc5ab0cba05d4140829b18920c7c1838ad6863f2e5c171831f0676198456b85150b9e1dd218fcad718661df4842875485370cb43b842818fba05d60ba81150fd21dc42d5865d201a1eac1ca85a709c20cb417f84631c9214a4181829b067a0c7c19d866125a6173c06981e90a9216e434380f106660a0411488550a3a29da18fc2e3063e1aec6fc8ad313b62764618431f85c61abc360877d20fa0c7a19ecab1172626fc16f877d1e021ab45ce86b90b9e48cc6fc429ba01a0c0c270860f0fd224444a288e705be183409b821b065a24b414d90931e020e0c356894d09761ae42e78bb305b905d62d58115201a0c0c2d38579072a1fa432e87ab10f6252c56c8c351882118c16f877d0c1a04dc24985130d5a412c35c870d1fd213ec6fc830109aa3a8c0bc817505621b7c365833c8fbb1eac4a4465d967a04543b885ab0f561fa41ca85a7201a2cec4d58b3f1242203459c8aa10606086c231811b0926144c15682f30a9e1ab45a1904b0cba13ec0bc8b1c8fb305e491747378e4a1cdc92b47d7892641da3e9c51909791bbe37786248f7b126c8c48f0b0a4644ea3dbd2db0a891ed60e381408f5f22e42ee47ab866a1dc23d4c53101a51e96412879f99ba3c740a98ea48f33085c10c8ad88193032467484250856339a3c9cecd1d6a096468b478d9a7e1b8a3c5c529081d122e30b85310915029e05385488eeb312c6b989de8ee349045e544638c1e1bbc8e642dd8bfe180c2314115822a0cb416e4769826e3bb2008c01111491d760088af88e9700445c746ef80221bba39cc0110eb91c9e0088aba8dcf0044373422f802208ba11ec01104790d4600883508e2700445a64139802204e237ac011130d048e00881228dc7004496046e180224b22354c011165d1a9e0088df08d0300449374475802211d2172c01105c919c600891c08c7b00448d2463580223cca2fbc01122bd078600881e08b73004486340d38022034a290c0111fdd00b6008802c8a3300447f543b58b920cec8a5435d8e721cca16ecbbd17862f2c08a8331157a24cc0908bc510960454157832f177e29746f1821d06b90abe008860f117509c62919176843f40742cc4115822a146410f8271076a0abc6124271822a146410f83b5055e148413885b9066629c44a485f7189a153c16e8ad68bef106434b8c4b15ae153416e45b98a32045410f83b5055e3122290c335076914764bc8a491e0228ea157c773055d0ed65e18519072a045210fc521184a148428c8271022a14742968c49201a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc3258ef112aa1ed47658d931e6e055c74b464b87aa12dc93f83cf146e00a409f864a8fdb1fb412bc257147105ee00b911e82cf05ec5df81672502290a5dfca2902ce2a5a59ccb3924a2264259cc30b060e26aa569c11b05e529b6828909691a747a4178455d823215721ccc4990c2644bc25e839911a619b24edcad316722efc5368c3d1876276c61b4bbf86662efa4edc9db18e30b3411c8f6923ed317e16681768e47086c912869f0d621c8c90785f31b3d30f64ed8305167130ee61e81150b3630ea0bbc21702ed22ee45d8e4b07d20f746a44a758bf648624bccd411ea60f847ac47bd834e0ce20c2c523093646243de818522ea1d62464ca4914ea23fc4648978958f48dc2854a659f2e132c75f42038c0a080c0898712931f18142b88d528f531ea44c78ac7042e299262cc3350619315e1258d6c849b09346a1425584aa317a62accaf16ce08e450d4c53873e02b258cd01d146e49fc21d480d88f6203230cd24d1e261de21e3c3c70c3219b2555cb1924ea336206dc0db15552c6622384250ebd1326264820292ab04fc0a0801522e5217642e895518a6092c58c84cd1a21314e6a484cd1a1d25564aa825904a63dea41ac15f104e054c71047678ece387460f852f1069307e70e92e719e125064a08ed11da6372c4518ece98333dc47df824b1f3925060a78c1890bb25042668eb310ba345260ccf291bde3c944518f268ae715cc4574c159f8e19842948ace982748dc25e486d90da272a10fc5cf043d231e03c8077017a231a5e1c0d1217526866b589a102be052468c49d7822a212c5e18c1e854308146c382a0925b0054496494196323d4a064c2c31c0e198200fc0c9166a275c4a08c131832007c60a4c4d847204dc710476d930202544f744b787a20f3c05f876c85af0b5c25b4c49877a02547094c458ab2146425d45dd8bba4732621c67f0ede0f5c0c8c1911e0e06446f38e3c8ab3156411185768a3317fc7f28518890f481401243ff890e0ffa620cc5909da322236fc39f0975163e2aa80e083fb07f436f42558ab63bbc2c7425184a2095261fc5630b4930e6644812112d507760b881dc986b04845024c33822a2f3212ec9d506162b3212dd1151bc5095e0018ac9051e39da12ace5704ba33ca128c25704b633e2126c24d04aa094469e424d84ae093412d8d5486f748141bd4c3182f22c02448c17921291fd644887f4908f48144234977a32a114c40c441589e63b5a106c415041911f605f847d12ed1ea62b187a8888703dc22145998796166240cd057103246525ffd0b306cd08f611e8bfe86ff11ec1cd85410976130c2a4837f20be10f24a6c94d0fb930be2018b7e985719d40cd4c27866608a2105c5ff04153096060833898470e2c25a4c2184320a5260dc4f509d51ede13d87b6982f02546e94c078b9e42c2601c0f709092f2625e85d725b212ea5e1c563178505a61d1816890df0c14437412b893a04aa5e2c2df05c2269a0bac21d02e92f0e1c583870f192eee3be85db23d92ece10d8174973b0ba42954b9b843a2612588c0dd1621227e44f85488b7f140c2df420b841616fa5ccc955163235225cad29902592e4e11c8c8a972304848f08d988e1f1c3c359446d9ebe35fc12c8fac825f4814097446188c211b25c7ce6919fa093c72d4b83812a371257ccaf913a511d623a8442969b161c775435186a20a0a372c6e5100d29ce3408a730bee15225a2c5cf0e052d0e02580a2967f4b845674b3b8176486a597cfb9163b1a1c2a440a98152348c2a446d7808e404c36b4b1992aa35741258d6e95ab18542d2421f8ab6087a39bc73723a52b3e2e985d101a50ed630a85cf159e1a5a0ebc6150b9e06bc3138ad503ad0b3e16783b50e392c5e1a092d286bb10241ae4af9859a299a56ec32122c2099c56cc40121f92b562328696959f07442ce901c86bb1ecc1ae924c8c5f18bc38082f6957b1c0435c830090e721cc5b0860916f121ce305860d1945004643980108cb319642bb4abb951602546334ab1815a0e7c2d4427183ee09c41bb4a7b8cb202b2372d0a10dca404200fc239026e007a3dbc5cf204206bc91a82770f6d29de23d92d694e71a0421f4a718942456252ed04b1fd1177641085dc904717142df85d3237119fe411867f00051ede29483488647446c19142319fee08c4313462d839218a20e3ce490282071c3db435184fa40dc06680d10ba62c343164323a11e18a20e7c18b039e4842016c02d06a2041427342b7856e0c8c05f897694732b2472a49d98c3e2ddc2df494787f612ea23cc54d0b0109c62fd91431e1505fe291847904e205fc868446d88da1502229c05100920882064c9470192051422949bfa31e438c2df424381a2090a3f6c46b028a337a372c4810a9115763f684bc882f32343728ba2854f15741538416930f02f405f85de8b8717142e185be8b1f163c2e0497787a60ffa4a6c6170ba2498a4a5c27d01c1105e20b85c49293172c6634933a17e29ea469d2ad079a22de49984e688bf234c45b40fd8a92150c07e845f090906560ca8cd6913b463c44e91789123224474883db1d291fd63fa8d04928f391474c8e8e928b33cc1258cf48697402c1a584849267033c833492d80520ec23e1c47113dd192e77a91ad1a4106560ca824f0c950d361a687c2924340748dd917891bb0814288870282d3) (q (ReplayFast.packedGroup 6 0x194c42181bd00dd003614582a506e6017413991a303ea003479f8713094e00d406d81bd03823c3c0868eba806b1b741df84c5099e0ecc4948eba8013027c03f805d01ee3e1c225856b01aa02fc0db8009022e194c37b815720f211cc6ab8423084e10ac07a8f851f023de402383fb075d002604f80f71f0e112c2b581571aae03d47bc82a9054a3dfc7bb80350df61be436e86eb0c8e00247c2836f084e22fc1dd840b099e3c3c27a8ebb064e0632004c0f71f0e035405e85bd05e2204c79f81ff22ca0024143832700b60272178c42308561fcc1b98f80806b15ac07b8f8701aa11cc2118427006a3e1204fcf8d013e0162093c4f5111d027e07b85e71f0d01be7878ebb021a04ea01ac7f30c62162c295400b81ee3e1c7c5844b09d600d47c28379024e380407580ef1aae3de415582a500163e347bb86fb0fe6190c04f84370e9e3e04126806e824f3e2c27580351f0a03dc7c3844b024e193c37f800b00b1049e7c584eb006a3e141bc80b7024e355c07a80f31ef23c8415582a51f1a3ddc3f985bd084640ac40988d91e7e399c6bb81ff1011049e01a8f8501ee3e1c22581271ef203e4190412786f215ac15582a500163e347bb86fb0fe6190c211876305960afa02dc1931e1d00d607b8f870896103437d86f90c861b543758647006a01667bc80f901ea016201ac0f71f0e0aa415582a51efe3e347bb80351c020bc466c8f3509ea13dc0c781271e1d00d60758d571f1a15ac07b8f8700b63e0401a842500de0db43c4838f04b21cda206c56b01ee3e1c06a8473084e10947008f8101de3de4155840c89d70004265ce01098303ac07680598642355a005c56b01ee3e1c06a8473084613ac07b8f870bce3e342c68833001629c44c3400181ee3e1c7c5844b0ad6035403f80011d7601640e086e90cb61bdc39084730846109c7c284eb09ea145c1f8c4cb1f11000607b8f871f16112c06a80bf017a02dc0008f2101e643146ab8f7900ae0fc44e88f091e1d103602d8f8c87e315ac07b8f8701aa1bdc23985e708563e34178c05b1f01001e6ab803100ae3de403f80f71f0e112c2b580d5017a109c5888473107a0a1c14586f7049a3ddc4e8816323723c3c1938f7e800301fc07b8f871f16112c2b580bd0982131417886cf022e015c00080071aae03d47bc83f11f0a109c588840d050e0a3c14585ad1e7e45947bb43f180ae355c1fa901c85e315ac07b8f8701aa1bdc239842b084e3e047c2901d1f120fc417844c19f1606dc03f80f71f0e112c2b580d50a8e1ba48f386f709ea11cc21184270981151e0ec856b01ee015c6ab83f50a8e21d22b5c0f71f0e3e241f483e307ba355c7c08f8301ea016c7bc854f8bce3e32282c14f1d75110673384411f0913062758f84875f0dcc3f9841d075e3ddc2d6857523463cfa251c05b1f0511060c781931e1e041c32644318e9e3dda1bfd0ff1d7503de07b8d5701f60c860ab8f2085e305946ab415782ca3e220a5cf211aae052c0ab90671ccd06e630791cd2212189a0d9c2cd04320c2411c8d6923a906662c984130a5a17720bfc68b115d05c6475811b1329058631e875d161903967458e3f1cc6394474180e51cf104be6058039866600e2047c2cd23ee085c387403999760cd45bc8b1305be05846629283007233340478c3911a5023e01c8161011e0dfc2d1408f82c2331401c8ccd0a9e4a0c5bc8b1305be2a6419a896b18da02540478caf081210c41c18a2d194621cc261849302324982047c33500720cb4097403982c233149418a9916f22c4c16f8335007231b40b8808f195e0664251408f866a2a644b58b1316f200e46368095065a0a045da4039865a2ed40b08cc525062de458982df066a25ac0bf808f195e05e40d982f100721ad42498675067a328a0d9c11b12d5023e589833515322de48c384a280730bc435686b5209619d427f819b00721004047844082ff0584662928316f22c4c16f833511a2322461c82f10d6a1c24667817f129a32bc694904e82e3108c6448c390a0a0bc48de86b50ad61c2443b4161865a05c4657833512d62de45898a99176a05e42da8335036633340dc8ca316f22c4c1838160836705c46578b7916260cd44b58a99065a2ed40bc883f03661b0a0dcc171195e2c4c19a896b16f2046c183832103720cb46448bb509224b2c41685b886430cd44b58b79162605c46578a9918da025481f8179176a49f4667417196260cd44b58a9916f20c842608e47230e05c22dad20918d913061908b13066a2a645bc84a3994625ac3be86b50e120bdc6448ccf093605fc785817198da05c4904432196260cd44b58a9916f233341968bb504d6128c1908ca30982004432e83070efa100435986ad0e7a1ae42da87550b920cec9638cce89830cb45da8ccd153209ac260832196f22c4c16f833512d6391c0b883210d861ac43be44c199122de4589925f194504be54c896b18da0254589849b098204bc08d800289472a6419a896b18da02545bc8b1305be333c29184a30f2a29c46518307207e477c0b88d1b191128b61c1912f0a0906ce35891f7145905864b5816107060e741d18c89188206ca0b0c96b015a05841078caf212605e424986ad211a412c4a1c26715b213fa488c9a5060e26f23f5c7eb1222047456847eb8fd6046c4a14b778aea0eaa42ec85d115d141e2838b769473) (ReplayFast.packedGroup 6 0x154c5a281d105fa3bbc97591b9108a135c16e4063a17e018a059cb7b0b962dfa058c9a925360c2454f409d97b602741998a80813b2d4c04e8ae9190627f418291f7042e31c43598c7d0d42156c0ea9224813f0c24000409d99022d4c5748c7f13fa0c148fb8c710d6631f439590e70b3631ea04dcf091c922b1a04cc3ef24fd025e4cb8219147d02361698af90452059c8c58f4a81170784037c52305b20b1c314406385aa1b8c896405b8b3e05fa02ccbc505d9015e12386151115011e1288e591cfa096467d403da4da2c2201bc2e10d5500d629890cc8063281c5c98b56801b13d4210400b88ba4262003c59f225100162b792988003001479080011aae05447c4815f00c500060008079000e0ff47c340098252049408584ba800f001c8348007000a3c840048e6720be002c1998916801705446ab4007800a3c840058001000e3e048008d571f12057c0d38e66801700040038f812002355c7c4815102be377473340078002001c1ea83e500f2355a003ce0108560e0c23780051e420034003800b01864434018909e80170014790800b1aae10ac01a82872282193c37f875e806b0014790910d1efe002c6ab805701ba01fc0008035031e3cd432282d50546016c3744035800a3c848868f7f0016355c02b842b01ba01fc000875f0df21bdc37582d505460ad415d86e902c63ddc7c681bf03763e2c2d78ebb1e1e22f47c240319efe0224045808d065a3c3c7bb843d063620c2003c00d1aae38047bc80310daa00346ab8f791c02001c018c42b0c921bb415f88130bce0a1c1458f3f1f1a3ddc0ff874f058209fc7c285ad047d001e7bc8d57085600ec1c180051e421b743218763049a09640038e67009e00c401a8f8302a224a426d88b0806b0dac22483c10f0e0e3c304854d23321ccc2f384788063399c0828150801b3804000807907ea3e244518f82801711342258f8d0d4e3e2a002c00102ae355c0028ebb028642047334005800a399c0ad8f88800b055c6ab87450003132c0058f8b000a3c8407b8f87089615ac06a800d08e61bf433e86850062399c0028f21000202ec0c781930079003607b8f87085600347c0403181ee3e1c0058f8b000a3c84225856b01aa00dc0cb80471f0200349328098801b000407b8f87017e108c213888f1f0900160028e6701e600266ab800782be3e22002c0bb017a02fc2fb8e0101e6355c018800100163e2c00285fd0c0615ac07b8f87016e04241688f0f037a001c00482010e720da411682270ac615d41438f810856450415e838e801302ec05e80bf0bee380403f80f31aae00c407c8f7901ee3e1c0058f8b089615ac06a824d1e7e1d8c06b828f0c820aac15286471f1a3ddc5af809b05e23e12003c0f91ef202ec05e80bf0bee38040798d570ad603dc7c3804f00a2093479f8f810ec60a3c85391408003002c002860309ea142c05d80011c0203ac076814a800301640028001031e044c05d818706523ddc04183251efe1fec0058f8b03860b2414580071aae03cc7908197006a399a003c0f71f0e002c7c5844b000a18042fe86030ad6035403380570062441c4808637049a3e1421582031f0100060048f2101f203cc2608e0100163e2c03780b10002001c7c1800d1f0901be06a80f71f0e15ac0058f8b0896130470080091e4203cc6ab80f91ef2025c0028517098a01bc75d810f1e19025e018871b0e32190c3238763059a025a037c00b07e23e2a023c42b24ca3cd201ac04305cd002e7c480351e42002c00286010bfa02ec0a780cb1d7500d605d80f31aae002c00286010bfa032c0a8400b808e03cc790800b1f0613742828f88801700d47c080eb1c0200ec07b8f87085613143c386db0dd6191c0054047806a3e0407b8f871aae011c7c18f891146132a023c4dd02a100d607b8f87006a113422484a31f1900d67c48035008e355c0b2815102be3c84031d0d71ccd011e00285fd0c0603dc7c380b701ea011c7bc806309d20dc4172905d0c46153a031c0050bfa180c08784dd250d00d605f80bd016e3dfc2608e0100123c8407986711ef20aa401a805b837606fc7878f091d7500d66ab803100fe00142b580d50caa093410080b480133e2405d815b029e399c8338eba800b00146ab8f8902a2057c73380bb20cd001607b8f87000a3e0c7c480f31e4203d47bc80090bce3e340a783f50166137475d400581d638040798f211f12002407b8f8701aa02dc01a8f81008e001421184271f0a0dcc281902525da141c27a8f0f032606c402d817d01fe040c2028ebb09be03a202dc6650cf2077a002c0f71f0e11240798f2101d638047c480090ad602ec07386fb0df21b74375864711b2399c0058005077e1314266837e801703ac70080f31e42236473380d501760264005818f032613d401ec1891e1d00d60798f2101d638042b580f71f0e0354215803b01ce1bec37c86dd0daa191c4608063007a026475d84ab1cce063c0f9400b81aa02ec46c8099089e1102004c0f71f0e3e2c225856b00163e0c2608e0100123c8407980f91aae3de4018800d1f0a109c0038b11059620f2006c0f31aae00c407c8f79013e03dc7c3844b0ad603540068473107a1be41268647057e0a1c1458430801b03e47bc807f00ba03dc7c3844b0ad6035405f80bb084610ac1788f811eee0dcc44782a5083a16b400690790d36))) (q (q (ReplayFast.packedGroup 6 0xcb400b802706ce0ccc48c8d37071a2a14701826b191d0af619a82b50c3a04642fd900d097a256a15ac2ab0c3a0ad408f82bd09de04dc04f830922a63b7215ec335023a238a15ac11f066a436c08e89128557403430e8119155e17ec25e811f16ad0aa61bd83ca854b18d439342a3842e2a1a0fec5a5201a07f43ed42a18a5218b4966427fa36a218c43f427b915e015441a827b029221a202ac055128a09641298e5284f720d48214273893219b2137c9411e5628cc76a426d9e3a34ac0af8e4083672d241398b6903662cf4136826e84e7168459e8b490b36120c238839904e509de0388807230509ce59e89b300da2d6457784f11fc204046cd426f870e09ba138c5a103662da2137c56d0e5e1adc138892704de2b4a138c33104e22dac3088c590c3909c694b854d05f22dba137c30b136509b610d89b2836706cc05a8b6d1366167c185821b16d60cdc493811b0c4106ce05a8a4d165a2db44d9859f06162dac8ea872f0d6e4aac0d94251817e03142e88034847f0e8c00887fd009e08f600484c2845b13cc04e422782e2047408f88e2840f1dfc1c3838912a2046c5714203915e2e641f08d5918ae3512100c7fd0b4d07f61b0830c800b01449028125000a47fa0fbc4c3030f17fc0c341f5933e0ef451c898a83e7046c47241eb860a31c20f2cd350541077e1cf8c4483ab043c09f41d1809221e20e2c0430dc9070e95d8474838317e44ec40f189e603c207dc0fb0695014e02988ac837f048424881790b7220ec75441bd8dae06e61b087668223044419a89c68223279c4ef8111201a2792088c11511ce27944e389911356166c3be89e30d5a279403789dd0e1a1ae430582df060604444ed8493026e37e48f78301067615ec7e3851309a906d69498b6c83670cb409640b5958a0ccc05a40b98b9e3c0c13d8277037102d60da80b5017215544cd81b30b4d02e64cd80b915ae06ce0da8b051612290455381b30b422c0a05cca41059a06d458280b507aa02e40de8777015a26fc55388dd256a08e40368d551ac224cc45340b987aa06d458280b50452416c44e81fd037e24cc8018aa7047215d405c41bf87aa290416681b5160a2a9c057823900da35520dec3d5036a02d40df81bd11ba169a0dfc3d5036a2c145538d8725d208e40368d3c837b290416681b5160a3cf411c8aa6836b2b1458480b51616166c4cd8a41059a173c330833b201a1ddc114835306be3d3a05acac5065a02d45848a41133611140968207156502d605a8a41133611145828551036a04b41be873b0e52407c55341b5865a2b1205ac99b088a2c2452085c90b962c2c58286150b36189c5818207025a0cfc56240938b9e18546cb80b4812310240bc92cb1d52425c0da86b30d5a1ad439e904b0d7e19d47f884fd22ce066c2f88495092e09b41378093012216c422c86328377155400c83a91fca1eac05691b91046034420d403995262db45848cc1180a0c146388039036e2ebc62f8cbf035e2a4c58481b7175e0b8493681bb0676188c5b681bd0d7637e464d81bf0d5a1afc95b8cbf0ab616520dfcb0923ee288a0decb09036e2ebc17086af0d82490c95b831d196e32fc1338b4483772c249368a93036e2ebc30a86270b9e32fc62f8a2282ef0c140bb41b7865a30120d8c2cd13a9069e5e1910e833f010403c92b5088506061668217139e483a096c12d03022eac2d08bae830304b45d7859f030104e610d856d0f060bba04fc239013d04b65d7812d156a270c2cd8139175904b655a8bab172e2e2c096833314b2087428d8691138601b49334183870e086c461886e82732e2c590830518e204e20c0cb21175a270c5c581b302730ccc52c412d860e2c8204dc16519a901be407806e81172aec4b0406f83ee1dcc291809b025a07940cf8f0b0a1a17ec037823d011504b604d827101360e542918d770ee6060c1bb85fb0bf21424785854110b21aa41a2862b159e0d3c09685a48137026c2918fc70302169204dc52310b2072404d87730a46069c09c82c708ce0d2475581ea834f07240c0809b03d60cdc291809b239a02320c0c09b0a46069c2868509038a17ec31483c500de0b6416d818121fa1eba0d3c523034e026c31582d90bf63c2c0e481b101e61a0a0d8c09b0a46069c16c85fb1e16473418890b1234205520d3c52308ce069c42c87730a461d2c09c90d11e15069e05e806f0bf63c2c06686830137148c2a081a70a4607dc0f3832d03c616ec3b986e10c5607a406985d30c5217ec7858b230052107400a91430dce026c23d87c500ea05520d3c523065a033c0d392bf08b614da0d3c0cf0a460cb40f391c70b75064e19a8c04831b32847f38a10831340341ad8fc6830f20e4004417f861a0324000417d962e03dc23185490a521a020b3c71d2336224a0b1d0db022342c4088881e82af0e7c8c0804f001104463078525223a055c847811100522bac271415789ca2dc42c68d3280d301a482d913280d344cc1f6806882a31824654414b8aae15da08bcfaf1ec209646c14113a0b642a4693410d829a262c4b9821d1369042e6b88f428207025400d80f9833619d435140f783d2078c58b84e101a503b6557830b122103ae196905c81cf12bc3f140db9166268c18389ba81af20a46e940d5823a046c55140c38e221b0c56e40b58b9e2c5c0d78615016902de2299194816b) (ReplayFast.packedGroup 6 0x2bc0e980bb01e6005409d826f04960a7e7208e6304ff053c70f402d8012184c19a817105ce00b20b8d20502520f349568499116d00b60048613005a03040b8813b019e0f34196868882e300a47dd83cd217e0152062d2a1027500b60048335005a0414017876706b60d944d0805504fe094c6838ced05f60314025829e818b463c6818cff000610a4199905b226610f468283e3166900b6309802f224e0dc406280cf08d200b40b8813b09ce126448a805505a30d943b34171894a139c08784071a7500b60bd8051005904160048613066a05c417c837105a204146b342d1805e4ad416842f9805e4ad430982fd05a333d4739816502a6390c710836520fe01542ba8d3a82e30024309833505a205c417c82fd84e604a217cc02f19ea39cc0b283611c8505c69748041100e02bc0e98e65000605c41478e5285a30b44173c07900ee02fc4ab42d1a31e0b4489983cd255a033c173812920ce41ea173ce6b19ea39cc7388e6f1cea054c7108aab1e1213dc71942d18052481467a8e7302ca054c721907f1c4100961e7927f0049060e0e984bf017603cc6008c428013276c004833500da060c131823905a24ad403c84b712aa074c05e80f3048e233c0ad81491d4d0b4608c802f05a20914013813f03710b466b0815b029234b43da8d1084c72a9408d89248307276c0368009066a00bc0c182d105ce48141e7817b048a098c0bd812913b60b0430d8e8d000a34f405a87fd192d0b9e036861b16b208e467a824722ba0b560f6876685a3276c95a8079100e074c05e82470402098e11c8b58840339c473983e31cd5060e5978183005e276c0368009154a08e41818333147e360457a82cd04c61a3c398924d088a23741af8d548307276c0368009066a00bc1818183124a08e416f8f05042e0ccc4814183965e276c0368009066a060c0948d0709e62d4411c8cf5019231da0c1c9db00da00bc181818306660b445254183805e20a44ed806d00120c0c11c82df0efa3c14359820f042e1a5413182c906c215cc0648333151900264ed8335005e0c0c5ae806d05ce0bc44ed802f15ee0cd44af8b5d04020c0c03682e70236002425e8d07246e0d8460f4009805e2bdc19a8b5d18ca060c64f82df00da0c0c0048051024a0ccc6328af712be38e45448fbb042e025466d400980da22ac57b80090976005c28c82d4840300bc181833516ba276c03682e715ee257c3be86b30e560be417e8009009e080217ecaf712be046c18183830746327c672833315110be657b84c307060e8c1998c9f0c7e2a22178d2b5100e130a173caf712be1df435a863b0236276c0948c7309e6341c0b781d303b2152464c42e5915e056c02a42dd82a6057c70f42dba0fe0b660878e0a85af0b7c0c042d583022a22151c21b05450b4610b82f30d661a5493342cb82be337a163c15b053904c616f860b0d721cc48f783010b06123409883b6857b0ad40f58b5b1ae60b841968b1e856b292c5d98a8682e339c40018e6d15fe39aa082c105127e4a62023d12f093212f41f78272805f00bc8068aaf21b640348028171057a00bc15a802f201a436c57e82bd005e05c430e9005201a04dc4d285fb013e0c241228d351b0e454c023833508ae251c3c942b595c22bf4126c137077a13c43258ef11d963a5a023c2451a6a091c6c38017017a404402340ed9cba398c1f18e6081d708e4182800081670c2c179402f857a00bc2d0900d200a18742fc8171016603b451580eb070603641838ce5066e2622076c305058d036647c8a2b0efa01ce3c18892805f02cc07582bd200a403486d927f005e314464e83bd060e13c47e4402f816605c4076802f049a1b340398548805f03b419a90db200a03ac93f80b302e218742fd900d049a01447658125020e0c1c06c8edd1e2e07a409b89db069a14fc017850b1fa63f3427b8c94849b0c1c74440ed81d603b42ba900681db03ac80383350c3a17ec802900d21b601c463b82b5075212f40928027048a03641b1824d022213c450940b3a01a436c5b180ed0b422d1c27882bd21b640345b185a1168e0ef480280b281db40345ba82bd201a05c44de821b01da1882075c2bd0c3a17ec80690db01d62d8c1658b750a9a26f46cf872d0e1212ec6f18b56859703ac86d900d16c60af430e85fb200a16845a383bd059602ce07680b2859713b425d8b5681673f248dd892101663f52161c10d0c4103ae15e81710c3a17e4802900d01d6168418382c3058f0b7c11c81eb0002144412483330c3235cc2e08a9485870b7c5158a4f06662622075c30701d50b0645288d507ce0f847c74243879e0f44015824281d718742fc9005057a0b0480382bd0c3a17e4802900d21b60b0c07590030aed03ae86d900d200a0af4161861d0bf215dc882865701d60d9a161c11105ae28dc8dd8921215a20447e283e31fa10b0611c83050b4e000469a8576857b0af4802900d1979017e182805e857b0ccc30e85fb057a12ec25e833500a204940138b7d200a40340e28245145e09341b192f50a92080444d42bd857a401480690db194a2dec92f8c8a80370b3400d42bda00a403458a42b5a1b620a2155c38b247e308a0b8c55d02e2401419a841082e30ad415e818f0aba05c4160830905550b0630e81190bf612f415e818f056a0aac802900d140e08e4000851104920b0c69a82451b0e)) (q (ReplayFast.packedGroup 6 0x1cac6cf85ed00ce1fc40a9830104660ccc1af822900a902ae10d89d70ada04e439685f505be1c2425a8b36812f04a4139849900a3161c023d2990bae0492020c0090b3e276c036804100a2011c004859f0b360cd40178303066608a410d89db012e33cc08d826305ae240a04bd2b50202074c1788b2f0d163dac7b283d71edd014602080090b3e276c2cd802f06062d6c0368050808f0104004859f13b6166c017830300da011c5ad805185be06041998a86808f00bc18180090c22166c0208119008e0e0c2cf89db066a0144092806d021212e43ab88071d96086c6fa8ce51a1e33743488333253216441ad836504c2292c2c482fb0405011e19a80090b361d5c2cf8807240a276c04b806d008d025e00480410b360ccc15140479a9e351c1ec83e31a9243c46a640418012167c4ed859b066a00bc57a806d00823b2c40387570666025c51f8cdd059a0d946a04041808200242cf89db00da166c57a804715ce13cc1c48d07256a3a4a023c0090b3e00bc60984c3256a06e2020c335122600242cf89db023204745738047256a010403c81010305011e0178119066a244c08e8ae7182606e2014d23703aa1812004c0ef184e00bc181802901e62d7457b813102320cd44af87790d6a19d4359872b01de327c10d80ab18ca22ac0bd8245025248140048047020a15b42b383830a9646440b3882507861e7c0ce83650852042a0b3c61b15d903ce079802f060600a40778333057903ce0178335026205ec12283030052011c0778105154a08e41998af5012e03cc7628f44826300bc1b083350052011c07781050262257c57b8c9f0236086c14f4131805e00a419a8131008e0c0c07781050ece019c19980f2826300bc18183350052011c07781050262098c08d8bb312b904c614f82a3043607945ad82391c8639cc0a78e20820b37548d08ecb027e1ed47248955004e3f1c122819512c503be2d08008815700242d08c27008e00a40048335005e0c0c0778067066603cc0879195020a0d9405582bd193e10445648722820b002419a80ef020a043e0948043103104160048029066600bc18180ef00ce03cc1518955066a465415e8411053d03ce5528af7147e493c57a40ef805e0d7c01783030052011c07781051d961ed40794105805e0c0c014804701de0d842b940ef8492091469a82471b0e079400b8027017a04fc808885501572a2415a8a3e808f002419a85a1008e09141238017017a3402023cc2720d200a40048335008e02ac077919500922062077c335005e04a4062c0ef0ecd02ae09f8141002a02ec680404780520cd4023813f002a0ccc0554047a0d20cd40238761009a4b0c2b94047805e41a40148009066a011c06280ef86ca09ea062c767008f481415b40298012184c0238028805b054c75782531d6500a601680090b420cd409482e701de3c24014906900e20ff41fa80c1018a000a014c02f01de3c24173832d066a04a401680090b42184c8ae80c1045201541ac90b3171e04ec0138015005203fc252810f257218140988561020a16b40fd81670cd2480c0ca416799de093c718413199ea39cc0b28e4281df0b9c19a812901de1d9a082ccf7049e3952077c2e7066a04a401680090b42184c834807107fa0fd4001804b0182031611480ef0bb60312077c76f035219fc451819080973c2402540c59cc6398472e88a31cbd012e37884e4805b00242d08335005e0c0c08c802d23061044067877f176600bc3c0891f016a149488e881f10420d0c290402d8012168419a802f06060e0c92d8411019e1dfc5d9854d0aca059c39285c9123e1ae4398914b059e0cfc482890e80130cd4004802d0232012c06280af01aa460c20887eb019e08e422f82c122660ccc82d40d58aea169a067c0d51246047c48640c581820314834804b0232033c457827b058e47d400a907e819f00bc834836501de028c00a80cf216604ea067c1190ecd0316017835f0182012c08c80cf018a09ec03c8077017a005c97740c58c26012c067832d023203140828027002a00a4252813104fa0a0c03b88fb0fd6034445783cd0c0a2e642aa83e107b21dfc69d88b4819f012c08c80cf020a046400a8077115e04c416588fa8263129425e4105a0fe04ec05d807901e70b9414e40c58c06043c17480c5250d033e08c8613019e23ec6fd814908d5033e24c918309d22864273404b823209241228d35048e361c00b8027017a033403b804b027607948bf87ed11f500b60048613066a00bc181802d046603247038249048a34d41238d87002e009c015820902f60cb405e80cd01a204ec1e684e909ca45fc24684a10a26170402581e504ae291406780f3212e242448388fd0d5a154409840f3819e0b842dc8a6f23ca29fa067ca4714aa49dc52b404b8182028a016c0090c260cd4082802d05fa03cc067831100964a1c274810f05f1012e025802f0c260bf425283610666028c05d83088623184c17e80f306220152067c02f06be033a188c35f005d0c2609d8766860f129440e40cf8c260bf4079805505ce0c1c27284e30c06033a183c61305fa03047dd911b0ecd0b9e1b0802e819f184c17e82f909320b9c25280031e12136409d907f06460334067832d0666150c81882290912177c2c781f918b62324742828b1cf50be64c7928685cf15d41ba40f3a5d24ad4020807900ee) (ReplayFast.packedGroup 6 0x411204bc119098a166c2d087fd02220f3c0918097135a25cc62489b6812f131409b824d2456374a039c33500121314472813700e60464765817b06661d1c75b85db0b36168447a824d022101ce01783350012015426288f1105206f4261405580aa00240178303016a01cc06c89ae80e7497c04e4055866a089c0948009098a015403980971316238c09b84d11c5a144c3da854281b3388c0774097801200bc262833500aa01cc6f1870b0d6e089c181832d00b101ce113812911d6220c4d78995056638b40ec80699c92150a02ac02f066a089c00484c5060613c42778111110626bc4ca859f0ef2183416f8a010d5a1ae41808df90676281c4d784c5110601bc7e389fb09261c34306851309aa15ec8f7404d8c1218344db404b898a09340fa80479736289a020c2291c5a398c09b810c80130cd402380090082012c4fc804d00aa01a427989db0b3e07f45094069808200240268a0d009604a44cb89f9023e0ccc114897d043a398a02ac0090082282a026c59b009604a4020800911da011c4cb89f9023e168402a4047801200bc0208997009627e44d8830313d6011c50682df009a16844ed404d823e0e1427991e2808f0104004802f13d6012c4fc838b132e047c181804680970cd4025804d1be60e8c0fb404d808200244cb89b111da282c4f58333142625f40c2832d012a282414089c0809700bc00483030082265c4d888ed0236012c50685a7009a011e6728046809b00bc00483030082265c4d88a0b009604443d8838713d605f4509404b85be167c2d08a0f141a293c023c33312f901060048041066a011c039917f00961684026809d02c6281a026c02f00961684088859b008e01cc8bf8227060613cc0268055805e044427983030666067c1968d07178a1ffc1f283db1d3601a474b404d91ca48f4477819911f1012e025804700e645fc11380c1005e0c0c2d3804d00aa0b0c4db405585be01540fe8a2f149e262202aca9105ea287a026ca2b03fa2872025c04d0b3e04440258389143a058c515404b805e167c088804b008e01cc8bf8227018226bc16f89ff060608a44bd9253043a280c076855b0d0e0152026c04b005e011c039917f044e0c0c749804d0b3e044427989ff19ca0ccc4bd404d805e011c039917f044e012c7498303009a13cc08880c1045239740868a9103fa014606c8a2e809b45fc028404b805e011c309807322fe089c18183830096013404b810501e6014650089af00a227fa079c30301e603ea082cf090942104c7919197224e446c81c830681f7285c67280c112fd03ce1818491063e2e44077c32d134d025e4798ce506662382026c02f00e2011c03981b8809700bc038804700e606e4023861300e645fc2cf892d012e4a1c2ff804b044e0f241d8804d0006044403882db01de236c0d483e10cf503be023861300e645fc2cf892d012e4a1c2ff83c9044e01c48e880550666176a04bc047005e184c039917f0b3e0f241d88017125a01c42c383610ece136c04b40738c2604a417e8499220612ec1d2891b02e20bf2023c04700e616840778163140e184c897800522fd03be01780730c261684088859b008e0c0c04e88f10366120c3e1827702361de416f86b30d5a1bcc35f8a250cd628540778383230605c40fc40ef93de10cc21692450eda1004510832f21fa04b4133904880e7011c039809d036628742f0802f06060b7c2cf8a1f149e03044c04073805e01cc1f587ad020a281a039c1630bc2281a028c0730ef1011e02880fb01e600bc2558129023e011c0778110808f047c02387a1020a26f2023c0470ed6041447c40478606366435986b50e561c2402387bb1456041688e881f06860d0429040fb81e600bc18188e9135a27c46cc86b30d5a1ad4395870901f6167c4f9854d1126041425691ee820b047c91e89ed00de27da07dc4ab0222114420a40f3895604a408f85a10222058c4fb80ef89e612ac23883851d363a4c34392db206604ec07d876680a3047c47889b313de1df435986b50e561c240238a1d0b4204441c28414808f47cc2f88c228083002405a879d055e2692004c3350012167c020804700a22cbc05a4097865a4a72028c051016a45fc04b859f02c6247a04bc09700da014405a917f0b3e058c68384f315e5025e2cd859f110101566798e6302ca0b7416d826c80a3184404b4047808200242cd859f066a014442580ef008e4ba495a8079100e01dc05781d3017a005c07690750402092c7418e7f07c63a02023c61100aa2d340798499008e45fa079c0ef0b36167c425812900da341c11684f302c6321a02ac0ef0b36167c425802f1e12378409480f3066608a402a85490a86446c00a82d902ba16240ca806d0bb633ca02ac36505b6162402a40f3805e03bc6f0859b0b3e0c0c094884b020a03cc88d8d53125a0b643fa858903de0152079cf0901e6212a082cf0910961374079d197013a2da4655822d247903be2cd811922fe1dfa028c02f001218440208335060603bc02880f3019e0b7c0c080c111f503ce19a80090c22167c02080510252086c079807900ee02bc7dc80bb002a398c720813b04fd03ce19a80090082184410d80ef0b3601440948cf3018208a2028c49922fe014413940ef8c22166c2cf806d012e45fc08a802f06061fac0b98b4704360c0c6fa86bb0f1a086c18182ef0d66)))) (q (q (ReplayFast.packedGroup 6 0x341a028c02f001601440e9812903710146017812900a241a40dc40518252002c0168051244e091401792b5005a00945bb80c480a300bc094800b004a00240288b2f0a9207e40628365040a03240f287ed00d22912028c02f0252009400480af1a6a07e43b3804d189a0d9459b84ef00a101a6535925f149101360678411047204dc7618ebf1d7a371c4518ec080171684613806900160b9c00484c5005e01542cf8025012e01cc026409786be2172039c33502f60912034c2e71639013600484c500aa1d9a005c2e70a921204016800a8083053409b80730006010471284ef051e28f2016c069005a41a436b8221165d00b6016802f001213140348055037100b60178009098a01a402a8333009a00b401281c5066a04a40e887fd06c220343d2814d21aa1e6451d407391f608643bf4069805a02d2029ce9d1df2050c79d402d866600bc016805306c21f6a029c33500a600b4026802f0012131402a802500d201cc06880bf08ee227c03c836510ba081483a801702f6028c42a80970436053486a884a812f20ac45d811b11fd01ce016802f0f8a00b403981d3066a002426280552016025c0948766812f01cc016900b03a601a419a8053009a00242628055004a025c8c884c3047a05ec00985a702fa14f406690b320ea217204bc009005e13140168055066a01340128435065a0d7c17f87f910ba025c0be80c8812f14f4066907502f61d9a039c02d005e0d842a44069866a00b400484c5203a01a42a0854908d243ec0f480c7100901a60178009098a040419a802d009a015401290f1240a42d40624053801213140168055066a014a02ac7b500d1014e017804d0ffa04a42d0819f037101361148fbb066a00bc3ad8009098a04fc2d080af037100b61998053005a1684114402d80a6167c1998335009a00b42d08055005e361c1ac8009152213148598141009e398c7b18f451d6e0bec067405580a60ccc19a804d005a0024027802500be1684548405386660cd4026802d004a0024262868b00a6015403580731cc6033c20887eb077a08e47b582431e8901ce10b88fb1d0609641258d0710be39ca035c59b1522017e7318f59059a23ea02ac04d06660024262802f06ca4ba4859805480a70024262802f1f7602bc09f82d100121314017905b0452166c1e78d350d1602bc7dd813f004a014402988a91a0e34841b0852e80ab05043b340518fd621fc683404f89de0272026c02d02b1011e09491ab066e3eea016c335008e05ec0168169009e1ff2016c335008e05ec00484c51d9600b4178812b004a1d5c02583330f4a085c0a690d50b99012e0128009098a00bc1b281ed204641d41e5885c808f12f426183a3066608a400484c5246e00b417880250096011c0a68e631d6e05146a7404ba1aa0454628404789e22cf2016c335005900ce16f860d0cbd00b61998009098a465476581190b3e043c0bd8245005e1684114802500120c0c3bb827100be1ad431d8825026e05b40128009005e0c0c41281371d4a05ac1b2802c804b00240178303066a015401284f1022216842cf804d0066464c40c80b7016a012c4d94033806602d4023806f1349011e0048025006602d427881110b3e267c2d0899d0a9a262c19a88e3009a26642498047102e0cb44c640478f3a144c23189a4806700bc0048055004a13c4088859f009a168419a84c5060600cc023804b10520ccc1148bbb01521ab402888f311ea1f5c47740518d6a19d43568137023601ac039809513e601444f84073930601444c2406b800606740e2809a80a315346ef920112fe2e0c4f6404b85be23c450a8a1f143a046c3bc84930a9a437a023c033005e0154004802509e2044419a8303093646448c48333070604643ac81070ef2143c35984010de6011c4788981239227ba023c59f0b4201bc0284033805e002401284f10222167c2d08335060626dc0f989b506660b0a012c33300e6015400484c50066304c023898b023601042cd85a1136e0444012906c808f00bc00484c500aa01cc0198c13026e0d847168ead0ece065c83480d6806701cc02a8335005e0024262830302323b2c0bd92050e8e025c06c860d026e3adc0238111100e012c690857900d600cc4b8879713060b7c3bc82b31522085435681d90d7202ec1804033805e002402a8073098a3b2c19a817b240a1d1c04b80d9026e3adc08c80470222012c4038d2100d615e4306830301da00cc3bb899d0f720b7c3bc821101762e92019c11100d60874109879b016a02ec761820504823b240198ed481db0d9482f80ee817700bc088807300121314756889f03b60f2c77883b90eca47ec1588ed506b23b92023c17b0e8e131476581371d6e481404b859f0176011c4cf40bb898a3b2c09b817b0b3e091476187471d6e481404b8119060602ec4b889830ef20acc548854d0d5a07648f792f5241902ee0bd8747026e3adc26280bb05662a4410e81d90fb627c40548c168177186c902859f02f61d1c75b80ed1de215f477d80f3017a02ec07d90691c720e6c23e40fb9ba602544c9839b038503ce905911101df374c1478ed481db44a41f986250a822c2a06cc02f0012015403984c51d960cd40bd92050e8e025c08c8303131626d408682f30d661cac06c859f233a26da06cc02f066a002402a8073098a3b2c0bd92050e8e025c086880706c2) (q (ReplayFast.packedGroup 6 0x464348825f104e0992039c007139a001c2cf8bf9201a0c0c00385a100d72fdc6b982e1065e2e22034ccb3000e2ff2031ccb112da2edc9688ca680af1854307812f0bf217ec18780eb03ca34d402b8245017a005c05286590b49017e49588f703d6242a02dcb67143607ac5474053986a268a028c09f026e268c47b82df0566477c4508a050dbe0442027cb6115f603ac508404d94362d9c1828b0080972c9455c83051389010e665806f196d00ce572891d012a290a017c361062900b60378c60805300b4017802902361f82014c02f010201fc07c802d0f4e00a43e4807f01060b34149402f805a00bc3bd4029805a216c021804d0c1e00a4017807d01020214806832f0dde0c0c289804b0e2e13f43c287ef106e046c019404b865e00b4364804a809b00b4435404b8fc23a7c41740458e0a0bda014c4f5005a00a2021c02d10c900be016885b066e00ba020c06f244100be016802e806b0694053402f8fc20cc40178035109a0684198917f225e1ef40d581a30a9214e4424403586620084426803500fa020404287cb0f8e3a7c01986c702321c548c484bd0f9a17ec28085130dde1f5201ac331105e0204041908d042e1e9a017c7e10042047c019882e805b001c19a878f006a235c19987d1005a225c400808100fe020c8b586730d421cf46ce8292805b0cd43c783330fa200d446b802f119a0204042807f01060cb44008841205a1b1435086f30e7a00b414a887d0b6d00be01a88d7005e458c3a086a50f8201fc0418c20806b200419a878f06661f44040807f01060cb44208e9f0d8a1b1c35086f30cea385c8b588cd112e00b443d80ac806745ec74f402f86661f42016c383010a01fc0418e17119a47241d188888053215c435806f10b5004e0098930804b0cb459240218606036c01780b0803330c455c40158056157c13c800b8b8227842e2400984a2185c37a80350ba614ca003c0190b3e001c46380190c22001c2c4802f0042002426280290371001e00c859b184e0cd400c859f005a4ba400484c512aa0054010800b000e1a2c2cd8025066601ac020805e805b00540108009098a00bc005800700321844012805b06ca00b48d08887035a06544b3402d805e009401080c4802b008400484c5005e00948348015027e031200ac007004a002c00484c5003241a402d802d002a0cd49614021800e056200cc00702b2002426280330032010c34380710192002c003804f12aa41a40168025066a01340018e2d1d3639cc7498e97047601fc09a813702660374215803b08920dac5a58235046e18ca00cc0090016001c0278025006600642d08020803313144aa9069256a01dc4038079015e4ba40e98fb90202005c29d826f00a6091400c824b0f7e2992019c007001600b40128009005e0c0c01085a1016a02746f1811f0e021ae40228b3d0066312a022c4c500d244d41d6804a804300bc003800b005a00940048303016a02742478021196a31a410d811f05550086304802116d2378c16f813704722af2010c25b22e1001e19a8021000e0114038823c800f00840038575184d001e010802f0c36018c2b8800725321d6a003c06300420024262802d00160144243804b000e12fc91b876703123142031c0210eae130a028c4870b3e16843ab8d53027e1d9c81183d307fd012e2cd83cf1129008602880210985010e1fa8100804301440218021001213147658063240a0144005802d004a012c3d2821b00e6025c2d083cf090607e46284097809600242628ecb004a008403187a50436002c65c40738b3632e2025c02f02f6481400484c51d96002c012836503da408c02590750b3e0f4c42e4063801602d2028c02f06be01c4017800b005a018c028861b00e6166c2cf80051c760b5483a40738016294412384b905a9014603180710016009400480510ae5018e00484c51051014626287b52046037c42e4043808608f2010c02f000e0d4c7e3401998323adc2678f6a800f00bc1af8009098a002c00c849b0fb214d424e80071bd241d4028817b0985001e00484c50016006424d85351676127424f800706660082003c009098a001c724802500a2217484084c2800f001c87d405180121314724802d004a01c400f885d0192166c2cf8b171c7641d2010c2290eb615d4261401f87de43ea00cc02f003200242628e49005a009425d85d7097a4814092817b003e21c4287833308ca3eec1af802105e22f2406388dd10b90086262859f000e09144a3885c803f175c25e8125004205ec25d8009098a3924005802d004a406429a8b3b20023a34002859f07de0914199806310b9006677b85d7228a12f2005c02f0f8a00bc1b0833300321524005889f005a121405e8009098a20a41788335055203f4012801f0b36091c42e8fbb0eb60354261401f80321524005889f005a12140178009098a20a41788335055203f40128bc90452126c42e92730a220d4c3304019866a002c0168009098a071c005802d001200642cd83ab003e1fac067820709e21da200fc02f00120094016800b0032166c0948303003e212c0558aa10e3e2b4200fc00b004a025c0044019801600b40128009098a0144080901d07a2090c93f83cf146e02fc00c80a50252131400f806921aa033a028c129001600940048051082201cc04bcb2f00d101ce56d8c2924be2d02034c06d09e2) (ReplayFast.packedGroup 6 0x116022800714ea415a022c04500d20e6c25d818723290116881806b196e464c0228cc103ae30fa022d193009a0194034806b1612016c65b802112ca01145498baf0fee32fa035d195101a012440c8069832646541cd81ab044101961988977036d016e423839b229a028411e40558ca216a2029d03101c1013603c804c80a30c3c55b404d809a0cd45fd404f874637cc3fe84c3093e05ec117404d80d601345fd804d1272013c026805109e201cc5f34051809a0f5401082f1139a01b41868d7e809f01344e6812900a2046c02783d5009a01b402984f317b1014e5978d0680a30134561404f809a2fd2017c21b005d01360348007009a32b45b38b0106662a3c06d82df02ea490c929812f0d5a32c430a86bf0b9e189c19d833f17520a14781404d800e2c045b382df06662a3c0268a1b00b604bc2ce802d00da0602001cb950005011e1f1802c808b0874549403d8b96332201bc949198500b601e802d006e2f1a016c02d0b3600dc619403d805a001c088802d179a2ce42bc8b27047205fa01bc007005900562aa80150fca1f4a017c02105d500b65e58b3915be0cd44a7802f185a31840168019188e06fc1968b9e805f0a6c016802f0aaa0cb45cf8adf066a253c59c8c4702f200dc8be820f21261ab435a807d0cea313c249833d13b500de1968b9f066629e419a894f15be2ce460e81112556434c00d402f95be0cb45cf833314f22ce462e8c5f13c900b60168c4e804b17441064019805e0094027803d00de183c30b8c930c1e18540978019161e153430b8afb155a181c5658335065a247455c82e30c5d0066037860f1602185c57d8aad15960cd4196891d157200641718045018500be30786150b52009401b8047007a01bc01780ad07260fdc0e08540805f00f40238025006e01bc0178703053207c482d80a8805f185446e92e10c1e04bc30b85fb0c3e17442e980210a8607840ec8009005e01fc0288b30808f00dc012803d0bf2011c1ce8ff50442430485585430c3e1702023c03d006e009430786170c2a17e402a8a7b012e0c4c0238154806f183c0298b31009e497c01b4053806e183c029804e80af1c3435c82df1bbe04dc180857b09a5014e0108e23065a497c59240378c1e185c01e806f19261854097818d16c100963078ad5007a183c01b802500ae014c521805986662b2a029c03d0c1e185c0378c930c2a04bc0298a5306662cc2029c5510c0e0b7c8f787530ea21ab4399873d249a1ecc200874900a62a2c0328a7880a70ccc49d832f2316014c02c40578c1e100c2228a9b066e0ccc02b8a30804b183c30b8025194e00f4027840324be1112012c60f007a01bc30b8c930c2a04bc3038025155a2c04572835d134500962a8806f004a0b7c3a987510e661cf492688850f6500960378b67004a2d3a01bc03d0c1e18540978037155a1f7c222855100de2b2c19a832d123a00644058ab8806f00f4037860f0c2a04bc0488c2f16ce172c598860f0c2a04bc2a88335065a24ac01b8b24804b172c2a885ef0e761cd417080251661024616f803d00de183c30b8c930c2a04bc3038091194e15443a8873d17e20df41968ba68123497c027c60f0c2a013c0978af116aa0244541404f8666183c5f1403d816a183c30a812f01462db451181eb152600f40968331009d00f63078617193600f471140a38c1e3202027c33300ad002600486150b9e0d5c3134009800e1694003800901b6237418981b50001002697081d900de0cd40f181e9167e002410588dd016e0f542d0806b025e0c4c06d804f00020144051892b02364b2c01240b783d24b840048357182a0292058c7dd0a4a44741ab8774815f06ec08940aba42e18a2054c1c10c55029e2708b170c2a11fc34085290de9029646e85a90c2a087a051caad0472268a04fc49300f902765f68007025d00765f2809f177a02745e7847117c6028c5ef8b29157e2724064823903d6297c5ed801d034e4b6c0608bd7111a0ef4052852718062e645bb82c0814b183c19783c4803b44e45f180a317be027c5de8bd7111a007204ec0a317be2ca404e8a5f157e07ac4e4409d97ca0cdc49a8be301462f7c04f8bbd1652213c307809d1392032403782af04722f641978b1917ae2e140e783bd02f23c42051cbe3013a166c5ee802116522f9455f82df1392028c52f92530e462aa45f040a38b362f944e48bdd0f6e2f8455f8f011651027e5f185a117c6027c2cf8bde813f2f740108b29157e2ecc4e4407f861e01fa04dc83925e5025e05792b50aed02165f18af119022d540428c07025e02460f58a04810b2bc46408b5505be42c42e4911d067601bc63c927d17460a1c44c8c8d082e4adc19586c50aa21cf40978ff309161f74631402980520242007c029001d020e0d88a688103149c0b0407f809e04ba03ec6bf209605e44a191668037085c00d407380e6436a03cc06900ef4034039c007061901ae039833300d601a2039c06900e601ae0358bfa80e701a4039806b00d201dc50d8a8f059a2d9c02d812f012632c40bb832d175101de0348a8f1436013465682cd0e46099c28d869104be2d9c62a8f011e0632c2039cb0100d701ac0038bc080d7001c561900d0606001c2cf85a100e601dc4e6806b17f101de9188a6280e7403418180070b3e1684039822905a627345fc87a914c62fdc3108f590a36))) (q (q (ReplayFast.packedGroup 6 0x185402d8af1010a010c2008697254e08c456585530c2a016c18c8803014e0cd402b82a1123a2e5406281791c6900965218b0900b6031c042802500c60df439f8acb0e2a0cd427d81791239009602d8af1010a006418c8803054e00942aa80430802170c5e98027019202c4565404380b6200c27c87110e2e2b2c3828677066a1f7402b891d15f612cc82a8a770085031e2bc806a815b29f44fa8ae501722e8201cc039144501c682d8070810b12449388085150501e623380c680a70ccc2d283350aaa1a3402980f918a629ec05684b10726214404a807880a716942aa83350666039c1ce832d00a6088405e8b4281cf169419a83330962032e0ab80cb01cd03e61fb80ac81e7006431340cb810e25ba060c0c115ca268c52182cd0205030617986b5010e30aa04ac0c10a8102262938770810f2a7404a8c6e80f3039c648803300f2022a03bc02102524a2c744401380420224043879100260d5202bc057066a12bc03b891e81871194063407b842e28d202bc0cb01e601ec2a280c308fe11dc02b833301f21dc45ff40c381e601ec2a280c325b603e6079807b0a8a046406180cb22fe05040e9814680f7046426181e303d2046406180cb22fe01ec0a0815481e7032c061811922fe3924178815481970d840654057800e0cd402b40cb8232130c2a485431ff64b943b340c38186046425e85ff0bf6130c1d0917f01e607a40f180cb20220552079c4bd093e130c8bf85430a920fe407481468187046425e849f098645fc1b085430a9203a41fc876680af2c6c08d896e809b030c2e1804d00ae009c96240ef95964b8c2a080ef163611dc23d87e71006029c3ee86e3025e28dc57d80f3019e3cc2077cacb00b203ba079c80301ee18ac88e8aad025e2bec3da91bb026e033c77140ef95ca2c6c5568a43123a025407780f1865a2ae2077c0db00b624740bc92d50d861b1c35e86750eaa066c57d87e9095d03b62708697017f2e74428403d817e020401e40eb87aa11ca070c3d50721037e1ea83be805b0f7401640dd87be00b206cc3e50059035e1f4802c81ab13c401640cf877a00b2066c4f50a79032627a84a8818f13d420f40c589ea062a026c50f0099030e20c804c8183147c02640bf8942013205dc0210f25002e292800a804b034401240b98042317a05bc02104c9007e1b8801e815f008490740a986160602051c021022d02860108d72813b0084236409793720132048c5ff0b7d0206296804c80ff0cc406d806f9c462e32033cc0510ce1754608406399a232fc222808112da01bc026809101b6046c17986ad2096019c3f4807f176e018c41692ca80cf1114040896d01b6024408d82f30d6a1c246078c8d00ce0bdc5db927d194d024660784451462085c1998a9a80cf01bc0268445010225b40338c8c81030cd4607407f865a303a03cd25f170101c61cb814a807b142c0264037807a00da036c49b009901ae02285a880d301142d54065a30a013202bc5090099010e276802c8083332c6048065065a2ec465b8043009a010465087e900ad01061968bb100860134020805781b601a2020c041008a00b4021804d09260cb45d88179161e0b8406d811b09e23aa42dc82ed0676144c3568629081e181c097805716e501a65878c8500cf00640df40418082019619a89688083036c587811b06662a5c6358b0f065a2ec484b86b30d42006c514402f80da00b200ac21d05e5002e037852901010016010800517d6002c56089cb043600bc0358691002a21b411482d304ca019c0168f5907d20f9c4bc8f5719d63d4200acbf1065e2e1c13a8bef01722fca005c9cb158200145f8859f00d500165f48015003a272c0058bd115822fc40028bef17e6010403780910b42013449b802d08120cdc1c28a6105a621b410b8fb30aea3d5200ac00b17a22b040028bef17e2214c5f4859b013a172c5f9806f08c6013428985ef0d961cec24685f50d6244ac25e400b958200144e5800b126e2fcc048823f0039002e5f783370662298462f8b86800b2b040058937000a155400a83a717d2013c00e806917e5013e8ee8168802b002c0028be917e624dc4298069009e0072005cac117e2166c04e833714c2272c0f58b2a800b2fcc0028937066e01945f8860f000a005449b855517d201bc19884c906a2416c005406597e2001400a8937066e0cc45f485551046487c03780ae802b24dc5608bf1015a16844e5802d00e201b419b8a6105a621b4717400580f22fcc5f8860f0b4200b44e580ad031e2b045e88853000a01c408d80f100da2fa400e8cf300de0ea40328015067101e60c7807915821a445f8855517e6183c03f8223044a4bcc04b80910039025e42987d2812301a45f4407f97e2166c0c78bd114c212c404a8bf10c1e083c4e5905b05a621b431282651c1216842ba8fb5005901e656086af00f224dc19b833114c22e1c95589ca80f32fc45f4869d17a215544298bf30c1e01bc034801d1396006c5308fe5002901ae04e8beb04360084035801d00f2046426183830ad21cbc35b9093170e046c198893680f32fac10d80210c420272035c09d0a9a008408f82ac80d30484255801900de2fc402681bf170e272c03282f30d661ad439586950e12413c959806917d616842cd802d013a0f9c9488b2a80d30e248b8802d0b3e0272032c217065e298202dc06f0099) (ReplayFast.packedGroup 6 0x242d480450016169419a80ca803b002c660400f80162a7409780090b4a2ac403185510b5201540058151001e16cc39d87410e521a942c0801d003e2c6c03d8290803f00242d28ab100c604bc2a885b30e761ac4005828f19822c6c51a80570165007603185b30e821a946fe801d1c1a092c51a401d85920a4a007c39f0ac60154255826704d2007c6fe8e111c2a00fc144805d06d6038470686d1216642fc36c800f01fe007470c845501be133c09e8b64803b015400e401f873e158c02a84ab051a0a2c7b38f6d1eba00ec1b590b3217e038436886d91ee60ae47ba801d819a025a00cc02f016d002e004806b000500260048b1b00320024005800301e20094013804080330164004c0090032002c1968bb88037085c92a801a8033002c004801906662a7200cc009003a12bc06d8cc1146a0b8417686b30d4232448ef8ca912de006c6378019005e02a200ec3350015006623d87db012a0764369401580c602e458d400b98222b2c004c00300120074199832d0016008c058400b802a002400e832d00b6002c06d8019174e31d40df8960803b002c00e80670009007600a800b184a001200ac009066a002c03980048013064c0db8c8100160064096811f01b6425c35686bf1936002406d81bf12c9002604080090079002e0058c810016036c71181b70259002e00f8003002a002c23d85450a26131402d92710072036c257801d065a00a44ac85b9174500762578003002a002c23d85450a2600e400e8029800611ec02d80db1bc634c48ef8707080217cc3958749087645bc020400b802a131401c801f095e01dc18a84af0252006400185430a9211fc0058529113e016c1998089165e03cc19687671a0e0314074881b005e3eec15d80e4803f0cd419880db00de007200ac039098a006400a801f03ce00a443386ee8053131401c801f03ce000c19b80db0032149c80587a3054a00a457c8fac8053079c18b401f803212bc09480770052402c74d801f1f72341a00fc0dd01b23a5c00f8e92805318a442c81c920e1005600a81e700fe00a200ac00308f6150428981d900b600e425781291d36010c06d84231c46378c69887010e161004223904b0cc619dc35b8749207605b40b7804101c6005407586f90cce191c8d382bf0339010e01c84af000611ec0948e9b0a82149c00c8899054a17a47414039898a036c001822b251613bc02d87db03b200a42578959259600741968ba28053079c00e400983ba18a2001c009066600240018c0517aa0cdc02d804b00c6462c02c8861127a046c014400980060024533806300962b2c019c0b913a50026010800300c6012c00480b5152602e451140098096018c02d8057001209ac01c8ae5066a247401983810ce61a8439e82930bca3fca01cc04b04d6015c02d8319212e29b4359833b0e7a0df409792350b923fcc056400980ae016c0258a4314fa1f3c01483351215000e06d800300123012001c05b000618542e785970ab6205434b809118363b9a001c00300b2000c004804b12760b8401c89d3025e028402092e103be16a201cc05b003206fc00e40098666000e02180030072012c02b90970d5a1ad433a8009025e169419a86bf00b6012c03c833b223a022c02f808500fa124c545408b92a6027c633408580ae016c1c0805e80f3016c025889100bd002602b805b063218542e784e10b2e156c19d8a6d04ce02fc2e3400380960c6405a805b0006169430a80ec8007015c02d800900960cd448e8033000605e402a819b15f619bc249904b217a13ea021cacb180a012c170805b011a15545ea804314ce0b4c57c89d3015e085c35986a10c720a5c14885eb04ce10ac2e090fd0ba20c5c0938fa480a31854270851501a60d143134003803215542588002809702140258051065a2f52028c051065a2b2a028c051065a299a028c08b00a2085c03c408b865a2be2028c05100f30cb44e94051836e022c0978051065a016c01082d3014e173c031807908120c3c7d440a780420c3c7d7405189c2185401080670b92178c40a92351b2e0d14169808d10ce0c3c02885531e9a147482d874d0b31022e0db81eb0042022c35982f300ae2cc2045c6a100360cc4196893c809702145d08a5b1572271410b804b171a04b402b82f30d661a8400d8335125d021619783331719019e196806680e7219c2ea405580e6015404285aa80ab45fc042808b00e612640e6812502120152045c07303260cd40398974810b01cc77e85a522fe12641e3407180420bca021c05b0b9242c40388057008604bc40a92350126144c19d8063081200841708a6d05da09ac3568a5d151501c602d84230b920c6403880630812172c0978615102a08c406182d315f23e841358a6680e3108c02d85c9063245e460d8255025e010c5338b3103d6274a021c5c90b96018c381826722f21004858805b066a017c21181790bc6459c36286c70de61c5421784ff0926022a013cb1b0ac6200c5848acb0b4a029c07b8548804b2c240128513004e0064314833b01de0cd45654027804a144c5218b090fd22bec01381af00d5009e0228063004e04bc30480cf0fbe0df42a8857e804f01143a189a3041e0b34021402594860c645848025025e167427080270fd21d0c4d18071041e0b341e5825500c6010e7cf869f005e1a4c05b402786322c24012812f09c2)) (q (ReplayFast.packedGroup 5 0xc0118039000a002c6c385f900020034009802f003a169c1d3804f251a00c2006c0050072001c0018023008e00b400680f525ee01d44658fc0800f00e40018019007600f406880070006008c7d68245005600141e990e513d2009a003c03d01a2091401580171a6a0b140018023000e006c58381e5000a0f4c8728035002a007c87980130bce3f2c7708fd5099a009a00fd0e51a6a00f41628003001e027405180bb006e009c00f84c71fcd00d600b80d1017a000c011800f0b4e01d42ac8337013a00d421c8012807b091c01dc003001e008c00082390006006a01cc0210015003601d8039013200347e4403b8076011c06b8d7880773f0c06c8d7e807300b406e8d7e806b011c06b802d1af243846bd40338472006a003c007010500be00381a68053001c5e14027800e2fca012c0071ff9000e80680028047001c12e40218c22000a00fc0071599007600382d28037001c5994019800e303200ac5a10005004e00190db00423f3c0098e871d963b6c0a781531afa4284796401382b6057c0a48f2d1afa416476d4011800e0c32007c00713a9003606b8d7a8017187400140098b3e000a003c0070005001686d8003800a0044004924b0006237a002c01100120014007800323ba14646f940058016299c565800506622e34006803300c5003600580110012004c5ea8005066230440228055076a16a2002c00b1822004c5ea80150016002402a80051822004c5ea80450672035400685a88027108c00940158022002402280550149004e001800e80230064007c00b18210036007800d068e1e2a007c00b18090036004800f00060cc4423800b00220764602801300b61384028800d017a29ca008c00f0016462c1988015068a3cbc60288c51172004200ac615081e02ac969801180060024423800b23163cbc60281cb0bee016c006843e801f0c5c005c0090016003c0018015003618542a983350136004200dc00f0033000c0348008802b003c00180090666011400580930b55003e1968b1b00160054031855b06660024007806d1982015c19a804d00422a7451a896f003631ba00ac3330b5a2a7451a80151771003e1998a9d066a2c6c0078cc100ae28d410b80710d661a5410b8009008a0b3400c400f801e2b944a98b4f146a021c047400f866a0084660805708460cb458d807b177225bc0bc80c080170ccc00485a50b520e7c022800b001e172434c855518a61c0c8bc905b215207fc41c806510a20344196894a801f16a4005800f0bb200742308052801f16a4004800b0b4a003c66080452302012401a400f801216a42d2800b003e003c1f98cc100aa1b7c2c28540803f) (ReplayFast.packedGroup 1 0x88005000e000c0048023001e361c000803300310016002800300460034003800b0042361c014802507a2018400c400d800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26255 : (runProg 6 (evenMask 217) (s26255,get4 s26255 0) p26255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h56 h64 h76 h84 h90 h91 h94 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s26255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4307 u60 60) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z5152 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5633 u32 32) u48 48),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6961,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4506 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,(R Z5270 u48 48),Z1073,Z1073⟩,⟨Z2074,(R (R Z5772 u48 48) u60 60),Z2074,Z2074⟩,⟨Z3489,Z7123,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),Z4927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,(R (R Z5395 u60 60) u90 90),Z1365,Z1365⟩,⟨(R Z2321 u61 61),Z6741,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3707,Z7297,Z3707,Z3707⟩⟩,⟨⟨Z635,(R (R Z5066 u48 48) u84 84),Z635,Z635⟩,⟨(R u65 Z1704 65),(R (R (R Z5508 u60 60) u63 63) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6845,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4084,Z7589,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4353 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,(R (R Z5174 u48 48) u84 84),Z885,Z885⟩,⟨Z1923,Z5663,Z1923,Z1923⟩,⟨Z3255,Z7040,Z3255,Z3255⟩⟩,⟨⟨Z292,Z4592,Z292,Z292⟩,⟨(R Z1125 u118 118),(R (R Z5315 u90 90) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),(R Z5805 u60 60),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3531,Z7176,Z3531,Z3531⟩⟩,⟨⟨Z459,(R Z4954 u91 91),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5424 u48 48) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,(R Z6760 u108 108),Z2429,Z2429⟩,⟨Z3757,Z7413,Z3757,Z3757⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z5084 u84 84) u90 90),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1753,(R Z5540 u60 60),Z1753,Z1753⟩,⟨(R u116 Z2706 116),(R Z6880 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R (R Z4132 u84 84) u91 91),Z7637,(R (R Z4132 u84 84) u91 91),(R (R Z4132 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4415 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5201 u48 48) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5681,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3352,Z7068,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4666 u48 48) u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5343 u32 32) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z5852 u48 48) u60 60) u63 63),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3591,Z7222,Z3591,Z3591⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4991,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1588,(R Z5449 u91 91),Z1588,Z1588⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6795,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3809,Z7494,Z3809,Z3809⟩⟩,⟨⟨(R u7 Z723 7),(R Z5106 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5590 u32 32),Z1788,Z1788⟩,⟨(R (R Z2767 u118 118) u125 125),Z6900,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R (R Z4183 u60 60) u84 84),Z7741,(R (R Z4183 u60 60) u84 84),(R (R Z4183 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4461 u32 32) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z994 u52 52),(R Z5238 u32 32),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u71 Z2013 71),(R (R Z5707 u60 60) u63 63),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3437,Z7090,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z340 7),(R Z4904 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R Z5362 u63 63) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6720,Z2235,Z2235⟩,⟨Z3649,Z7256,Z3649,Z3649⟩⟩,⟨⟨(R u12 Z562 12),(R Z5027 u60 60),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u94 Z1644 94),(R (R Z5479 u60 60) u91 91),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2556,(R Z6814 u108 108),Z2556,Z2556⟩,⟨Z3868,Z7530,Z3868,Z3868⟩⟩,⟨⟨Z788,(R Z5132 u84 84),Z788,Z788⟩,⟨Z1827,(R Z5613 u32 32),Z1827,Z1827⟩,⟨Z2877,Z6924,Z2877,Z2877⟩,⟨(R (R Z4263 u32 32) u90 90),(R Z7823 u108 108),(R (R Z4263 u32 32) u90 90),(R (R Z4263 u32 32) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4318 u32 32) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5157 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R (R Z5641 u32 32) u60 60),Z1879,Z1879⟩,⟨(R u57 Z3032 57),Z6985,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4547 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5280,Z1077,Z1077⟩,⟨(R Z2081 u120 120),(R Z5781 u60 60),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3503,(R Z7133 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),Z4933,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1402 12),(R (R (R Z5401 u48 48) u60 60) u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6745,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3713,(R Z7303 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z647,(R (R Z5072 u63 63) u84 84),Z647,Z647⟩,⟨Z1726,(R Z5513 u32 32),Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z6856,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z4100,(R Z7593 u108 108),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4362 u60 60) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5181 u60 60) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,Z5667,Z1931,Z1931⟩,⟨(R (R Z3260 u125 125) u128 128),Z7044,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z297,Z4602,Z297,Z297⟩,⟨(R u7 Z1137 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,(R (R Z5816 u60 60) u63 63),Z2131,Z2131⟩,⟨Z3546,Z7192,Z3546,Z3546⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4962 u91 91),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R (R Z5433 u32 32) u91 91),Z1490,Z1490⟩,⟨Z2437,(R Z6775 u108 108),Z2437,Z2437⟩,⟨Z3778,Z7439,Z3778,Z3778⟩⟩,⟨⟨(R u94 Z692 94),(R (R (R Z5089 u32 32) u84 84) u91 91),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1758,(R Z5564 u60 60),Z1758,Z1758⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6887,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨(R Z4142 u84 84),Z7691,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4422 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u91 91),(R Z5210 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1984 7),(R Z5687 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,Z7073,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z328 71),Z4674,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5348 u32 32) u90 90),Z1182,Z1182⟩,⟨Z2194,(R Z5859 u63 63),Z2194,Z2194⟩,⟨Z3596,(R Z7234 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z550 12),(R Z4995 u48 48),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1600 u91 91),(R (R Z5457 u48 48) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6799,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3825,Z7502,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5117 u32 32) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1805,(R Z5594 u32 32),Z1805,Z1805⟩,⟨Z2825,Z6905,Z2825,Z2825⟩,⟨(R Z4203 u32 32),(R Z7750 u108 108),(R Z4203 u32 32),(R Z4203 u32 32)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4466 u32 32) u63 63),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1030,(R (R Z5246 u32 32) u63 63),Z1030,Z1030⟩,⟨(R u71 Z2021 71),(R Z5733 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3446,Z7098,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z344 7),(R Z4910 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5375 u48 48) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2239 u108 108),Z6726,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3661,Z7266,Z3661,Z3661⟩⟩,⟨⟨(R u12 Z566 12),(R Z5045 u60 60),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1659,(R (R Z5488 u48 48) u91 91),Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6825 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R Z3967 u60 60),Z7547,(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩,⟨⟨Z804,(R Z5138 u84 84),Z804,Z804⟩,⟨Z1836,(R (R Z5618 u32 32) u48 48),Z1836,Z1836⟩,⟨(R u64 (R u56 Z2898 56) 64),(R Z6928 u108 108),(R u64 (R u56 Z2898 56) 64),(R u64 (R u56 Z2898 56) 64)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4332 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R (R Z5163 u60 60) u84 84),Z869,Z869⟩,⟨Z1897,(R (R (R Z5652 u32 32) u60 60) u63 63),Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z7015,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z262,(R Z4562 u48 48),Z262,Z262⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5292 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R (R Z5788 u60 60) u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3509,Z7147,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z428 65),(R Z4940 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5408 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2347 u125 125),Z6751,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3737,Z7325,Z3737,Z3737⟩⟩,⟨⟨Z653,(R (R Z5076 u84 84) u90 90),Z653,Z653⟩,⟨Z1736,Z5522,Z1736,Z1736⟩,⟨(R u116 Z2647 116),Z6864,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R Z4116 u60 60),Z7607,(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5188 u60 60) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5672,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),(R Z4620 u63 63),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5328 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5833 u60 60),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3566,Z7203,Z3566,Z3566⟩⟩,⟨⟨Z493,(R Z4978 u63 63),Z493,Z493⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R (R Z5441 u32 32) u60 60) u91 91),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2444,Z6783,Z2444,Z2444⟩,⟨Z3784,Z7454,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5093 u84 84) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,(R Z5575 u60 60),Z1762,Z1762⟩,⟨(R (R Z2740 u54 54) u61 61),Z6891,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4156 u84 84),Z7705,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4434 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z975,(R Z5218 u91 91),Z975,Z975⟩,⟨(R u7 Z1992 7),(R (R Z5692 u48 48) u63 63),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,(R Z7078 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),(R Z4704 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5353 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,(R (R Z5871 u60 60) u63 63),Z2212,Z2212⟩,⟨Z3632,Z7241,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z554 12),Z5002,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1605 u91 91),(R Z5464 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2518 57),Z6803,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3833,Z7514,Z3833,Z3833⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5121 u32 32) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1816,(R Z5599 u32 32),Z1816,Z1816⟩,⟨Z2865,Z6912,Z2865,Z2865⟩,⟨(R Z4247 u60 60),Z7762,(R Z4247 u60 60),(R Z4247 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4478,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1044,(R Z5251 u48 48),Z1044,Z1044⟩,⟨(R u56 Z2042 56),(R Z5754 u48 48),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3454,Z7102,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4914 u48 48) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5380 u60 60) u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2251 12),Z6733,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3670,(R Z7274 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z599,(R (R Z5057 u84 84) u90 90),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5495 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),Z6833,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨(R Z4058 u90 90),(R Z7561 u108 108),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5142 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1848,(R (R Z5623 u32 32) u60 60),Z1848,Z1848⟩,⟨(R u57 Z2945 57),Z6936,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4342 u48 48) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R Z5168 u84 84),Z877,Z877⟩,⟨Z1905,Z5658,Z1905,Z1905⟩,⟨(R u121 Z3058 121),Z7035,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z269,(R Z4584 u60 60),Z269,Z269⟩,⟨(R u94 Z1107 94),(R Z5305 u60 60),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2112 121),(R Z5797 u48 48),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3522,Z7158,Z3522,Z3522⟩⟩,⟨⟨Z440,(R Z4947 u90 90),Z440,Z440⟩,⟨Z1447,(R (R Z5414 u63 63) u90 90),Z1447,Z1447⟩,⟨(R (R Z2425 u48 48) u63 63),Z6755,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3752,Z7398,Z3752,Z3752⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5080 u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1746,Z5526,Z1746,Z1746⟩,⟨Z2665,(R Z6870 u108 108),Z2665,Z2665⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7619 u108 108),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R Z5195 u32 32) u90 90),Z926,Z926⟩,⟨Z1963,Z5676,Z1963,Z1963⟩,⟨Z3335,Z7060,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z319 71),(R Z4644 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5338 u60 60) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R (R Z5842 u48 48) u63 63),Z2171,Z2171⟩,⟨Z3572,Z7216,Z3572,Z3572⟩⟩,⟨⟨Z519,(R Z4983 u32 32),Z519,Z519⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5445 u91 91),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2450,(R Z6789 u108 108),Z2450,Z2450⟩,⟨Z3803,(R Z7479 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5098 u84 84) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1770,(R (R Z5586 u60 60) u63 63),Z1770,Z1770⟩,⟨Z2757,Z6895,Z2757,Z2757⟩,⟨(R Z4167 u84 84),(R Z7714 u108 108),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4442 u32 32) u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5228 u48 48),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5700 u60 60),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,Z7085,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),(R Z4716 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5357 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2228,Z6716,Z2228,Z2228⟩,⟨Z3642,Z7250,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z558 12),(R Z5019 u60 60),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1637,(R (R Z5474 u48 48) u91 91),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3841,(R Z7518 u108 108),Z3841,Z3841⟩⟩,⟨⟨Z758,(R Z5128 u84 84),Z758,Z758⟩,⟨Z1820,(R Z5609 u32 32),Z1820,Z1820⟩,⟨(R Z2872 u120 120),Z6919,(R Z2872 u120 120),(R Z2872 u120 120)⟩,⟨(R (R Z4254 u90 90) u91 91),Z7798,(R (R Z4254 u90 90) u91 91),(R (R Z4254 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4490,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1056,(R Z5256 u60 60),Z1056,Z1056⟩,⟨Z2061,(R Z5766 u60 60),Z2061,Z2061⟩,⟨Z3469,(R Z7114 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4920 u63 63) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1349,(R Z5386 u90 90),Z1349,Z1349⟩,⟨(R (R Z2316 u46 46) u61 61),Z6737,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3690,(R Z7287 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z609,(R Z5061 u84 84),Z609,Z609⟩,⟨(R u65 Z1698 65),(R (R Z5501 u60 60) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6840,Z2613,Z2613⟩,⟨Z4068,Z7578,Z4068,Z4068⟩⟩,⟨⟨(R u1 Z817 1),(R Z5148 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z5627 u32 32),Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R Z6942 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4296 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4308 u60 60) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z5153 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,(R (R Z5634 u32 32) u48 48),Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z6972,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4508 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R Z5275 u60 60),Z1074,Z1074⟩,⟨(R Z2077 u120 120),(R (R Z5773 u48 48) u63 63),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3498,(R Z7124 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z398 1),Z4928,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R (R Z5397 u48 48) u90 90),Z1394,Z1394⟩,⟨Z2332,Z6742,Z2332,Z2332⟩,⟨Z3708,Z7299,Z3708,Z3708⟩⟩,⟨⟨Z641,(R Z5067 u84 84),Z641,Z641⟩,⟨Z1712,(R Z5509 u32 32),Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z6847,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4088,Z7590,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4354 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R (R (R Z5176 u48 48) u60 60) u84 84),Z897,Z897⟩,⟨Z1924,Z5664,Z1924,Z1924⟩,⟨Z3257,Z7041,Z3257,Z3257⟩⟩,⟨⟨Z294,(R Z4594 u48 48),Z294,Z294⟩,⟨Z1129,(R (R Z5317 u90 90) u91 91),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z5809 u60 60),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3533,(R Z7184 u108 108),Z3533,Z3533⟩⟩,⟨⟨Z473,(R Z4956 u91 91),Z473,Z473⟩,⟨(R u94 Z1475 94),(R Z5427 u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2430,Z6761,Z2430,Z2430⟩,⟨Z3763,(R Z7419 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u94 Z684 94),(R (R (R Z5086 u60 60) u84 84) u90 90),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1755,(R Z5549 u60 60),Z1755,Z1755⟩,⟨(R (R u116 Z2713 116) u120 120),Z6884,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,⟨(R Z4136 u84 84),(R Z7639 u108 108),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4416 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z5206 u60 60) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5682,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3353,Z7069,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4668 u48 48) u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5344 u32 32) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5853,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3593,(R Z7223 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u12 Z547 12),Z4992,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1589,(R Z5450 u91 91),Z1589,Z1589⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6796,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3822,Z7495,Z3822,Z3822⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5108 u48 48) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,(R (R Z5591 u32 32) u48 48),Z1790,Z1790⟩,⟨(R (R Z2769 u118 118) u125 125),Z6901,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4190 u90 90),(R Z7744 u108 108),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4462 u32 32) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z995 u52 52),(R Z5239 u32 32),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u71 Z2016 71),(R Z5715 u60 60),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3439,(R Z7091 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4905 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z5363 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u108 108),Z6723,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3651,Z7258,Z3651,Z3651⟩⟩,⟨⟨(R u12 Z563 12),(R Z5028 u63 63),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u94 Z1646 94),(R (R Z5480 u63 63) u91 91),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2560,Z6815,Z2560,Z2560⟩,⟨Z3875,(R Z7535 u108 108),Z3875,Z3875⟩⟩,⟨⟨Z794,(R Z5133 u84 84),Z794,Z794⟩,⟨Z1829,(R (R Z5615 u32 32) u60 60),Z1829,Z1829⟩,⟨(R u64 (R u56 Z2886 56) 64),Z6925,(R u64 (R u56 Z2886 56) 64),(R u64 (R u56 Z2886 56) 64)⟩,⟨(R Z4266 u90 90),Z7824,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4322 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5158 u48 48) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R (R Z5645 u32 32) u60 60),Z1893,Z1893⟩,⟨(R u57 Z3033 57),(R Z6988 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4548 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5283 u60 60),Z1079,Z1079⟩,⟨(R Z2082 u120 120),(R Z5782 u63 63),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3505,(R Z7141 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),(R Z4935 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1408 12),(R (R (R Z5402 u48 48) u63 63) u90 90),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6748,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3715,Z7309,Z3715,Z3715⟩⟩,⟨⟨Z649,(R (R (R Z5073 u84 84) u90 90) u91 91),Z649,Z649⟩,⟨Z1729,(R (R Z5514 u32 32) u48 48),Z1729,Z1729⟩,⟨(R u116 Z2644 116),Z6857,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4104,Z7594,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4364 u60 60) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R Z5182 u63 63) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z5668,Z1937,Z1937⟩,⟨(R (R Z3261 u125 125) u128 128),Z7046,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z298,Z4604,Z298,Z298⟩,⟨(R u7 Z1139 7),(R (R Z5323 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5817 u48 48),Z2136,Z2136⟩,⟨Z3550,Z7197,Z3550,Z3550⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4964 u60 60) u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),(R (R Z5434 u32 32) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2438,Z6779,Z2438,Z2438⟩,⟨Z3780,(R Z7440 u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z5090 u84 84) u91 91),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1759,(R Z5566 u48 48),Z1759,Z1759⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6888,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨(R Z4150 u84 84),Z7692,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4424 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5213 u91 91),Z971,Z971⟩,⟨(R u7 Z1986 7),(R Z5688 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3376,Z7074,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z329 71),(R Z4686 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R (R (R Z5350 u32 32) u60 60) u90 90),Z1183,Z1183⟩,⟨Z2196,(R (R Z5862 u60 60) u63 63),Z2196,Z2196⟩,⟨Z3610,Z7237,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z551 12),Z4996,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1601 u91 91),(R Z5459 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2507,Z6800,Z2507,Z2507⟩,⟨Z3827,(R Z7508 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5118 u32 32) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1813,(R (R Z5596 u32 32) u60 60),Z1813,Z1813⟩,⟨(R u56 Z2826 56),Z6906,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4219,Z7753,Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4467 u32 32) u63 63),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1032,Z5248,Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z5741 u60 60),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3447,Z7099,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z361 71),(R Z4911 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5376 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2240 u108 108),(R Z6727 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3663,Z7267,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z567 12),(R Z5049 u60 60),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u1 Z1663 1),(R (R Z5489 u48 48) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6829,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨(R Z4052 u84 84),(R Z7548 u108 108),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R Z805 u76 76),(R Z5139 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1844 u52 52),(R Z5619 u32 32),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u56 (R (R Z2901 u52 52) u54 54) 56),Z6932,(R u56 (R (R Z2901 u52 52) u54 54) 56),(R u56 (R (R Z2901 u52 52) u54 54) 56)⟩,(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z871,(R (R Z5164 u63 63) u84 84),Z871,Z871⟩,⟨Z1899,Z5653,Z1899,Z1899⟩,⟨(R u121 Z3047 121),(R Z7018 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z265,Z4570,Z265,Z265⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5296 u48 48) u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5794 u60 60),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3510,(R Z7148 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z430 65),(R Z4943 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5410 u60 60) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2401,Z6752,Z2401,Z2401⟩,⟨Z3738,Z7333,Z3738,Z3738⟩⟩,⟨⟨Z654,(R (R Z5077 u84 84) u90 90),Z654,Z654⟩,⟨Z1741,Z5523,Z1741,Z1741⟩,⟨(R u116 Z2649 116),(R Z6865 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4120 u63 63),(R Z7608 u108 108),(R Z4120 u63 63),(R Z4120 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4384,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5189 u63 63) u84 84),Z917,Z917⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5673 u48 48),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3319,Z7055,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),(R Z4624 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5330 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5837 u60 60) u63 63),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3568,Z7204,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z497 12),(R Z4979 u32 32),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R (R Z5442 u32 32) u63 63) u91 91),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2446,Z6785,Z2446,Z2446⟩,⟨Z3786,Z7461,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5095 u48 48) u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,(R Z5576 u63 63),Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),Z6892,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4160 u84 84),Z7706,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4436 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R Z5220 u60 60) u91 91),Z976,Z976⟩,⟨(R u7 Z1993 7),Z5694,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z7082,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),(R Z4706 u63 63),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5354 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2213,Z6713,Z2213,Z2213⟩,⟨Z3633,Z7243,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z555 12),(R Z5010 u60 60),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u94 Z1633 94),(R (R Z5466 u48 48) u91 91),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3835,Z7515,Z3835,Z3835⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5125 u32 32) u60 60) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1817,(R (R Z5601 u32 32) u48 48),Z1817,Z1817⟩,⟨Z2866,(R Z6913 u108 108),Z2866,Z2866⟩,⟨(R Z4248 u60 60),(R Z7763 u108 108),(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4482,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1046,Z5252,Z1046,Z1046⟩,⟨(R Z2052 u48 48),Z5756,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3455,(R Z7103 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z365 71),(R Z4915 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5381 u63 63) u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2257 12),Z6734,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3675,Z7278,Z3675,Z3675⟩⟩,⟨⟨Z602,(R (R Z5058 u84 84) u91 91),Z602,Z602⟩,⟨(R u65 Z1692 65),(R (R Z5497 u60 60) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6834,Z2596,Z2596⟩,⟨(R Z4060 u90 90),(R Z7563 u108 108),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R Z810 u76 76),(R Z5143 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 Z1850 116),(R (R Z5624 u32 32) u63 63),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2946 57),Z6938,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4286 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4344 u48 48) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R (R Z5170 u60 60) u84 84),Z879,Z879⟩,⟨Z1919,Z5659,Z1919,Z1919⟩,⟨(R u116 Z3106 116),Z7037,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z270,(R Z4586 u63 63),Z270,Z270⟩,⟨Z1108,(R Z5308 u60 60),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R Z5800 u48 48) u60 60),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3524,(R Z7163 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z452 12),(R Z4948 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1461,(R (R (R Z5417 u60 60) u63 63) u90 90),Z1461,Z1461⟩,⟨(R (R Z2426 u48 48) u63 63),Z6756,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3753,Z7400,Z3753,Z3753⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5081 u48 48) u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R u116 Z2694 116),(R Z6874 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7623 u108 108),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4394 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R Z5196 u90 90),Z938,Z938⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5678 u60 60),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3337,Z7061,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z320 71),(R Z4648 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5339 u63 63) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5845 u48 48) u60 60),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3574,Z7217,Z3574,Z3574⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4984 u32 32) u48 48),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,(R Z5446 u91 91),Z1553,Z1553⟩,⟨Z2452,Z6790,Z2452,Z2452⟩,⟨Z3805,(R Z7483 u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5100 u60 60) u84 84) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,(R Z5587 u32 32),Z1771,Z1771⟩,⟨Z2758,Z6896,Z2758,Z2758⟩,⟨(R Z4168 u84 84),(R Z7719 u108 108),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4443 u32 32) u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z5233 u60 60),Z984,Z984⟩,⟨(R u71 Z2007 71),(R Z5701 u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3390,Z7086,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R Z4720 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5358 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2230,Z6717,Z2230,Z2230⟩,⟨Z3644,Z7252,Z3644,Z3644⟩⟩,⟨⟨(R u12 Z559 12),(R Z5020 u63 63),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1638,(R Z5475 u91 91),Z1638,Z1638⟩,⟨(R u121 Z2544 121),Z6810,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3854,Z7519,Z3854,Z3854⟩⟩,⟨⟨(R u12 Z759 12),(R Z5129 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1822,(R (R Z5610 u32 32) u48 48),Z1822,Z1822⟩,⟨(R Z2873 u120 120),Z6920,(R Z2873 u120 120),(R Z2873 u120 120)⟩,⟨(R (R Z4256 u90 90) u91 91),(R Z7799 u108 108),(R (R Z4256 u90 90) u91 91),(R (R Z4256 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4492,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1058,(R Z5257 u63 63),Z1058,Z1058⟩,⟨Z2067,(R Z5768 u48 48),Z2067,Z2067⟩,⟨Z3470,Z7117,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z369 71),(R Z4921 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R (R Z5388 u60 60) u90 90),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6738,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3691,(R Z7289 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z620,(R Z5063 u84 84),Z620,Z620⟩,⟨(R u65 Z1700 65),(R (R Z5502 u63 63) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,Z6841,Z2629,Z2629⟩,⟨(R Z4071 u32 32),Z7581,(R Z4071 u32 32),(R Z4071 u32 32)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5149 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1860 116),(R (R Z5630 u32 32) u60 60),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2956 121),(R Z6955 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4298 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4310 u63 63) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5155 u60 60) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,(R (R (R Z5636 u32 32) u48 48) u60 60),Z1874,Z1874⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6973,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4510 u63 63),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R Z5276 u63 63),Z1075,Z1075⟩,⟨(R Z2079 u120 120),(R Z5777 u60 60),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3500,Z7127,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z415 65),Z4931,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,(R (R Z5398 u48 48) u90 90),Z1396,Z1396⟩,⟨Z2334,Z6743,Z2334,Z2334⟩,⟨Z3710,Z7300,Z3710,Z3710⟩⟩,⟨⟨Z644,(R Z5068 u84 84),Z644,Z644⟩,⟨Z1723,(R Z5511 u32 32),Z1723,Z1723⟩,⟨(R u116 Z2640 116),(R Z6852 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4091,Z7591,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4355 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R (R Z5177 u48 48) u63 63) u84 84),Z909,Z909⟩,⟨Z1925,(R Z5665 u48 48),Z1925,Z1925⟩,⟨(R (R Z3258 u125 125) u128 128),Z7042,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z295,(R Z4596 u48 48),Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R Z5318 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z5810 u63 63),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3534,Z7188,Z3534,Z3534⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4957 u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5429 u60 60) u91 91),Z1485,Z1485⟩,⟨Z2433,Z6764,Z2433,Z2433⟩,⟨Z3775,Z7436,Z3775,Z3775⟩⟩,⟨⟨Z689,(R (R (R Z5087 u63 63) u84 84) u90 90),Z689,Z689⟩,⟨Z1756,(R Z5550 u63 63),Z1756,Z1756⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6885,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨(R (R Z4138 u32 32) u84 84),Z7689,(R (R Z4138 u32 32) u84 84),(R (R Z4138 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4420 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5207 u63 63) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1977,Z5683,Z1977,Z1977⟩,⟨Z3372,Z7071,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4670 u48 48) u63 63),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5345 u32 32) u48 48) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z5855 u60 60),Z2189,Z2189⟩,⟨Z3594,Z7224,Z3594,Z3594⟩⟩,⟨⟨(R u12 Z548 12),Z4993,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1594,(R (R Z5452 u60 60) u91 91),Z1594,Z1594⟩,⟨(R (R Z2504 u110 110) u128 128),Z6797,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3823,(R Z7497 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5113 u60 60) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,(R Z5592 u32 32),Z1791,Z1791⟩,⟨(R (R Z2770 u118 118) u125 125),Z6903,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4198,Z7747,Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4463 u32 32) u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u52 52),(R Z5241 u32 32),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u71 Z2018 71),Z5720,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3441,Z7096,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4906 u84 84) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5371 u60 60) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u108 108),Z6724,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3653,(R Z7261 u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5040 u48 48) u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1649,(R Z5484 u91 91),Z1649,Z1649⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6818,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3881,(R Z7542 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z799,(R (R Z5136 u60 60) u84 84),Z799,Z799⟩,⟨Z1831,(R (R Z5616 u32 32) u63 63),Z1831,Z1831⟩,⟨(R u64 (R u56 Z2887 56) 64),Z6926,(R u64 (R u56 Z2887 56) 64),(R u64 (R u56 Z2887 56) 64)⟩,⟨(R Z4268 u90 90),(R Z7827 u108 108),(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4324 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5159 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z5646 u32 32) u63 63),Z1894,Z1894⟩,⟨(R u57 Z3034 57),Z6991,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4554,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5284 u63 63),Z1082,Z1082⟩,⟨Z2083,(R Z5784 u60 60),Z2083,Z2083⟩,⟨Z3506,Z7145,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4937 u90 90) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5404 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6749,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3716,Z7320,Z3716,Z3716⟩⟩,⟨⟨Z651,(R (R Z5074 u84 84) u90 90),Z651,Z651⟩,⟨Z1734,(R (R Z5519 u32 32) u60 60),Z1734,Z1734⟩,⟨(R u116 Z2645 116),Z6858,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z4114 u60 60),Z7596,(R Z4114 u60 60),(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4368 u63 63) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5185 u60 60) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5670 u60 60),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3263 u125 125),(R Z7049 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4614 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5325 u60 60) u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2138,(R Z5826 u60 60),Z2138,Z2138⟩,⟨Z3563,(R Z7198 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z491 u90 90),Z4967,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R (R Z5436 u32 32) u48 48) u91 91),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2439,Z6780,Z2439,Z2439⟩,⟨Z3782,Z7448,Z3782,Z3782⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5091 u84 84) u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1760,(R Z5567 u48 48),Z1760,Z1760⟩,⟨Z2719,Z6889,Z2719,Z2719⟩,⟨(R Z4152 u84 84),(R Z7693 u108 108),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4431 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R (R Z5215 u48 48) u91 91),Z972,Z972⟩,⟨(R u7 Z1987 7),(R Z5689 u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3378,Z7075,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z330 71),(R Z4687 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1195 56),(R (R (R Z5351 u32 32) u63 63) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2198,(R Z5864 u60 60),Z2198,Z2198⟩,⟨Z3613,Z7238,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z552 12),Z4998,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R Z1602 u91 91),(R Z5460 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2509 57),Z6801,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3829,Z7512,Z3829,Z3829⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5119 u32 32) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R (R Z5597 u32 32) u63 63),Z1814,Z1814⟩,⟨(R Z2851 u63 63),Z6909,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4223,(R Z7755 u108 108),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4474,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1038,Z5249,Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R Z5745 u60 60),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3449,Z7100,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z362 71),(R Z4912 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5377 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2244,Z6731,Z2244,Z2244⟩,⟨Z3665,(R Z7268 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u12 Z569 12),(R Z5052 u60 60),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u1 Z1666 1),(R (R (R Z5492 u48 48) u60 60) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6830,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4054,Z7551,Z4054,Z4054⟩⟩,⟨⟨(R Z806 u76 76),(R Z5140 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1845,(R Z5620 u32 32),Z1845,Z1845⟩,⟨(R u57 Z2939 57),Z6933,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4280 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4336 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5165 u48 48) u84 84),Z873,Z873⟩,⟨Z1900,Z5654,Z1900,Z1900⟩,⟨(R u121 Z3055 121),Z7021,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z267,(R Z4582 u60 60),Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),Z5299,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2100 57),(R Z5795 u63 63),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3512,Z7153,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4945 u48 48) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5411 u63 63) u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2412,Z6753,Z2412,Z2412⟩,⟨Z3739,Z7334,Z3739,Z3739⟩⟩,⟨⟨Z657,(R (R Z5078 u84 84) u90 90),Z657,Z657⟩,⟨Z1743,Z5524,Z1743,Z1743⟩,⟨Z2651,Z6866,Z2651,Z2651⟩,⟨(R Z4122 u84 84),Z7613,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,(R (R (R Z5192 u60 60) u63 63) u84 84),Z921,Z921⟩,⟨Z1951,Z5674,Z1951,Z1951⟩,⟨Z3326,Z7056,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z317 7),Z4630,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5333 u48 48) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5838 u48 48),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3569,Z7205,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z500 12),(R Z4981 u32 32),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5443 u91 91),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2448,Z6786,Z2448,Z2448⟩,⟨Z3787,(R Z7464 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5096 u84 84) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,(R Z5579 u60 60),Z1764,Z1764⟩,⟨(R (R Z2743 u54 54) u61 61),Z6893,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4162 u48 48) u84 84),(R Z7708 u108 108),(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4438 u32 32),Z88,Z88⟩,⟨Z978,Z5223,Z978,Z978⟩,⟨(R u7 Z1995 7),(R Z5696 u60 60),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩,⟨⟨Z334,(R Z4714 u60 60),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5355 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2215,Z6714,Z2215,Z2215⟩,⟨Z3635,(R Z7244 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z556 12),Z5015,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u94 Z1634 94),(R (R Z5471 u60 60) u91 91),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2538 121),Z6807,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3837,Z7516,Z3837,Z3837⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5126 u32 32) u63 63) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R (R Z5606 u32 32) u60 60),Z1818,Z1818⟩,⟨Z2868,Z6916,Z2868,Z2868⟩,⟨(R Z4251 u63 63),(R Z7765 u108 108),(R Z4251 u63 63),(R Z4251 u63 63)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4485 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,Z5253,Z1049,Z1049⟩,⟨Z2057,(R Z5759 u60 60),Z2057,Z2057⟩,⟨Z3456,Z7104,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z366 71),(R Z4916 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1346,(R Z5384 u90 90),Z1346,Z1346⟩,⟨Z2295,Z6735,Z2295,Z2295⟩,⟨Z3677,(R Z7283 u108 108),Z3677,Z3677⟩⟩,⟨⟨Z603,(R Z5059 u84 84),Z603,Z603⟩,⟨(R u65 Z1694 65),(R (R Z5498 u63 63) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2602 116),(R Z6835 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4062 u91 91),Z7565,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨Z811,(R (R Z5146 u60 60) u84 84),Z811,Z811⟩,⟨(R u116 Z1854 116),(R (R Z5625 u32 32) u48 48),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2947 57),Z6939,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4346 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z5172 u48 48) u84 84),Z882,Z882⟩,⟨Z1920,(R Z5661 u60 60),Z1920,Z1920⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7038,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z271,(R Z4588 u63 63),Z271,Z271⟩,⟨(R u94 Z1113 94),(R (R Z5312 u60 60) u63 63),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2117 121),(R (R Z5801 u48 48) u63 63),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3528,(R Z7167 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4950 u60 60) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5419 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),Z6757,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3754,(R Z7407 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5082 u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1750,Z5528,Z1750,Z1750⟩,⟨(R u116 Z2695 116),Z6875,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7627 u108 108),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4396 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R Z5198 u90 90),Z940,Z940⟩,⟨(R Z1973 u118 118),(R Z5679 u63 63),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3341,Z7063,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z321 71),(R Z4650 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5340 u32 32) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5846 u48 48) u63 63),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3575,Z7219,Z3575,Z3575⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4989 u32 32) u60 60),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5447 u48 48) u91 91),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2453,Z6793,Z2453,Z2453⟩,⟨Z3806,Z7490,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5101 u63 63) u84 84) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z5588 u32 32),Z1773,Z1773⟩,⟨Z2761,(R Z6897 u108 108),Z2761,Z2761⟩,⟨(R Z4170 u84 84),(R Z7723 u108 108),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4446 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,(R Z5235 u32 32),Z987,Z987⟩,⟨(R u71 Z2010 71),(R Z5703 u60 60),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3425,Z7087,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4730 u60 60) u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5359 u90 90),Z1235,Z1235⟩,⟨Z2233,Z6718,Z2233,Z2233⟩,⟨Z3645,(R Z7253 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z560 12),Z5023,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1640,(R Z5476 u91 91),Z1640,Z1640⟩,⟨(R u121 Z2550 121),Z6811,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3861,Z7521,Z3861,Z3861⟩⟩,⟨⟨(R u12 Z769 12),(R Z5130 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1823,(R Z5611 u32 32),Z1823,Z1823⟩,⟨(R Z2874 u120 120),Z6922,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4260 u90 90),(R Z7808 u108 108),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨Z194,Z4494,Z194,Z194⟩,⟨Z1070,(R Z5266 u60 60),Z1070,Z1070⟩,⟨Z2069,(R Z5769 u48 48),Z2069,Z2069⟩,⟨Z3472,Z7118,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z370 71),(R Z4922 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1363,(R (R Z5389 u63 63) u90 90),Z1363,Z1363⟩,⟨(R (R Z2319 u46 46) u61 61),Z6739,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3692,Z7293,Z3692,Z3692⟩⟩,⟨⟨Z621,(R Z5064 u84 84),Z621,Z621⟩,⟨(R u65 Z1701 65),(R (R Z5504 u60 60) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6843,Z2632,Z2632⟩,⟨Z4076,(R Z7584 u108 108),Z4076,Z4076⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5150 u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1863 116),(R (R Z5631 u32 32) u63 63),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2957 121),Z6958,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4300 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4316 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z5156 u63 63) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1877,(R (R (R Z5637 u32 32) u48 48) u63 63),Z1877,Z1877⟩,⟨Z3018,(R Z6978 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4546 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5279,Z1076,Z1076⟩,⟨(R Z2080 u120 120),(R Z5778 u63 63),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3501,Z7132,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),Z4932,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u12 Z1397 12),(R (R Z5399 u48 48) u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2336,(R Z6744 u108 108),Z2336,Z2336⟩,⟨Z3712,Z7302,Z3712,Z3712⟩⟩,⟨⟨Z646,(R (R Z5071 u60 60) u84 84),Z646,Z646⟩,⟨Z1724,(R Z5512 u32 32),Z1724,Z1724⟩,⟨(R u116 Z2642 116),Z6853,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4092,Z7592,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4356 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,Z5666,Z1928,Z1928⟩,⟨(R (R Z3259 u125 125) u128 128),Z7043,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z296,Z4598,Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R (R Z5320 u48 48) u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5812 u60 60),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3545,Z7189,Z3545,Z3545⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4959 u48 48) u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1487,(R (R Z5431 u32 32) u91 91),Z1487,Z1487⟩,⟨Z2435,Z6768,Z2435,Z2435⟩,⟨Z3776,Z7437,Z3776,Z3776⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z5088 u84 84) u91 91),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1757,(R Z5557 u60 60),Z1757,Z1757⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6886,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨(R (R Z4139 u32 32) u84 84),Z7690,(R (R Z4139 u32 32) u84 84),(R (R Z4139 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4421 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5208 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5685 u60 60),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,Z7072,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4672 u48 48) u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5346 u32 32) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2193,(R Z5856 u63 63),Z2193,Z2193⟩,⟨Z3595,Z7227,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z549 12),Z4994,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1595,(R (R Z5453 u63 63) u91 91),Z1595,Z1595⟩,⟨(R (R Z2505 u108 108) u128 128),Z6798,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3824,Z7498,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5115 u32 32) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1799,(R Z5593 u32 32),Z1799,Z1799⟩,⟨(R Z2771 u125 125),Z6904,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4199,Z7749,Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4464 u32 32) u60 60),Z141,Z141⟩,⟨Z1023,(R (R Z5245 u32 32) u60 60),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z5723 u60 60),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,Z7097,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z343 7),(R Z4909 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5373 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u108 108),Z6725,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3656,Z7265,Z3656,Z3656⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5041 u48 48) u63 63),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R Z1657 u128 128),(R (R Z5486 u60 60) u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6819,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3907,Z7545,Z3907,Z3907⟩⟩,⟨⟨Z800,(R (R Z5137 u63 63) u84 84),Z800,Z800⟩,⟨Z1833,(R Z5617 u32 32),Z1833,Z1833⟩,⟨(R u56 Z2888 56),Z6927,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z4274 u90 90),(R Z7843 u108 108),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4330 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5160 u84 84),Z864,Z864⟩,⟨Z1895,(R (R Z5648 u32 32) u60 60),Z1895,Z1895⟩,⟨(R u121 Z3045 121),Z6996,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨Z1088,(R Z5290 u60 60),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5785 u63 63),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3508,Z7146,Z3508,Z3508⟩⟩,⟨⟨(R u65 Z427 65),(R Z4938 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5406 u60 60) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6750,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3733,Z7322,Z3733,Z3733⟩⟩,⟨⟨Z652,(R (R (R Z5075 u32 32) u84 84) u90 90),Z652,Z652⟩,⟨Z1735,(R (R Z5520 u32 32) u63 63),Z1735,Z1735⟩,⟨(R u116 Z2646 116),(R Z6859 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4115 u60 60),Z7605,(R Z4115 u60 60),(R Z4115 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z4371 u32 32),Z35,Z35⟩,⟨(R Z915 u90 90),(R (R Z5186 u63 63) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5671 u63 63),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3317,Z7053,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z306 7),(R Z4618 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5326 u63 63) u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z5830 u60 60),Z2151,Z2151⟩,⟨Z3564,Z7202,Z3564,Z3564⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4977 u60 60),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5439 u32 32) u91 91),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2443,Z6782,Z2443,Z2443⟩,⟨Z3783,(R Z7449 u108 108),Z3783,Z3783⟩⟩,⟨⟨Z705,(R (R Z5092 u84 84) u91 91),Z705,Z705⟩,⟨Z1761,(R (R Z5570 u48 48) u60 60),Z1761,Z1761⟩,⟨Z2735,Z6890,Z2735,Z2735⟩,⟨(R Z4154 u84 84),Z7696,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4432 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5216 u91 91),Z973,Z973⟩,⟨(R u7 Z1990 7),(R (R Z5691 u48 48) u60 60),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3380,Z7077,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z331 71),(R Z4702 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u32 32),(R Z5352 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,(R (R Z5868 u60 60) u63 63),Z2207,Z2207⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z553 12),(R Z5000 u60 60),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1604 u91 91),(R (R Z5462 u60 60) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2512 57),(R Z6802 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3830,Z7513,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5120 u32 32) u48 48) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1815,(R Z5598 u32 32),Z1815,Z1815⟩,⟨Z2862,Z6911,Z2862,Z2862⟩,⟨(R Z4245 u60 60),(R Z7759 u108 108),(R Z4245 u60 60),(R Z4245 u60 60)⟩⟩⟩,⟨⟨⟨Z164,Z4476,Z164,Z164⟩,⟨Z1041,Z5250,Z1041,Z1041⟩,⟨Z2030,(R (R Z5752 u60 60) u63 63),Z2030,Z2030⟩,⟨Z3451,Z7101,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z363 71),(R Z4913 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u58 58),(R Z5378 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2246 12),Z6732,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3666,Z7273,Z3666,Z3666⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z5056 u60 60) u63 63),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u1 Z1672 1),(R (R (R Z5493 u48 48) u63 63) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),Z6832,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4056,(R Z7557 u108 108),Z4056,Z4056⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5141 u48 48) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u116 Z1847 116),(R Z5621 u32 32),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2940 57),Z6935,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4340 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R Z5166 u84 84),Z875,Z875⟩,⟨Z1903,Z5657,Z1903,Z1903⟩,⟨(R u121 Z3056 121),(R Z7027 u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z268,(R Z4583 u60 60),Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5301 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2102 57),(R Z5796 u48 48),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3519,(R Z7154 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z436,(R Z4946 u90 90),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5413 u60 60) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u48 48),Z6754,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3741,(R Z7358 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z663,(R (R Z5079 u84 84) u90 90),Z663,Z663⟩,⟨Z1744,(R Z5525 u48 48),Z1744,Z1744⟩,⟨Z2656,Z6869,Z2656,Z2656⟩,⟨(R Z4123 u84 84),(R Z7614 u108 108),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4391,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R (R Z5193 u90 90) u91 91),Z924,Z924⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨Z3328,Z7058,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),(R Z4642 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5336 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5841 u48 48) u60 60),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3570,(R Z7211 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z503 12),(R Z4982 u32 32),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5444 u91 91),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2449,Z6788,Z2449,Z2449⟩,⟨Z3801,(R Z7470 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5097 u84 84) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5582 u60 60),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z6894,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4166 u84 84),Z7713,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4439 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z5225,Z981,Z981⟩,⟨(R u7 Z1996 7),(R Z5697 u63 63),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),(R Z4715 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R (R Z5356 u48 48) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2226,Z6715,Z2226,Z2226⟩,⟨Z3641,Z7245,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z557 12),Z5016,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u94 Z1635 94),(R (R Z5472 u63 63) u91 91),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2541 121),Z6808,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3839,Z7517,Z3839,Z3839⟩⟩,⟨⟨(R u71 Z751 71),(R Z5127 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z5608 u32 32),Z1819,Z1819⟩,⟨Z2869,Z6918,Z2869,Z2869⟩,⟨(R Z4252 u63 63),(R Z7778 u108 108),(R Z4252 u63 63),(R Z4252 u63 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4486 u48 48),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1053,Z5254,Z1053,Z1053⟩,⟨Z2058,(R Z5760 u63 63),Z2058,Z2058⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4919 u60 60) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1347,(R Z5385 u90 90),Z1347,Z1347⟩,⟨Z2310,Z6736,Z2310,Z2310⟩,⟨Z3689,Z7284,Z3689,Z3689⟩⟩,⟨⟨Z605,(R (R Z5060 u32 32) u84 84),Z605,Z605⟩,⟨(R u65 Z1695 65),(R Z5499 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6839,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R Z4064 u91 91),Z7568,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5147 u63 63) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1856 116),(R Z5626 u32 32),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6941,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4350 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R (R Z5173 u48 48) u84 84),Z884,Z884⟩,⟨Z1921,(R Z5662 u63 63),Z1921,Z1921⟩,⟨Z3254,Z7039,Z3254,Z3254⟩⟩,⟨⟨Z289,Z4590,Z289,Z289⟩,⟨(R u94 Z1119 94),(R (R (R Z5314 u32 32) u90 90) u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2119 121),Z5802,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3530,Z7175,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4951 u63 63) u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5422 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,Z6759,Z2428,Z2428⟩,⟨Z3756,Z7412,Z3756,Z3756⟩⟩,⟨⟨Z679,(R (R Z5083 u84 84) u90 90),Z679,Z679⟩,⟨Z1752,(R Z5530 u60 60),Z1752,Z1752⟩,⟨(R u116 Z2700 116),(R Z6878 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R (R Z4130 u84 84) u91 91),Z7633,(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4414 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R Z5199 u90 90),Z943,Z943⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5680 u48 48),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3351,(R Z7064 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z322 71),(R Z4654 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5342 u32 32) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5848 u48 48) u60 60),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3589,Z7220,Z3589,Z3589⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4990 u32 32) u63 63),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1583,(R Z5448 u91 91),Z1583,Z1583⟩,⟨Z2489,Z6794,Z2489,Z2489⟩,⟨Z3808,Z7491,Z3808,Z3808⟩⟩,⟨⟨(R u7 Z722 7),(R Z5103 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R Z5589 u32 32),Z1787,Z1787⟩,⟨(R (R Z2766 u118 118) u125 125),Z6898,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R (R Z4182 u60 60) u84 84),(R Z7727 u108 108),(R (R Z4182 u60 60) u84 84),(R (R Z4182 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4450 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u52 52),(R Z5237 u32 32),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u71 Z2012 71),(R Z5704 u63 63),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3433,Z7088,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4732 u60 60) u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R (R Z5361 u60 60) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,Z6719,Z2234,Z2234⟩,⟨Z3647,Z7254,Z3647,Z3647⟩⟩,⟨⟨(R u12 Z561 12),Z5024,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u94 Z1643 94),(R Z5477 u91 91),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2551 121),Z6813,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3866,(R Z7527 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R Z5131 u48 48) u84 84),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1825,(R Z5612 u32 32),Z1825,Z1825⟩,⟨(R Z2876 u120 120),Z6923,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨(R (R Z4262 u32 32) u90 90),(R Z7812 u108 108),(R (R Z4262 u32 32) u90 90),(R (R Z4262 u32 32) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4498,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z5269,Z1072,Z1072⟩,⟨Z2071,(R Z5770 u48 48),Z2071,Z2071⟩,⟨Z3473,Z7120,Z3473,Z3473⟩⟩,⟨⟨Z387,Z4925,Z387,Z387⟩,⟨Z1364,(R Z5393 u90 90),Z1364,Z1364⟩,⟨(R (R Z2320 u46 46) u61 61),Z6740,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3696,Z7294,Z3696,Z3696⟩⟩,⟨⟨Z625,(R Z5065 u84 84),Z625,Z625⟩,⟨(R u65 Z1703 65),(R (R Z5505 u63 63) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z6844 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z4082,Z7588,Z4082,Z4082⟩⟩,⟨⟨(R u65 Z843 65),(R Z5151 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u108 108),(R (R Z5632 u32 32) u48 48),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2961 121),Z6959,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4306 u60 60) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26255 ok26255)
