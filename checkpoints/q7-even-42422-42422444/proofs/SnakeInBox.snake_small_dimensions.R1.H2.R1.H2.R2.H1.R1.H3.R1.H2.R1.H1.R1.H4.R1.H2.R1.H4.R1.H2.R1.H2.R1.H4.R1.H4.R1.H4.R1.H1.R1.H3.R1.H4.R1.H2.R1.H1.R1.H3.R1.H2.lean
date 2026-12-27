import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s23437 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740903148535836) (lf 90117) (lf 90117)) (node (lf 3825508361) (lf 8043744292016778559552) (lf 3825508361) (lf 3825508361)) (node (lf 117661100425350) (lf 8560081960708442816524) (lf 117661100425350) (lf 117661100425350)) (lf 1630363545428901930)) (node (node (lf 1663115) (lf 119856096297032) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 891795194289324054) (lf 6375989319) (lf 6375989319)) (lf 16577650871)) (node (node (lf 14295408787) (lf 85768752660508) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 8559964864919107715080) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 891813885987192864) (lf 122609976533143) (lf 122609976533143)) (lf 3211553)) (node (node (lf 6375612447) (lf 8633995060882726027318) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 7969876220142187741192) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 7305793455477668479024) (lf 1859683) (lf 1859683)) (lf 3359063))) (node (node (node (lf 1138823) (lf 94567060275244) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 9150666030031676768320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745221) (lf 5682272796012252938260) (lf 57730333745221) (lf 57730333745221)) (lf 13503521126143666798638)) (node (node (lf 1187979) (lf 1080980468130512980) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 1080989262411513956) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716465226405969936) (lf 891795194960723990) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 15973728446)) (node (node (lf 7896026205551422750854) (lf 9150404810258172526636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 891787497707929608) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 6789194542823244169252) (lf 16711885015) (lf 16711885015)) (lf 3326251)) (node (node (lf 2617548835) (lf 9150666024534118629430) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 8560289124092278980616) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474425541) (lf 1071957873766563896) (lf 128108474425541) (lf 128108474425541)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 1053942377423388726) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 981902372551442504) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 891794094777696276) (lf 113813212455107) (lf 113813212455107)) (lf 13577312605488242360368)) (node (node (lf 1140957193) (lf 128652189450342) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 7231754255613330292744) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 6789167515727921758234) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 1269787) (lf 1080958476085690412) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 7453232278088559411208) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867162) (lf 7453277330577507614758) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244351)) (node (node (lf 6778363941) (lf 1116994970222919738) (lf 6778363941) (lf 6778363941)) (node (lf 42336097181763) (lf 7969660049559096819724) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214755541699262988326) (lf 8560262135479863541828) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506539))) (node (node (node (lf 581639) (lf 105559961894923) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 131948912361544) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849541) (lf 882786896194338836) (lf 121509793849541) (lf 121509793849541)) (lf 1859795)) (node (node (lf 10134659219) (lf 9150422815860589019164) (lf 10134659219) (lf 10134659219)) (node (lf 103366442385556) (lf 7453151213295266594824) (lf 103366442385556) (lf 103366442385556)) (node (lf 52232775720983) (lf 747687700647411744) (lf 52232775720983) (lf 52232775720983)) (lf 3227925)) (node (node (lf 18143888187405) (lf 7822284278442500816950) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548445) (lf 792708306576998408) (lf 1548445) (lf 1548445)) (node (lf 12913148743045081579550) (lf 891803991053746214) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244363)) (node (node (lf 100066766635142) (lf 1080969471201968192) (lf 100066766635142) (lf 100066766635142)) (node (lf 954875284410613892) (lf 855760899175350284) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121032805) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 85771235688476) (lf 155659) (lf 155659)) (node (lf 7046897713) (lf 8855401031261475225664) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964805) (lf 8560117989505461846028) (lf 48933166964805) (lf 48933166964805)) (lf 131407411765419)) (node (node (lf 81000833945388945089052676) (lf 128652189450312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 9150666041026793046100) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7010510428015306260502) (lf 14966972619) (lf 14966972619)) (lf 136905708339416)) (node (node (lf 1745045) (lf 8633995046589074866204) (lf 1745045) (lf 1745045)) (node (lf 7010591510958326464662) (lf 6272586614173472079880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 891817184522125344) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326241)) (node (node (lf 4228112407) (lf 9150539923744552026166) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 891787498379329544) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 8191264192615101841456) (lf 6913024067) (lf 6913024067)) (lf 3178841))) (node (node (node (lf 1204363) (lf 94564845453323) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 1026932871938015304) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852041) (lf 6125012668180596998164) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090831)) (node (node (lf 1695889) (lf 117654589980683) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 9150666049822886068324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 765696601867157530) (lf 5704933395) (lf 5704933395)) (lf 3187075)) (node (node (lf 12416376969) (lf 7822284272944942678060) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 1071931485487104008) (lf 16711688377) (lf 16711688377)) (node (lf 2040025) (lf 7305739405685070168100) (lf 2040025) (lf 2040025)) (lf 3522861)) (node (node (lf 11208532131) (lf 864793389882146874) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 5682263784414951669772) (lf 5033730115) (lf 5033730115)) (node (lf 127558718603460) (lf 7305793463174249873470) (lf 127558718603460) (lf 127558718603460)) (lf 3457381))) (node (node (node (lf 11074084997) (lf 1116992772206690358) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510409228) (lf 1080981565829988424) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8043708269824413548682) (lf 7305658332095684329492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175186096)) (node (node (lf 5435957257) (lf 136347495743499) (lf 5435957257) (lf 5435957257)) (node (lf 12416606373) (lf 8190984947447971807240) (lf 12416606373) (lf 12416606373)) (node (lf 1531270608053633044) (lf 7231952423892539605018) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 9150548925446248644652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 8560036922513145774088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810651) (lf 7305739406784581795878) (lf 1810651) (lf 1810651)) (lf 3547567)) (node (node (lf 11611185285) (lf 9150566947541339553850) (lf 11611185285) (lf 11611185285)) (node (lf 55531042054213) (lf 5682272791614206427148) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 8191264204709729747014) (lf 66527500755045) (lf 66527500755045)) (lf 3285391))) (node (node (node (lf 1630343) (lf 1080969473014235200) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 1117024657037197384) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 7969885233938512265236) (lf 112713499443340) (lf 112713499443340)) (lf 2023543)) (node (node (lf 12013723795) (lf 7896071240443822080028) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 8781316786604770230280) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 792724797103849504) (lf 65426780905495) (lf 65426780905495)) (lf 3277079)) (node (node (lf 103914386186389) (lf 8633941017687197483062) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148527) (lf 7305739390291907379208) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827023) (lf 8560289140584953397286) (lf 1827023) (lf 1827023)) (lf 3178833)) (node (node (lf 3825524773) (lf 8412634137495366893632) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276964839556) (lf 6494001588452941152268) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7584161865) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 981870490002604060) (lf 548883) (lf 548883)) (node (lf 10920940896786848202760) (lf 9150566950839874437184) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729796874311) (lf 7453376395475658784780) (lf 57729796874311) (lf 57729796874311)) (lf 130857655943338)) (node (node (lf 7527046280383705464964) (lf 136348770959432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 1117010363385954390) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 8560036930209727168534) (lf 16040845519) (lf 16040845519)) (lf 1802428)) (node (node (lf 10256777031044682629126) (lf 9150548916650155622428) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 7453178234893030866952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 108857020432416) (lf 48934106603593) (lf 48934106603593)) (lf 3309863)) (node (node (lf 12819095707) (lf 8634058111277509328950) (lf 12819095707) (lf 12819095707)) (node (lf 35737953509409) (lf 8781541966586139164680) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789603) (lf 882806687403638840) (lf 15369789603) (lf 15369789603)) (lf 3473755))) (node (node (node (lf 1597587) (lf 864791193073483830) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 1117004865827602504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527523827993837576) (lf 7231817312605183361044) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040943823)) (node (node (lf 1302663) (lf 1053962168901124186) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 5460866824533992112136) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295916739) (lf 891797393312579610) (lf 14295916739) (lf 14295916739)) (lf 3285391)) (node (node (lf 14563844233) (lf 8855301941074556616748) (lf 14563844233) (lf 14563844233)) (node (lf 34638576115739) (lf 738665111048454152) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275530) (lf 6494019617145101828134) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408183)) (node (node (lf 11476983971) (lf 918836583665827898) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (node (lf 65428391796839) (lf 891820483728162884) (lf 65428391796839) (lf 65428391796839)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 102261426962443) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 1053962166686400584) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478159274122) (lf 7305703368091958116372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974899)) (node (node (lf 9731940489) (lf 1117024658312331376) (lf 9731940489) (lf 9731940489)) (node (lf 12685090981) (lf 5682263782215928414216) (lf 12685090981) (lf 12685090981)) (node (lf 121510599237829) (lf 8560117997202043240474) (lf 121510599237829) (lf 121510599237829)) (lf 3293453)) (node (node (lf 8043492070650799079562) (lf 9150638997438796218412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 7305676339897124077576) (lf 12953559227) (lf 12953559227)) (node (lf 1810637) (lf 7305766428382346068006) (lf 1810637) (lf 1810637)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 9150666026733141884986) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289283) (lf 6789095450437302304780) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584161895) (lf 999910174259544138) (lf 7584161895) (lf 7584161895)) (lf 3482023))) (node (node (node (lf 1138699) (lf 112159246352456) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 9150566957436944203852) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 972858889278717972) (lf 1695823) (lf 1695823)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 8633941003393546321948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 6124994647185017716744) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 91264834125856) (lf 119311441748167) (lf 119311441748167)) (lf 3195163)) (node (node (lf 990895282651873428) (lf 954863182198407222) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11732412989545260630046) (lf 8560117987306438590472) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967038159) (lf 7453313361573549899818) (lf 14967038159) (lf 14967038159)) (lf 3293521)) (node (node (lf 3288653833) (lf 9150503900445091135552) (lf 3288653833) (lf 3288653833)) (node (lf 47834058006599) (lf 7305658327697637818380) (lf 47834058006599) (lf 47834058006599)) (lf 16108036324) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 1053947873035337792) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 7969903243938975268876) (lf 57729259986953) (lf 57729259986953)) (lf 62129856929895)) (node (node (lf 385055) (lf 1080976070084001868) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 9150612001129799385178) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12396576851988690042896) (lf 8560117995003019984918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16040845503)) (node (node (lf 14429642899) (lf 9150638988642703196188) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 747672307484590088) (lf 8120705081) (lf 8120705081)) (node (lf 1549287205854937160) (lf 7305658340891777351716) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3195179)) (node (node (lf 14966841503) (lf 1080963973644075062) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 999873890375827464) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 8560181064089500958776) (lf 1876069) (lf 1876069)) (lf 3244383))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 116555078336584) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 765693303332274196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856913489)) (node (node (lf 1695903) (lf 125353654534244) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 6051162634893771505672) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 7305658335394219212826) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 118757323341960) (lf 981879282807144492) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629402) (lf 6789149491433807593480) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350219) (lf 8560054953404329705510) (lf 122610379350219) (lf 122610379350219)) (lf 3440955)) (node (node (lf 15235113123) (lf 1026922976333332538) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 7231790286609372577804) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 8560199085085080240196) (lf 65428391780423) (lf 65428391780423)) (lf 3359083))) (node (node (node (lf 1105927) (lf 1116994971229945914) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1053967664244621384) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 828743700665794580) (lf 42336231399437) (lf 42336231399437)) (lf 1666396739890462770)) (node (node (lf 1204243) (lf 819740898920677404) (lf 1204243) (lf 1204243)) (node (lf 103366442500260) (lf 6789068426640514777096) (lf 103366442500260) (lf 103366442500260)) (node (lf 990909030104334484) (lf 891797393983979546) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260687)) (node (node (lf 1286173) (lf 8633913996089433210934) (lf 1286173) (lf 1286173)) (node (lf 1581245) (lf 6789194527430081380360) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 7453367402570055188518) (lf 1826911) (lf 1826911)) (lf 3408201)) (node (node (lf 30239724199971) (lf 981890277923422272) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289221) (lf 738667307118886924) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341) (lf 3473779))) (node (node (node (lf 614411) (lf 116553870278667) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 9150666036628746534988) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 6125012669280108625942) (lf 7449747535) (lf 7449747535)) (lf 16712130775)) (node (node (lf 1243008891726479364) (lf 954848888547246108) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505339063) (lf 7305586267904576503816) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 891806189405683744) (lf 119311441649815) (lf 119311441649815)) (lf 3375389)) (node (node (lf 1302559) (lf 100062403821622) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 855758701360300040) (lf 12953575607) (lf 12953575607)) (node (lf 14899970264) (lf 891806190077001770) (lf 14899970264) (lf 14899970264)) (lf 3424597)) (node (node (lf 7046750217) (lf 954868680964603968) (lf 7046750217) (lf 7046750217)) (node (lf 98531217821735768226848774) (lf 6789167508031340363788) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1925227) (lf 117656804573195))))) (node (node (node (node (node (lf 155653) (lf 819740903416971292) (lf 155653) (lf 155653)) (node (lf 7046897701) (lf 8412679173491640680512) (lf 7046897701) (lf 7046897701)) (node (lf 117661570228358) (lf 7231952416195958210572) (lf 117661570228358) (lf 117661570228358)) (lf 1630361895557480490)) (node (node (lf 1155085) (lf 125353654517832) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1117009263874326612) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 999881586956828694) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 1286293) (lf 1053928081825792028) (lf 1286293) (lf 1286293)) (node (lf 105015642742935) (lf 8781325793804024987656) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 909828284765110304) (lf 135804653068439) (lf 135804653068439)) (lf 3244321)) (node (node (lf 2080595991) (lf 9150503894947532996662) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 8560172030501967134728) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 882802289357127728) (lf 6913040483) (lf 6913040483)) (lf 3408215))) (node (node (node (lf 1204359) (lf 94567328710700) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 954875276826345544) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 7305586274501646270484) (lf 48933166948361) (lf 48933166948361)) (lf 13503521126143398363182)) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 1117018059967348836) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1044917583902015510) (lf 1728595) (lf 1728595)) (lf 991345)) (node (node (lf 10134659209) (lf 837764093523214380) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 74772159660040) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777879) (lf 7305703376888051138596) (lf 1777879) (lf 1777879)) (lf 3391789)) (node (node (lf 2885984291) (lf 864793387868880954) (lf 2885984291) (lf 2885984291)) (node (lf 106115490054320) (lf 8781650052977196253192) (lf 106115490054320) (lf 106115490054320)) (node (lf 128108474425509) (lf 8560262128882793775160) (lf 128108474425509) (lf 128108474425509)) (lf 3375461))) (node (node (node (lf 4630683653) (lf 1053942377691824182) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458404) (lf 1026938369496236104) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206375243971) (lf 7305649324896429572116) (lf 129206375243971) (lf 129206375243971)) (lf 132507192074417)) (node (node (lf 2214731789) (lf 131948912361483) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7305541231908302716936) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 765696604417376282) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227913)) (node (node (lf 50031738724379) (lf 1116987273641525292) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 747672310303211528) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253801626) (lf 792724799251415078) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277119)) (node (node (lf 11611185315) (lf 9150503897146556252218) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 8191020978444014092300) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118569510) (lf 8560289157077627813956) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539307))) (node (node (node (lf 1122439) (lf 105562445234240) (lf 1122439) (lf 1122439)) (node (lf 846773498580074636) (lf 136347495743560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 8560172037099036901396) (lf 112713566560397) (lf 112713566560397)) (lf 1859763)) (node (node (lf 10403094675) (lf 864776895194464284) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 666607517010395144) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 792723697592205344) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 1279039888305635340) (lf 7896071254737473241142) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12684992669) (lf 8560081958509419560968) (lf 12684992669) (lf 12684992669)) (node (lf 1827035) (lf 8560181054193896308774) (lf 1827035) (lf 1827035)) (lf 3342667)) (node (node (lf 100067236438150) (lf 1116998268757803072) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026932878448541828) (lf 882782497342226444) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7047258185) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 918820095219302428) (lf 286731) (lf 286731)) (node (lf 7046832137) (lf 9150548936441364922432) (lf 7046832137) (lf 7046832137)) (node (lf 57729259987013) (lf 7305793435686459179020) (lf 57729259987013) (lf 57729259987013)) (lf 129207851638955)) (node (node (lf 81000834017446539126980612) (lf 131950455947336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 9150566962934502342742) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 7305658333195195957270) (lf 16040714443) (lf 16040714443)) (lf 136905708339384)) (node (node (lf 14295408773) (lf 9150503880653881835548) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 6789095448238279049224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 891820483057057824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359011)) (node (node (lf 6375596055) (lf 963870382661222454) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228129) (lf 7969885227341442498568) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913024035) (lf 1044931877553176624) (lf 6913024035) (lf 6913024035)) (lf 3359067))) (node (node (node (lf 1335435) (lf 94567328956460) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 112157031759944) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874249) (lf 6272586620770541846548) (lf 57729796874249) (lf 57729796874249)) (lf 132507192090799)) (node (node (lf 1302667) (lf 1117010364392734806) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 1117021358502264934) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107619411) (lf 828746997589868570) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 14563860617) (lf 7896071249239915102252) (lf 14563860617) (lf 14563860617)) (node (lf 2039993) (lf 6125057697579801018376) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 828752496758816804) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 11476967587) (lf 8633941019886220738618) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 666609712812425228) (lf 5033746499) (lf 5033746499)) (node (lf 127558718603428) (lf 8560172060188781084734) (lf 127558718603428) (lf 127558718603428)) (lf 3506533))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1117010363385823304) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 747678907372978196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175136944)) (node (node (lf 3288604689) (lf 136348770959462) (lf 3288604689) (lf 3288604689)) (node (lf 12685041829) (lf 8559919828922833928200) (lf 12685041829) (lf 12685041829)) (node (lf 1531272257522401300) (lf 7305739400187512029210) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195149)) (node (node (lf 85232590957989897410068490) (lf 9150566939844758159404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 8781397851398063046664) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853205) (lf 7453313359374526644262) (lf 14832853205) (lf 14832853205)) (lf 3227973)) (node (node (lf 15369347237) (lf 9150611983537613340730) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 6051225687487578062860) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 972886377069412422) (lf 57731273498697) (lf 57731273498697)) (lf 3309935))) (node (node (node (lf 1122313) (lf 1116998269764829248) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 8855392030659290234956) (lf 4228259887) (lf 4228259887)) (node (lf 120960038027404) (lf 8560181044298291658772) (lf 120960038027404) (lf 120960038027404)) (lf 8121147495)) (node (node (lf 14161207443) (lf 8043645193033766928412) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 5682272789415183171592) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 882796790993436704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463)) (node (node (lf 103914386186381) (lf 8855301946572114755638) (lf 103914386186381) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 7453313342881852227592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826975) (lf 8781695105466144456742) (lf 1826975) (lf 1826975)) (lf 3211601)) (node (node (lf 2617548809) (lf 918839883945574464) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 6789149493632830849036) (lf 1630279) (lf 1630279)) (lf 8121032777) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 1053928084040663068) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 8634103152771341254720) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 891789697402585100) (lf 44535120453641) (lf 44535120453641)) (lf 129207784521898)) (node (node (lf 7527046286980976582794) (lf 981896878281670732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 8855491115348650704982) (lf 7583703085) (lf 7583703085)) (node (lf 1071978770998051014) (lf 8781397859094644441110) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577847519)) (node (node (lf 10256777044239291965446) (lf 9150566931048665137180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515577) (lf 693629114774667272) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1044943972181000224) (lf 66526426882133) (lf 66526426882133)) (lf 3457321)) (node (node (lf 14966579355) (lf 9150566945342316298294) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 909801896888844296) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 8560172056890246201400) (lf 15772442819) (lf 15772442819)) (lf 3490139))) (node (node (node (lf 1597603) (lf 100064618414134) (lf 1597603) (lf 1597603)) (node (lf 8633913991695816810634) (lf 963886874261880904) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1663051) (lf 7305604288900155785236) (lf 1663051) (lf 1663051)) (lf 16040943791)) (node (node (lf 1433735) (lf 1080983766665396314) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 5534653800828964536328) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 6789149501329412243482) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 14564139157) (lf 9150449846254446313516) (lf 14564139157) (lf 14564139157)) (node (lf 34638576050203) (lf 8560027915313891016712) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 6789167522324991524902) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522871)) (node (node (lf 12013854883) (lf 954865381221662778) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 6493920523659648335884) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 7969885260326791331908) (lf 61029942616135) (lf 61029942616135)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 102263910350906) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1080983764853276744) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 792714903646765076) (lf 1679437) (lf 1679437)) (lf 811091)) (node (node (lf 11879456909) (lf 774704902646890524) (lf 11879456909) (lf 11879456909)) (node (lf 12685090965) (lf 666607513789169672) (lf 12685090965) (lf 12685090965)) (node (lf 119311307415701) (lf 7305793443383040573466) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 8043618172539944263818) (lf 9150666019036560490540) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548475) (lf 765686708812726280) (lf 1548475) (lf 1548475)) (node (lf 1810589) (lf 7453340380972290916390) (lf 1810589) (lf 1810589)) (lf 3260743)) (node (node (lf 3691307043) (lf 918839882200711232) (lf 3691307043) (lf 3691307043)) (node (lf 125907840311491) (lf 7010456379322219577356) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 1071967769371213898) (lf 66527500755017) (lf 66527500755017)) (lf 3359091))) (node (node (node (lf 106507) (lf 112159514787912) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 9150611993433217990732) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1044916484390387732) (lf 5436465227) (lf 5436465227)) (lf 7986798647)) (node (node (lf 1220629) (lf 8855301932278463594524) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 6493929528659879837704) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 999890383049900064) (lf 122610110881991) (lf 122610110881991)) (lf 3244315)) (node (node (lf 990895282651873420) (lf 963870381587365942) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691405495) (lf 8781478916191355863048) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967038111) (lf 828755795293700138) (lf 14967038111) (lf 14967038111)) (lf 3342673)) (node (node (lf 7046832167) (lf 7896161332227578953792) (lf 7046832167) (lf 7046832167)) (node (lf 56630687899719) (lf 7453232280287582666764) (lf 56630687899719) (lf 56630687899719)) (lf 16644907236) (lf 85770966892555)))) (node (node (node (node (lf 1204357) (lf 819749699241558060) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 1080969471202213952) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852101) (lf 8781559983183671934988) (lf 48933703852101) (lf 48933703852101)) (lf 62129856929839)) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 1117012562409209946) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901283135817486237712) (lf 7305793441184017317910) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16510730462)) (node (node (lf 12282224791) (lf 9150666010240467468316) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 792708304429383688) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 747687703466000420) (lf 14564384981) (lf 14564384981)) (lf 3244331)) (node (node (lf 10625612834976808796176) (lf 1116992771199909942) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305118384) (lf 1044909887320621064) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603338648727339076) (lf 909828285167910968) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 981884783653765174) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 1053958868151468104) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 828743699054985236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856716849)) (node (node (lf 1695919) (lf 1080989264223535204) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 6124949611188743929864) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 7453232287984164061210) (lf 14698569923) (lf 14698569923)) (lf 3514795)) (node (node (lf 118759605059732) (lf 1026915279751938092) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414164371814563866) (lf 7010510420318724866056) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066955) (lf 6789194543922755797030) (lf 122610245066955) (lf 122610245066955)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 102261427077178) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 7305577262904345001996) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 972885277557784644) (lf 61029808136231) (lf 61029808136231)) (lf 3391851))) (node (node (node (lf 73735) (lf 1116994971498381370) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 1080989262411497544) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8560117993903508357140) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 1543675923) (lf 7527091322972686172188) (lf 1543675923) (lf 1543675923)) (node (lf 103366442500244) (lf 7010429355525432049672) (lf 103366442500244) (lf 103366442500244)) (node (lf 990910679573102740) (lf 8560199061995336056858) (lf 990910679573102740) (lf 990910679573102740)) (lf 3293455)) (node (node (lf 18143888236565) (lf 9150422830154240180278) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 7010555456314998652936) (lf 12953559213) (lf 12953559213)) (node (lf 12913148743045081579550) (lf 882796791798988838) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457353)) (node (node (lf 88859811120685952352403462) (lf 1026926274868215872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 747674506507845644) (lf 125907840311429) (lf 125907840311429)) (lf 62129454227529) (lf 3506547))) (node (node (node (lf 1155211) (lf 116557561364552) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 8634040113371674230868) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 7010456384819777716246) (lf 5302214727) (lf 5302214727)) (lf 16712130743)) (node (node (lf 10182981046450943836164) (lf 963856087936204828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 7453160220494521352200) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 891809487940616224) (lf 122609976631495) (lf 122609976631495)) (lf 3440925)) (node (node (lf 2214846491) (lf 1053942375476953142) (lf 2214846491) (lf 2214846491)) (node (lf 12953575599) (lf 7305793433487435923464) (lf 12953575599) (lf 12953575599)) (node (lf 1818844) (lf 8560181056392919564330) (lf 1818844) (lf 1818844)) (lf 3473749)) (node (node (lf 3825606693) (lf 8634031095177303195712) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821735768159698950) (lf 7453250294686092181516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459) (lf 9060532235))))) (node (node (node (node (node (lf 548869) (lf 837755301926486044) (lf 548869) (lf 548869)) (node (lf 7046733833) (lf 963875880219361344) (lf 7046733833) (lf 7046733833)) (node (lf 963883583311200390) (lf 7453313345080875483148) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407411962059)) (node (node (lf 42334217805837) (lf 6845693963) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 8855491114249139077204) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 738672807629848598) (lf 7449862223) (lf 7449862223)) (lf 13872496543862660726840)) (node (node (lf 14295474325) (lf 1080949679992668188) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322663) (lf 693629111553441800) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 101160438923296) (lf 135804116066455) (lf 135804116066455)) (lf 3277089)) (node (node (lf 4228112411) (lf 954863183406465078) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 8781532959386884407304) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 891809488611885104) (lf 7181475939) (lf 7181475939)) (lf 3424599))) (node (node (node (lf 1335431) (lf 918828891312324652) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 963882476215304264) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259970569) (lf 675621313334919188) (lf 57729259970569) (lf 57729259970569)) (lf 13503516619794991923246)) (node (node (lf 1302673) (lf 1026938372113596502) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 8855491123045232099428) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 738675003700281370) (lf 5839167571) (lf 5839167571)) (lf 991297)) (node (node (lf 12416376981) (lf 9150422824656682041388) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 999873890375434248) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 792723699739787300) (lf 16711885015) (lf 16711885015)) (lf 3440941)) (node (node (lf 2886000675) (lf 7527136375461634375738) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 8781695088973470040072) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 8560289150480558047288) (lf 125909316706469) (lf 125909316706469)) (lf 3391845))) (node (node (node (lf 9463472261) (lf 1080963975187660854) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 117654589980744) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314784459) (lf 738671708118220820) (lf 129207314784459) (lf 129207314784459)) (lf 16175186152)) (node (node (lf 5435957261) (lf 131950724382822) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 7453115184498247565320) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522515988) (lf 7305703371390492999706) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260681)) (node (node (lf 50031738740763) (lf 9150503889449974857772) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 7969741112153366380552) (lf 105015911211163) (lf 105015911211163)) (node (lf 990912328639266970) (lf 8560081975002093977638) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 125905692565667) (lf 9150539925943575281722) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 8559955859918876213260) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 8781695121958818873412) (lf 1908841) (lf 1908841)) (lf 3162479))) (node (node (node (lf 1237127) (lf 1053947873035026439) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1080992560946430024) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 7453376399873705295892) (lf 121509793800333) (lf 121509793800333)) (lf 1728691)) (node (node (lf 14161191059) (lf 7527136358968959959068) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 8191020976244990836744) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 891802890870751264) (lf 47834326425623) (lf 47834326425623)) (lf 3211543)) (node (node (lf 1279038238836817932) (lf 8412580088802280210486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 7010591485112017682440) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 8560199068592405823526) (lf 14967070879) (lf 14967070879)) (lf 3457357)) (node (node (lf 819750800901554310) (lf 7822338327135587500096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276495052932) (lf 891789696731185164) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66528037642313) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 954848891969896476) (lf 548875) (lf 548875)) (node (lf 7046897673) (lf 8412697187890150195264) (lf 7046897673) (lf 7046897673)) (node (lf 40136939708425) (lf 882782498147827724) (lf 40136939708425) (lf 40136939708425)) (lf 130857656139978)) (node (node (lf 6346382602072256233604) (lf 131950724382792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 9150611998930776129622) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 7453232285785140805654) (lf 14966972615) (lf 14966972615)) (lf 136905708208312)) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7231817306008113594376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 107757508788256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227943)) (node (node (lf 6375858207) (lf 8634040096878999814198) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 8191246156226359771144) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 7305793459875714990136) (lf 15772459235) (lf 15772459235)) (lf 3391835))) (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 1597579) (lf 1597579)) (node (lf 129205167022243) (lf 1053954470104891464) (lf 129205167022243) (lf 129205167022243)) (node (lf 57730333745161) (lf 6789095454835348815892) (lf 57730333745161) (lf 57730333745161)) (lf 16175194319)) (node (node (lf 1433739) (lf 1117010364661170262) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 1117024657037197414) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107586579) (lf 855768595756744730) (lf 6107586579) (lf 6107586579)) (lf 3227907)) (node (node (lf 14564139159) (lf 8412580083304722071596) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 6493992579054663139336) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 8560118002699601379364) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 12013838499) (lf 8855301948771138011194) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 891817185193279550) (lf 125909249589412) (lf 125909249589412)) (lf 3539301))) (node (node (node (lf 10000375941) (lf 102263910105146) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 1026940568519524424) (lf 103915728511147) (lf 103915728511147)) (node (lf 8634058124478226456714) (lf 8560036929110215540756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974947)) (node (node (lf 5436088337) (lf 1080992562758418538) (lf 5436088337) (lf 5436088337)) (node (lf 12685041813) (lf 8781280757807751200776) (lf 12685041813) (lf 12685041813)) (node (lf 119311307530437) (lf 7453313352777456877594) (lf 119311307530437) (lf 119311307530437)) (lf 3244301)) (node (node (lf 120409073868947) (lf 9150611975841031946284) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 6789167505832317108232) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 828753596270444582) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 125905692565637) (lf 1116994970223165498) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505150469) (lf 6125012663782550487052) (lf 55530505150469) (lf 55530505150469)) (node (lf 7047274597) (lf 1044943972181082182) (lf 7047274597) (lf 7047274597)) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 1116998270033264704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 9150539935839179931724) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 8781541973183208931348) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147479)) (node (node (lf 12013756563) (lf 8412580074508629049372) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 675614713043927048) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 891803990382395424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231)) (node (node (lf 846763051944411276) (lf 9150449851752004452406) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732417495893935505438) (lf 828737103596027912) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070935) (lf 6789194546121779052586) (lf 14967070935) (lf 14967070935)) (lf 3244369)) (node (node (lf 7046750245) (lf 8633995066380284166208) (lf 7046750245) (lf 7046750245)) (node (lf 47833655337027) (lf 7010510422517748121612) (lf 47833655337027) (lf 47833655337027)) (lf 136355549880548) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949681804935196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 8855464081656258527296) (lf 58826892337187) (lf 58826892337187)) (node (lf 57730333745223) (lf 7969885229540465754124) (lf 57730333745223) (lf 57730333745223)) (lf 1071985919098699946)) (node (node (lf 7527046286980775231620) (lf 112157031759883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9150639020528540401750) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 7305703369191469744150) (lf 62127843418185) (lf 62127843418185)) (lf 16577847487)) (node (node (lf 84023517546408279781031942) (lf 9150611967044938924060) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543159) (lf 8781343808202534502408) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882121) (lf 6494001601647080685604) (lf 66526426882121) (lf 66526426882121)) (lf 3522857)) (node (node (lf 12819095703) (lf 9150611981338590085174) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 8560199052099731406856) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 8781532985775163473976) (lf 15772442787) (lf 15772442787)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 918834388602028086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 981901273039798344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033081294923) (lf 738671705165398036) (lf 50033081294923) (lf 50033081294923)) (lf 1080995317913600174)) (node (node (lf 1695879) (lf 1117012563415990362) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 5682227753418909384712) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 7010510430214329516058) (lf 14698602707) (lf 14698602707)) (lf 3326211)) (node (node (lf 14564139145) (lf 918828887084433452) (lf 14564139145) (lf 14564139145)) (node (lf 32439015923739) (lf 6272640657369000624136) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224209946) (lf 7010528451209908797478) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359035)) (node (node (lf 15235080355) (lf 963872580610621498) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 6789068428839538032652) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 8560181070686570725444) (lf 61029942616103) (lf 61029942616103)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 1053944576715079738) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 1117012562409111624) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 8560081965106489327636) (lf 44535388921925) (lf 44535388921925)) (lf 811059)) (node (node (lf 11879456905) (lf 9150359765465805717532) (lf 11879456905) (lf 11879456905)) (node (lf 12416491669) (lf 6124985639985762959368) (lf 12416491669) (lf 12416491669)) (node (lf 121510330671253) (lf 882790194729222170) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 8043618171440365453450) (lf 7084387493895012302902) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 8560054936911655288840) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 8560145025396877279270) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 3691372583) (lf 954868679756546112) (lf 3691372583) (lf 3691372583)) (node (lf 125908377182403) (lf 7231817308207136849932) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032807) (lf 1044953867785797712) (lf 8121032807) (lf 8121032807)) (lf 3391859))) (node (node (node (lf 221195) (lf 116553870278663) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1117004865827815500) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1071938082557263892) (lf 5436465223) (lf 5436465223)) (lf 7986667575)) (node (node (lf 46731190509587) (lf 9150449837458353291292) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 6789077433839769534472) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1044926379994693664) (lf 122610110881943) (lf 122610110881943)) (lf 3277083)) (node (node (lf 8117414155484147122316) (lf 981884780365283382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405471) (lf 7231979435594699227144) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967087321) (lf 8560118005998136262698) (lf 14967087321) (lf 14967087321)) (lf 3375445)) (node (node (lf 3825524745) (lf 8043735284817523802176) (lf 3825524745) (lf 3825524745)) (node (lf 98530627489893313900199942) (lf 747674509326467084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16644964585) (lf 105562176487435)))) (node (node (node (node (lf 1335429) (lf 819749699509993516) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1116998268758048832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 1071933684510752780) (lf 57729796874309) (lf 57729796874309)) (lf 61030076833839)) (node (node (lf 647215) (lf 116557293076564) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 9150639022727563657306) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220432) (lf 882787995705966614) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16510730430)) (node (node (lf 14429708439) (lf 7084369473998944649260) (lf 14429708439) (lf 14429708439)) (node (lf 1515703) (lf 828737101985218568) (lf 1515703) (lf 1515703)) (node (lf 136903762043093) (lf 8560036937906308562980) (lf 136903762043093) (lf 136903762043093)) (lf 3260715)) (node (node (lf 1297054836638056464) (lf 8855491097756464660534) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 106115624304824) (lf 1071931485487497224) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603338648727339044) (lf 8560199078488010473528) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1026920779927552054) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1080980466318344264) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 855765297221861396) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129454063665)) (node (node (lf 7600842271574581133446) (lf 1117018061242564708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 6493884492663606050824) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 747682205907861530) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 118759605059720) (lf 94564845682732) (lf 118759605059720) (lf 118759605059720)) (node (lf 1414162721943142426) (lf 7231871349203642138632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 7010555472807673069606) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 1351717) (lf 1053944574500208698) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 7453151215494289850380) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 999906875724660804) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441003))) (node (node (node (lf 188423) (lf 105562176553024) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 1117018059967332424) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1495239061920104460) (lf 7305766418486741418004) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023635)) (node (node (lf 1812111379) (lf 8633895967397272535068) (lf 1812111379) (lf 1812111379)) (node (lf 101167016476820) (lf 7231790284410349322248) (lf 101167016476820) (lf 101167016476820)) (node (lf 1761367) (lf 1044919782925271066) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 18143888236557) (lf 864791188845625398) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 7231916385199915925512) (lf 12953559197) (lf 12953559197)) (node (lf 1576312102422429726) (lf 8560172046994641551398) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3162443)) (node (node (lf 819750800901554310) (lf 105559961960512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377182341) (lf 765688905285763084) (lf 125908377182341) (lf 125908377182341)) (lf 7584161893) (lf 3539315))) (node (node (node (lf 1269899) (lf 117656804573256) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 9150548947436481200212) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 747680004065984534) (lf 6375989323) (lf 6375989323)) (lf 2023639)) (node (node (lf 1243039678052057092) (lf 981870486714122268) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802102669479) (lf 675614716265152520) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 1044931877552914464) (lf 122609976631447) (lf 122609976631447)) (lf 3522845)) (node (node (lf 2214846487) (lf 1080963973643829302) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 7453367386077380771848) (lf 12953575583) (lf 12953575583)) (node (lf 1818840) (lf 8781541985277836836906) (lf 1818840) (lf 1818840)) (lf 3490133)) (node (node (lf 3288637449) (lf 8855392024062220468288) (lf 3288637449) (lf 3288637449)) (node (lf 963883583311200390) (lf 8560054939110678544396) (lf 963883583311200390) (lf 963883583311200390)) (lf 1630363545429098570) (lf 131950455947275))))) (node (node (node (node (node (lf 548871) (lf 85770967253020) (lf 548871) (lf 548871)) (node (lf 3825606665) (lf 8634040102376557953088) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453701) (lf 828739302619283468) (lf 44535120453701) (lf 44535120453701)) (lf 131407411962027)) (node (node (lf 80999653353768227677749252) (lf 9328967752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 9150639019429028773972) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 6272640665065582018582) (lf 13893198023) (lf 13893198023)) (lf 136904835801273)) (node (node (lf 1220741) (lf 1116978477548503068) (lf 1220741) (lf 1220741)) (node (lf 135801968320663) (lf 6125012661583527231496) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1044936275599491104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293473)) (node (node (lf 6375596059) (lf 8634031089679745056822) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 7453376393276635529224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 8560181059691454447664) (lf 7181492323) (lf 7181492323)) (lf 3490135))) (node (node (node (lf 1597575) (lf 981879286095626284) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 981896874993221704) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333810761) (lf 6051225691885624573972) (lf 57730333810761) (lf 57730333810761)) (lf 16175194347)) (node (node (lf 1433745) (lf 117656804704342) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 9150639028225121796196) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 747682203089240090) (lf 6107603027) (lf 6107603027)) (lf 925761)) (node (node (lf 14563860629) (lf 864785691287486508) (lf 14563860629) (lf 14563860629)) (node (lf 1581241) (lf 1044909887320227848) (lf 1581241) (lf 1581241)) (node (lf 1777877) (lf 8560081973902582349860) (lf 1777877) (lf 1777877)) (lf 3457325)) (node (node (lf 87650737709102135901454371) (lf 8412580091001303466042) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 5534689831825006821388) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 8781695115361749106744) (lf 128108474179749) (lf 128108474179749)) (lf 3424613))) (node (node (node (lf 10000343173) (lf 1080963975456096310) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 1053959967663112264) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509461699) (lf 6494001592850987663380) (lf 129206509461699) (lf 129206509461699)) (lf 132507124957360)) (node (node (lf 2214731785) (lf 136348502524006) (lf 2214731785) (lf 2214731785)) (node (lf 12685090995) (lf 630578719991365640) (lf 12685090995) (lf 12685090995)) (node (lf 12544182333624451366932) (lf 8560081968405024210970) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326217)) (node (node (lf 85231410240267290920763402) (lf 9150539918246993887276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 8191102041038283653128) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999919527894007962) (lf 7231952430489609371686) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 15369281699) (lf 9150548933142830039098) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 8781316788803793485836) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 909835981749305414) (lf 62129454243941) (lf 62129454243941)) (lf 3244399))) (node (node (node (lf 1368199) (lf 1053947873035026443) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1117021358502264904) (lf 3288719403) (lf 3288719403)) (node (lf 120960038027460) (lf 891794095449096212) (lf 120960038027460) (lf 120960038027460)) (lf 135255098540210)) (node (node (lf 10403111059) (lf 7822284264148849655836) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 8559955857719852957704) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 765703198936973344) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 1279039888305586188) (lf 864791190858891318) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 7231952413996934955016) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827031) (lf 1044926379995037734) (lf 1827031) (lf 1827031)) (lf 3490125)) (node (node (lf 3288653861) (lf 7896125303430559924288) (lf 3288653861) (lf 3288653861)) (node (lf 8412670172895966150788) (lf 8560027917512914272268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121098345) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 963856091224653852) (lf 286739) (lf 286739)) (node (lf 10920940896786848202788) (lf 8855419045659984740416) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933703852103) (lf 8560172032700990390284) (lf 48933703852103) (lf 48933703852103)) (lf 130857656139946)) (node (node (lf 7526974222789667537028) (lf 136348502523976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1080981565830119510) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 747680006884605974) (lf 16040714439) (lf 16040714439)) (lf 1810621)) (node (node (lf 10256632915856606773254) (lf 8043744272225569259548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 7305604282303086018568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1044942872669356064) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 10671579287) (lf 9150548930943806783542) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 8560181037701221892104) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 7453367412465659838520) (lf 15369789635) (lf 15369789635)) (lf 3440987))) (node (node (node (lf 1335443) (lf 837769595577647158) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1080976068271767624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485877828) (lf 7010456383720266088468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175194287)) (node (node (lf 1695883) (lf 119853613269003) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 9150666053121420951658) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698586323) (lf 882790193923620890) (lf 14698586323) (lf 14698586323)) (lf 3260675)) (node (node (lf 12416360585) (lf 864785693300752428) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 6789140484234552836104) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 891802891542118436) (lf 50033349713947) (lf 50033349713947)) (lf 3359031)) (node (node (lf 15235063971) (lf 9150449853951027707962) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (node (lf 127558718357668) (lf 7453376426261984362564) (lf 127558718357668) (lf 127558718357668)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 918836587893719098) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 119853613269064) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058123378647646346) (lf 6789194534027151147028) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974931)) (node (node (lf 5436219409) (lf 1117021359777448042) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 5534689829625983565832) (lf 12013838485) (lf 12013838485)) (node (lf 117112149942421) (lf 828746999200677914) (lf 117112149942421) (lf 117112149942421)) (lf 3260685)) (node (node (lf 6862900449933387776138) (lf 1116987273641771052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 7231889363602151653384) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 8560118003799113007142) (lf 1810645) (lf 1810645)) (lf 3211591)) (node (node (lf 15369281669) (lf 9150639005135377612858) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 6272586616372495335436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 8560262136579375169606) (lf 62129454243913) (lf 62129454243913)) (lf 3441009))) (node (node (node (lf 79174032212100) (lf 112155286896647) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 9150548943038434689100) (lf 3154468903) (lf 3154468903)) (node (lf 120960037978252) (lf 909808493958610964) (lf 120960037978252) (lf 120960037978252)) (lf 8121147447)) (node (node (lf 14161240211) (lf 864776897207730204) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 6051207670890045292552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 909818389160312864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162395)) (node (node (lf 990878240020267148) (lf 918834384642572342) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893667069982) (lf 8191183105831576469512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245099679) (lf 8560081977201117233194) (lf 122610245099679) (lf 122610245099679)) (lf 3260753)) (node (node (lf 3825606695) (lf 8855355995265201438784) (lf 3825606695) (lf 3825606695)) (node (lf 56629748359235) (lf 7231871351402665394188) (lf 56629748359235) (lf 56629748359235)) (lf 136355549880548) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 1116978478555529244) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 9150611986836148224064) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 909804095912099852) (lf 48933166964745) (lf 48933166964745)) (lf 1957999)) (node (node (lf 385041) (lf 1053954472319729740) (lf 385041) (lf 385041)) (node (lf 7583834161) (lf 9150666042126304673878) (lf 7583834161) (lf 7583834161)) (node (lf 62127843385361) (lf 7231952421693516349462) (lf 62127843385361) (lf 62127843385361)) (lf 16577716415)) (node (node (lf 12282159251) (lf 1116978477548748828) (lf 12282159251) (lf 12282159251)) (node (lf 8120639543) (lf 738665108095631368) (lf 8120639543) (lf 8120639543)) (node (lf 66526426865737) (lf 6789149506826970382372) (lf 66526426865737) (lf 66526426865737)) (lf 3162411)) (node (node (lf 14966579351) (lf 1053942375477198902) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 972852292208951304) (lf 106115691389105) (lf 106115691389105)) (node (lf 1053967672365564066) (lf 891813886658396216) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3211615))) (node (node (node (lf 1089541) (lf 918834388870463542) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1026937269984591944) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979623499) (lf 747678904554356756) (lf 58829979623499) (lf 58829979623499)) (lf 1974385)) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 630578716770140168) (lf 1499315) (lf 1499315)) (node (lf 14430134467) (lf 7231871359099246788634) (lf 14430134467) (lf 14430134467)) (lf 3350935)) (node (node (lf 101165137297544) (lf 954857684640268332) (lf 101165137297544) (lf 101165137297544)) (node (lf 1414164371814629418) (lf 6494001586253917896712) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 7231889380094826070054) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391803)) (node (node (lf 12013887651) (lf 981886979388538938) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 7010429357724455305228) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 909834882237677636) (lf 57731273252903) (lf 57731273252903)) (lf 3539303))) (node (node (node (lf 13221798021) (lf 1080966174479351866) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 125351171489864) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 7305739396888977145876) (lf 44535388921869) (lf 44535388921869)) (lf 679987)) (node (node (lf 96766755176584) (lf 7084369465202851627036) (lf 96766755176584) (lf 96766755176584)) (node (lf 12684927125) (lf 6493920521460625080328) (lf 12684927125) (lf 12684927125)) (node (lf 990910679573217428) (lf 8560172040397571784730) (lf 990910679573217428) (lf 990910679573217428)) (lf 3244303)) (node (node (lf 8043618172539877081226) (lf 837769591081353270) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 8781415865796572561416) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 7305793449980110340134) (lf 14832738461) (lf 14832738461)) (lf 3342663)) (node (node (lf 6912663591) (lf 963875879145504832) (lf 6912663591) (lf 6912663591)) (node (lf 125908377247941) (lf 7305604284502109274124) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274569) (lf 1044957166320730192) (lf 7047274569) (lf 7047274569)) (lf 3424627))) (node (node (node (lf 352267) (lf 116557292929096) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 9150639015030982262860) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 693636808134836246) (lf 6376005711) (lf 6376005711)) (lf 2040055)) (node (node (lf 46731190509573) (lf 918820090991411228) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091735) (lf 7231799291609604079624) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 1071947978161569824) (lf 135804250415303) (lf 135804250415303)) (lf 3326235)) (node (node (lf 990895282651824268) (lf 1026920777310076982) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575611) (lf 7305766411889671651336) (lf 12953575611) (lf 12953575611)) (node (lf 14899970264) (lf 8560172049193664806954) (lf 14899970264) (lf 14899970264)) (lf 3391829)) (node (node (lf 7046897703) (lf 8412670166292385923136) (lf 7046897703) (lf 7046897703)) (node (lf 98531217785703672605851654) (lf 8560036924712169029644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136355549880548) (lf 112159246352395)))) (node (node (node (node (lf 1597573) (lf 837764098019508268) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 9150639008433912496192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8560262104693537964044) (lf 44535120437257) (lf 44535120437257)) (lf 110620845065368920025317422)) (node (node (lf 81605370723245044590002182) (lf 116555078336523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 9150666044325327929434) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716465226540187664) (lf 8560172038198548529174) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16510599358)) (node (node (lf 14429905047) (lf 819749695013699628) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 882780298318970888) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 8560054952304818077732) (lf 14564384981) (lf 14564384981)) (lf 3309867)) (node (node (lf 1297071879269629968) (lf 9150639002936354357302) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115624304816) (lf 8560262102494514708488) (lf 106115624304816) (lf 106115624304816)) (node (lf 1603338648727093284) (lf 1044936275599687736) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 100064618659894) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 1117009263874179144) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 882786895388737556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7583965233)) (node (node (lf 1187857) (lf 128649974824971) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 6789032397843495747592) (lf 12550856883) (lf 12550856883)) (node (lf 8043744303020015894674) (lf 8560036932408750424090) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3383707)) (node (node (lf 118759605043336) (lf 1053936877918814252) (lf 118759605043336) (lf 118759605043336)) (node (lf 105016045559979) (lf 7305658325498614562824) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867210) (lf 7305703377987562766374) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522875)) (node (node (lf 3020202019) (lf 1080966172667084858) (lf 3020202019) (lf 3020202019)) (node (lf 1613893) (lf 666609716033650700) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1044942872669454404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457387))) (node (node (node (lf 319495) (lf 963875879145439243) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 128649974825032) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1495237412451287052) (lf 7305793440084505690132) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023603)) (node (node (lf 1812127763) (lf 9150404801462079504412) (lf 1812127763) (lf 1812127763)) (node (lf 103366039732372) (lf 7305577260705321746440) (lf 103366039732372) (lf 103366039732372)) (node (lf 52232775721031) (lf 8781650062872800903194) (lf 52232775721031) (lf 52232775721031)) (lf 3195157)) (node (node (lf 15944730714125) (lf 7527136373262611120182) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548461) (lf 7453277314084833198088) (lf 1548461) (lf 1548461)) (node (lf 1576312102153994270) (lf 7453376409769309945894) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3195211)) (node (node (lf 95668720124038) (lf 1053947873035092032) (lf 95668720124038) (lf 95668720124038)) (node (lf 1026937276964839618) (lf 828739301008474124) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66527500738633) (lf 3252619))) (node (node (node (lf 1400971) (lf 117657073008712) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 9150566961834990714964) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 855766396733489174) (lf 7449731147) (lf 7449731147)) (lf 2023607)) (node (node (lf 1220755) (lf 1026906483658915868) (lf 1220755) (lf 1220755)) (node (lf 105015642841239) (lf 8191029983444245594120) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068487) (lf 882806686598234144) (lf 135804653068487) (lf 135804653068487)) (lf 3178785)) (node (node (lf 4228128799) (lf 1116992771199664182) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 882780299124572168) (lf 12819325111) (lf 12819325111)) (node (lf 1802456) (lf 8560118009296671146032) (lf 1802456) (lf 1802456)) (lf 3539285)) (node (node (lf 7046832165) (lf 9150539929242110165056) (lf 7046832165) (lf 7046832165)) (node (lf 113263053914246) (lf 6789194529629104635916) (lf 113263053914246) (lf 113263053914246)) (lf 1630363545429098538) (lf 774704907143184412))))))
set_option maxRecDepth 524288 in
private def p23437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d263f5875c8e7f1d2439f47298e921ca238ac7490e291bf63a486fc8f271e843c947878f421e1a3bec7a10ef91d9e3d087668f7f1f443df47b58fa21ed23b2c7d10ec91d6e3e8875a8f531f443d446b58fe21ad20d3c7f1034d1ee63f887b88f5f1fc43d747478e8e1f323cfc7470f3d1dce3a387728f3b1e743e5479b8f921e6a382c7c90e091aae3f686aa8cb31f7432c47d38fb61962385c7d90cb11ad63e98658834f1c2c0d340158d6a0052357c6af00291ab635680148d571aac00a4ec7850a189c1bb82369ccf037c02e8e669d8b05ec76241dd80ce0772715c07f1c55389e03f8e269c5301fc714425180fe0942224c0810891025603d8094812301ec048444b8102112a227c081089d079603381e483c3019c0f041df80ce077a0f1c06703c508de03f8236845f01fc117423180fe08c2119c07f046537a603f8de8846b01fc11a412180ca0482047c07b011d023603d808c812701ec0494de380fa378a0a8c07d02a1053e03e814e82ab01f40aa440180d21002201c06908050ff61da83fc9bf701246fd4ddd80ce3772762c07501ba056c0a34e8f8b2600d2393c7d10e4d05be1ad825c82db05bc347816c9d1706147478e8b03353b0e02280d11bf13a3e0c2805f05d63a3a369c5a707c5027e04f84770da61fac37f8769033e0a5424e46f18de21fb4380819c8deb01d437a440580d21012760c6e70e811bd60a586f504413a2631386a08deb3a2437a47458f3a1d123b1c7470ec53a0636486ef8fd61bba354c0cb00f21aa4740410f81b6043a75fc03107cd3af6353819e8e331c641104deb80fe37aa04fc0cf08ee027a36cc6d9013d3a062398e809d7705744844e9780be3a5a73dc025003a01ba045ce7b01153ae603b8e829d6f1d3436046b780b601e435b8ea49d6b1f543d84ea39d16067a3a8c3ab1d3d1b5e04f86d70fbe1d4436987eb0d82104c7518ea68ebf1fb43af4eb380fe09ec05e444d81021132758c2a501793ab602d8eac8e5b027c39681109d5f027c36986d70fd61f7c36087511d5b01b400283f488a302042284eab80ce09f405e4ea98072022a752c47300b60eac7524ea780b63a9620983f69d47001403646dd8dba027a750c05b0221046e08d830c9d3f17ec21f4e9d8d861db274dc6d3013d1f563f787d50cb11d0e3e487429ca7027c729819e9d3308e41544e9781be060c03b833305d6051c74786f38dce1bca730c015013e3984355471f8f3a1c7a3a5c7df0e951d5e3a387569d2b0e5c749c643055d39ee73d809e8dab1b5404f4e638666027c73181469beb027c24f8df50da539a60d48e689d231b0c3664e8f81be043a10ec3330439393e0338e4e9d1b01dc10e47378fde1cda745c6e70e053a263e4871c9d0f1c7c3ce86d09cff01ec06982571cfd077613e81dc8e271f443894125824a0e7235dc6bb0ef9393e13e8e4e8f1b1fbc3c646db8db6027a3bbc7ef0eed39e60688e788e33027c73087188e2f1fac38b4e85834a16ec0ed470d8fbe1c32361c7df0d853a0e02e809f0e5a0452740c0cf013d1cd63f887348d971fb43654e578cb2395c3d14e7f809e023273ec7ed0e3139ee36987eb0d9139e603d804501191ade3ab809f0d6e1b7273bc6d7013d39d63ef87509ce701743584e71809237e2737c0df0d6139b602e810e9cd71cb404f46b18d62027a373c7df0dcd1cb637387df0dad1ac635886d88d671acc39646e38fd61b8a734c28900ce0bd40ee46e98f921bd2358c6b10dd2043a733c183021d39963f686f08e9b1fac3a64e638de239863f686d49cbf027c729ce530dfd054e03e81529cbb02941544e5b813e1aa636986a90dfe067272cc6e90f921c3a36fc7ed0dbd395e3f887d29cab01fc72a4e0981023822388c6b30e211eee3f787ba9cab0a14119415780fa039c0ab4e538fd61b4a728c0670512393e0d481dc9c9b019c14481a903bd392e2ac857a8e6701f40ab46bd8d7a1cca724c1b3036a199a35dc6bb0fd1391e08f830e9c8b19c41f984ea9c870adc16d4e418cf60c8c3464e3f809e0742397c7f10e5d1f5e25384c48f171f5c32c47798fca1de237cc78b0fe21be271ec6770d391afe35f878b0a6138ee294857e9c731e4c3d0873c9c6f1dd471ac7f10f151ae627584370f0a14c435c878e9c67154c0b94e318a6619643c787e50fad38be27587750f031fc43c04e2d854e0a7c05e4e2b83720a1c1184e29850a08ba713c283046138962888e23894a130a710c01b00620f8270fc349069a387603f81ab050a08c2128c1ab04a208ba70dc50109f603c2286c3b50a1938660408487076a114270bce17172e10445c54e17884e2e6c20a8b889c2b0d541a64e1386b61a42213c427081e2e3a1ffc06907fd38463a98e0f8f921ba2706c35305720b62705c0af016a00d20d6c1ad035e199a1fec069090e0ff2704c48908a1381e322864b0502381624880bc81cb039425f4e038aa211aa700c473093937fe2a8846e9bfb19dc3464dfb80c603540374df980c601ba6fbc74d1beb1fac3b4450d8102121c22445098a1a19742844df380d20eb41ff4df1839e071c01a4def86c61a426f6c5570d2137ae14382329bd306c411747a58fde1e926f3c5510d21379621b85369bc703bc0a84de1896212cc01a4ddf856a0d9c19b4ddd83620a0c0f24ddb895614c26ecc1d7062a083a217c3f3085d) (q (ReplayFast.packedGroup 6 0x1e7436d4f71986a05745d64c2180f601f46108bd29127202c0a188929edf020403d846a98730704615c5850b392f7603f8c2b17ba05740af8c3897bb30ac03d807f1762056c5ee48b19162204a7b6c4370a613d96040807d0a963d927b5c08100fa158c2a14f698b0a085c21b86029ecb12bc2a24c219eca0bac6108c7702c22f227b3c3591ec20b827b2c07b00fa329c614816117993d6610b833d0bfe1cee3df873a9eaf1ea42cd4ca983823c9a615c07b00fe01f45e78ca902c230aa458c143116130f62918f588adb020403e856c97c3020403f8ed6824b1a3c0924bd380f601f45e98f57187a057c5f04f638e6e1cc25e9cbd319593d866fd83a29ebf159c2bc4e91807201b474887c49c670d7403d807d1c653d7603d807d02d93d6e01480ab0242148c055802902423d662b3857c985f189c3244bd3985e05845e94f5782b605745db4f558cf21494346456d896a15b42a34f5385063d460d881de8ca709f47a5464d8c9a194c2754f4f836e06e43334f4d80ee099c36d4f4b8352077a7a4c5bb07f13d1e06f872c9e47112c228854d1e453d1603c847d0f4132de65d8459196d3d0e069824f01213d060c88345029d3cfe24784029e1309ec1258ee3835608ba60ecc1d16c607d46a24e879812010462d4c1d841207bc1038b488a1301942844c1788ae11545dc474998360fd2284c0690a111c863908c1d08fe305a0a3c679028d1c862398ee28e2f1d1c390450b834a021c7438e8c828f148428540138306037c0a3400788fe17ec13980c508ae022436487170e9210ec21e800700263c240a282209e7b03b41a18f3b8ada1cca79cc0db01be2ea2285c5670a151cb602e872c9e6f015c01a4f35890616cc1fb4f33817602a473dce7b03bd3cc60c780e7024113ce279848d08053c762438f1c9cd705f473581129e5f0adc1b082da9e5b06441a28285070d3cae1a28e28856319ec18f868c85570ac405382aa9e530dcc15f83469e4f160c2ce4f258a9e1a42791c4b50a813c86071814e84a30a1c1284f1f865a1a3278ec3b507fd0fa62cd87a70f790f7e1ef801f07d13c6e1d783e09e33198c2d64f178a9612bc26b4f1585720d32789c7770f4a166c32984c29e2312bc26c4eb183960b7a464c32705c1230e340830c917f0d6434848af856e0b7244ac35905b522161eb85ac90c308a470a48518ef21ce2414c58d0c191fee2a684450a7d1d962c8803488bb1e3c3bc84c4867716442c78034852b0cec46188510f221d9403c8073052a117444a42958676230c42887910e4e154403980770d220d7c4148245052a0d64430433b915e0cea3cac29d1d610cee19d85690ad621443c887270ff601c403980770c920a3c71688610f2a1a7413f80bd054a091441447958cee221219dc8af10a21e5439f869b0d4219dc19d88c8915f21443c887bf117d227e31780bc910b1a94464433b8d4a0cea2bbc5270aed2146428889f115222ba22ec45d092a2212454c5630af5227e428807500f23c2c29a8537113e156425588a90a3615da428c07500f215242a788af1e16227a19dc86100ea01dc1b2833b06ee2142787c1ab046122fe03c80770c2e180431388be9e1b122c31a4f0b894e14da784c07908fe1e82783c3ad08093ad675a85be9e0b0144047437186660dc2781c44d08a20ebc6ff4f0184d60e341b54eff8aa605da75bc03f081a0fdc60dceb700d9304660d85bb18210116022808e9dfb18e42d9861e9df719f434e4ef981da0ae40a74ef781aa012e0258df89deb06241758e6c9de7048427a813e9d1f053c0a980ef0a7d37262ca8e8e9b8f372423b84811b8d37266e884751b91165e2cb866684b309643484ef187720edc3334e6380ee09c47314eef86c20b6238cc07704e20ccc38c4eed8aa2119a775c7dd07c13ba63c5878f0a613b9e316869a9dcb0adc16c4ee388f2306a1ccc3990d213b8633e85670d3d3b7e318869a9dbb00646fc4edb8b1a16a276cc19504fe0e5c17b83869daf189c3084ed5808e37e2769c2810c860ab2768c199070d38160cc8e049d9f03840904ecd833a022436587009d971f741f24e05851a3812754c48d1d513b262c686129d3b3a7424c4ea98a02100a753c48d08093a8631b85f09d3f116c0444e59822239640ed46af9c1e1aba310c7470c413a6e01983e29d0b06b40e8411589ce045270bcddf0fe31cfc32c46f382221bcc0a447ef870e0a3434d47ed8f421da424e46ef8b4e0f92367c0df02f61b3436486cf0dce1bbc3828e6d028e066c171832f07120e1a3f5c705033d1f961d683e48fbf021c367870503391f761d983b10ccd0c4633e85670d350c26184865f0621027e067809e811701cc04546b788f61ada10ec07704391f6e23b849e8fb301e474f475180f21d423e8c0611d091f362e28e16821f05f4087406f80d201ba3e5c17d1d411f2623a8ea68f8b01cc75444278852109a036c05b00d9051e03a8146843f01dc10f414980ea05220a5c07502950fde03083f6810f01cc043443b80f210ea1fac06107e90fee03083fa87f301841fc41db80be076a08ac05d0229044602e811082270174089443980f210e221ec079087902260398088844301dc110443f80f210fa3c5c7e50f151ece3f287b28f0b1f943c247a78fca1e9a391c7ef0e451ab63ef86ac8dc31f7c37047a18fd63a6a3aec7eb0f89) (ReplayFast.packedGroup 6 0x149c6228c691b2e31c66a684191b3e1bbc0f58d2a98d301a40338413085636646a486ef1a51311679d8d90988704cc7c34ae980d2018c0998b6895cb2b94214842b1b9d2b966e5842d1b99131e263806900c62b7c633842b18d610a46348add00ce31242938adb8dde2b5e0f58c42914f01a40318adf085231a44538adc898f131c209841918e6131c20684170826019c6258c6118e2149c37781eb1889229e0138017113b149c1f047f982ba32c2263c4c700ca018c291813889d3018c0338ad50166028c13b827504d22ba456d8e9515ad139635a87e0898f018c569806300ce2b545728065159e04e428785290a4e2b8c208840709ca2ba42dd84c689cb018c032813915c6149c0668407082211d4294850f159e13941f984c689cb018c0338ad500ca2b3c02c87f91f061a6456d44c7918e227445384e509d2131c7c9c6bb0d093e463a98e751c1e39dc00481109f1f102c5bf4f8d8f3a188a5b1cb6316913e2e0998b6c9f1305f46534f879b2e3e162068d908ddf009c00b86ee82d302c41a98168996301cc01c80890d9a1b2437387a103aa39b25ebcbd71962057c5f24bd782c2056c5eb4f8385d609d47354f4783063d1a568cb6b15a62ac40ae8ad096d72dac55b815f16092dae0b0815b15691fde031807300f21fdc55f846316d53e0679d8b689eff01a403280631602104457c4f7d80d2018c593841116413dee33b868a9edf160c2cd4f6b86b63d9615183a29ebb1a643244f3b8826107c6c64add80d22b74209841f18bd2b76034806315be101c56e4eb78cf60c8c3454d3f874e3ada68cc06900ce018c59f8d1903fa34fa68dc06700c62d0c68d81fd1a853ca63398e5696c7079c5b14ded86c237b278dcb1903e62c6a78bc1f9041633a2780c24b0551315662a8ad703f2311a75fc6730df13ad60e58f1905b13ab60338065056e0c3a694c06900c62da40f58d288613019c032837906113a7e362875308263ab2740c17f1e011d861aa834881bb03140c3815f0a5a3a7c74080dc8e971d2c3b04e619c160ffa718c48f07fd35c667e81f119e935562318149875e112206ec0dd02be05226a5c67f0d3934ce1bb8f3a999b39240f24cbf8a5a052a659c07700ea2d4c1a28b1298770ef43334c2d84de076a610c52b02b20cbc0a1815316251bce0c180df02b61bca0b4c1691e412f762458605077a112a28dc51b1ebd2a3e3df8790933319ac336866f0d461a944cc8a8e97930d4479449999dc226641bc8a1a91a301940318138919b019c0ef802b01791be615a81431c61058e29986f902c522ee33d85f10d1122ce1e488b18b0a166a456c5530af5228618e8f2e913319fc1bc869e912f0f1c2ef859a91270f2478942518b1a3b24128860c911b16ac2d480571e350fa62c283e90bf9215e15e810105bd214e30c85870bf9213e00d8ebe908f070414882489077149c78b481180a202522b6c327020a15b47bc835b015e02b4040807f10223b2431a86910cee1a6c2ba868c90230c9c082856d102219dc2b648119ef22042417c677102317c4345456d820a3de41ad856d103e17ba2b6c82f015a00ac0f281051ef20c9c2b68847118a2044468456d8d4615b2408c31703ae353a2b6c82f015a00ac0f28811020a0d6c7ad807f00fa232c425867303ae0ad469c8cbf19220ccc6aa881f117a160c41d856d116e050c40c81031eb920ee46580af010200b403f8405115a358c27384e51ad23ad434c86190c22233a417c1051ef217a62f488c50bae22322f4c5e90ba2221a40fc07b00fe072c1304811820a3de442b86a31026216a402c2730e590416082881310b620bc18b8811064e207c03d8e3302ea20144278085181217ac42648159aea302411e8d7e90230c9c082881310b620bc056802b03ca0c5c40881d710a5204640f808100f6006403f802b1a662fac6a5823f1a2e07442d384691a9a351c22a884e820b0c9c4058e33102a0414193882d103205d47ad80ad00f600ac03e889b010a3ddc40888b6906f0d6416c482b87563982412c02b03c92056082884b10270c9c405c677100714a43464105820a38cc405880310263ddc41d4813828601ec03f807d0d46211c5f08843042e2f3c0428175106d202e7ba81051c66209440583271eb63dac7b786a3015a01ec015807d1026226445980851023050c408481397c2205440988b1042e228240ac07f00fa224c18b8897042e3302409c0ad00f600ac03e808510230794415480b864e1a8c40a8f6f1ed6202c40888bb17c2204a45dc08100fe085c4664825864e0414719808100fe15242a88825042e22ec408880b119b10dc18b8d709177085c03f807d1142224c18b8cc0914301ec03f8085062e2fe2412c1051c6615442a4882490572f445e482e717992096040807b005a006403f807d0d46209440a88cd114222cc44c8ec9028602141f388bb07962f52412c82517c222c2412c32717c2225c18b882a903b1f4c3ffc77d0985041640e8327020a0c5c71987ff02ea2092413cc3b185a05745da4825904a20ac0a18f77104d20ae040807b005a006403e8bd1199a11641f08cc882eb15447b74105864e02b403d802b00fa3d9441381e50a9e041440e831700fa050c65981d7105504163ff835d020a05d25e9cbdd17a60ccc6104f7986b601ec03f82a304bd3dde2a48f6a9eeb153c45f4f738c46))) (q (ReplayFast.packedGroup 6 0x107c2158b5d16421e1c0c084771cb52d76034806716b92c86058802302a201a413a826f16ca3d041cb8b2118ca35ea5b2c06916ca36a2285c0230162053c197806900ce3584285827504de36b47a08d788a1701a40338d61018e00ec05980a303d634bc2858b8d864e0aa2285c23904ae092c609850b1af1096e06e809f00d2019c0ac816104b635846098b8d1cfe07ac6974b8d80d2019c5c3cd6103e236125b7c1f119292d765b28d5684b7027c05881590046037420f825b02a210a40b0816d00d22d746058c1516cb1a4401380170a9a134626883e096bb05b40518017011e02c401181510a9a1a4212dc15b02b201a40518067002e2f5c65c8ccb19a6023c232825903e233120b6c0dd013e01a405180170d1e15ec2bf816d16ba05640ad8b6f083e2d945eb808d04b6332c12c8b1e96df01a4609816b19b12d7606e809f0d1e15fc2bd85590f0e03cc0328063026e0d741b180b301462d725b2c069004e005c56c816b0a7a302c701889c82db1a3c2bd85590afe037404f80f30162009c0118017010605843c3835702da1ccc29e8e0316ca107c44e8161018e01a4033806500b2355c64d8daf01b605f422b847319611e1e28780dd0a4e148c294880d101e205c252866d09d61e0c3c387770fd21a142128e24868302cc0588341070d134e04f80f309a52d9603380691ac202cc051836306ba07c41548d8496bb0aa41688b1e82d702c40518023002e05ac5b2808c964309dc1378d7c963f3a540348d1903d6348a585c0b301460e64154408982c20222571c0a3002e094c046470180ee069435540898186022206ec06300d22e2406e8b8b08362dec2bf8393804e005c2a78c4281bb018c0348b89013e02d405880a3004e008c00b8527072615d42a485510aa62e340a883e10892023c5878b7b170e2b0c02180dc8727027c031806916d22c845c480cd0d22018c034806515f205f406d8067167e02cc058805915c6067438187010dce39940878ef505c62ddc1c98387065e0d047628b0e95c701a40318161158602c4051806900c6008c00b815902b62dbc0464ae182c23b3256fc66109b12b76034806315b72c7c591840716412b5e034806315ae2dec5c4841d171d2b5e2748b83080e2e6a569c4071685125e5638407158105a65ae840716c1027e0b4809f00d2018c24b8b6916ce101c5b644979a92027c0b48133092d2b3e032806315ee229e2038afc89d310447c7449780c62b74571416989d2107c24b8169161601a4633416989d2107c0b444e9892e027c6a480691b1a04cc62f44979a92027c206841318c204cc2098169813e01a47c3409f9a92009c00b889d02d23524099809e872b019c0318b43019a2c6204fc09f092e0e54274841918e513a60318ae2872b125c0318ae302d20e5404f8497159e062c2a884530902229c2748c52914f09641cc8bbf007203044534acf80ca309212cc0b301460e6412c82a8914f019c62580b3014601643fb82a90c8608e463a8277011513a603381f11895125e1ca809f090205a40328063082610445678ae709ce018c56b84e900ca2b3c0c5845300b2125c3f680cd15a5125e24b88a695af01cc03c8ab108c62b82453c06309d20194567818b00b2375436e409f82d235241ca806918ae319c034806315be10ac6358c5d0d0e0194611818b08ee03240338c4900b2009c00b809f18b21b743b988a707c6114c24e86370bed229e2d38ad6813f01a40318adf085631ac62088a700d2018c56f806718921564229854d013e2eec231853f095e2b6a04fc06900ca308c0318adf18ba062c23b80c900b201cc01c86dd0db2022c3b98705013e12740cf8c510c6e0e243fb4c5d80ce01a4624826904ea09dc6288c5d18da0e5c632c6430fed316605a806900e601e45dd8d5518c9315e0b48b0b8266352257ac2171bbd2b6605880230e660d5c0a847f9818e1fe2269c06500c604da0b4cd4900d2018c0b484d315b2315c2098c5882d3018c0338c6902d231c45b64169872a31a46e7806308262b64031806515ea139c0c584810d2205a458580df02223e2e3768dd58f3e157a634c0691b2e018c0348c6916d126664cc86849b9f3524013801709a2310a6e0c6bb09851fe606f87f89a930e542ac857c884310542108b7a9a570194031813c885b34ac6d9842d1b6934ae21184251b9d31162068419082e3702263c417082610646ea4395898e0e546a48d2b0826103420b8f8b188a36ea7c5c3950afd34ae26383951a9201a47c58423085234ac6d84f8b80d2372c20f8d2b1b653a5614781f11a3135261ca84c700d2018c6a48b8b1712106c6958b7a9a93018c6a48b97080e34ac5c04d4980c6103c2048b7f1a5715fc622c027002e1354621c55107c12dbe5878b6586aa053a5a6cb8f08122e0a58ec6770d112ba6033806304d2099c59a43959886131c031839502662dba3fbc0b301460aba1cac4c718862ba462280b30146019c03185751a5604cc2938b39163a1a443fb826f04ea09a45a68b6516b209341ca82a88fef101c0318b67004e005c1f084530fee019c59c8b710dde2cbc066806515ea05f423a80b3014601643d086ff0ed2067c24e83890c6e079c1578b589a57131c62180631f1534a65c98459158d311603184111f152ba66218ae9098d310e2638c45083e0efc0348c42988b131c03480670266) (q (ReplayFast.packedGroup 6 0x1a42059c0cd02fa11d402c863f0fd902c604f801309a6096c05a8043010e0104066817d08ea036c02c80b100f20fec75e87ec8163018c12c8b5e8113004c04f80db04b6134c05a8043010e010423a85230a52009c00b852707c2114c044805901621bb40ea810e8163004c1f980cd08a611d43b9849d0d46231a044c0cd02fa22ac08886ed0ee61a8c24e404180ce018c02c8027002e02c45a18b230082114c44e4041808201cc06d817d018602cc04440b180c62c8c56380b116c203f412c40b181fa05f40318b9308f601e40338b4301b60164065826907f61ac417182eb16f206740cf815b07121a441a08b12810f010c12d8027002e227402184610162021a059c6cd0d961b9c1f88111013a0fb40ec40b189a6022e1cc86ac810f010c231825b016a004c0338063010e01cc5638abb157a104456585270dde079c55c40878086118c2308453016a004c04f80f30162018c01180b316462c6c55b84751efa033c043818b03062c94582853d15b205dc0a840878082018c0338b1904d2036c02c83f101161b7c1208087162d02ce021846308a602d404f80db002602c4033806300b2008c0be80f9158e2aec55e8475019a09a405983fb09ce0674564815916d603ee29e815081f305f404f804101862b82059c17d01961cb2021c0b50026018c059804300e601d424b816b1626101c58640438166004c05a83c100c603ec0b4826909a62b74065817d013e036c02c83fb07e2010c05a8add00c603ec0098169019605f423a86b3033e18dc14b404380c601645bf83a700861aac0d082d1166102ce00980b50782018c07d816904d2134c56e80cb02fa027c06d805909a218dc3598b7f074e010c05980f907f60fc40cd87010d5605640b08b530342125c5718b3081f3018c01280770fea2d4c3248ec7073d02ce1e08269019602cc0588063004600941c4838d16f203e403b807900ea32cc5a98b93162608dc39983870a7a189c17c869a81f3018c5bf8043074e05f41e080db00b20fc436f870116a6142c07c43f18dca0fc436a46b3802602d41e0806301f605a41348add019605f404f80db014601640118017080e11d43598389071a2dd4364819d02b2056c5868f41169e01dc0b087ed092e114c04746b384d2032c0be806300b200940cf87030e0e0fec37386b300ee01d477a8299169e2c345ba82391e55134605a825b09a62b5c34385f4852f018c05a80fb002605a456e838d0712134424b83c104d2032c0be809f0162028c02c8023002e0a5c2038b750d9206740ac815b011a2c3411c814f1e820cbc5a781a51d1a1c7c7a646c982fa036c03180590e060fec373807700ea043c5a78b0d05c63cb214bcadd071a0f0413480cb02fa036c031805916fe2de41d38043052e0fec36a870116a60674285c063004605640ad8f4116250a5e14b87fc89a3004c05a83c100c603ec0b4826915ba032c0be809f01b601640398161033a0fee38186ff0dce1e841f8c3f1022103ee05a825b09a62b5c34383fb01f617d21fdc68f06be2c2a07dc01300c602d456b864309a2120c1e085bb0c6e2b740be801701f62dfc066869107f601dc0398b4f158215447a143fb84ee01647b940fb8026018c05a809f15ae190c2688483078216ec06d83a70d22142c27380fb1c220fea285c013080e02d412d80630aea2e62268cb9d080e2e121e0c06700c62b4c59e40b58026027c12d84d30826103405a80b1004e008c1e085490aa20e4c2a9857502a211246868dbd19aa36dc273852d0de50f06293840d082610641e0850b09a21ab605980a30d220d7c15444d180ce1342285c067073213466c58d831a861bbc0f58d248783149c20c8413081a0a3c03381f11ace346c3778d5a86d712fc333425b813e03cc46841d9808201cc06d817d0112030c36686c90dce1ab43d081d91cd905b6079813681fb009c00b846509a103ee0c580dd89ce0442043c6ef098203f201dc03b083e10946e6403b9b6210ac6da401381ba027c03480131a0205b467d803b010e028c00b808f0aa60962043c06904b211941b5403b80d200ec5f280c104b603ec3668087047202cc0518b8c81f7096c03480651902036c0338ced00761b840f580fb03f233942608d130dde0dae685841f1a21096e0348be500ca320406d806719da00ec05980b10146008c0ac8bd7029e0cbc1e08d09031209d41758ef50dd607ac3a28ce506d60e2415482390496096c67c43c1804602c40a7832f0166028c03483971e8233e474c825b80ce01a467681a504de03040398059004e005c746871b0e3e1ab436881eb0f8a07e467284530782344c3698d0a82db0374009806700d207c4676401381ba01a4033806504b6004c0b6817d16de322a0b6c0dd00d2019c5c380dd013e031c01d806900ce019420f842b033a1c0c3708b1f0a1607c46458d5702da358a285c06900ca36046c38c9502db1bbc06d84c101f5004e0b6801304af154c348401384b605b406e809f018e03cc034806700ca018c09b81390a161e1c6b08ca119b21bc4009832f04ae0e241cb8e8b1b59095e01d806500d232840338d61018e02cc05880a303d634bc15482571e1208e46098d79010e3a5c3678dac8de305f406386f08f0f143c06e841f0856149c2918529101a203c40b84a50cda3704342450b8fe6037404f80c70162016401181510a16) (ReplayFast.packedGroup 6 0x2b9453f4d0d8b7634fa3a2c74508992da6208842b16d1342e372813683b31a040ec4d098b56198c16c4d0185760af401a4cfb9602139c5c74cf98516077a672c85705be0aec01a4cd996e235fc0f88d4e99ab1a047234cc59392377c4c9400180c2000260ecc1d041a08240fb8b3696b3331469d81f916b11a2e33d868a99a7069436f4ccb85020aba662c1f304162ce265fc6950ccd32ce25d844a8883380c78184411c1129ee53d85170a26291a53dca3b0a2a29ea64ec6a30d4a2784504851113f9326e4ea851513e52bde64e8af70826326a44bc585112d2086009882099630eb42004ca98b0a17f2651c43714dd32562a98c8b8a4e15fa642c013111d32063f1868498eb1a94351893098e7129c2528a0098d30f2c63446898a521a2238cc6190e3131c62b388ac985b30b41244c6d8a523c7a635c77b0f520fea31fce570c7d31a61e48a3098cf17142948b1c98c30f2c630485d90ba0c4c0094c658ab222b2630c3c9144d317e25384ab14f93176009885c9573154c55c4a8f951e379262cc1ab1c7d315e71683a28a6b17f4547853487a30f4426c4c5380ae0f8c628c03303a12d962ac8b64989710cc2984b85970a1e8a1cfce2d073d31261e583c9145d177e25585de988b143c3be80588bbf177c29946bf8d7e1e8a621c3c9103921de2e28876987716142ff4c2d8e521eb2612c5870ce61864611c1d70b7d177e2ef84ec982b122c450845098272a3c2fe4c0b806612fa5f2cef108091e1e1e580590b3f1e1c2cf4b9987961ffa5c9c6170ab2231a5c6c3291ef512de25b8666970f10cc78547d988661f625c2ce3516bd2de62c383c510392dd62ac85fd16df185c4634b6b878a38925b2c6170d352d8621b875096bf129c6f24b5d803a00cc1f04b5387a616b24c2c66f0cd626125a7c44d058b122424588c685870b0c162803496630ddc1ce4b2580ba39ba590c43714e91f3e2478404857f0afc1bf83468f0b1de43e745e5875e113a2efc7850f1d17662ef85d90bca29622efcaa50bbe299258fc27d0c8d2c4e02680d301192c461a68349050a08c2586c54b095e015c02984d896170a3c324434f857e0d3a3ffc7ff11612bce2528aef879222cc3ffc7ff0f552ba62538ae5894a2a2a571c5c51ef52b861e5875095bb1e743aa4ad980ae0f9256bc3cb1e252b4e05480bb05512b3e2a8857a8ffb1ff43d54ac98cba1a7a43bc50f16390fae1f585bc8ecb16bc2d583db0ec919e600988768a4b149433c868895730d5c348468b864a1a2a468c5df1165231e33b869a901f203c225404f809e0252450c3bb187522760eb808517d5207e0be872c901f02ec05482a90e8920361f085ac8ffb1df426547f58796388a3f9c67d0ccd1f7e2ec85db14cd1f6e71c833c8fb3050478547d1877a11423e6c7950c911f1629086790a0d1e1e3be87aa8973063c073815083b312e433340d181a207623a8c4a71e1638dc2614745891619221a0c34102791c6e2c387f08e330fcc2de47078f161ef43014701879238920e6c3db039a16b2379c78b0f791bc602e8e6a836306c414182368ddf19dc34f46eb81861f7a372c1971de51b860c28e628dbf061438c46d381923a7a368cf171ae1157e23b855e8d9f066479e437184e20dc2366c4831df91ade06486b689d31064274442d988a10b2365c187197d1b262418f48843b09c410e46b3819a1f6a358c47f0fb11ab623d87508d5709cc3e843ed83660fb20cec057033903ee0c980fa8117034c045463f8b8e3c9a285c0d500dd135e1af881e89a7040c45044d1865a3d52263c6071c5512d61418de8893b0afc18544978c2e109e1bc8d4a87f7173465443f184fa078a000ceaf000200343a443ed85e607821e0c1a903c10e562c685aa87270ae41a9834886833b3c09f430789160a1c30486348603069461642f99b3a369c2fd8d74852f153c26b426b882600ea12dc5e70ba2298a068c0d10f99096606a82ae849f0d341258e1e83b303445cd8427173d03462638ae4808b0344022419d8496169c0cdc1ab03a105de0d88e2682d706441a2828505ee039c0908387025a1ccc25a8d330cfa141a0b4c35f1d69043e2c984430c1903f62a98dee81f3020403283070602392433383bd006902d60d481e48167196c3308e49016309f40ef409f84d6033c31e8df48117093c044c0510119004e009825a8083155c0bb401380ca0104031809f15fa134c00980891efe0e4c03280630a4e1bbc57780b101162bca058c06300ca019c0f38af0813f004c020808900ca019c20984191946323c29386ef03d63212044c065159e10342098c9c810f155426c4059894e130a021c6870bed0106021839304b6021c02180410106149c013801708d60f82020c013013e134c12d80b50086021c020847500ce018c044839516822aec03c80fd00b2096459b405980c6019c58c817d01b6008c02c81110e5a1b9c1358ae90e062cec0ce815902b63d04583405981fa018c0338b1909ce2d1c02c826b04da2cec34c8b4a80b305f406d806700c601641fd86b1033e06741718389071a056c59d8b0706821a42044c09f0026134c12d80b50086021c0208063004e005c293839307c211ac0448f7d0dde096458b81e7163502260218027002e096c29383e108a6027c00984d3016a021c020839308d6018c04480b1016601e403a8b1102d6)))) (q (q (ReplayFast.packedGroup 6 0x14760508edc88732c7409a8f7a882b01fc03e837f069d102e2058f431e921714345440b907a02b401581e5010201fc2058415166a2d0478a8b4b08f60eac2d982730c4a22e446087c71dae39d446285db07ed102e20584158b6e22e42db888688173d0c01480ab015a00ac0f2841515e2048426e840a882b02b401581e501022d0423d807b157601f4583807f166a018406f8439168e1a6459d8b43163203140ae86e0881700b400c85c50a4a172c20a840b117a22945a28b3d0a3a0f92292c8910a4a21fa21cc07d160e060c0408b41075611ec016801909ce14b42b087990f2e39d43af83f50872102c22983e316793c5659a85fb16950d2e03f807d06a20d2a5bbc07f00fa0d4c78a4ae386662dda41ecf431e92173457180ad0056077c59f81d7063e20f27a4c5cd11793d0e45c88878bc6221a56fc55507ae2b7c4424f4180fe02047644f3d84c23cae069808e9e3f1a8c5044f17879622c2789c181033d1ede7bc81048d7b1af43db4efd818e01b2779c5831caf395c2cd4ecd947a1a8c51f4ec78d4a239a762c0c90da53afe2c18ebe9d6b1a9428b45718ae23b9a29ac4370a693a6e114822d03a1308e3398c22999b0a246664095803a3a6a026c04d012915ce33e85730d3d361e0c98d869353075c15a82ee8e33173c38c492f925e286410b89a896c73ad45b18b329d6b3ad40f881eb1a4d3ad668e81fd1a89320e0c1817b030e320a757c05b00ba018457c4ea3830605ec5764e9586f20e823a5c5490aa605421e7c3a908761d2c1e746bf894e16141e5859b086e1afa717ce23094a38ba655c4ab1ed92f4674a8bd102be32aa74fc643060d3a560b08bd09a7705840ad8bcc9a430a240f24caf850e08da421c67303ae210a61bccaf1a4230dc6bf81e71a9d348669081ff03da34ea690cd2103e6345a657ccaf0412080c0fb8d14995f30dc0f481fb1a8930de6938d1d03de34b25f1c3c70b352f565ea815f02b62f8a5eacbd502c232ba619cc33177530a66148bae986731040ae8c32985330a40ae8c3697a32f7c0ad8bd095432a8474a4e97803637e2550c5d50bc2179c5504e959d2a2aa42e88aa29d2b17342ee8aac9d1717ec4444825904a02f2737c1f117ed39ae1ac82d50745398e01e806c82e70d740b94e5d9e9e08ba72dc191068a3a3a723c489029139162ad80d90a5605421d9c3b307c538fe7a78e289c731a0c2fb40438b4e010a63dc17f18f538de1d5847b07ed38ae01c806c9c23006c7084339856a0ce2713c07700ea2f3a708c03107c537be0be8ea31cd9322e2a78c8a9b6f103c24c46af890a1892178c2f11b6e01743574ddf8a92158c2a04dd38516078a6e7c47309353706680803501fe0b6a6dfc35305bd335618e8dbc91870c7415b8cd5118536f61ac8379073936de17782f1031204426d7c489089136b61ac831b1dc935e602b8d7491870c744614d499c7214ca6a1c47d08ee12146e949979c9207824c8c3ed080a2f9401982fd03c126360c584e11a9108ce23d83ab07e906e6119822f037218324c3c0e701f504560c581149303163430749698c4e191a4acc6270c1d170e0eb85c2916b050c45a48dd881a36fa454c4e70ba5210e15a836705dd210615186468ff307443e5c35f056e0c7416d4371830a0dc23bfc5591a851d661a98d788a37153c28d467b8cf60c94401475180be3e0a3a4c05d0ff11bf602e8f908da7107c01f806c8ba71b4c2098e0f0f960044001874889df01d47a3442f8a9222a20b6c35f0d21059642188411b6e05942bd857f0ad615a4294899f0d4626746d48e2d0c9105964b483271b6e0c444c68549132212ac2a889810aa623742a789870d1e373c4218841166225640a18dad0a52267c4bd866d078a37046de89970ea21d643c1877f0ba60fcc21784570dfa13bc2188165021a01ac0b64dad873a0df41d1857d068215a406a8dac92d325a46ef85291b5d377e6e7854f130e36dc188898d0a922644255897b1b821e0c6ef857c9bd301541f04ddf8ab239144cb4dcf9b6e0c444c6850f0afe153c6e789869b6f36dc4cf8dd58cee14a4195868c9b9f14444bd4db78d4626746db8da89b831ddc3c68dbd0af615642b1899100b214c41df83c50866119c4c04dbd8aa2130c1e289809b6f36dc42188410c5a0c9c1ce83a10d1e38b42b5857a9b6f210c42086990af615f4347854f0aa225ec28785290a46261c4c0899f131a0f143368e250efa1fa435286a312d22674316837d1c5a315c32583130b8a1a1214bc527052d227e316889e9b5f1a944cf4dad873a0dee1be837b01792cc61a88b309b531a944b4426384c6098414d82369a2301ec040846c973f10b45c08d11173d367608b830e9b0b1a9464241c58b2207142d5480d8b22203225bc681096d0a761308263053a08da66ac1a919a918ae3158d850c91090e10b8242993717544ee45179936144c28b89d69b1b113456987449b170f5425884d89aeb02046ba4d8783320d226c2c27b0502183a6c1c88d1051360613d822e9afb02dc72e4d7b835608d26bcc2b905b5328e5458ca3152935d61d780349ae3113c2c783af0b59203600e80331019355608880090f41352606d81109a8711f46e34d338bf6087a697c3bb0891349629384da9187047c66a88c31a470a240ef4d1b891a0ffa68cc217129d344e2738f469a23102c5c54ae598be) (q (ReplayFast.packedGroup 6 0x3bfc1ab8156968b18dc1554b3b977e02fc5dc8c170da6107c74e406b80d6035a138c07704e239da448cbbf023e11d42398bbb0edf0ff45de476b840207ac5da82fb175d1b3e3ee8f368c3701842398079019a186c203840f17722f0477b8bb304ce1b3c3d08b808d9f05f40958ba68c370334030847300f2186c5d9826716761db473b817f030205f45db8bc3174e1b3c4608b388d9f18ec367461d86ae3bfa30dc0cd075611cc03180d51dee305c5a28bc30c3605fc0be817b176e2e9c5d4812b00fa2f047028db7178e1db473a823307ee13742dd8f3106062eba30dcb4517863bdc60b8bb901aa03341d5806108e601e430e83f70e9e39d43af876d1cee10ec6db889104ca2f0431b861b026a0ab41578bc706b61a641ce461d9dee305c06a861d178204d47388df9176a2eb400e81e901622eba30ec0cd0756018423980791b6e1dac3b4876f0ebe1e84382843b04ca067c30e83891d262f1a5a2cef7182e033423984990eda39d45a24b3b9cea08cc5c18b3b17852e0e23983ab1cea0fdc11984dd170605fc0be817b176e2e9c5d48f3106062ebc5cbc5bb0d9d2e0e13384731cea08cc066806100f21e8437f876916b203345e088c109c618dc5d385f5025237f2133c26504ce09a45d88f51175d2e0637f8b5896c72f045acc135176a2d461c8819e968b08cc59dc4e709be2e9c59cc12b17812cde0908ba68367007401981b503662cdc0548033080a13ec2be4b3789e210140548df88e2f2cac5d7421f84e6087c38b861e874b0ea40258bb885330b8c5d88f2d1751033e5df804184ee16ec24180cf0c7607c455881ef176a04d45e08bab1182103c3b687711cea1e741fb83f90c3e0e941d5829909be17e45de8bc3091201042254b2f88ea2efa3aec0cb17551cae5d486cd82f62eaa363c181175501060bc817d02f62e9c5d480e70a7a261c399835700810a66006826d0c76033c23a80611be905de7a98bb0813f11d40308411041207cc0ff8bb5175e2eb47348bab176e05fc0bb8f35001a027a0bbc6c70e5607fc5d68209176a2eac0f98baf1cd22edc0bf863b019e09b414c823908ea01843aa8e750f3a39dc36680770bf205dc5d8472b841207cc0ff8bb5175e2eb47348bab071a2eda363c5b304da18ec23a872b0eba188a281c503156204ac5e0840f177d140e2098bbe89fb04a40968ab1082e2f020b5cbab02f606040bf8ba917862edc79884fd0a0605ac6668bae82d73cc4280816b17622eec0948ab1025a2f0420b84dd0d8e1b3e34c8bc68d8f1b1c364800518351b1e24185bb00ee09dc032805f07ee07ac3aa8e750eae2eb438886c70d560b8c5968e771a7e01b45d58bb9006e05ec0c0817f17522f0c5db807d01ce3cc428184fd035a1b3c3ee8034965b031c5d54b2b9bf62eb409481e91769209e0948bb489ff13fc5c084131b7513fe203840d172d13de5e8882689e313dc278866689f713ec27f8e4890570d544154b0f8a0a199a573cbd1189d2b8e5718c6f08b22efa571c45b08aa2ef256ac5f30c892af62478cf900661012462c17d09c6044a460c475081e127a45ec01f07fd22e62b48ee6915f030474848a588aa22442fd876b0ebe10ea448c4551b9d221e4ed887f8d4a2972436cf530ca60982434c72d0dfa004600883f490c7218c6968d4f03d62dc2431c86303f207b459748639a2e081459c483d907a34741068b2a907b08041018b48905738540c883468f8f1f1c4158abd03e62aea415c1f904162fa23e3cc011cde2b2a3cccc1d16b23362368c6d11e362c9a22ec4a708ba14c210dcc5504362b9c0f88c4c8f2f03b40a7421b843607cc56a407196c61e64038879716c61e640388b2c8f332d8c0ff820503da2cda3cbc1f3165517a62098407170514e623085391c8d04163138644804300843cb81050d4a218a082c5e91ef22ddc66a81048f2f1754010468b886e021460c45db863a22ba2b6c4a50a2613122b0c217010201ec03f807d010a2fec5e784370286215220ac55507ae34421a7c6a50d4621a21a5c437182614c210dc1f90416311a010c021005a006401580291cc108660af82468077171420c803a8043319c01040af9ee2309a055cbd9194a057c61a407183f2082c1028d1480431584719856d119e0d2c0fc805b015e02b405580210142020403d807100fe01f4436834f104a212c5bb885b1eb60e1c1b38d35196a2fb46a98c891aa2086c10c80c10072060c06f847b10550d3e2b0856d119e0d2c10581f9015a028403f802b00fa10541a7885b01fa0aa4416821703be34c220ac561069607e4105820d0ada233c20a885b01fa02b4050807f055220b410b8d3105ea35b22b0c34b03f202b401581df0ac115b67a088bd0b9a232a2b0c8190ac201ec03e8bf119720574676456186961064448434b8696171434588cb0bae2242205c15f17b50d2e1a5840b015a02841548b770ad9102e26b840a88732f5c619434b86962ddc05680ab0ada0e1a1a5c40b069610e42ed886d109602b401588cb03ca15845bb885a8ac315841b385b71675176e20585c51c7a3d0405780ad0c9618d22b0c07f00fa2d445718b0e8873171421c834b0ac221b21a5c07b00fe0d2c082835b04bd15864258b7710b60d9c4258021015602bc05080ad104a3d04467807f1196075c69a821709ae20b2292c0ad015604141c3440b8816) (ReplayFast.packedGroup 6 0x2ef470d83fc83b3039c5d4818506ca045c5d7805f00ea03a404b80d9006200bc1618bb1034a0ccc0ec855b05ca08741108bb5047217ec0948bbd15622f4436c86e903e2052c5d9852b08a20c9c569455b80ea025c06c871d1cfa1ba436a814b090611fc2958bbb1c322ef2161c2370ec208c20ecc3010e1e1d0c1b84117822e0762127c43f065e2f3a0ecc02f03c9025e1328097013300bc0ef409784ca00c400d80230052010c5d7827504d209bc5db8bb317621bb44c38ab1012e0b0c1a2833f0132093c04ec1eb175902665d78275176e09dc5e38bd9175e09bc5d88277178e18245de85f904ea2edc04b834517520cbc04e809901b200c429686cb0dee1d8c3cf843f0ab60eac26e87cf1775025e5d782691766010c01482650dda261c5588275176e008c5d580bd177e09bc5d88277178e027404b8031005e08dc714860705420e1c16081d90d321b8c5e180eb0f9e2e9c4548bba8ddb2ebc13b8bc709162ef42488bc304de2ec413a8bb7013a026413280d9005e18c411b832f068a2ea429686cb0dee1e7c2ae46e38d2a181c33344f18d36196c306427989161814791418d831a05ac17b8bb682270c440198400807b062402e8547007a13c436086c30dc6044c73684dd001209e45e38abd177611d40bbc27102ed13c62a386d317721f74036841308522eec5e080b309e2100201ec03d18dd09e623c82791ced1aa602f8bb100ee1b043d0850b976e05fc5d54019891e010c14089870032142a23bc07908ee151c5d58063008613843a88bb702b22ecc06a8bf082b3138402f8079030211dc2a3804304d21aa436e8f470e5a05643cf8e4517511b5e26e852b0ab51b1e1388bb080231b1c20985470906018413980770db21b7470787570dae16ec5d783f105c6309c5d384e70022045236bc07704e6120c03085470dad1b7e1c485471756060472f8c1c8adf17ec31244f384e634ca250c4a1175e09f415782ad06b621b2277c2011769128623a854700c2010c2dd8bc709220a0431a86990bf22edc1b78eb3017a2ec403e81a50dbe2ea21b7c27500ca2e9c0c482eb0fee0e241b787410e861b9c60986d8893339c409a80a7176a3d2c136c1ef175d098637e83f483db346c065c01f0a162ecc1338bab01960ed45de8079075a2ee45df846915c611cc2798bc10836126443787690f4205f47548ba6832f010c132826d130e2eca0bcc699176d04760f681f3175a37ec5d9404382f209845d78bbf00862eec2a3811d1786065c0cc8193174e2edc5d48f3904ea0bac03a8e7308e60e2e78e8bbc823b2efc2508ab1175611dc2a38261175e017c0bc811d174e06540c78bb7175209d403a86d90e0a067c1c58826823b2efc23b8bab0a8e010c5dd8261175e02e408e8191176e09d417584031e3a13745de80790de104762508ab1023a2efc05284ef176a04d45e0804b08362ee2277c261175e128455884ef04d232d2277cba900ea3ce45df847709422ac42a38261175e05e42778cb91ce5128608e8bbf00862eec05c841f1be62ee208ec261175e2efc08e8477178606645db8197174e0bac5d581931e72010c5dd8473177a0ed423c8bc70a8e3bd46f786ed118a1dcc31b84a108a614342b787ce996b2ecc6fd81e9175904765df85470239231605280b707120e341578bb28a8f03345d544fb8356092c118411d9756010c5dd8bbf04c22ebc05c83ff08063c741d683b709ba2ef42348079182e04745d38751176e06440cc8ba90a8e2f0c2968a2681bb01b400283f6808709845d780dd174e06545db827502f2063c5d48075177e2eac06681971786017c4628ab108262f5c31b84751cee39d427d8cb507ee07ac0fa81f9074e2eb45da8bc500862ee265acbbf01ba2e9c5d580cd031e2ea403a817904c22ebc02f8195176e09d40cb8bc3118a2ac42098bd70c6e16dc5e286ef0be9231606e8ba7025613ee06e8ba7032e15f206ecbbf08ea09845d781791756033406e84e7178606640c98bb717523ce413a82eb196903765df8bab08ea03342e98ab101ba2f040528e71175a306c09a8bb481bb2eac5df8179019a037437686e70ee61c0c75e88c081bb09845d788c501ba13ea65cc2e709c22ed4652c13517813226296855c98cf3d3c11b44fb85d62eda06ec179032a06440cc8ba71e7203745e1426189f609823b5c1930d3d13ee05280b71cf5098605b8ab11e96078c5d6876b04022e9c5da82f5175602dc13082e303c509866338bc51562031c5db80b9016e32245d681fd04022ecc5da8261178e09e46528bbb03be3d4c4c88bb109ba13ec03b8bc3090a1bc2130c0a5016e190c76982af1ea60d6c1304ca582f209e42418ca509ce2f0c0c98ba91e7232d603a8e72994b1bc403b8176991302dc7a54c679562319c1028c6f8ca62eb2633cbb304162ac262ac24b0559313e17181e4989b37e45584c47832a048261ac17d175530ce2448bc2984f09f432981e30ed62eb260ec0c91e25306e0f48baf03f62ecc60cc0d504fa39ea609c0091cd9080e5d6820317692fc61468e31091e00b405e41db8666052a007c18900ba0bac0058e771d061c3400781da801700240058e5880830a240208bae97db07fc5d9463d8c7a2efa5ecc69917852f5e23b8df497a311e45df4bcf8bf208da5c1c76d0ed21b9c6aa4b819e660ffa4c3c06301aa02f21abc9870a7a))) (q (ReplayFast.packedGroup 6 0x3bc076809701b200bc27e8e8300ee01e45d88bbd068a06c40f2860b060a199a08acbb701d62eec06c8023174e053408a86e700162ebc0c5805d09fa05da0a6c00b175e0b8c01781e08017008c5d3800b05d605345db400b81d62eec0bc8bc70b76008c5d3818b09ce025c06c84fd00163a0a0a6cbab029a2ecc0758bbb00de2ea40118ba7012e036400d82e305ce2ed41cb8f2d176201dc0ec80bf018e31320ecc18b09ce1cb20bcc14d1766008c5d3818b01d62eec273809701b20a0427e872d029701bc5d48031005e01dc03c8bb102962ef20a6c023174e062c0758bbb09ce025c06c875d175605e45e3872d005e01dc03c8bb1177a05343048cae82f303ac0678bba829b01bc5d480eb1776008c5d380d9065e0d145db82eb022a3b04740414b8916182411b814d08a1045e2408d12816304d4558406f81622f1c0378baf00462e9c0c1807501d62eec04b80d909fa2efc23a8d131ce6045c5e140b180de2ebc0758bbb029602c40378baf00462e9c13f8bb705d613f40bc40b189fa03ac5dd806f175e02c40a5c0cf176502c60118ba700de2ebc0bc82e7176a0bac5db80eb1776120c0c1809700ea017436e87570db61e7436a8e65016216ec06c803100860e5c1c3832f0c4618940a586370bf214ac12c8ab1055e02a45df8451030f3a945de417981d6061c5dd40b181d62eec2418023174e060c03a809701b20b8c27e8e7280df00bc037875d01622eca037c1d9005e01bc0bc41d981d61bb20c3c48302f3008c5d380750306059e06c80971ce504660f88ab0822f0bac0bc40eb80620ffc0118ba7012e0364238848d090e2f0c5de8bbf031601e42a3872d00621374200406f85c60782011c02300de2f1c1408bb305162ebc0f881ef104e2ac2073c1f3178901be08b802300de2ecc13e8baf00be039c5d480eb00ea025c10e86d516560b0a08bc0e71752008c0378bb304fe2edc13d8bb1066609f45d781a501d602ec04b80d9006239f47328221029617e42fd852b08a22ef2037c06f175e045c558802f040e2ed417d81e0822f008c0538e9680df008c053801b03e2033c558806f177503ae073872a8047059c018802307fe2eea011c0290046010c0b380bd017e04645db8117175e017c0738ba900ea025c06c803101d62f1c2dd80cf09062ecc4c38ab117562efc0fa817b176a1b6436d86b71db21ba43ce8bbd065e052c29586250bf21142075c03101ce03a407581670052008c02180bd022e2ebc13c80bf02322edc02f8ba900ea025c34a86670d322f0c0c386d90f3607645de86050df907660c38c8882cf04645db8117175e017c0738ba900ea03a404b80a908e213f40b382e9177607640678bb316562ac40fa8bb51db20e5c70a82a885d3045c5d784fd02ce2ec40d28471015204645db805f01ce2ea403a809701b21234243848f17862ef45e381870a5a17ec36e86f50ec60cbc35883a5156207d40f88bb51db22eca0eccbc70922122c5e18bbd030e14b40ec86d885cb12245de42c3965a2ac20b3c0e717521b340b3424f85ee05aa0b3c471015204645db8117175e017c0738ba900ea025c36c86db1cee1b74374879d1cea1d8c0b38bc7049e121c2448bbb17862efc2dd82c3074e2ee40678bb305ca17e430f86371dee0abc36f8ab085cb0364018802f046e0cbc19f814b0a56113c2308690858711c41fb87c9081e2ce4558424f81ce2ea403a809708e2045c5d7805f0db21ba436e876302ce2f1c73b8e7501b200bc5de824f046e0cbc3658bc3091a2eec2dd83ab0a060fda127cbbd178e11c403a809700be1b743b18e771cea1b6c3ce85f91052093c2968bc3091a2eec5df85bb0756187c1fb84950875093e2388031003610fc21e83a908a60f8c5dc416788e20364017848f0922122c5dd8bc3177a14b436583ab049d046608b8baf00be039c5d4807501d2025c06c802f06ca061408c84fd0ab61ba40b38471091e124424586dd17762f0c5de87630a5a1b2c1d5833305ca10fa0edc04303e607e45d989871561059e2ad86e9023213f40738ba9030a0d9408b8baf01d603a406c8031005e09e42828167177a1bdc1618e09176214ac0ed41678062046428284fd01ce2ea404b8185022e2ebc02f80e901d609e42ad87430dd20d9406c802f0c0e0b0c5d8869306661b841b8866702960db417682e90b0214bc3c586fb071e059a303c05f0bf21a4c33386070d5d141608c84fd01ce2ea403a8097030a045c5d7805f006203a407582790dba1d8c2ad86e906ca03640178bc30e1e2ef429686cb06662ec416186070bf2199c21f83ab177614143e7470f97521bdc37ec451089615342a046f780be17e430486af99a62ec213cc6af1786120423e8bbb177a1f3c13c8b0e8d5f1abc376cb2f17751abe28087ce8ab7046427e80e71752061408b8baf00be01d404b80310db2156c5e18bbf08ea11cc5dd8bbd0a020ff22aec6050d26199a2adc4811c622eea08cc11909fb151c5df42e58bf20b0c5d841d98f36157208ccbc70232039c5d48075012e061408b8baf00be087436d879d00620b945e181d90b7610045dd41d9812e1abc2fc81d885cb045c5d7821d00623a9c5dd82e5176a07a406781f5175a2ecc6fd8ab085cb045c5d785bb00be039c5d48075012e061473b86c31cea04a427e80dd1561087607480e7090a120c23f8bc31776) (q (ReplayFast.packedGroup 6 0x2eac5db803d02fe37745d88e630d8609c2067c0191562104c238827703ea2ed41cb8bab176e05fc35b8bbd09122f0c3598f8d0ee1012e5dd80191562033c5698399176a08040fa804a819f08e4030802d08e202ec5e280191562384c05882af178e2efc31b8691049a09545d88bad03460044065c21f178617ec172402d977e00b404c8baf00322ac4065827b0552092c04e40cb8a8e01845e2802d01622f1c04c8baf0b762eec78e8bbd00322ac45d880b517720eb41888400816b17ec23f803f083e2b8c1d483cf114a166475040b18c86332a016c099175e01845e280b10c860a7c5e38bbf04ee16ec5dd804317a20064558805b005a3c742468bbd178601e436f40b180c22f140588ed3055a09fc71e85f4816302645d7829b177e0064558805b01622eec23a84a1178607ac5d6824b176201dc13786de816301845e285f5008600b42468b6f091e2f1a016c069017a00b41ff40998032010455840979c92077a030c019156207e4102804b98de2eba00cc019178a008404b8baf0096029c05481da8097012c5dd8019178a025c5d785b700c22f1c0108bab00c6010c04c80b117660a0406c8bbf017a2ef423a841109220eac5e183f71bee1aca058cbaf0032039a04cc04b177600645e28097175e16dc31b80990c7a2eca04cc04b177601845e38019178a00845d5806300860a0406c82af177e02f45de83890a8e11d4208849107562f0c1fb81810fd61d4a04bc061178e0a2c67c8f4b003a2eb46fc8019178a03545f6406180322f1403085b3177616d45d78097014e06cc0ef409780322f1403085b3177616d45d78df91e6622f2030cbbf00962eec00c8bc5013e2ecc0308bc1026a37ec1014061852a012c5dd8019178a104431c85470906018401088c10eda1dcc73a83f707f20eac26f84e3177a2f0c5d380cf0912065c36e405d98662ef2025c04b00322f1408e8f33175d012e00c8bc50042018c005804b176607cc0ff8209175e2eb45da8049035200d41db83b90592199c0f086811321012e00c8bc50042010c06a8eab023a2eba00ccbbf0a8e2eac0588ba702fa017400c8bb304ce025c5e3804b177638c478e803301962ef467c8bc31e8a2ebc37f847716c5012e5df8bab0c362ef40588ba70016010c02584e71786026403a8ba901f614f430e8732813300645d9826701622e9c02e8bab02fa2efc2a384750f421bfc0068b6280972eac0588ba7177e151c00c8bb304ce00345e0847502fa026443486f1080e0b8c5dc804b026a029c0f18bb505ce2eba04cc0191766099c0588ba7177e2eac0be8547001a2f0400481110dce1c0c5ac400d88ea05f420784e3016a0034434409780322ecc1338bbf0a8e2eac0588ba702fa017423c863b012e2eec04c8bc11182138c5c140b5881e02d204bc09700f20e2a04bc0f9177e151c23c80b1174e017400c8bb304ce2eac0be86dd0f3e185c04b80ed175e18ec3f6845301de2ef41fe86d70a1903be00c8bb3177e02c45d38bab02b23292076cb811e660fb408983b9080612dc0f04097977e11e400c8bb304ce151c5d580b1174e05f402e8bb5072203b437f87a100ee00240f78bb11bde2ebc1718ddc8033147400c8bc701de37ec04b8bb480332efc5d58043003203645dd861b177903be28e8ef7177202c45d38135178203bc27184e1177603e60f68bc281df2efc5e0841b175611e42a380b1174e05f42be81ed1776186c1d38261177a12240cb40ed8eba2d42075c4f90af903662458281130d02c65df80b11766306438b40cf9756010c0c0817b17860d5c5d440b181622eec09581ed0af902c60958129176a09b45d5861b01622ef205ac17d09c60982058c3130102018c00581fb175a06a47388049006a029c1dd80b501f204ea04cc135176a02645d981fb09322eb204ccdfb012f306c5d6404180820fc2037c6e5178501063298bad177e13bc01ec2e305f60bd417e82f3174e00f45db40299782105c73483c1176e0bec5d384e3031221a2011c58d0b59003e14588cc801700c40758bbb00de2ea407680ef001611c4241848108f62f1c5e18bbd0a7a1574228400b9756003c0058bc7029613f40588023174e025c06c881e8017002c5e1800f09fa02c40758bbb00462e9c04b80d90052010c0208bb3177e2eac0be85d31562261c2448bbd00f21cb2020c0eb177602640678bae801f02c404c8baf01d62eec0118ba7012e13f408a8bc70b76003c5db827f176601045df4115816202645d78023174e025c06c828d050e2edc5d8818905d63ae2058c4fd00462e9c61a8099175e03ac5dd8167176e02c413f828d1766033c5e340b18162052c0a68bc68163008c5d38099175e04541738bb505c6059c5db80eb1776138c5e0800b178601bc5d4805d012e010c36e86d50e8e39f45cb81d301622ecc34c8397178e3cb41c38bb1065e3a343118239168902c60f880b0822b008c5d3809701b204520b3c023174e02645d7809701b20bac08ac11502ce2f1c0a58e7282cf008c5d3809701b239cc0a6c0eb177602640a68bae822b02645d780eb1776045403b8bb1050e2f1c0a6c5bb052904560118167174d02665d5809905062ec403b809704fa2ecc3ae8023174e01741448bb703121e8437f838d0312067a005c02f00162ebc08a8289189e002c5d781150512008c5d3818b01d62eec273806f1752) (ReplayFast.packedGroup 6 0x190c12582aa800300045978bbb17a22efc5e38473177a0ed4718400180322ac40058001175e001417a8bb5040e08046378bb2800b003c05381e280070ae46df4001801600045d3800f017e02a405380a100322ac402d81f103b607ac0fa8bb3178a2eb45da8397177e2eac0be80090f4239dc3608e750da600445dc8005000639cc39681d709ba1f247838bba801300045d38bab02fa01dc03a82990011004600780bf0152006455886d300da2ee421484130b4e015c5e08bbb0fca147c783400b80022e9c00780bf01520064558805b176e06240088bb3177e00a45d782eb03f207ac5e2800b175900a60088099176500460088019156207f40f88029175a06a45d74029801e029c00c8ab103e207945d7401180222ebc012c019001e026406b401185c600045d38bb70312003c05f80a900322ac402d81eb03f207c45d68bc517662efc005c0090f4239cc36080030da601b45dc84131be62eea004c00f177e00045d380bf00322ac403b8009176239b40ce8e0f17721b143694001804a047c0148019156200440128001177614040754001805a1d34007802917562efc01284dd017e0064558800b082611d4364823307f22f1c5de85b7178a3a7c5d8826f000206040b5806e805b00a400c8ab100221e24360800f00522eac5df802509ba02fc00c8ab103f207ac0fa8bc5175a2ed40968bc108523bf43698519006e2ee4260819d0b4e2ec43f2826f177611d4000824f0a150096012802980322ac4035800e804b002c021812100322ac40148bb706060bdc0128bae8053003c5d58bbf00522eec00580430242224417180bf00322ac402d817f01322ebc0f58bad005a16ec2db8bc7178a190c01e8bb916761b4c5de86c3060e1b1a01ec5a70be100b600780bf00322ac40f58bad175605fc02d8d3f03f22ee45e2819d019e2ec2014c00b00860484448800f015200645588f0716761dba007c00f00522ebc00c811880530064558800f0eba00b4132828b178e0a0c5d88bbf007a2eec0fe8bad013e2f14147847900ee081c5da80290d0e19242fa403d977e00b41418bb105162f1c05d800f0eba0064558803d1be62ee478e80b5177900f600780191562082c5e2402d801e00645588f4b03fa2eb2007c01915622ecc007801180822eba007cbbf1766003c0348043007a004423c8473178e2ef414080810179004600c8ab103ea2ed45d98061178a00445e38327016100465d9802d00222ec41378bbf0a8e0064558805b00ba01dc73b870d06020b8c36e879f007a003c034800b008601f45de8081017a09fc5db82eb174e048426e85010abe2f0a03ecbb3005a00445d8826f177e151c00c8ab100b6017403b86dd0e8e15ba02ec03d00222ec40d28019156207d45da8bb3001e01a40168061178a010c04d850b04fe0e5c05e80b1055e0aa40408bc70c6e08e45de85fb043d00f60088bb1034a09bc00c8ab103ea2ed45df85471766003c016805b017611c42468487091e2f0c5de8bc7007a06340c58ba6807b17ec03b86dd0db61d1c38f861f09e618dc11c82ac8023006455881f5176a07ac5d68bbf0a8e2ecc007806900c22f1402d80431d660174025819d091a121c2478637072e2ee45e18bbd178e2eac5db841f00f209dc0bf8bd6801f00f45dd802d00c22f1400c8ab100862efc2a3841308ea00445de8ea51cea1db40078bb100fe3acc7558baf00fa032c31b849b182e067404e407d80ca2e9c00c8ab1186a1adc13a8bb7072e00960fa8bb4801f2eec016801915622efc0088bbd1d4a1d543888547004a003c5d7826f0602036435b82e303ea2e9c0b58bb4801f00941098bbb005a00645588bbf00222ef4752874f0ebe00f40218067016609f4412800f1d5618545e48bc700fa09cc2fd86ad17521adc0a28854804b084c0088bbd177600645588bbf082600f40218025175e02cc0078eab0c2a3a2c5e34025805a00645588ea50e9e39f40308bc5034a09bc35b80b1178e142c279827f1d3100465dd8bbf08ea006455884130a8e00f40168061178a016c005804301023aac5d78011004a032c5d882af016209fc5e38bb70a1609c473a870d07f21aac26e82e305d62cda065c27b055d009601e804301023aac5d78bbb08ea151c01680191562016c0658bc7050202f40128065174e03645d88609046e0ddc1b78bb681b311d400c8ab10a8e016c0fa8bb5072e2edc28582eb019f09c43868300819711d400c8ab10826151c016805b04ee07ac0fa8bad176a0e5c5d58bb702fe01745d886a904e239d406e405d84f63152008c03d008602047558baf177600b400c8ab103ea2ed40088e2d072e01945db8ba705d60c6c41f401180322ac40308bc50c862f1c5df81f5176a07ac5d6801105a21a42008c019156207ac5d6804b176200445e184750a8e00b429c8d3f1771012e13d8f00807b2eec0168061178a02ec025868f007a017405882af178e2efc31b80cb10da2eba065c23908e2006455881eb175a092c5d88011034a032a02ec03d005a00645588389019e2ebc5d58bbf00ba2f1c24880d917861d4c3828c1c80bb0064558827703d607d45d68bb504960e5c5d8850b00221adc02e40d980322ac42458187177d033e01e868f10d900f6030802d01762f1476982ad178e00645588bbf0826151c31b8ad308e2016c0678baf0ca62eb41008bb5072e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2a68445001e396c2a14307947e31a452e42038a92080a182c5490ac6198432d853f0c0a0c02016c62700590c0e0098dc88603158c34d42f38c661a72177c5931b5d08162e885dd14ad080e2b1857883ab17c458e4115822a2b020bbc40d1ab503ae2c387188147072c6844091864e0d641ce40678aa222fa032c3271661018e15a81d506d20bba00bc3c90b0605da009c013062634ac28780910606005c451806300ca0bcc09b80f30a4622ac25284c50eea1cd41848b31109221641ac8103073a205c1b28339085e22d2013c0850491005e009820301d60c5c17983131ed60c240318065026e02440518067004e005c41c881b06b2040c6f38801011a20d46f483c5010a2fbc0fa8ac084071a8c009831305e60c2418b884481d7004c18982f301d60c2418b883281d7004c1898303111d02462938d2a80270c146958301190a080c351801311160c1417983591bce21c443e866d0146019403180170a1e04dc0758527074603cc0818821012219e4147856d100e1dec3be80850e4e1fa455f8249040a1a12182c32705e5080e291820286030c04181c06500c614a409e4301865a0bca17ec5cd1edd0bee2a4869085ef152c78841618da205843e342f58cca1362179c2f30626004c17b832b111d0bce179880b1b0a0bd417986a510160bcc18a884885ef1a9417940799d360ae403c42f58cfe3ab2179c2f318ba0bd417b885d1d590bde33f82f318ba0bd618b883085e721ac33b885d100621aa176c5131c450bae2c185c70b350ba61a98de685cb0b9455185e314c50b962eb85cd14b907b60f68b9b11ba3732171cdfb026d0b0e69c81f516a909ae3068613050e39720f6c26b03da2e3a08ecf53093902be08e837b1df500166d28d99090236646838d9f193200145b840ab815602ba0adc5d9154e1f7c55740ab815605840ad8bca853718340d142999812058468342958e52090a146c479090a11fc6e842899db63a6a141c5a90ff10a0614089e10d46278a140c6a50d4e29a213ec517141614444ff427b8afe1a3c72140db8722036a03ac075164909e629d84891a5d09d650b86a71551099e67e8c0102ba331a0d4c1a904cd01e61aa834680ef1ebc2e0407380ee01cc03c8bfa822f01d408b427184e20c5418b8a0a84e3263c18c896284db0c644b042679a4633e46a54265856e0c741864263895627d2034c55300d10986130899506322592130c317062a285a12ac9a114420d9c4e8425384a6235c18b88f484a70c5418c88de849f037c6f7424d899e0392125c4651e09090605c844883132a5c1f98aac830733ec5d0417b831205ec0c18c7c83133e2463c417d9d462c140be8aea830b06140c1817d031232b20c2c24102f6061463f424198f631da11fc3550452097a11ec4b51caa0c2a11dc19106861e5a11bc5c90ffd08d60ca839d1af902262a8864b08d6034c04440b58522070405a423387961ff404e408988d6022423342218956050c0a2421f8b96160c5f1421d8cfe158c34f42118bea0e52105c14303f908260fe82079ec6076a02ec68f00b9080e2b3850884030d9c0a184a71a920ce206dc0db1bdd07fe291868f1ebd07f61b3833883f72f7429f41f98cbe199463340e981d2311a08cc1190a8907ce25586b8801b033400641ed882217a20edc315108503b618180ec83b3094c62c400b86be002a0e9c55507a106ce0608e2a82df0a8c0b741b18cfa15c20c7c0731c4d055e0c78156834b153c69241a386b6098a0cbc17d0e91064e2a8857e806f00dc27f8417081e10245bf4037806e064c211841b1711064e6d8842916f500de01b8db2831b3e046cb41678b061724289816682f3175c0bc41879d6e0c8c21386431d29059e0b38e22830317540eb821082ff0fcc71741798cea0fcc2e1417782ce1c020b5c3170d09059e7ab877a806f00dc6e54159895e2c34742404186b60102028c3df07ca0144701414d8ba2309204bc30d061e0a2404b414b85b2197c3464145886e2a3c2fe413b82860ce2096c2b50fa9032e1928f54817f032c05f4121989228f41e38a6a823f11d42e9411d86f615cc44f4119829e05540c9853e822b2dfc22b8b7c822700bc0198b5d0eca0f92088c0551d9503ee313842681f30c9c41b404b81aa3c2402583270eb103be3f7869e81db0654144838681d70d7c1938f6481cf26a435e8c2281bb17fc39d833681b30cec0e585ac81af038c0a8402983961a3c0148f1905bd033e25e84bb1be1032e43181f7107902fe431883d03ea07a459940bd806608bc11a8287021d02ee05d80bd163607ac67440bd83fa079c58c40bb99c62c5c0f88ce0803700bc00d81d0816b30b42ce40b38c4e1a72058c6750bc2144c2b683171f25027e1af8d0105bd02761e5859a81330f64043407d86b22322037c2b7063a041c16e406b84260cda034c36302e101861af8eb080bb11bc23583af08a1016e1bc8ee0801300246008be704762ff2021c35107390106151839a806f13fc20f8b8a805b20a41d9860c80530f541ee84d519c900962a6816c8023196c32f822900221f641a640198a261fd2008c2290c25003e22286128017072408582de801300246b7823f1a4d0026120823d1a3d001606388a88003000400780a9014e028400c8ab1004a2ebc134827704ea09bc0ed81eb03ea2ecc5e38bb717622f145d68bb5072e) (q (ReplayFast.packedGroup 6 0x9ec52c8a57086e129c52e85870cd60c6c30b842705d625dc15a870b0f161ad43df878f0eea180c6f284c5042e05040a180f3127601a447f431b886e0d2c2fe85590f7a22643c582b512ed09ee3138ad482e305c411bca550d4a27620b8c205110e09ec19284a707960c6c4f189df13ba08dc2e4851702e20ca218dc31b094e0f2c19584370b0a1afc45883290ab21e8c3d486170d3638d43dc866916be180c19a870a86571a945334329886e0fa213dc27b064b28fc35289d484f7221c1e581570c4e09ec4f189dd02ce0c444eb427b82ae081413d831b8d4a0b9213dc4a70796189c3528a630622160c7b78a4b0f461eac33886b50efa0ad402c84c912fe143c079831d04f50bae52e8513058b0c44521420582ae26e44d989b713820f2c10289bd13760f2c0b385c9136a19f40c542059366189c18889b502ce26ea0eac6a5134505ce15b82790ccd055e0ab8677071a055c33b838b058a05cc0ab820505d616140db8a3d0d4e275451e84371472075442985210f7a1f045198793095619c4655830d8f16156415a889912e106de21b83cb094e06dc2e28b1d0a1e01643bd87750f7e38d46548b930a610bae0b981570cee29943538c6d13bd0b161998156840b26f44dc89b3136e26fc2ee81b7879610dc35f8b9307d1055e1978ecd02e60f7c0ab418b886e0f2c35f8b6507d1055e55085ed040a0c341e5815714a629945348a61086e059c1f48a4902e3185c1884157864a0e6425383cb05d6055c0a08143036e05c20abccd70316055c64f4205937a26e44db89bf137610dc1e5861907d105ce162832b058a05cc1b683a502e705cc162815706620f2c1028a53149e0bac3d5877d03aa143c26187f50946051c5204205858a0ca4253833107960c6c16283b706620f2c10282c486630ccc162431b858a0c6c4d8432d9b5e1832162c32f1d9a05cc2f68aa102ae05041ef830d0796327c16283cb14a629840c58f6e858b055c1e58c9f07320f2c0a082eb064a062e3d5877d0f4638d42538f0b00b214cc264843509c2062c7c5898c82e70b1419582c506e205cc1628279065a0c6c251833307960cc4530836f0a1e0ecc261433186520d0c1c885c706c50cb61b482c4805f00bc605431b93720d5c4d942c5865e3b340b98aa10bda198425183df058a0c341e58cd704f20d6c3068a5306620c6c34c8daa84f3197469782791dbd0b160b98aa10bda0b1425183df061a0f2c0b8ccd7050205c45348a61066219ac2c18dab1cae0de415a897c82e30e6466b82eb0d461eac52a877d028613241aa890701e605c2162c3df137226cc4db89c113760f2c0b38351136a0c6c6978631062105ce1628173065728bc2f88f7b0d4e0cb44e94173858a0dc4162832b07960d5c0b98a5314c2129c1da4173858a0cac1e58173149e0bac3d5877d03aa143c7118521148105ce19585dd02e60b14195835707960f7c2f88b1d19ae143c0a180590ef61ea4175855312010e461e583df0be22c742ba831a86af0f2c4db89bf13760d5c175432b86660b1619781731d9a17b455083df0756143418683cb19ae0cac1c882c5072d0eae2f68aa107be0c341e58cd706b6294c1c8c9bf0286154c482435b864a0f2c66b831b06a20b160a181b78d46154c4834173836e0d6c33b82c508920ef433382b302e628bc35388bf13a505ce0b9839114790e963538a3c87231a9c45f89d482e710cc1c88a4d14a6293c63082eb0f561d9c22f808302da24e404288fd0d4e05cc4ec43918866129c1c883a507960eac1dbca61076b0dbc287805907671dec3d482fc87570f2c25381d50a1e2b8402c81430ef61dd43d48e3505d614c41d3cc6512010e9652d86a7117e276a1c8c4a7137226fc4dd83cb0b8e160c1758e570f5619cc3be895700b2143c45d435b865e06dc286832b1d9a0e442f68aa107be129c1ad89bf14d2298452d81210cd6160c66b8d77066a395a1adc5ed15420f7c18683cb19ae0d6c1cb43998d46298a1cbc3cb138226ec1a8816705d626d43d5867d188a141a1c8c6090c163b3455084a7072229a45308a5b0242059c2c1866b1492395c15987f2872317b455083df061a0f2c66b8db51b8a05b425a8d5d0b7626ec1adc14306b506de0db867706d20e3651786a718da274a1b4c16d0cee0da41c5ca530d4e31b44ec436986660da41b8ca3d0d4e0db619489d486d3129c1e58369137e2504530836d06df29842c18b1d117617144be809d056a3ca21b6c50f18d601621b4c67718da081610286a713ba3dbc1abc7ab0efa016428781d4866719dc52d86a718da276a194c329105d06de0db832f07be0cac55085ed061a3b342fc84a7079635dc18d8cd71b7210d41a88333066a36ac34c86151b8a16042c982731cae346c6da85b906ae38da1a8c3cb138226ec0b38567136906de0db83510cee38f47a7863302da08ba1b1c6a713b90d4619781b7065617b455083df06c60c341a889b30286335c66d845519b90d4625383cb1b56335c0a1835106610d8e1ef8aa10bda0c3476684a7079636ac66b833106b70d54348435795ba1892198c9bf14d22984198866b1de50d5635186a7120e0d744f143518d4627021a1c6a713b10cfe33885830fe10cbe51886a3145d0cae52983258d46295218dcdc31b7214b466b430d94ba1a8c52d41b7850a05b411781b9036e1b8a184c6a511c5) (ReplayFast.packedGroup 6 0x238a0b1c16302de25e4100890082df129c2c1816f0ce604b439881da82df160c46c814307f6173405a87a3010638d45c38e0282c7234c49e891f02af050c1044145949a276c47f8a570286082433d897681f7010403489b9134626ec2c1855102da248c0e0829107f6173405a87ad01061c546ff8dd9077e0b144ab40dd80d201042ab8e3a81b7197c33182bb016638a44ac40698082019c19280dd00b601040a2827b110e064c2878237094e379c6f6855101f6050c0ab89e313be249c10b806912ba19fc15b88b900ba020c18e823d0af615642b585670a66058c0a989d70f1e1e446608cc30cda1de439380cd0bbe1f5c06d824482af1a944a18a6702e2298a0a3c4331dd9051602080fd8aa205b207dc309120d03760ea89c08197214419c405b80b602be33b85f10d1101ae07e8c2a80d30ad42c282171eb20cf430b873906221e2c33a89d680b7010403382808083055c02d806b01ba01045168a271362288c514806912de0c8c6de4069894e28ac0b785850b9a032c33980fb0c2e38f41b281e68083016c0ab806b01ba010451a89b3146e28ec2c280691d6e226421385c50ab2185c51c834b0c9e062a034c97100d212ac2688a3280d310dc0658a388083016c0ab806b01ba2d3c1ef8145030e004c0b9804114a2161433b8881079625d452782eb0b9a075c7b784a3094a1e8c4cb8a410f5e35640d880af1846029c2fd8c671a6d01061e581b7028e25ec75b83231c820de42e2850f008201a20a3c4a705d6297a0a2ca4d137229642538437028a156452b858701960d2c24b8976828b226452b89770197161c06540dd8cee189c5f080b3118e0df40a2406b80b6055c0358a27144628a42538147145a161433d80dc82e30fec0e0829101fb0a543d640dd93a626c44b78a2b06ce0ad406e8673019617ec70b40dd856a19cc32c80dd0e7e085c0fe893501fa050c47b414790e619dc31380b3118e06640a2c1a1013a004c45c87cc813b0a140dc82791c7d01ae02d815700d628d451b809d147628e44d98145095628cc32784a3086e17342b38585118e185c65487bd0f660fac3e241459472004c2c2843710f619dc2e681450ab214c43c787910f4e1efc45c856b07f630ac3018937037a084c1af879504b905162c288c70c2e05140a188ad11f1032e15a86730f163ba43de8b74813b26cc51a86770c4e02cc4638a39033206841428f53070e0cc42c18627118e156433b80b306ca04142e2809d05661944158831f0a1e0c3c08684f5146613b42ef878302861e9447c8f27037a3bba04ec62702e219c4197406b80b6055c035809d02e60bbc527809d02e60bbc52882050946129452080cb0ace19dc37780ef032a051a102c3cb05d625d42e6820517310bbe1e581b714be129c175867b12f50bae2c182b50ce6207443b8e5682e726dc0db89bc813b0f2c33b8627020a02cc46385c506ca06640d08213050a0e1c162809d0f461eac39a877d066e0ac432b850f0985027604e858102e61832162c9b713763dbc3d5877d00b2081628782b080d7004c4dc8a4d094e220c33b8a5700d6296421b8587040a38f446381990ab214c43c887bf1172180c10b87cd1275081630b834b028a15640a188ad11fd01ae52b8a4d0c4e231c0d082131ea601ac33882c480d7189c46385590cee02cc0cc83651372129c035820502e20cdc2c0873d0c1a1e4c62542058ab2129c15982b1063e143c187810d09ea290c27685df0f06050c3bb88ff098a03cc79741a19dae0bbc4ac406b86ca26e44bb8387056a0a140b8858112b1016e0ab805b144e26c451181a100d6274a0f3c5850f161ce410280fa80d705bc2538a29146228ac2c185c90cd601ac516878b0fa61ad407d87390efa1f8430b81e70d361a742ac83651dd208162fd833683cf197c33e8a250a2615b434280f3062622520b7c2b519aa25ba07dc78b0d6a1ef43d18c3b1856084c10b81bd02de24d2035ca31145619ac5148583094e03ec4b782b50f161ce403585590df223dc1ae825680d703ec4b782b50c4e3a2434d83650cb601ac4ac41a18d4a28c20b8c78b1dd21ce4219833704263b5a02dc157040a016c0b840698f0e070449f405b80d2016c51a8a5518c2293c0b38c3d1481016e034831b00b628ec51f8a390b9219ac0c5842712e20ad41988585086e1e2c38587bd0f52180c7b48f27042624dc0de816e8317004c51d8585086e21d443d88790c2e18b41948ca9089a0f0c1e687bd0f4e1ecc79385bd0b7e06840c584ab095a28cc00a80af0eae029415383f5090214d40a188f903ce0d741cf86991b11062e186834a80b7129c02d8a6714c616140c585c505d6185c2d88427108225fc4a182b50de63da2175c585086e0d2c65485590f7a22644bf82b50ce61e2a0c5c585094e0f2c458818b0f4619a433f86b5056a25fa02dc5e1094e0f2c02d83291732062c30b85130cfe19f41758a4480b70f2c52f85830cd6059c72b8a47056a016c4bd431b8c4e0c6c195833189560cbe1888a32865703ec4b882b5147e28e42e48583130a189c38587a91e4e17cc42081c1126d0c6e07d83cb094e0c6c531897f0b060ad433982e51cad0c6e07d86270bc2129c1e582eb12f20ad43378e570b0218341888433148a0064289877515c238d40a183a71bb50bae1e585830cd6059c72b82b5062225ca034ca4d146e))) (q (ReplayFast.packedGroup 6 0x16b400185810cb6163c09689a51dda10bc45c845082831e3433789dd0b0e1f5409682b313460d4c17480031c3e1a444e981410a9237944ec43558fc61ddc28b835f054a074c1aa89f313ae130c1e283aa86ab072c3f387b50fc61ddc337808705da03662b683bf01e603642d64263876e004200cc3171916095c337802104c6280c4fb85130d0a1f8c3d287370eee0dc41aa82e900310dc61af8de70031098e12b8c8b04c619bc010837106e61f8c342850f0a2623a449583a50326279a1d2c1c118561eac3b383cb010a117c21b820314010dc6010837112521e9461c43738f4a2344008426386be19bc0108de704c60dc63f183258a2e1a12131c0210eee1e9400c83a483a731cc13140d98cc60182043c9d506e227e2009c3d701b2074c1b980868017004c26b81cb001601846c583dd03cd06562b5832503290ede28a8af2876b0f4c0f343b385fe062c0dc43a78eee12943ea858713ba2dac4f5401989820e9c459801887631a142898f1e874b0e944fb43ab9bce279a1d3c9f71406276c5b589e8874b279444b89d4873f1a944b043998d46146c50443978946377a1c8c5f50b5d0dde1ea81e686e3161c1b4c1d707e617021aac8ed134e0da415a8337067a0d940a08143141a377c2b18ac8854b15240b641f9814e0a940fc825c86871a94351896a85d7020c0428dff12bd0366442841506aa2b7a005c35f10ae03642d6866300150b962a48342840b0ddc102411385d60b92015c02b0225047e063811e866b197c1b8424d8762093217fc58f066903a617f80e883a712c40e940e78ce6039a1c6c4731149044e00e81128027135c00940d989ae0362075c67101d50dc633283711bbd0e2e3ee810180aa0f9a04cc66503a60aec080809903cd098e13189f2870b28542e48a1a81c304f40708c4686f70c6418b896a81c304fc070813c81470d7c05141c98392041c00143798b0e3d621bacc291a76102c65343618b0e10dc0e2433b8cd60de219cc319062e259a162c4a7058908ee11d819106433c8416d42ef819a1fb2154c14316c1008612d82570baa00820e2c2b505dd00862f58375038a0cec190833900420bac2e2893d010a0c5c35289dd06b224f419380651a120e8c6bd89bb1cfe0d820e2c0210b8a154445f86450c5e192c1548acf085e0c92010c0210b8a0bac0e581c50b5616bc331858f00c2015407f803486f319b4337898a86eb175452f41fb8a92196c0fd4321864217544bc43738966062a1b8c56304761a7a01dc03b09d22dec20e8b8886df2da45b684191b2d0db621b8217010a2fea1b4c92d1426085c4d343638a4e064a1b0c21717f104662a4811883ab0d64193837503a90d76099839c8667169419941fb8cc2158c0fd830086b71a944d6433587a616a208dc38502350cc631884488643096c33f82eb0042171415b8321038e073c19a833100620d42197c62d0c890c8617583210d4a17ac64d43218b8a16ac2c886630cfe0de4190832e86971a941a54357870618bc6a5434b8bd60d2a1aac58f0b22040212dc5eb0d06096c2ea8a6086a30c74160818a8697179c4f0425786c2095a110c58704410d0e2b2857a8677175451543398baa240219ac1df19f22c7a199c4cd0ccd0cc601085c5041208f42d4432f8616077c67c829f0c8d0cae01085c5037316bc1e981b8848b19fc1c28244865300cc00f81d085d717842f582ea821712bc333410182160402028c0511dd90c9632580d30881038e07181548203040401a404386e6010a191c1430bbd0b061608d9c863f1a8c3528a1486370c6418b895c8623342c2bd430d821220ea020c04111f10c2615a81a1842e068204ec627013a02ca177c2170e0d0bae2ea8a56834310dc25581430fb614da04ec09d034100466458010858b050c6f242b18562115c22a8c028563363c22d8c04822b0454694845508b62b12102c3790a4a081214ac6350d4109162b5869e816b054406b801b00050106483851311f5004602080651baa0042049c0d3012500a604280b4802300441924013802600a204fc013013d033e00980ce81b3004c06c41138026044a11ec0130d9d08de0098d788413004c19d420580260dea100c0131b8107f60098d7483cf004c68041d58026315a0dcc0130ec906de00987948363004c71641958026381a0c5c0131be100d60098034830f004c6f041738c4e08a40c540119baa0042057c7bb0f610046020801113b6278c17489d3079630f44eb816713b900460b9887f015e01041a98c3d1bce0f7c3528907060e292c2528011099203cc3ac8003063a25fc53185f305ca0f040eb8d5c80230d4c6f38a310ef61dd43d487271c6a061c2a4801112860214423401194aa0d4c0088a6705ca22c2008c627045200440c5c1a10d35061e1a9869082e72ae402040af815e0a020b7c5630ff5058e2b18ddf1966150a0a2c285016500664e9801913ad043e313856306020c14744865d0cfe25647968dde81f7160c338863e81bb3a3c2a14041885e0102034cad71901016e2b18ace808301a440980690082016c51a89b313aa37b447c81431472082433d897080b703ec020855100d2016c33b80dd02da05140b189d9127223f4527858302e207042e680b514a2020c313810f01b602cc6ff88c703320f94088815300ae02aa0b1c55102da19ec2538acf0ab2058c4ee895d1d7e) (q (ReplayFast.packedGroup 6 0x3dc22d88ae813f0f7c1ac83270746024413f84fb1c72194c008803b07fa3cfc119406380c60c4c04f835905c2041c1458df906b20352145c063013e092c1ac831303bb3b9441b82bb074602fe0ee80be813f092c031831306b2027c05183a301223d8413f80e91c3a0ab407f80a10766194c1ac83130746024413f82ad015218d406cc42f089a08ca04fc06306260d6412183a3012209fc07480f300a6036427d814b1542092c031809f04db0744156803301520f9420281a38076004204fc50f0ca603f41ef809f00760ff479f81a2813f29a451f8a6314ba027c518424386b23d820d1c2430345098e070839c808f0b840238df901ab03541d1425f86b20e8a125c14b0be908d609e8235068108ce119824a848f091c11b424b834607dc0f44247875e071c1f2420d841a07d46b184131acd090e01d83fd046708340fa82c31ad617ec6b2421996862cf42038b3e81d30b6c0748136822f2b345818b15173a2e445d180c5022d08560fa817782ee107c2098d5682ef05dc6b041f997ea107c5f741ef95822b1c2038ac283db2aec5a180c515e22c1c59f8117168d07a678a8b40833f031c0cf403b807607b20e6c41f081a32820dfc05500ae0b820d1cb9516aa17ec5d2418d885a2d3207bc0f7031a10ac20e8b66831b2dc420f8d9281d70dbc075416b831a07347c28b6c82d336846cd85fb1ae503ae5b88d9f08263662031c06301b30d6419383a319aa05e46fd80d51daa0b82031c14b01220d6419383a300ca018c00889071382379c0d1816b1462250c72a8107042e02147958bf880c7052c1ac83270746024428781691bce0a3c0318a7d1522244453785cf0c3205ac24a83c501e619043c284ca80c7052c1ac832707460244287816900ca0df406c81e91bce09fc0318635015206fa031ccd500ca0c9c0f784a500c6237c4708917121619d415a8b7880c7129466a806506ca0c9c1ac816b01e603fc08384c50ef61dd43da873501d6232c4e6899b04120ad419b80631a3107be5418a6d0c3212546d041e9954217b466881e914fa271c546891102862bbc1cb8a8a83d307a430c83f31b4e3cfc6cc41e995062bcc55141698a1e052c048836506b20c9c1d1891b152e2a240b584a501e613143ba873503d1018e193835902d2072c03182a10d220f841d7824b16ba383414d41e995121294534806519aa27444d082b5066e19d40f482171552254c0d1c2a10345052e1ac8327074619ec294814b1bf605e20f4c5851885073679d840716cd06fe15681a380ca0c9c1ac81690d22072c0318b5d0496068a0d3cccf02ba301a0c0c41f19fd05e619380e1012105b640985f482d71d64170823b1cfe13da0a3c3c90b3e1c0207bcd9f16da10946c8409f8b8e160c1194069848a19fc2a480690ac60c0406e848b0896058c018814e80d30dfc10e40198cfe0c0200ac66b0cda2812005c00b1b5230f4005801900d2095c00a8c8b00421a0c04f82530d0609c413684a505d20c6c28a83130d4a24744aa89670b0e0fcc07b877b0e4e1ed42e081ef03d2090a07bc2e912aa085c0b584c301e60efc77682eb08661c1c30182b30f860b7439481bd048d027e00c8683191609c418d85150016005401086a512c2257c07b83c50ef60ce43ad87b50b0e0fcc21881f50b8101a600c831304ae322c04f800b06be072c031816905c20b647068b5d020e0d0c0fc808f05390066010800b013e322c00c806905d20e7c0b6866d0a261a1435287e3123a25543bb87bb042e259c1768587077e051c3014069873e01a40b6c6a512c501a633685130d0a1a943f1895d0eee03da00cc33b073e1a9403489630d0a1aec00c416b92c215b44b140f792c2258c5b5895e81eb0a2c34e409f8016008464586a512ca258461e826312c501a64b0851312c5018e1af809f09ae072c0b482d9020e0ed200ac66d0d0609c2005c6a5062e002c034816d002627ec0b588f110ce219433780210d4630f41748a0714f628644d589df094a1a141f987e30fce1f843bb812d0f6a1cbc3c0856d0b12162c326817900c603d407b8015090a18820b6c317001627b43378021187a281c64589df14f627ec7c98b6a82d737b40058317192a27ec337802118e227b450385130d0a1f8c3bb8b6b13bd004e20a8109002501a6352800b0cde00845098069187a281c1b189fb0a2605b43f1816a82db224c4ef4069801619bc01089ed187a281c645806882830abc12f406993f6144c18b8068813f072c16f809f0cc62d4a04fc1cb09ae0b7c04f86630399036677c8320801730f4005408783ae2fda005c6a5001500660e580d91c45002e18b866f04ae0064043800b00421a0c35189fd11e628241d887e30e461cdc3bb82ed0ada0efc1408b6b13de15441c88de702da06f41a98c75135a0ad410b82190679002e3418527061a153c084800b09b60f5c40885e50d460e6463a828111e6283c4f785150d15021e18b8c8b0032145c12b866f00421a143f187e70fc21ddc38987b50e5e0d54043885f13e623a449589d7140a161c0eb8c230b82185c1f781410986132c32b84a901ee0bc40df8215034d05062068b0b0301021e3f387b50fc61eec3bb866f0042021c2528e230ada0efc079814116d60dc41b482e91bfe3bb473f84330c92185c2fe86010b0e24ba1b4c7e30eee2dac3f387b5074e27ac32a836886e3) (ReplayFast.packedGroup 6 0x3e403e8e0d057a0aec0838f6b0746190c6c0800680a70c9c1ac80211ed60e8c1ce805301fe190c003807f03563c240cd820103aa111c41440438336001a01ec03d1b5a0c9c07c82bb049602fa01ec065007900fe143822e807b0c9c125800506b2019c1d18f09007a16344468ec8807b092c01080ff00a60d641d18f09000a019c1ef80071e7e068a003c60f0c220204181400586b20c9c0708007064e0d640ee800500430c9c1ac80e907390016193803d06b23dac04f803d1cd639fc1538359064e0e747b58e1d059e03fc0938653007e185c79f80431c3e063c02f800509160812002c03d02960c9c7b58007011222fc2ba8549000a00844e08a6314ce292c4838a310442295202fc03d06b20c9c1ce8f6b01fe00fc1678f3f000e014c01d824701121a54775403f807a001c3224005800a1dfc6e384731bad0016002803f03ea359c6b18d6919ea3244273811e807f2d245aa8b2715962c040c1826f01860b9c3784007864e0d64070832706b20e8c0038dad02f20c9c0038837007a22fc321865f0aea1a6a003c32706b20e8c1938359000e390c16d82bd04660242003c0ff008600f4151832706b2001c093809e800f0b3c1ac803d0546387c003805302b60a7c78786531cfe190c1938637071204f403683fd1bfe22fc2ba854900be00fc08a8a2d126a26c447b8a27042e050c584403f83ea00fc6828d03019211cc066403f818e00fc04d8c83019a333a02fc17b00e6017c6778ceb19ee2f6c6788ce7075203041c6406d859e0d6401e82a31c3e001c029815b053e3c3c3298e7f0c860c9c1c4813d1bfe01b406280df00ea152445f4075831e3c0c238807503ae297c4dd893d120229145158309149d037e1938637117e1524781847103ea037c06080c717bd037e0668d911b4234346cb40cd893e1db436181b31d8a300a062c389117e15d42a48f0308e2031459a8b4b04e607b2062c17b031e017c6768ca718fa33cc67b8bdb19ce037c27380c1100901b601e8327027a0d641ce8643054e0a8c45f85750926081201fc0c7033e1c0c38486c30ee606cc0368721007e07d424f8d9080e707a408a8a2c80bf031c0cf87030d8606cc036803f17dd00e64448873109a208c40485611101001e07f88bf19aa00e40038043864e0d6408b839c8073311c0924007829600f432186530546014c0ad804307fa22fc66a8e7f053e3c3c1938637071201cc234813d0aea1524003805f007205f407b8115018a03345b98abf051a051a062cab716522c8c14680c50fd9033607b817d00be01cc06682e715f62bf457f847d05dd0336039807511b61c841468d4302ba337a01cc1f5019a059401c841f0562363c64b8d95199211fc0cb403988d236446cd8169034e1164484400788d205ec003803903d22c6455d8b07022a3aea01cc46903f200e40758d47083e3532075c0c1033e1c243b980eb062e057448c890d1216244c1e284371ab105960c08d04819b300c20f8c0680eb017c0be80f7019a051c5768b051646031403a40cd82fa2adc55a8ab3158e033403a4007800e2c6455d8af1160e030c127400782f607e4003803999d6107c6784007818200e40cf87030e121b9c3b980eb1cce05746438c8f1926001c64640eb997632f465b8e00808700f4151805302b60b3c07f86531cfe190c1938359006e0d740938117008603aa0adc5a702b503ae075816a822f06443a588be81d702c475782a3053e3c3c1c48e1f031e1edc075817d03de03dc56d814708e206c40cc82e502ca045a021c03d05460a7c78786531cfe190c0a5832706b20e24021823b031e17cc2d380b102d600dc02f81270d2215d42a480eb02fa07bc07b811715b6051c23881659e060a320a3c0c31ca503de137827716ad03ae0fa80b081b3075c5154047864e0d64070403d864e00f41ac804701b200f206aca7b152a2a1c2888a66816305dc10c403d807a0c9c1ac8cd504c5018e33a817e807b00f40b680f905760c9c6d680be807b0c9c287806306b206f405883bf037e00f406a815b038e03ac481888914ca291c51d893f0402388c14982ff0ef628b4393802681d702c41ac8327037e03540ad803d00c6051c1d1809104fe03a415680ff014202940548f0701d60ecc0328cd502ca10bc07b8317155e246453b89cf153a083424a8c2082b731441f24147807a2e3206ac0b1039603f41ef403d807a02c6193806306b203540a383a3012209fc05882ad0152056c11c40b186b20c9c0a3809101d203cc0e5806319aa1a8c4ce8a93154a02c4542414781aa0c9c0318359028e08d453383a3012209fc15680a902b7100c01d4147837a018c0e5823514ce2a545438aa702b6051a11acb8d01ab035411a42398d46299211ac063046a14a45334235864e018c1ac823502962abc48c8a8712a20e8c73f8dff14ee12541e28085181908d60e585290bed08ce62382e281ef393c728839a81c30364023406380c60c9c1ac804700c60366193824280c703dc193835900c6077205fc0bf064e097a04fccd501c208d41d04063813e072c1ac832700c60e8c048827f055a02a40748e1d01fe028407b83b319aa393c31a8021085e036422682f881b309fc15680a901b103de03180d58d0617d204fc0631c720c9c1ac83a3012239fc13f80e900a609b419380211c7208e407e83df013e2dc46c98c091b3e)))) (q (q (ReplayFast.packedGroup 6 0x7960ee83c1034107764068d7103c206820e2c91312162444470891711be246462f84370ce207120d0c1b9052203c404581a7056a024c57a82070341069e4bf8983131e264c4cf8161878a14441544093953a055c555408b939a256c4e489c3139e075c21b80851a82024c5f94059864e0c4c005833b0c4e26046ee81450cba0a5c07d8de70c8a0b4432485c5004635f40458ef7077e064c0a9850f0d0a1f8c3bb806d1d8e388c02c890e81f7189c41489810b1a05847448e47034e16b2075ca11142e24cc4b68a1d141626bc51084ab01f5007e19380eb003e322c09d827503ba24cc4b68a1d141626bc0e980fb838203ea0eec32701d6007c64581cd8d4e04ea075c327003e0c4c0758363012903ae193800b003e0c4c04a85270a9e007426d8c5305bd025664e80ea803b1a3c14b801d0a4e198413c84db0c26025409e41b99242253c49288d502ae252a03ec13500f9007e00f82d1064e379c0dc8148830f061c14b41b9803e0b446f3858d032e3c940154165852604a60eb808517d103c653f89891506055c4e2402b8bea223200fc3270556084400581cd03aa17d41c885ab077e00ac330865b003e05f40f08165025203c40dc832b00f60022094c12900e107561088149801605220e6c2970cc201d2021c01b008507162c381c4837f174448b41bb83ae050c0428bcc8367362c19441b192b2069e3158ee283470ae41a9839301ae02e46c38294823719fc08d40f5833e022204cc2bb01ea02620cfce09159d063650b89cb15462a044ca819f154e2ba433982b50e3503d607a818c8323051c2d64183935e1a9c4e8413b955a2a5c4e88a891552268409d84a5030504ee48d89d104aa268409d8a9e802f004455081910d4e285c50e8a0b002e27fa0c8ca8915520f2406540dd81ba150c32e81910d3d02ae1df817d0196068c35388f512da28744d78a11143e0ad40a180aa83470efc0658f41022e19a414086a7143a282c4ff827d07e6392c71740cb92362a5c4e882551512268454f80cb14d105f6490892511aa24cc4a189471292252c1b380cb9c4a050c065416793fe1174508414582ce051405940c181820c1a05fc0c102f2068c0be8ae909921dec3ba87a90e6a02fc10f8198834306844e6414b939a245c5488a9b133629d4184894e8167189c0a580b282bb0044060815c8333273448b8a9b0416266a07dc2b501f5057655085ed181e066466b815d1a1d067e0cf8994834729cc55389cb122a265454c894d06122a320d0c91715222a6c53a81a1129d067e55389cb15ea25320afc3df002217b455080c10332318c66b815f181d066648b8911121a005c48a41978c2618343198ee2831f233c40c885b105a226c2b088b6829305e4066c6a702dd00fe170868f04d6183c06686310291007601f801c831b3d6c292881910b62f4c425417d931229fc53e8a83150227140be8c5f03070ad419f4181926625b450e89f1135e074c5088a1f0ce60d820bec989150e251c57a89c481eb079469080f482f7196c4ac4179926623d44b689f1141626bc5088309143d05de3538a1c82df2abc53c89a1152e254c48d8a9f0612274200ec54f0cba196c00e84d90c260f8c2238148807f153c32e865b003a1364708809503fa00fa0b6c4d7041105a646f89931336267c04284371821059e6f58e550d3904f61178e2905e5007e71484c70d39007600f865b027a0074278860f02c21a8200ec01f003a18cc318822f0892184a0b2c15303221daa0b0ce29050a0e1c019824082b71a9c4f840c38186184c307801f0661052e768869a828f1f741b540ef8cca197c13583af066a112472380b901dd04f6349832c824b10bc22841218122004208fc627013a192432d8d8112b1045e18180c50cce00cc07240c5860600d445080c4803308741228563003215241c18f0d01b9045635186a514362824090816713f9040e35286a3068627bc50789fd14360ad425383cb1de503de351835a81d70c7c35280eb0d4626b2075c33b0d4625ac5078a1b070a282415a84ab0b0613944cc409d8c4e027434d400f8ac60c140b7800f159102de58880b701ad03a61a680e101ad02de05b823101c100f62c681bb007903861a381910699037e79f8644817b3b2c05e83de81b30f741bb40cd85ea0b7205ec3e50cb602f205fc0bf138503267788e0b17c902fe4f88983128a2bd453b40bd817a02fa063cd870af9014e0b580530161030e79e825c818303040618a80818b184c01fc03f0c19030e1e283c914e503061e383c914d902fe2218612815718641bc4005987a001204fc4f715a207d41ba409b8bea3b6a040c685004f1f8c3f387230e26083c04d80270101026e49e81d7123d01b60368ad081232e7c21684210319020606c896e80fb058410d400188722b442068bd5000201f40ae8c3080fb30fc2068c4080eb17d42d5402188ce3c7401d4005800a0c9c7b38020800b040c0024021800a040c01040059eea0012039c3fd007501b605581eb06e9019e1fe8f3f1051017e6ee8dd31301014e1738af7039a229c57c404780ae0f8a01ec02303fa3b22002c04706b20c9c02981dd007a014c01080ff020e0c9c00283591ed60e8c1ce805f0c52100c0368067048e3b6c0d1406d80fe075478440678c263b242ca81d080bf001c03f819b06060ecc6c14053864e00141ac803d00a6) (q (ReplayFast.packedGroup 6 0x55c53840298056272a011c01706be0bec002802d0046005c1af8de7005200f40288aa1007e00ac0108ae50276011c353896c808f0ad40ad83cb1cae160c0bb403f811a27fa01ec02d00a2060a016c00500a200fc016801706be379c014804700790146011827a808f0cec081403f8046044a01ec02304f60c7a016c02304f603da011c01706be379c0e5858d01860894113800503960e54011865f016617d2011c1cb00460d7c6f3806100aa03fc10881fd005900ae54c8915154626540ab8a168053005c1af8f24802f001400b40218042263c338899a804319cc33a8a90802f00ac01480170cbe0af419a8551004222e46f382c7059a017473c83108043005c19a802b0042002c07581cd002e00ac00580290212197c04c402b802e197c014802101b617bc1558665132e379c16382cb186d00a60108017066a00a400b833500420aec331865f0cca036c09e82ab0bde2a84015803f01d606e4023803d0399011e167804d001100fe01f8021002e036c19a806c807f00ac010801701b62a842f782ab05760cd432f813d0cca198c01e82cf009a002463a403d8a9e136401f81b3008d00ae010801701b60cd41898c8b00a100860028017004200ac1658de68057198c2d683db07a605d40f34021802e0af419a8021059e00ac005818f0316034c2a78d8a805700840278017059e0b2415e833502aa199432f899701b6032c35186a511e60dec27b4021802e0cd433180210016063c0bc80cf0b5a03640ee81c48043198c0778022803f002c4cf8a1f02fe246200bc005085e00f400b81070212007c16b83c10652066c0e881af0042379c4ac800b089e06340bc81b905220714045806302e2052a010c01f002e0b5c01e81091bce016200fc021003e0b643478017021200f407980110be600ac32280890af6189c3498c148057041400580be8043005c084803d0042002c0154021802e00f40848059002217bc00f82d90d1e041c05e805f1d86008202fc017020e042401e8059017a37fa02cc0e3009a0f7c0ae8095022a098201ec005002e041c08480ff00b2379c2a882d700b600f402f81750af60824220819116261a4c324405f807a002c00b80ff00b2379c16b805b0aa2042408380ab072100f600b80591bce0b5c02d80ff06561544084810701e63d0408b8023072a19a41df805f0bea00f403582130af610cc2ac857f0a1e02ec0b3808d099611743ba8735198902ee35281d301ba1e0c3f1868504e20c5c18d80bb09d503763bb878d099614c44fa4059802e042402c842f01a7002c0bc81b9038a1a9c0b78d8d03c90236078890c80b3163400b8109011a256431580588197032c067c1b91265032e15580cb04a6060c06689f112da28740dd8a10819b1a9c18a89a08197026c4f888f512da227450e40a583ae2faa04dc2910d4e2ffc53c80851235023600b808d038e16340cb80ff046e026a046c0ff0212041c011821116ba07f4035401f803e005c16a80f90119024e0eb8437010a2fca046c31301e604cc0848203011a064c13d800b017e0042046c10900a30254015c13b0d4e03aa00fc01705aa03e400b82d31bce0b5409981090406007c07d880d1ae2002c0bc81e10195007e00b82d31bce04cc10182d503a90076761813e802f007c16d82dd112a00ac1948017003a10bc13d8193033e149c028401d803e0b6c44a82dd0056005c194801b0d1e00742b1810f101e037408c401d803e0b6c44a82dd0056005c1e0827b001636340bc81b91916024a00bc32907821a3c15585ef003a005c41d87991cf22b6423740179916005a00ec42f0292007400bc01700db020c04a402b803e0b6c16e8895005601b405280cd085e02340cf40cd8d1e00c41d78dff1d860c42052ceed0b4e0222036c68f00da3ddc2b180cf021e150429f8f31101e00c40a78137014a39c2036cc8b078201b40058d8d02f2032e0dc809383420712046c58d036101b60e3811e8057007c16e83c105b62254155806d005617d417f87991cf239c405481251c0500ae0368c8b0d1e02347bb8563019e07ec015853e811b002c066818080db322c2c68251011a09441558c8b0782024c03685f51db61e641df84631ce2032c0be80a50526054c069825306ea07dc13340d39afe2b9c0df409384a20ff415583c10d1e01b412d85f51db61e642318e710afe029c052812b070e3b8c0a981850126094c138831906360c5c21c80bb87e6259a049ce871812316c14c88150dd6341a046c00f0055020e351837a80db09442c68c8b0055007e217801e80d7189c76b860d0cb6051202ccee3101a08ba00fc059003e09ec0358175159e17cc0ca406b864e007c02c827b0053002c0bc81b9191606340e28063005217340a540298b0a0704148806b0052270a031c9cf0126267a02cc01f064e0c4c02c81e91bce004c168806d0326143c09a8acf0ab215a42b58441010607b41df83db07a6023407a80a701a617142d081e3070e192430b86930cce128c05d89ff12da2874505806313c502ee0dc80bb03d6238448b88df1232161c1b380e683d70a4407884c30ef61c9c1c7824916b607ac69e41ed8b5a1f44776417f8126273a036c6270b1a18ac01188290c92078c05983bf08c63bdc6be8669159e064c0a985590a1e01b44868911122e05fc48341e9803e016419380fb02f2322c0dc8d8d038a) (ReplayFast.packedGroup 6 0x2c7a98cd50cfe049c04b84bb05562a842f78019001e0f8c026800918ea0572006c5db0212335433f800d01da1a7467c802f1c91003618e82b704ca025c0178d228017000c000867f001639340e38cf90d39002e00080030bb601bc07f8075036a082405681de8007000418e8cd50cfe0adc18582c1061e0e0c0058107024e048c00985ef00060b5c01081c301920484006823c8043000433f82b7063a0c3c093810702120ca4742820301c9000e2f780010cfe0adc18e830f02123b943478123024e15e475480030021004e0008cd5063a0084155867f056e0c3c00581230bea1e62005c001056e0c7433f830f19aa1f2c00585ef00260aac101812b0f31004e00087cb0bb6002c19485ef00260c7466a82ab0cfe0b0425f8e8500921e62005c00100160adc33f831d05821f2c2ed81c7039e005c00c400b80020adc33f831d05821f2c2ed81c7039e005c0098cd5003a17d42ed81cf038e0c7415b82db0d1e1f2c14182091a22002a00ec5a5028d005e7a080c4802700043e585db0cfe0adc009810b02b2169417b401380020c7415b82db0d1e176c00980571a49004e0098001063a0adc16d85db0f96005c34781a50a4e314c2bc801d0881005e00085db002619fc3e5831d056e0b6c18580430d321a3c2bb401380020c7415b82db0d1e176c3e581b30cfe0b041a881c7039e004c0508f41019217d401c8df901a20ccc01d400d80fe01ec050814080170d3c0c7400591d223c447588e311de239400a83f303e5000e0888090800330f40028065085e001455c800505d2001415c83530002072400180e902123774114800b001a005c1ef85f30022044c06f80c11b6a009c0118db9065e3c0a00bc10901fe072415c835316ee072c0b68e0d032204cc00b80c70afa15a40db40178c921a4c2be400d8006000400282b906a603a4114800b039203fc1118ddd001a17bc011810905720d4c07481a3068a005c0ae4023808a3cac0ec8070802f04241ef400d839605b403a4003800a0004006801700160ae403080031916008c008811307be037c0608db5004e36e43a28dfb00e5009e65183f315362c845554023800a000415c80610be5005e114817b02e5003600680050572000403085ef15420724011800b004e005c0158403080202a405c8031011e05440af402b802203046da86a70311009e15c806107bd008e15c806100060724114886100f220ac0a883810062213c0088401004608fc12c803a8047011401d400d800a000400181c303922ddc0c340018002042400282b906a603a400680b7006606ac706880d026604bc08085f300221004048400d800a0ae41a9800101d23774026810701fe00345bb8627045a08ac1818c2f006a18341478d7d15a622841d7850d01ae3b3c4c386690692191434b85c50afa143c0998e0d037a008c01680270056278a016c25302d6241a015c027146225fc4a18a63010a0c54052402780a605ac4c18921042a009a011c6a50046094c0b588e28047008c18d8317042a257c48e8027810a07ba011c16b010100066458027000a000c02783c1037a003415c8353005a35f456980011c3e11340a88e21080637ec01f828f005600ec3218022805728c44bf894314c629540498a66804702c401e8023010a00aa01ec94f03ae2482015c24902d21c940eb877915062dac5484001800a00b400183c106a61a44313803d00961914015819d068a17cc41483fd000200fe48388df008e245a000c00106ea25fc0eb8a62805b000c15c8353185e387c028834701c200b46f1803e80a30d4c00181ab1c3a08c4053862f0d2239c4015404783ae02c2013c0050006013c1e081bd0eb20c4c006835300160cec3488627007a322c617804b005619141a285c5033a1a942f983250fc61ddc033802711c6239c4748b6b11c9009e000837515a207c4013403f8c9619242d18cbe807b2604016402b87261a8425c85750271003600282b906a60aac01580e9009a37740068047007a0b5401f403d8056001415c835301d23774155803c808f23d44f88a1d144225b40b28932807f1a9c066809b12a5003615c835301d2377408380ff05562ddc005822d006a00f416a825b010617d46a78d7f05121e6413483ad0262048c6cc8da31a0e367c0068c98807b383409785f500e1005e0058a1d002e2882016c2b906a60d3407080b4805700141a98f250bea000c02783c1055600ac016803d143a1744510403d8d4e254c48d8a7913422ab41488128805b00b447a89f1143a25b44998085010d00b6353895313422ab414881d71a8900ae001804f07821d641a582ab0d4a1a8c4f78a0911e627f449880850a2601f460f4017943e25b400b89f1143e10dc5084029835a165a011c98303ae29d2002c257000900862fa80a2800b30f4002401f8be625a200bc853015e0532002c0051916008c00b800b01fa0a9401f8ae5003e00b401480211336256c46f8983132617340a18b851e2d00862c280210056011c15a803d0f16287439c8198808f0f2c2c289cd138e27240eb85cd05fa2e6435f87a309be01da016c00b00422b9401f801f039620346b881e1005a256c0d388de805b00ac016803d122e2a4454d816114c500f615a8587025a1e2c398878f03b6284416288f4805b27344e389c91382075c21b83c507e635646588d5e8057270c4858a7513e2))) (q (ReplayFast.packedGroup 4 0x2c194801b00020adc33f800d032602740148c8b097d0036000867f056e22e45f2831d06ae3d2c18783290a4e04ac2f9801115b200ea005c001056e0c7433f85db1dca0034347800a801f17cc09040058006003c00982d705f6000466a82b70cfe073c18e83571e960b040e380171bce36340268109003a0c3c091812701923b8c00280d5006e010475a8943146227041b68a54800b000c007801305ae379c00082b70cfe042418e83571e960b0417d801d061e048c093810d038e073c00b80c919aa15f42ac8037000a298c4e08a4b14aa241c3388322800b1a94002801513b2275c19189a28027000415b831d05b61a3c2bf8001063a0adc16d868f0cfe000c45c811b06ae003c7a582c1029e073c0e380170026158c56781628027000433f82b7063a000c1ab800f1e960c3c095850f19160b6c34788b9038e073c160811b029e005c66a801d002639fc781846d0af6156400c809f120e245c488890d12160fcc33883c51c5d0066352809f0009004e33f82b7063a0b6c347830b1eba15ea007c0010bb604240018357001e077c006805b1019003e000831d1dca1a3c15b85db0cfe002e18781270afd000e001800100130c7446181ff1dc9000e000800303520004001800d04060004001800d063a3b941af82b70236176c790810900de) (q (ReplayFast.packedGroup 2 0xdfc08e82be80070004004800100060d5c15b831d0cfe00143e5835f021203fc08382d903963d2c0e1830f0192049c0918007001a0094005400d800219fc15b831d06ae3d2c1878123024e003c12687dd0051002e1c5800e800f189c00f8f09000d00160008cd5000600142b1810f159e01a2002c0050006) (ReplayFast.packedGroup 0 0x375400084d3000219fc18e800306a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23437 : (runProg 6 (evenMask 217) (s23437,get4 s23437 0) p23437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h90 h100 h104 h112 h115 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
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
  have good : Claims4 f s23437 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4062,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z984 20),Z5617,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6990,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4484 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z7195 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u90 Z476 90),(R (R Z4997 u100 100) u115 115),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1381,Z6762,Z1381,Z1381⟩,⟨Z2233,(R Z7446 u80 80),Z2233,Z2233⟩,Z3470⟩,⟨⟨(R u7 Z714 7),Z5460,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1594 127),Z6859,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2507,Z7705,Z2507,Z2507⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4206 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,Z5650,Z1049,Z1049⟩,⟨Z1832,Z7037,Z1832,Z1832⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z318 71),Z4580,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R Z5854 u115 115),Z1222,Z1222⟩,⟨(R Z2056 u48 48),(R Z7273 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z545,Z5220,Z545,Z545⟩,⟨(R u76 Z1426 76),(R Z6786 u80 80),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 Z2274 112),Z7512,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3525⟩,⟨⟨(R u1 Z814 1),Z5506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6881,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2589,(R Z7762 u104 104),Z2589,Z2589⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4354,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R Z5672 u100 100),Z1088,Z1088⟩,⟨Z1898,(R Z7075 u80 80),Z1898,Z1898⟩,(R Z2901 u54 54)⟩,⟨⟨(R u7 Z335 7),(R Z4696 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z6723,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z7333,Z2136,Z2136⟩,Z3351⟩,⟨⟨Z599,(R Z5255 u100 100),Z599,Z599⟩,⟨Z1476,Z6812,Z1476,Z1476⟩,⟨(R Z2344 u125 125),Z7582,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3609⟩,⟨⟨(R u20 Z877 20),(R Z5530 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1713,Z6897,Z1713,Z1713⟩,⟨Z2637,Z7813,Z2637,Z2637⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4451 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5699 u100 100) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1955,(R Z7147 u104 104),Z1955,Z1955⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),Z4977,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z6742,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2196,(R Z7398 u80 80),Z2196,Z2196⟩,Z3415⟩,⟨⟨Z663,Z5433,Z663,Z663⟩,⟨(R u126 (R u90 Z1545 90) 126),(R Z6834 u104 104),(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,⟨(R Z2427 u63 63),(R Z7613 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3665⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5595 u100 100),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1760 u100 100),(R Z6937 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u20 Z2681 20),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4076 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z988 20),Z5622,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1820,Z6999,Z1820,Z1820⟩,Z2761⟩,⟨⟨Z269,(R Z4500 u100 100),Z269,Z269⟩,⟨(R u71 Z1172 71),Z5786,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z7218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5008,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1388,Z6767,Z1388,Z1388⟩,⟨Z2237,(R Z7454 u80 80),Z2237,Z2237⟩,Z3475⟩,⟨⟨(R u7 Z722 7),Z5471,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z6864 u104 104),Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z7720,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4235 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R Z5657 u100 100),Z1058,Z1058⟩,⟨Z1836,Z7055,Z1836,Z1836⟩,Z2854⟩,⟨⟨(R u71 Z322 71),(R Z4603 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z5860,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2093 57),(R Z7295 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3318⟩,⟨⟨(R u76 Z580 76),Z5237,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u90 Z1433 90),(R Z6792 u80 80),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7524,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3534⟩,⟨⟨(R u65 Z840 65),(R Z5516 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z6885,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7769,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5677 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1919,Z7100,Z1919,Z1919⟩,(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4703 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1316 90),Z6728,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7354,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z621,Z5283,Z621,Z621⟩,⟨(R Z1496 u125 125),Z6816,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7590,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3620⟩,⟨⟨(R u90 Z907 90),Z5564,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1726,Z6901,Z1726,Z1726⟩,⟨Z2668,Z7820,Z2668,Z2668⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4460,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5705 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7154,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3018⟩,⟨⟨(R u65 Z427 65),Z4982,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,Z6747,Z1352,Z1352⟩,⟨Z2209,(R Z7412 u80 80),Z2209,Z2209⟩,Z3427⟩,⟨⟨Z684,Z5439,Z684,Z684⟩,⟨Z1564,Z6841,Z1564,Z1564⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7630,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3689⟩,⟨⟨(R u20 Z972 20),Z5602,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1764 u100 100),Z6960,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u20 Z2685 20),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4092,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z995 20),Z5630,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1824,Z7016,Z1824,Z1824⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z296,(R Z4508 u100 100),Z296,Z296⟩,⟨(R u20 Z1193 20),(R Z5809 u115 115),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2023 71),Z7225,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R Z515 u12 12),Z5027,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,Z6773,Z1392,Z1392⟩,⟨Z2244,(R (R Z7469 u80 80) u104 104),Z2244,Z2244⟩,Z3505⟩,⟨⟨(R u71 Z745 71),Z5484,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1623,Z6868,Z1623,Z1623⟩,⟨(R u121 Z2542 121),(R Z7743 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,(R Z5661 u100 100),Z1072,Z1072⟩,⟨Z1842,Z7060,Z1842,Z1842⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z327 71),Z4636,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),Z6713,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2117 121),(R Z7300 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3324⟩,⟨⟨(R u76 Z587 76),Z5244,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1459,(R Z6801 u104 104),Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u61 61),Z7567,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3574⟩,⟨⟨(R u65 Z849 65),(R Z5521 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2618,(R Z7798 u104 104),Z2618,Z2618⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4403 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5683 u100 100),Z1107,Z1107⟩,⟨Z1923,Z7121,Z1923,Z1923⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),Z4724,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1325 90),Z6732,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2173,Z7360,Z2173,Z2173⟩,Z3378⟩,⟨⟨Z647,Z5308,Z647,Z647⟩,⟨(R u126 Z1530 126),Z6822,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7598,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3645⟩,⟨⟨(R Z913 u84 84),Z5584,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1743,Z6922,Z1743,Z1743⟩,⟨(R u20 Z2673 20),(R Z7834 u104 104),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R Z4470 u100 100),Z194,Z194⟩,⟨(R u7 Z1143 7),Z5730,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z7163 u104 104),Z1977,Z1977⟩,(R u57 Z3032 57)⟩,⟨⟨Z436,Z4987,Z436,Z436⟩,⟨Z1365,Z6751,Z1365,Z1365⟩,⟨Z2217,(R (R Z7418 u80 80) u104 104),Z2217,Z2217⟩,Z3443⟩,⟨⟨(R Z701 u80 80),(R Z5444 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1579 u63 63),Z6846,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2444 127),Z7646,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3694⟩,⟨⟨(R u20 Z976 20),Z5606,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1770,Z6964,Z1770,Z1770⟩,(R (R (R Z2715 u84 84) u100 100) u115 115),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R Z5643 u115 115),Z1038,Z1038⟩,⟨Z1828,Z7023,Z1828,Z1828⟩,Z2826⟩,⟨⟨(R u7 Z314 7),Z4544,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,Z5826,Z1206,Z1206⟩,⟨(R Z2052 u48 48),Z7255,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z523 76),Z5052,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u20 Z1412 20),(R Z6780 u80 80),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7494,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R Z5500 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R Z6875 u104 104),Z1643,Z1643⟩,⟨Z2560,Z7752,Z2560,Z2560⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5667 u100 100) u115 115),Z1076,Z1076⟩,⟨Z1893,(R Z7070 u80 80),Z1893,Z1893⟩,Z2884⟩,⟨⟨(R u71 Z331 71),(R Z4676 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6717,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2125 121),Z7325,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5250 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6808,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2323,Z7576,Z2323,Z2323⟩,Z3593⟩,⟨⟨(R u65 Z856 65),(R Z5526 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z6893,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,Z7806,Z2630,Z2630⟩,Z3801⟩⟩,⟨⟨⟨Z88,Z4414,Z88,Z88⟩,⟨Z1116,(R Z5694 u100 100),Z1116,Z1116⟩,⟨Z1931,(R Z7132 u104 104),Z1931,Z1931⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z387,(R Z4954 u100 100),Z387,Z387⟩,⟨(R (R u90 Z1336 90) u122 122),Z6738,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2187 u122 122),(R Z7378 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3386⟩,⟨⟨Z652,Z5427,Z652,Z652⟩,⟨(R u126 (R u90 Z1539 90) 126),Z6829,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,⟨Z2401,Z7606,Z2401,Z2401⟩,Z3653⟩,⟨⟨Z928,(R Z5590 u100 100),Z928,Z928⟩,⟨Z1756,(R Z6932 u80 80),Z1756,Z1756⟩,Z2677,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4475 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5750,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z7175,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4992 u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1374,Z6757,Z1374,Z1374⟩,⟨Z2224,(R Z7427 u80 80),Z2224,Z2224⟩,Z3451⟩,⟨⟨Z705,(R (R Z5449 u100 100) u115 115),Z705,Z705⟩,⟨(R u127 Z1586 127),(R Z6851 u104 104),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z7668 u104 104),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3710⟩,⟨⟨(R u20 Z980 20),(R Z5612 u115 115),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1790,Z6972,Z1790,Z1790⟩,Z2719,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z985 20),Z5619,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6993,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z247,(R Z4492 u100 100),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5781 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z7199 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4998 u100 100),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1384,Z6763,Z1384,Z1384⟩,⟨Z2234,(R Z7447 u80 80),Z2234,Z2234⟩,Z3471⟩,⟨⟨(R u7 Z716 7),Z5462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),Z6861,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2509 57),(R Z7707 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4208 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R Z5653 u100 100),Z1051,Z1051⟩,⟨Z1833,Z7046,Z1833,Z1833⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,(R Z5855 u115 115),Z1223,Z1223⟩,⟨Z2083,(R Z7285 u104 104),Z2083,Z2083⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z574 76),(R Z5223 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,(R (R Z6788 u80 80) u104 104),Z1427,Z1427⟩,⟨(R u112 (R u76 Z2275 76) 112),Z7515,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3528⟩,⟨⟨(R u1 Z817 1),(R Z5509 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6882,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2590,Z7764,Z2590,Z2590⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5674 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1903,Z7088,Z1903,Z1903⟩,Z2911⟩,⟨⟨(R u7 Z336 7),(R Z4699 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z6724,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7338 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3353⟩,⟨⟨Z609,(R Z5256 u100 100),Z609,Z609⟩,⟨Z1485,(R Z6813 u104 104),Z1485,Z1485⟩,⟨(R Z2345 u125 125),(R Z7583 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3610⟩,⟨⟨(R u90 Z895 90),Z5540,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1718,Z6898,Z1718,Z1718⟩,⟨Z2638,Z7815,Z2638,Z2638⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4452 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5700 u100 100) u115 115),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1957,Z7150,Z1957,Z1957⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),(R Z4979 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z6743 u104 104),Z1341,Z1341⟩,⟨Z2198,(R Z7400 u80 80),Z2198,Z2198⟩,Z3422⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5434,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z6837,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7616,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3670⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5596 u100 100),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R Z1761 u100 100),(R Z6938 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u20 Z2682 20),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4080,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z989 20),Z5623,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1821,Z7009,Z1821,Z1821⟩,Z2764⟩,⟨⟨Z270,(R Z4502 u100 100),Z270,Z270⟩,⟨(R u71 Z1174 71),Z5794,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z7220,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u90 Z486 90),Z5010,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1389,Z6769,Z1389,Z1389⟩,⟨Z2238,(R Z7461 u80 80),Z2238,Z2238⟩,Z3477⟩,⟨⟨(R u7 Z723 7),(R Z5476 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1612,Z6865,Z1612,Z1612⟩,⟨(R u57 Z2522 57),(R Z7725 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4236 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R (R Z5658 u100 100) u115 115),Z1064,Z1064⟩,⟨Z1837,Z7056,Z1837,Z1837⟩,Z2855⟩,⟨⟨(R u71 Z324 71),Z4614,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),(R Z5864 u115 115),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2095 57),(R Z7297 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨(R u76 Z581 76),Z5238,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6793,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2295,(R Z7526 u104 104),Z2295,Z2295⟩,Z3545⟩,⟨⟨(R u65 Z843 65),Z5517,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z6886 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7774,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5678 u100 100),Z1103,Z1103⟩,⟨Z1920,(R Z7102 u104 104),Z1920,Z1920⟩,(R (R (R Z2930 u104 104) u118 118) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4704 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1319 90),Z6729,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7355,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z625,Z5290,Z625,Z625⟩,⟨(R Z1497 u125 125),Z6817,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2380 126),Z7591,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3635⟩,⟨⟨(R u90 Z908 90),Z5575,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1729,Z6918,Z1729,Z1729⟩,⟨Z2669,(R Z7823 u104 104),Z2669,Z2669⟩,Z3824⟩⟩,⟨⟨⟨Z141,Z4462,Z141,Z141⟩,⟨(R u7 Z1137 7),Z5714,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7156,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),Z4983,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z6748,Z1358,Z1358⟩,⟨Z2210,(R Z7415 u80 80),Z2210,Z2210⟩,Z3428⟩,⟨⟨Z686,Z5440,Z686,Z686⟩,⟨Z1574,Z6842,Z1574,Z1574⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7632,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3690⟩,⟨⟨(R u20 Z973 20),(R Z5603 u115 115),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1765,Z6961,Z1765,Z1765⟩,(R u20 Z2686 20),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4108,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z5639,Z1023,Z1023⟩,⟨Z1825,(R Z7017 u104 104),Z1825,Z1825⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z297,Z4524,Z297,Z297⟩,⟨(R u20 Z1195 20),Z5811,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2024 u104 104),Z7226,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z518 u12 12),Z5034,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1394,(R Z6774 u104 104),Z1394,Z1394⟩,⟨Z2245,(R Z7472 u80 80),Z2245,Z2245⟩,Z3512⟩,⟨⟨(R u71 Z746 71),Z5486,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,(R Z6869 u104 104),Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z7746,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4322 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1073,(R Z5663 u100 100),Z1073,Z1073⟩,⟨Z1871,Z7061,Z1871,Z1871⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z328 71),Z4640,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z6714,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z7322,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u76 Z588 76),Z5245,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1461,Z6804,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z7568,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u65 Z851 65),(R Z5522 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z6890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z7799,Z2619,Z2619⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4404 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5684 u100 100),Z1108,Z1108⟩,⟨Z1924,(R Z7123 u104 104),Z1924,Z1924⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z363 71),(R Z4925 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1326 90),(R Z6733 u80 80),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2177,Z7370,Z2177,Z2177⟩,Z3382⟩,⟨⟨Z649,Z5310,Z649,Z649⟩,⟨(R u126 (R u90 Z1533 90) 126),(R Z6824 u104 104),(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7599,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3647⟩,⟨⟨(R u20 Z919 20),(R Z5587 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1744,Z6923,Z1744,Z1744⟩,⟨Z2674,(R Z7836 u104 104),Z2674,Z2674⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4472 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5741,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R Z7165 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,Z4988,Z440,Z440⟩,⟨Z1369,Z6753,Z1369,Z1369⟩,⟨Z2220,(R Z7420 u80 80),Z2220,Z2220⟩,Z3445⟩,⟨⟨(R Z702 u80 80),(R Z5445 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1580,Z6847,Z1580,Z1580⟩,⟨(R u127 Z2446 127),(R Z7647 u104 104),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3696⟩,⟨⟨(R u20 Z977 20),Z5608,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1773,Z6965,Z1773,Z1773⟩,(R (R (R Z2716 u84 84) u100 100) u115 115),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4194,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R Z5644 u115 115),Z1041,Z1041⟩,⟨Z1829,Z7026,Z1829,Z1829⟩,Z2829⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z5830 u115 115),Z1210,Z1210⟩,⟨Z2053,Z7265,Z2053,Z2053⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z525 76),Z5054,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u90 Z1421 90),(R Z6782 u80 80),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2269 112),(R Z7496 u104 104),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3521⟩,⟨⟨(R Z779 u12 12),(R Z5501 u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1654 u128 128),(R Z6876 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7754 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4340,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5668 u100 100),Z1077,Z1077⟩,⟨Z1894,(R Z7072 u80 80),Z1894,Z1894⟩,Z2888⟩,⟨⟨(R u71 Z332 71),Z4684,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6718,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2126 121),Z7326,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5252 u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6809,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2332,Z7578,Z2332,Z2332⟩,Z3594⟩,⟨⟨Z859,(R (R Z5527 u100 100) u115 115),Z859,Z859⟩,⟨(R u65 Z1703 65),Z6894,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7808 u104 104),Z2632,Z2632⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4416,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5695 u100 100),Z1119,Z1119⟩,⟨Z1937,Z7135,Z1937,Z1937⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z389 1),Z4955,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1337 90) u122 122),Z6739,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2188 u122 122),Z7386,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3388⟩,⟨⟨Z653,Z5429,Z653,Z653⟩,⟨(R u126 Z1541 126),Z6830,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u48 48),(R Z7607 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3656⟩,⟨⟨Z943,(R Z5592 u100 100),Z943,Z943⟩,⟨Z1757,(R Z6933 u80 80),Z1757,Z1757⟩,Z2678,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4476 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5757,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z7179,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z462 u12 12),(R Z4993 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,Z6758,Z1375,Z1375⟩,⟨Z2226,(R Z7437 u80 80),Z2226,Z2226⟩,Z3454⟩,⟨⟨(R u7 Z707 7),(R Z5450 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1588 127),Z6856,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z7671,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,Z3712⟩,⟨⟨(R u20 Z981 20),Z5613,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1791,Z6976,Z1791,Z1791⟩,Z2735,(R Z3955 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4068,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z986 20),(R Z5620 u115 115),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1817 u115 115),Z6995,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2757⟩,⟨⟨Z267,(R (R Z4495 u100 100) u115 115),Z267,Z267⟩,⟨(R u71 Z1169 71),Z5783,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z7210 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u76 Z479 76),(R Z4999 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1385,(R Z6764 u80 80),Z1385,Z1385⟩,⟨Z2235,(R (R Z7448 u80 80) u104 104),Z2235,Z2235⟩,Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5468 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1598 127),Z6862,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2512 57),(R Z7713 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,(R Z5654 u100 100),Z1053,Z1053⟩,⟨Z1834,(R Z7048 u104 104),Z1834,Z1834⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z320 71),Z4600,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z5857,Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R Z7293 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u76 Z575 76),Z5233,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),(R Z6790 u80 80),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),(R Z7517 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3530⟩,⟨⟨(R u1 Z823 1),Z5510,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z6883,Z1659,Z1659⟩,⟨Z2596,Z7766,Z2596,Z2596⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5675 u100 100) u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1905,(R Z7090 u104 104),Z1905,Z1905⟩,(R (R (R Z2925 u104 104) u118 118) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4700 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z6725,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7346,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3355⟩,⟨⟨Z615,Z5266,Z615,Z615⟩,⟨Z1487,Z6814,Z1487,Z1487⟩,⟨(R Z2346 u125 125),Z7586,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨Z897,Z5549,Z897,Z897⟩,⟨Z1723,Z6899,Z1723,Z1723⟩,⟨Z2666,Z7817,Z2666,Z2666⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4453,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5702 u100 100),Z1129,Z1129⟩,⟨Z1968,Z7152,Z1968,Z1968⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),Z4980,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z6745,Z1346,Z1346⟩,⟨Z2204,(R Z7404 u80 80),Z2204,Z2204⟩,Z3424⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5437,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,Z6839,Z1553,Z1553⟩,⟨(R u112 Z2431 112),Z7621,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3675⟩,⟨⟨(R Z969 u115 115),Z5598,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1762 u100 100),(R Z6939 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2683,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4082,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z990 20),Z5626,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1822,(R Z7011 u104 104),Z1822,Z1822⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z294,(R Z4504 u100 100),Z294,Z294⟩,⟨(R u71 Z1175 71),Z5805,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z7221,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z493,Z5019,Z493,Z493⟩,⟨Z1390,Z6771,Z1390,Z1390⟩,⟨Z2240,(R (R Z7463 u80 80) u104 104),Z2240,Z2240⟩,Z3501⟩,⟨⟨(R u7 Z725 7),Z5477,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z6866,Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z7741,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1067,(R Z5659 u100 100),Z1067,Z1067⟩,⟨Z1838,Z7058,Z1838,Z1838⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z325 71),Z4616,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R Z5866 u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2102 57),(R Z7298 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3321⟩,⟨⟨(R u76 Z582 76),Z5241,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),Z6795,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2310,Z7529,Z2310,Z2310⟩,Z3550⟩,⟨⟨(R u65 Z845 65),Z5518,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z6887,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7777 u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4376 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,(R Z5681 u100 100),Z1104,Z1104⟩,⟨Z1921,Z7105,Z1921,Z1921⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),Z4712,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1320 90),Z6730,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2164,Z7356,Z2164,Z2164⟩,Z3375⟩,⟨⟨Z644,Z5301,Z644,Z644⟩,⟨(R Z1498 u125 125),Z6819,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2382 126),(R Z7592 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3642⟩,⟨⟨Z909,(R Z5579 u115 115),Z909,Z909⟩,⟨Z1731,Z6919,Z1731,Z1731⟩,⟨(R u20 Z2670 20),(R Z7825 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3825⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4464,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),Z5715,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u118 118),Z7157,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),Z4985,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,(R Z6749 u80 80),Z1359,Z1359⟩,⟨Z2212,(R Z7416 u80 80),Z2212,Z2212⟩,Z3430⟩,⟨⟨(R Z699 u80 80),Z5441,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1577 u63 63),(R Z6843 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2439 127),Z7633,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3691⟩,⟨⟨(R u20 Z974 20),Z5604,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1767,Z6962,Z1767,Z1767⟩,(R (R Z2713 u100 100) u115 115),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4112,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,Z5640,Z1030,Z1030⟩,⟨Z1826,Z7018,Z1826,Z1826⟩,(R Z2771 u125 125)⟩,⟨⟨Z298,(R Z4535 u115 115),Z298,Z298⟩,⟨Z1197,Z5812,Z1197,Z1197⟩,⟨Z2042,Z7241,Z2042,Z2042⟩,(R u127 Z3255 127)⟩,⟨⟨Z519,Z5045,Z519,Z519⟩,⟨(R u20 Z1399 20),Z6778,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2250,Z7490,Z2250,Z2250⟩,Z3515⟩,⟨⟨(R u71 Z748 71),Z5497,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,Z6872,Z1634,Z1634⟩,⟨(R u121 Z2551 121),Z7747,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4326,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,(R Z5664 u100 100),Z1074,Z1074⟩,⟨Z1873,(R Z7068 u80 80),Z1873,Z1873⟩,(R Z2874 u115 115)⟩,⟨⟨(R u71 Z329 71),Z4642,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z6715,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z7323,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3327⟩,⟨⟨(R u76 Z592 76),(R Z5247 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1464,Z6806,Z1464,Z1464⟩,⟨(R (R Z2319 u46 46) u61 61),Z7569,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u65 Z853 65),(R Z5523 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z6891,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,Z7801,Z2620,Z2620⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4408,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R Z5685 u100 100),Z1113,Z1113⟩,⟨Z1925,Z7126,Z1925,Z1925⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z366 71),Z4935,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1328 90),Z6735,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2180,(R Z7372 u104 104),Z2180,Z2180⟩,Z3384⟩,⟨⟨Z650,Z5418,Z650,Z650⟩,⟨(R u126 Z1535 126),Z6827,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z7603,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩,⟨⟨(R u20 Z922 20),(R Z5588 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1746,Z6924,Z1746,Z1746⟩,⟨(R u20 Z2675 20),(R Z7844 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4473 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5745 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z7166 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z447,Z4989,Z447,Z447⟩,⟨Z1372,Z6754,Z1372,Z1372⟩,⟨Z2222,(R Z7421 u80 80),Z2222,Z2222⟩,Z3446⟩,⟨⟨Z703,(R Z5446 u100 100),Z703,Z703⟩,⟨Z1582,Z6848,Z1582,Z1582⟩,⟨(R u112 Z2481 112),Z7650,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3707⟩,⟨⟨(R u20 Z978 20),Z5609,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1787,(R Z6966 u104 104),Z1787,Z1787⟩,(R (R (R Z2717 u84 84) u100 100) u115 115),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5645 u115 115),Z1044,Z1044⟩,⟨Z1830,(R Z7030 u104 104),Z1830,Z1830⟩,Z2838⟩,⟨⟨(R u7 Z316 7),(R Z4570 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5833,Z1212,Z1212⟩,⟨(R Z2054 u48 48),(R Z7267 u104 104),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z526 76),Z5209,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6783 u80 80),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2271,Z7499,Z2271,Z2271⟩,Z3522⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5503,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6877 u104 104),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7757,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4348,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z5669 u100 100),Z1079,Z1079⟩,⟨Z1895,(R Z7073 u80 80),Z1895,Z1895⟩,Z2897⟩,⟨⟨(R u71 Z333 71),Z4688,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6720,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2128 121),(R Z7327 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5253 u100 100) u115 115),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6810,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z7579,Z2336,Z2336⟩,Z3595⟩,⟨⟨Z864,(R Z5528 u100 100),Z864,Z864⟩,⟨(R u65 Z1704 65),Z6895,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z7809 u104 104),Z2634,Z2634⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4422 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5696 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7138,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z392 1),Z4962,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6740,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2189,(R Z7390 u104 104),Z2189,Z2189⟩,Z3390⟩,⟨⟨Z654,(R Z5431 u100 100),Z654,Z654⟩,⟨(R u126 Z1542 126),Z6831,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7610,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3661⟩,⟨⟨(R Z964 u84 84),(R (R Z5593 u100 100) u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1758,(R Z6934 u80 80),Z1758,Z1758⟩,(R u20 Z2679 20),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z5759,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R Z7189 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4994 u100 100),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1376,(R Z6759 u104 104),Z1376,Z1376⟩,⟨Z2228,(R Z7442 u80 80),Z2228,Z2228⟩,Z3458⟩,⟨⟨(R u7 Z710 7),(R Z5451 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1589 127),Z6857,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z7672,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,Z3713⟩,⟨⟨(R u20 Z982 20),Z5614,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1813 u100 100),Z6980,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2740 u54 54) u61 61),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4074 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z987 20),Z5621,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1819,(R Z6996 u104 104),Z1819,Z1819⟩,Z2758⟩,⟨⟨Z268,(R (R Z4496 u100 100) u115 115),Z268,Z268⟩,⟨(R u71 Z1171 71),Z5784,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z7215,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3117⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5000 u100 100),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1387,Z6766,Z1387,Z1387⟩,⟨Z2236,(R Z7451 u80 80),Z2236,Z2236⟩,Z3473⟩,⟨⟨(R u7 Z720 7),Z5469,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z6863,Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z7716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R Z5655 u100 100),Z1056,Z1056⟩,⟨Z1835,Z7054,Z1835,Z1835⟩,(R u127 Z2853 127)⟩,⟨⟨(R u71 Z321 71),(R Z4602 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,Z5858,Z1228,Z1228⟩,⟨(R u57 Z2089 57),(R Z7294 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u76 Z576 76),(R Z5235 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z6791 u80 80),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z7520,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3531⟩,⟨⟨Z833,Z5515,Z833,Z833⟩,⟨(R u1 Z1663 1),Z6884,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7768,Z2602,Z2602⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4360,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5676 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1909,Z7096,Z1909,Z1909⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4702 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1315 90),(R Z6726 u104 104),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2160 u58 58),Z7351,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3359⟩,⟨⟨Z620,Z5275,Z620,Z620⟩,⟨(R Z1495 u125 125),Z6815,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2347 u125 125),Z7589,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨(R u90 Z899 90),Z5557,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1724,Z6900,Z1724,Z1724⟩,⟨Z2667,(R Z7818 u104 104),Z2667,Z2667⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4455,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5703 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7153 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4981,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,Z6746,Z1349,Z1349⟩,⟨Z2207,(R Z7411 u80 80),Z2207,Z2207⟩,Z3425⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5438 u115 115),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,Z6840,Z1554,Z1554⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7625 u104 104),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3677⟩,⟨⟨(R u20 Z971 20),Z5599,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1763,Z6957,Z1763,Z1763⟩,(R u20 Z2684 20),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4086,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z992 20),Z5629,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1823,Z7014,Z1823,Z1823⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z295,(R Z4506 u100 100),Z295,Z295⟩,⟨Z1182,(R Z5808 u115 115),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R Z7222 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z514 u12 12),Z5021,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,Z6772,Z1391,Z1391⟩,⟨Z2242,(R Z7466 u80 80),Z2242,Z2242⟩,Z3503⟩,⟨⟨(R u71 Z742 71),Z5479,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1616 64),Z6867,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2541 121),Z7742,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R Z5660 u100 100),Z1070,Z1070⟩,⟨Z1839,Z7059,Z1839,Z1839⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z326 71),(R Z4631 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),Z5869,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2115 121),(R Z7299 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323⟩,⟨⟨(R u76 Z586 76),(R Z5242 u115 115),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1447,Z6796,Z1447,Z1447⟩,⟨Z2313,(R Z7547 u104 104),Z2313,Z2313⟩,Z3572⟩,⟨⟨(R u65 Z847 65),Z5519,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7797,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4380,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5682 u100 100) u115 115),Z1105,Z1105⟩,⟨Z1922,Z7118,Z1922,Z1922⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z344 7),Z4716,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),Z6731,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2171,(R Z7357 u104 104),Z2171,Z2171⟩,Z3376⟩,⟨⟨Z646,(R Z5305 u115 115),Z646,Z646⟩,⟨(R Z1499 u125 125),Z6821,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7595,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3644⟩,⟨⟨(R u90 Z910 90),Z5582,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1735,Z6920,Z1735,Z1735⟩,⟨Z2672,Z7828,Z2672,Z2672⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4469 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z5723,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7158 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),(R Z4986 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,Z6750,Z1363,Z1363⟩,⟨Z2213,(R Z7417 u80 80),Z2213,Z2213⟩,Z3441⟩,⟨⟨(R Z700 u80 80),(R Z5443 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1578 u63 63),Z6845,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2440,Z7641,Z2440,Z2440⟩,Z3692⟩,⟨⟨(R u20 Z975 20),Z5605,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1768,Z6963,Z1768,Z1768⟩,(R (R Z2714 u84 84) u115 115),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5641,Z1032,Z1032⟩,⟨Z1827,(R Z7022 u104 104),Z1827,Z1827⟩,Z2825⟩,⟨⟨(R u7 Z305 7),Z4540,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1200 20),Z5814,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2049,Z7249,Z2049,Z2049⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z522 76),(R Z5049 u115 115),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u20 Z1403 20),(R Z6779 u80 80),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2256,Z7491,Z2256,Z2256⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R Z5499 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,(R Z6874 u104 104),Z1637,Z1637⟩,⟨(R Z2556 u115 115),(R Z7749 u104 104),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3752⟩⟩,⟨⟨⟨Z35,Z4328,Z35,Z35⟩,⟨Z1075,(R Z5666 u100 100),Z1075,Z1075⟩,⟨Z1879,(R Z7069 u80 80),Z1879,Z1879⟩,Z2878⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6716 u80 80),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2123 121),Z7324,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3328⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5248 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6807,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7570,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u65 Z854 65),(R Z5524 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z6892,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z7803 u104 104),Z2623,Z2623⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4412,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5693 u100 100) u115 115),Z1114,Z1114⟩,⟨Z1928,Z7130,Z1928,Z1928⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4953,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u90 Z1331 90),Z6737,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2185 u122 122),Z7375,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3385⟩,⟨⟨Z651,(R Z5419 u100 100),Z651,Z651⟩,⟨(R u126 Z1536 126),Z6828,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2394 126),Z7605,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3651⟩,⟨⟨(R u20 Z926 20),(R Z5589 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1755,Z6925,Z1755,Z1755⟩,⟨(R u20 Z2676 20),(R Z7846 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4474 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5748,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z7173 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z458,(R Z4991 u100 100),Z458,Z458⟩,⟨Z1373,Z6756,Z1373,Z1373⟩,⟨Z2223,(R Z7422 u80 80),Z2223,Z2223⟩,Z3449⟩,⟨⟨(R Z704 u80 80),(R Z5448 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u127 Z1583 127),Z6849,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z7665,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3708⟩,⟨⟨(R u20 Z979 20),Z5611,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1788,Z6969,Z1788,Z1788⟩,(R (R Z2718 u84 84) u100 100),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5648,Z1046,Z1046⟩,⟨Z1831,Z7032,Z1831,Z1831⟩,Z2848⟩,⟨⟨(R u7 Z317 7),(R Z4571 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,Z5835,Z1217,Z1217⟩,⟨(R Z2055 u48 48),Z7270,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z529 76),(R Z5210 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 Z1424 90),(R Z6785 u80 80),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2272 76),Z7510,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3524⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5504,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6879,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7761 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4350 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R Z5670 u100 100),Z1082,Z1082⟩,⟨Z1897,(R Z7074 u80 80),Z1897,Z1897⟩,(R u64 Z2898 64)⟩,⟨⟨Z334,(R Z4695 u115 115),Z334,Z334⟩,⟨(R u121 Z1274 121),Z6721,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2131,Z7330,Z2131,Z2131⟩,Z3341⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5254 u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1475,Z6811,Z1475,Z1475⟩,⟨(R Z2342 u125 125),Z7581,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3596⟩,⟨⟨(R u20 Z865 20),(R Z5529 u100 100),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1712,(R Z6896 u104 104),Z1712,Z1712⟩,⟨Z2635,(R Z7810 u104 104),Z2635,Z2635⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4435,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5698 u100 100) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7145,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),Z4964,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u90 Z1339 90) u122 122),Z6741,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2194,Z7396,Z2194,Z2194⟩,Z3413⟩,⟨⟨Z657,Z5432,Z657,Z657⟩,⟨(R u126 (R u90 Z1544 90) 126),Z6833,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7612,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3663⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5594 u100 100),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1759 u100 100),(R Z6936 u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2680,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4480 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5766,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z7193 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4996 u100 100),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1379,Z6761,Z1379,Z1379⟩,⟨Z2232,(R Z7445 u80 80),Z2232,Z2232⟩,Z3469⟩,⟨⟨(R u7 Z713 7),(R Z5452 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1592 127),(R Z6858 u104 104),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z7695,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,Z3715⟩,⟨⟨(R u20 Z983 20),Z5615,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6982,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R (R Z2741 u54 54) u61 61),Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23437 ok23437)
