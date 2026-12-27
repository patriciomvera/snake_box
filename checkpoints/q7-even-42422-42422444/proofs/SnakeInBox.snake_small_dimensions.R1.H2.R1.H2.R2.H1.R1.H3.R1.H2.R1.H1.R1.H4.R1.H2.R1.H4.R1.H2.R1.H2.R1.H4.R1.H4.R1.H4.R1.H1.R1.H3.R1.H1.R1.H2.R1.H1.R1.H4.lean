import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14362001448) (lf 90117) (lf 90117)) (node (lf 1053944578930204834) (lf 1116991671688233012) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121509793849541) (lf 1130514568150859812) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 7305739406784581795878) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 125358687682646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 981894676372734024) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 6124985639985762959368) (lf 118211661586583) (lf 118211661586583)) (lf 1729451534196801632)) (node (node (lf 117659959222418) (lf 837764092583575592) (lf 117659959222418) (lf 117659959222418)) (node (lf 69823216705567) (lf 117656200675414) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967062742) (lf 7969660049559096819724) (lf 14967062742) (lf 14967062742)) (lf 3178801)) (node (node (lf 12013854883) (lf 6715425585324827770924) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 1103463281961631756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 6494001593950499291158) (lf 62129454227529) (lf 62129454227529)) (lf 3375461))) (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 918834385984782390) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174915785) (lf 1130512369530224682) (lf 16174915785) (lf 16174915785)) (node (lf 2007253) (lf 8781650069469870669862) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 16643981408) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 9150666034429723279432) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 6125057697579801018376) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 981886983818403986) (lf 900819985864507432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685025441) (lf 1080983765792981082) (lf 12685025441) (lf 12685025441)) (node (lf 15369789603) (lf 7969732107153134878732) (lf 15369789603) (lf 15369789603)) (lf 3522875)) (node (node (lf 1026919682631049378) (lf 8486403088396713525292) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200121538) (lf 1130494775867523092) (lf 126458200121538) (lf 126458200121538)) (node (lf 1630363545429098538) (lf 7969714100451206758426) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 119858981978166) (lf 13221568645) (lf 13221568645)) (node (lf 1958079) (lf 8634112154473037873206) (lf 1958079) (lf 1958079)) (node (lf 14430134419) (lf 1130534360702631992) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8191246182614638837816) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 954848888546983964) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 9150621000632472748108) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558297154224275482) (lf 7010555456314998652936) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391)) (node (node (lf 103914654638229) (lf 963886874261880872) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 136347898544224) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 7231817312605183361044) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260743)) (node (node (lf 57727112241189) (lf 1035922479141093420) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 1130514567211335702) (lf 13490512009) (lf 13490512009)) (node (lf 15906676941) (lf 999887085186564128) (lf 15906676941) (lf 15906676941)) (lf 3178881))) (node (node (node (lf 79791760605864921497911300) (lf 136352864600136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282405043) (lf 8634112156672061128762) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1130525565817438282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007229) (lf 972885278631592004) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 954848889352650780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 8486529211176512684116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 891787499989942280) (lf 14832853149) (lf 14832853149)) (lf 3277089)) (node (node (lf 6375596059) (lf 131948912312360) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1130485978969063432) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 7305658332095684329492) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490133)) (node (node (lf 57728185999369) (lf 900818889976905780) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410282221763) (lf 1130493677161185312) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194347) (lf 8191237164420267802660) (lf 16175194347) (lf 16175194347)) (lf 109961632350236)))) (node (node (node (node (lf 155655) (lf 15435874344) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 8634112153373526245428) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 1103483074916057126) (lf 15906480325) (lf 15906480325)) (node (lf 2023651) (lf 828753597881057318) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136196747268) (lf 136353804124246) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857885867424759972) (lf 1080973869248675912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 8191020976244990836744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)) (node (node (lf 50031738740763) (lf 94564442800168) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696719070832541726) (lf 1026940568519573594) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6510338137) (lf 5682272791614206427148) (lf 6510338137) (lf 6510338137)) (lf 3375413)) (node (node (lf 1351717) (lf 810742497369554988) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1130493675819008012) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139051561) (lf 8191183113528157863958) (lf 57731139051561) (lf 57731139051561)) (lf 3506533))) (node (node (node (lf 872488965) (lf 109963242962996) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 954863185017077814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1966284) (lf 138000118644778) (lf 1966284) (lf 1966284)) (node (lf 8523800679) (lf 999892582744703018) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 131956697071716) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 954875279644983372) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 7969732104954111623176) (lf 119311441764553) (lf 119311441764553)) (lf 3260685)) (node (node (lf 18143888236557) (lf 981886979388424232) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222547104) (lf 1080989262411497568) (lf 104466222547104) (lf 104466222547104)) (node (lf 15772442787) (lf 747674510937079820) (lf 15772442787) (lf 15772442787)) (lf 3277119)) (node (node (lf 1026919682631049348) (lf 7896161321232462676012) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 40136939708425) (lf 1130507970007253012) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498250) (lf 7231952423892539605018) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 128655075131446) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227708629008) (lf 1116992771602710582) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 48933972254741) (lf 1130525565012131902) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 972878681561825336) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1220629) (lf 7527046286976412385308) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1117004866230616140) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 792708308187611144) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 103914386137229) (lf 1117009263874179112) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 9150639028225121796196) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 31338833174537) (lf 9150611975841031946284) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 1130493676758532122) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999)) (lf 1032199))) (node (node (node (lf 13422895236) (lf 126457528238156) (lf 13422895236) (lf 13422895236)) (node (lf 12550856883) (lf 1116994970625966138) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 138003608305758) (lf 52232775721031) (lf 52232775721031)) (node (lf 1126034063100707004) (lf 999910174930747466) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 954862087519248516) (lf 8634058096983858167836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548475) (lf 1053958869493825620) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 1297054836638056464) (lf 1080989262411497512) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840344261) (lf 1130494775062216712) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 6494019607249497178132) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178841)) (node (node (lf 58826892337187) (lf 918833288486420532) (lf 58826892337187) (lf 58826892337187)) (node (lf 128657491853515) (lf 1130507970812559392) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129856913457) (lf 8191264186018032074788) (lf 62129856913457) (lf 62129856913457)) (lf 125354795368476)))) (node (node (node (node (lf 286739) (lf 1032232) (lf 286739) (lf 286739)) (node (lf 1351106279510409228) (lf 1116991672091082804) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 1130512369261789222) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 7305793449980110340134) (lf 2056403) (lf 2056403))) (node (node (lf 112160656171140) (lf 126458467762266) (lf 112160656171140) (lf 112160656171140)) (node (lf 1499191) (lf 8855464086054305038408) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 6493929528659879837704) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 1116987273641295912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325111) (lf 1117012562409160794) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 7231817308207136849932) (lf 1859683) (lf 1859683)) (lf 3506485)) (node (node (lf 55528894308389) (lf 819749696624312364) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 1130507969470382092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 8191210135125922136086) (lf 66527500509225) (lf 66527500509225)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 126455917625396) (lf 1409392645) (lf 1409392645)) (node (lf 1450151) (lf 8634058111277509328950) (lf 1450151) (lf 1450151)) (node (lf 6107603027) (lf 1130512369932877872) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 891809490222497840) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 15436071014) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1026932871938179148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117012018962530504) (lf 6789149491433807593480) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244303)) (node (node (lf 1279038238836817932) (lf 109957605818408) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 1080990361923141728) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 792710507210866700) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178821)) (node (node (lf 10847144904496058220550) (lf 963864884700430380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57730333745221) (lf 1130534358286712852) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444022773874507946) (lf 738678306798600224) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3539315))) (node (node (node (lf 188423) (lf 12483035194) (lf 188423) (lf 188423)) (node (lf 1450157) (lf 8043735281518988918842) (lf 1450157) (lf 1450157)) (node (lf 1531272257522401300) (lf 1130514570298343492) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905573990584) (lf 882809987549134910) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 99516339626131) (lf 774704906270769180) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 981901273442500692) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 828737105206640648) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 8117414155484147122316) (lf 1117010363385823272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505183301) (lf 1117018060370149476) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 6125057704176870785044) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 26940786647049) (lf 1035922480751755308) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829174317131) (lf 1130504671874973722) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574823) (lf 7305703376888051138596) (lf 69826572574823) (lf 69826572574823)) (lf 954873077803057159))) (node (node (node (lf 13422895236) (lf 125358553464916) (lf 13422895236) (lf 13422895236)) (node (lf 12550824083) (lf 8412670170690432434248) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 5682227753418909384712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826438225983)) (node (node (lf 10256777031044682629126) (lf 1116978477548699676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548469) (lf 8412697199984778100822) (lf 1548469) (lf 1548469)) (node (lf 69825498701911) (lf 6124985642184786214924) (lf 69825498701911) (lf 69825498701911)) (lf 3457321)) (node (node (lf 1335331) (lf 1080990361923141672) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1130507969201946632) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 855765300040679444) (lf 57731273498697) (lf 57731273498697)) (lf 3440987)) (node (node (lf 10994736881380184383498) (lf 963869282746941492) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 42336231399437) (lf 1130534359092019232) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177905) (lf 6789194543922755797030) (lf 16175177905) (lf 16175177905)) (lf 10470015004)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 8633913996089433210934) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 891803992664358950) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 15301640288) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 9150620998433449492552) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 6125039683181291503624) (lf 66526963769431) (lf 66526963769431)) (lf 3211529)) (node (node (lf 120409073868947) (lf 1035926877187244072) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308705) (lf 8855473103149164445786) (lf 12819308705) (lf 12819308705)) (node (lf 7181492323) (lf 6125039685380314759180) (lf 7181492323) (lf 7181492323)) (lf 3424567)) (node (node (lf 125906229502117) (lf 8043618180232095678508) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661167575234) (lf 1130534357749841932) (lf 117661167575234) (lf 117661167575234)) (node (lf 108807751488355205353373736) (lf 6051252716781923729434) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (node (lf 1564843) (lf 1053942375477149750) (lf 1564843) (lf 1564843)) (node (lf 14295916739) (lf 138000521297968) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7453367412465659838520) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 16107159664) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1117004865827766348) (lf 1515577) (lf 1515577)) (node (lf 136354006204616) (lf 7969741112153366380552) (lf 136354006204616) (lf 136354006204616)) (lf 3178773)) (node (node (lf 121506840682651) (lf 1080973869248479272) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 1117021358502264928) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727093284) (lf 8191029990041315360788) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342661)) (node (node (lf 126456052375714) (lf 981879283209945132) (lf 126456052375714) (lf 126456052375714)) (node (lf 13490512069) (lf 1130496975025029142) (lf 13490512069) (lf 13490512069)) (node (lf 15906726061) (lf 747685506053357600) (lf 15906726061) (lf 15906726061)) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 12483280954) (lf 40134925950981) (lf 40134925950981)) (node (lf 1466419) (lf 981886981804605498) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1130514570432561222) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 8191327250706466537534) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 810733703289798684) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 1053958868151566420) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 7305793433487435923464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522845)) (node (node (lf 4228128799) (lf 119855223881768) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1117021358905032810) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 8191093040436098662420) (lf 127008828350631) (lf 127008828350631)) (lf 3539277)) (node (node (lf 57727112224777) (lf 1080958477025542188) (lf 57727112224777) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 1130514567479771162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666995278) (lf 7969849213937586257956) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 126452293746699))) (node (node (node (lf 614411) (lf 136353669906516) (lf 614411) (lf 614411)) (node (lf 1387139475112869908) (lf 8043744296414825070664) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881943) (lf 630578721601978376) (lf 122610110881943) (lf 122610110881943)) (lf 1040481)) (node (node (lf 12215050386) (lf 1053928083168247836) (lf 12215050386) (lf 12215050386)) (node (lf 12685058205) (lf 1026938369496318038) (lf 12685058205) (lf 12685058205)) (node (lf 105784551419033653416149022) (lf 7010429357724455305228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260715)) (node (node (lf 11208532131) (lf 128651317035048) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 1130522262853320712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 1071938082557460500) (lf 66527500755017) (lf 66527500755017)) (lf 3211615)) (node (node (lf 15772000427) (lf 981883683269722164) (lf 15772000427) (lf 15772000427)) (node (lf 13758980293) (lf 1130504672546062372) (lf 13758980293) (lf 13758980293)) (node (lf 679987) (lf 8191147093527231856678) (lf 679987) (lf 679987)) (lf 12482723880))))) (node (node (node (node (node (lf 155653) (lf 14630469672) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 98964503003188) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130534359360454692) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 7453313359374526644262) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 126458199326806) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 981894678385999944) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 6493920521460625080328) (lf 122609976533143) (lf 122609976533143)) (lf 3162371)) (node (node (lf 1269787) (lf 900814488306286632) (lf 1269787) (lf 1269787)) (node (lf 1432179320012849182) (lf 1026938371241181270) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1827034) (lf 8191020978444014092300) (lf 1827034) (lf 1827034)) (lf 3211569)) (node (node (lf 15235080355) (lf 6862999537914772619308) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 1130484879725854732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227497) (lf 6789149499130388987926) (lf 62129454227497) (lf 62129454227497)) (lf 3391845))) (node (node (node (lf 1597603) (lf 128654404042796) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 9150503894947532996662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16107798728) (lf 1130514568553513002) (lf 16107798728) (lf 16107798728)) (node (lf 2007221) (lf 7969786166841337839658) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 1032288) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1080973870188331080) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 6493992579054663139336) (lf 66526963769417) (lf 66526963769417)) (lf 3178765)) (node (node (lf 119859250946194) (lf 100062001020968) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416589985) (lf 1117012562812010586) (lf 12416589985) (lf 12416589985)) (node (lf 15772475619) (lf 6494001588452941152268) (lf 15772475619) (lf 15772475619)) (lf 3162431)) (node (node (lf 1026915284114751620) (lf 8633977040986658373676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1130496974890811412) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 7969732114849716273178) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 12214599734) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731369638) (lf 1035927978309894198) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698569875) (lf 1130511271360757822) (lf 14698569875) (lf 14698569875)) (node (lf 8121032793) (lf 891813888269008952) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013756563) (lf 1026906483658653724) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445291048) (lf 9150639015030982262860) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1558297154224209946) (lf 7305703361494888349704) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211543)) (node (node (lf 121506840682645) (lf 116554675683368) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 8855473108646722584676) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 7305604288900155785236) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293511)) (node (node (lf 31339370061863) (lf 1053936877919010860) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502125705) (lf 1130525562327777302) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 6494001601647080685604) (lf 15906676909) (lf 15906676909)) (lf 10469212167))) (node (node (node (lf 9740205152082650513412) (lf 13422805064) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12550840499) (lf 1035930177333149754) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 138002266128458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 972886378143219782) (lf 1941725) (lf 1941725))) (node (node (lf 954862087519248530) (lf 9150539909450900865052) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9224227824150619963546) (lf 1026937271729553492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 8191327221019652587528) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 4228112407) (lf 136347495694376) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 1130488177992351752) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 7969741118750436147220) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539285)) (node (node (lf 89464347826477860678582308) (lf 918833286473154612) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 129207314784459) (lf 1130494776672829472) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 882795693897973796) (lf 16175194343) (lf 16175194343)) (lf 117658213859356)))) (node (node (node (node (lf 155659) (lf 15704342568) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 1053941277307781172) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 1130504672680280102) (lf 13758931085) (lf 13758931085)) (node (lf 2023635) (lf 8781478932684030279718) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 14362329174) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 1117002666804510792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 666607518621007880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 85231410240267290920763402) (lf 1026915279751708712) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 1035947767908532314) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 6051225687487578062860) (lf 53332690018337) (lf 53332690018337)) (lf 3391797)) (node (node (lf 29139809902627) (lf 8412526040109193527340) (lf 29139809902627) (lf 29139809902627)) (node (lf 98530627489893313900199942) (lf 1130494775330652172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 828744801788035094) (lf 66528037642313) (lf 66528037642313)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 963870382258569270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1966280) (lf 1130534359763107882) (lf 1966280) (lf 1966280)) (node (lf 8523800631) (lf 8191183127821809025072) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 15301853284) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 963882476886474828) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 8191093033839028895752) (lf 136903762043093) (lf 136903762043093)) (lf 3293453)) (node (node (lf 15944730714125) (lf 1035930175722176552) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954111648) (lf 1117018059967332448) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876069) (lf 7969759128750899150860) (lf 1876069) (lf 1876069)) (lf 3309887)) (node (node (lf 1368103) (lf 954857685445673004) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1103490770289606676) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234498218) (lf 7305739400187512029210) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914660876304) (lf 900822186498523194) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1531272257522516036) (lf 138001460822078) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 8781650079365475319864) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46732801187861) (lf 774704904257503260) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 963886874932985940) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 7010591485112017682440) (lf 121510733373595) (lf 121510733373595)) (lf 3326231)) (node (node (lf 121506572181645) (lf 116556688949288) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530236715075) (lf 1053967665586847844) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616135) (lf 7231844334202947633172) (lf 61029942616135) (lf 61029942616135)) (lf 3244363)) (node (node (lf 57728185999399) (lf 1026915281496997932) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564270217) (lf 1130494776270176282) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929895) (lf 8191102056431446442020) (lf 62129856929895) (lf 62129856929895)) (lf 126450682626059))) (node (node (node (lf 13422895236) (lf 13691240524) (lf 13422895236) (lf 13422895236)) (node (lf 12282388643) (lf 918844281589432392) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1130534363252768862) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735135) (lf 999917871512141912) (lf 8523735135) (lf 8523735135))) (node (node (lf 47832446984211) (lf 1026906483659112476) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685107381) (lf 1080980467258097748) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 5682263784414951669772) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 10625756950164884652048) (lf 1117018059967332392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377215173) (lf 1130496974085505032) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 7010555462912068419604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993)) (node (node (lf 58827831877675) (lf 954862083492184116) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173263995074) (lf 1130512368859136032) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7584210993) (lf 8191327236412815376420) (lf 7584210993) (lf 7584210993)) (lf 126454307012636)))) (node (node (node (node (lf 548883) (lf 98967589650476) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 7379535399074901999670) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1130514568285077542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 7969876236634862157862) (lf 2056371) (lf 2056371))) (node (node (lf 112161729912964) (lf 131956025983066) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638441930791) (lf 9150611991234194735176) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603593) (lf 5903651732698609958920) (lf 48934106603593) (lf 48934106603593)) (lf 3350935)) (node (node (lf 102814874558611) (lf 94566456066088) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819341497) (lf 119855223930970) (lf 12819341497) (lf 12819341497)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1130512367516958732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820872) (lf 855766399552307222) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 128654940913716) (lf 2483134469) (lf 2483134469)) (node (lf 1564849) (lf 981884782781349942) (lf 1564849) (lf 1564849)) (node (lf 6107619411) (lf 1130514568956166192) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 972874283515314224) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1035940071327137868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374647496) (lf 7010510420318724866056) (lf 119311374647496) (lf 119311374647496)) (lf 3260687)) (node (node (lf 1279039888305586188) (lf 1026930672914726952) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 1117019159478976608) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 882782499758440460) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195205)) (node (node (lf 10847144912192706764806) (lf 8412679162496524402732) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 48933166948361) (lf 1130488178931875862) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177963) (lf 6494001599448057430048) (lf 16175177963) (lf 16175177963)) (lf 3252619))) (node (node (node (lf 319495) (lf 125356808634426) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 963872583295090746) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 1130525565414785092) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 7969885257028256448574) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 810733701276532764) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 981901275455766612) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410684874907) (lf 7231979435594699227144) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 8117414157133615890572) (lf 117656200593448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042054213) (lf 1117019159881777254) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 6493992585651732906004) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440973)) (node (node (lf 57727649128485) (lf 8855491092258906521644) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979623499) (lf 1130507970409906202) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 7969786163542802956324) (lf 69826438324327) (lf 69826438324327)) (lf 1035945568885194763))) (node (node (node (lf 106507) (lf 126458065109076) (lf 106507) (lf 106507)) (node (lf 6863008549520194945170) (lf 8634031099575349706824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110882003) (lf 5903588682303826657288) (lf 122610110882003) (lf 122610110882003)) (lf 14093884494345342271550)) (node (node (lf 10256777044238822162438) (lf 85770363469852) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548461) (lf 8486484176279750525014) (lf 1548461) (lf 1548461)) (node (lf 69825364451415) (lf 6272559594774731063308) (lf 69825364451415) (lf 69825364451415)) (lf 3162411)) (node (node (lf 2617548835) (lf 1117019159478976552) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1130511267736879112) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498665) (lf 8191246162823429537812) (lf 57731273498665) (lf 57731273498665)) (lf 3473755)) (node (node (lf 10994736881380117200906) (lf 963869284760207412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 182524098199620) (lf 1130494776941264932) (lf 182524098199620) (lf 182524098199620)) (node (lf 132507124990128) (lf 7010555472807673069606) (lf 132507124990128) (lf 132507124990128)) (lf 11543085096)))) (node (node (node (node (lf 1335429) (lf 117659287601196) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 8855274924974350483510) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 1130500274902138922) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 8191327237512327004198) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647185) (lf 15435874400) (lf 647185) (lf 647185)) (node (lf 93696104730989123407855654) (lf 1035937873914544200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 6493974564656153624584) (lf 66526426882121) (lf 66526426882121)) (lf 3227913)) (node (node (lf 102265051635858) (lf 1116991671687872552) (lf 102265051635858) (lf 102265051635858)) (node (lf 12819243169) (lf 1035947769519194202) (lf 12819243169) (lf 12819243169)) (node (lf 15504023779) (lf 7231844329804901122060) (lf 15504023779) (lf 15504023779)) (lf 3277113)) (node (node (lf 125905692565637) (lf 8412553061706957799468) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457260597442) (lf 1130485979774369812) (lf 126457260597442) (lf 126457260597442)) (node (lf 1925227) (lf 6125039693076896153626) (lf 1925227) (lf 1925227)) (lf 3506539))) (node (node (node (lf 9463472261) (lf 112162400469046) (lf 9463472261) (lf 9463472261)) (node (lf 1958059) (lf 1116992771199860790) (lf 1958059) (lf 1958059)) (node (lf 14295916691) (lf 1130534360165761072) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8191237175415384080440) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 16644030584) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 112158642536524) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 8191102041038283653128) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 86322065875085) (lf 1117002666804314152) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 128651317035104) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 6051225691885624573972) (lf 125909316706469) (lf 125909316706469)) (lf 3162439)) (node (node (lf 26940786663461) (lf 8486484153190006341676) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 1130500273559961622) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 792721502327144480) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691421747) (lf 1035930175722487866) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1130525565549002822) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 7969885260326791331908) (lf 2056413) (lf 2056413))) (node (node (lf 117110136348821) (lf 8043618171436002656284) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276699) (lf 1080980466318442580) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 7969876220142187741192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178785)) (node (node (lf 6375612447) (lf 125351037239336) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 1117024657439916144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 738671709728833556) (lf 135805726941383) (lf 135805726941383)) (lf 3375445)) (node (node (lf 31339370061833) (lf 1116987274044571692) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 1130525562596212762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584177088541573198) (lf 855774096133701668) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 14228111444) (lf 1155085) (lf 1155085)) (node (lf 11363446580124630417428) (lf 963880277863219272) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804250415303) (lf 5682263782215928414216) (lf 135804250415303) (lf 135804250415303)) (lf 991345)) (node (node (lf 14362534034) (lf 1080949680932519964) (lf 14362534034) (lf 14362534034)) (node (lf 12684992669) (lf 1035945568885276758) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 7231790286609372577804) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309867)) (node (node (lf 11476967587) (lf 1117024657037197352) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 1130525561388253192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 6125057705276382412822) (lf 66527500754985) (lf 66527500754985)) (lf 3277151)) (node (node (lf 129204227498147) (lf 1026919677798645812) (lf 129204227498147) (lf 129204227498147)) (node (lf 14832738507) (lf 1130507971080994852) (lf 14832738507) (lf 14832738507)) (node (lf 1666396739890462770) (lf 792724800862027814) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 13422362664))))) (node (node (node (node (node (lf 286725) (lf 786472) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 9150611980239078457396) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 1130496976098770982) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 7969822193439333613606) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 128657222615126) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 1026930672914923592) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 7010429355525432049672) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 32437539397651) (lf 954857684640038952) (lf 32437539397651) (lf 32437539397651)) (node (lf 1432213954964701214) (lf 1035945570495938646) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1827030) (lf 666609717644263436) (lf 1827030) (lf 1827030)) (lf 3244337)) (node (node (lf 12013887651) (lf 7379508371979579588652) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1130488178260787212) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 8191102048734865047574) (lf 66527500738633) (lf 66527500738633)) (lf 3424613))) (node (node (node (lf 106663500726404) (lf 11543756844) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486564) (lf 918834387998048310) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1671368) (lf 1130522265135022122) (lf 1671368) (lf 1671368)) (node (lf 2023543) (lf 8191183124523274141738) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 126459138850916) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 1117002667207360584) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 6789140484234552836104) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3195149)) (node (node (lf 1286173) (lf 100064014286888) (lf 1286173) (lf 1286173)) (node (lf 104466222612656) (lf 1035953265466703968) (lf 104466222612656) (lf 104466222612656)) (node (lf 15504007363) (lf 6789149493632830849036) (lf 15504007363) (lf 15504007363)) (lf 3211583)) (node (node (lf 1026919682161262724) (lf 918828888426643500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 1130500273425743892) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 6789149501329412243482) (lf 131407411962059) (lf 131407411962059)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 125356540198966) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1053942376819408950) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1130512370872401982) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 8781541992974418231352) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161240211) (lf 6641602571436743295004) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 1053954471447314508) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 7969786148149640167432) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)) (node (node (lf 103914654638221) (lf 1026937269984591912) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 7969687075554907602964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663)) (node (node (lf 26940786663433) (lf 1116987273641721900) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 1130534358420930582) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 6789149506826970382372) (lf 15906480301) (lf 15906480301)) (lf 327691))) (node (node (node (lf 9740205152083120300038) (lf 117661435084876) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12148170915) (lf 1053944575842664506) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 1130534361910591562) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941693) (lf 999907975907491910) (lf 1941693) (lf 1941693))) (node (node (lf 954862087049461892) (lf 954848891365916700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 1035944470984310868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832803997) (lf 972852293282758664) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 6375596055) (lf 8456503336) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1130491476527284232) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 8191102047635353419796) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359063)) (node (node (lf 89464347826474012186542088) (lf 8412634130898297126964) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 119860459299010) (lf 1130496975696117792) (lf 119860459299010) (lf 119860459299010)) (node (lf 131957436268774) (lf 7969885242734605287460) (lf 131957436268774) (lf 131957436268774)) (lf 119857237147676)))) (node (node (node (node (lf 286731) (lf 16107044904) (lf 286731) (lf 286731)) (node (lf 1351106279510458404) (lf 9150666023434607001652) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14832738445) (lf 1130507971215212582) (lf 14832738445) (lf 14832738445)) (node (lf 2023603) (lf 8191210143922015158310) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 14630518874) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 109959619280968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 6051207670890045292552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 1035922479140667432) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564859) (lf 1053962166686449754) (lf 1564859) (lf 1564859)) (node (lf 6510338081) (lf 6125012663782550487052) (lf 6510338081) (lf 6510338081)) (lf 3424565)) (node (node (lf 29140078370853) (lf 9150395803058917769260) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 1130496974353940492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 7305766419586253045782) (lf 66528037642281) (lf 66528037642281)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 12080382004) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 963870384271835190) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1130507971886301232) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 828759095439196208) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 963882478899740748) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043081) (lf 738665112659066888) (lf 136903762043081) (lf 136903762043081)) (lf 3162383)) (node (node (lf 18143888187405) (lf 1053944574500093992) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366442483872) (lf 125352782102624) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139264581) (lf 7969786150348663422988) (lf 57731139264581) (lf 57731139264581)) (lf 3350935)) (node (node (lf 56628540153895) (lf 8412670155297269645356) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 1130514567077117972) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 6125057710773940551712) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473779))) (node (node (node (lf 13221798021) (lf 12214845494) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660481040) (lf 8486403096093294919738) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1531272257522515988) (lf 1130534361105285182) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 1071957873766760504) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182836931262867980292) (lf 8412490002516081475612) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 8855401042256591503444) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610245066955) (lf 7453313342881852227592) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 8117414157133615939732) (lf 117654187327528) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412128323) (lf 9150666049822886068324) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616103) (lf 7305631310497920057364) (lf 61029942616103) (lf 61029942616103)) (lf 3260747)) (node (node (lf 57727112241161) (lf 8634112148975479734316) (lf 57727112241161) (lf 57727112241161)) (node (lf 972888033719779464) (lf 1130496975293464602) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574827) (lf 747687705076613156) (lf 69826572574827) (lf 69826572574827)) (lf 837764092583575559))) (node (node (node (lf 13422895236) (lf 117661971955796) (lf 13422895236) (lf 13422895236)) (node (lf 12282388627) (lf 918844283602698312) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 138004682096744) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523735103) (lf 1071978764487688286) (lf 8523735103) (lf 8523735103))) (node (node (lf 47832447049751) (lf 1053928081825988636) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 1117009264277127252) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 5903624713299868942348) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 1297089471455674384) (lf 125352782102568) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 117111478853765) (lf 1130500272620437512) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243941) (lf 7969786154746709934100) (lf 62129454243941) (lf 62129454243941)) (lf 3277145)) (node (node (lf 10994520700901422022666) (lf 954862085505450036) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128657491845314) (lf 1130514567882424352) (lf 128657491845314) (lf 128657491845314)) (node (lf 16175194349) (lf 972867686445547556) (lf 16175194349) (lf 16175194349)) (lf 131951865233436)))) (node (node (node (node (lf 548899) (lf 100067101294636) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 8043618185729653817398) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1130525563401519142) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7969885243834116915238) (lf 1859795) (lf 1859795))) (node (node (lf 112161730035853) (lf 136354072559706) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638441930775) (lf 1026930674659786824) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 6789095448238279049224) (lf 66526426882133) (lf 66526426882133)) (lf 3383707)) (node (node (lf 120407060603027) (lf 900818886352863272) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341473) (lf 1026940570264436826) (lf 12819341473) (lf 12819341473)) (node (lf 7181475939) (lf 7969687071156861091852) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 125905692565667) (lf 9150404810258172526636) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 1130514566540247052) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 972859989864153110) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 131953475846196) (lf 4630618117) (lf 4630618117)) (node (lf 1958065) (lf 1026920777310273590) (lf 1958065) (lf 1958065)) (node (lf 14430150867) (lf 1130522265537675312) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 8191210153817619808312) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 15704506474) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1053954470105055308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117012018962530504) (lf 7231871349203642138632) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293455)) (node (node (lf 88521223397525) (lf 1035937872303685672) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 126452293746784) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 972854492306014220) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227973)) (node (node (lf 10847144912192639614982) (lf 8634040091381441675308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1130491477466808342) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726117) (lf 6789149504627947126816) (lf 15906726117) (lf 15906726117)) (lf 3449251))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (node (lf 1974449) (lf 8486484160886587736122) (lf 1974449) (lf 1974449)) (node (lf 117112149942421) (lf 138001863475268) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 8191246185913173721150) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 1026937269984690260) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675210) (lf 7305766411889671651336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293467)) (node (node (lf 2214846491) (lf 1035947767908483112) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 9150666053121420951658) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 6789140490831622602772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357)) (node (node (lf 31338833158153) (lf 9150638997438796218412) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979639883) (lf 1130511268944838682) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 792723701350400036) (lf 61030076833871) (lf 61030076833871)) (lf 119855223881735))) (node (node (node (lf 221195) (lf 128657088397396) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 9150539933640156676168) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 6124949611188743929864) (lf 119311441748167) (lf 119311441748167)) (lf 1040505)) (node (node (lf 10256777044239291965446) (lf 1026906485403975708) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548445) (lf 8855419057754612645974) (lf 1548445) (lf 1548445)) (node (lf 69825364451407) (lf 6493920523659648335884) (lf 69825364451407) (lf 69825364451407)) (lf 3195179)) (node (node (lf 2885984291) (lf 126452293746728) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1130512367248523272) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 8191327227616722354196) (lf 62129454243913) (lf 62129454243913)) (lf 3490139)) (node (node (lf 11611234467) (lf 981883681256456244) (lf 11611234467) (lf 11611234467)) (node (lf 182524098199564) (lf 1130496975964553252) (lf 182524098199564) (lf 182524098199564)) (node (lf 811091) (lf 7305703377987562766374) (lf 811091) (lf 811091)) (lf 12080021544)))) (node (node (node (node (lf 1597573) (lf 11543511084) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 837769594705231926) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1130507971483648042) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 972868785957175334) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 15704342624) (lf 647199) (lf 647199)) (node (lf 93696104703966975552176150) (lf 9150639012831959007304) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 8191075019440519381000) (lf 53332287332425) (lf 53332287332425)) (lf 3260681)) (node (node (lf 119857237680274) (lf 98964502642728) (lf 119857237680274) (lf 119857237680274)) (node (lf 12685090993) (lf 8855491117547673960538) (lf 12685090993) (lf 12685090993)) (node (lf 15772459235) (lf 7305631306099873546252) (lf 15772459235) (lf 15772459235)) (lf 3359035)) (node (node (lf 125906229436549) (lf 8633913990591875072044) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 1130488178797658132) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61030076604459) (lf 7231844337501482516506) (lf 61030076604459) (lf 61030076604459)) (lf 3539307))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (node (lf 1564839) (lf 100064014630966) (lf 1564839) (lf 1564839)) (node (lf 14698602707) (lf 1130507972423172152) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 882806689014251576) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 774704900767809564) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 9150611993433217990732) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 747672311913824264) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 121506572230805) (lf 109959619084328) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 1117024657037197408) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 6125012668180596998164) (lf 130307497435301) (lf 130307497435301)) (lf 3211591)) (node (node (lf 31338833174565) (lf 8634058105779951190060) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 1130507970141470742) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177933) (lf 909815092638990368) (lf 16175177933) (lf 16175177933)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 117661166649416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959857203) (lf 1080966172667281466) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 138001997692998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 891820485338775620) (lf 2056381) (lf 2056381))) (node (node (lf 117110136283269) (lf 918820092333621276) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 1117009263874277460) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 882780300735184904) (lf 14832853205) (lf 14832853205)) (lf 3211553)) (node (node (lf 2080595991) (lf 126450683084840) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 1130480481410842632) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 6494001592850987663380) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)) (node (node (lf 57728186064937) (lf 819754094670823476) (lf 57728186064937) (lf 57728186064937)) (node (lf 99740291233317385855918090) (lf 137999044902938) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584177088541540430) (lf 7453367401470543560740) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 100066027552796))) (node (node (node (lf 24740152582149) (lf 119861129461846) (lf 24740152582149) (lf 24740152582149)) (node (lf 1387137825643986964) (lf 9150548940839411433544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 5903624711100845686792) (lf 119311441649815) (lf 119311441649815)) (lf 991329)) (node (node (lf 117659959222418) (lf 1116978477951549468) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564735) (lf 1080981565830070358) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 7305577262904345001996) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457325)) (node (node (lf 12013838499) (lf 131949851967528) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 137997836943368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273269289) (lf 6493992586751244533782) (lf 57731273269289) (lf 57731273269289)) (lf 3318163)) (node (node (lf 129205167038635) (lf 1053941275965521972) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906480331) (lf 1103489671851704356) (lf 15906480331) (lf 15906480331)) (node (lf 2023669) (lf 7010591501604692099110) (lf 2023669) (lf 2023669)) (lf 13690830888))))) (node (node (node (node (node (lf 548869) (lf 15301640232) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 1026919679543509044) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738501) (lf 1130500274633703462) (lf 14832738501) (lf 14832738501)) (node (lf 2056439) (lf 8191183122324250886182) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136398098442) (lf 131955757547606) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915996881045) (lf 1053952271081799752) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 7969660047360073564168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139)) (node (node (lf 50031738724379) (lf 981879282806915112) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432213954964668446) (lf 1080981566769725526) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 14967062742) (lf 8781316788803793485836) (lf 14967062742) (lf 14967062742)) (lf 3309873)) (node (node (lf 15235113123) (lf 7527082324569524437036) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1130491476795719692) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738601) (lf 747680008495218710) (lf 66527500738601) (lf 66527500738601)) (lf 3457381))) (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 954863183003811894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16107798728) (lf 1130525563669954602) (lf 16107798728) (lf 16107798728)) (node (lf 8121147447) (lf 972870984980430890) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 128658162139236) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 954875277631717452) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495457864) (lf 7305649318299359805448) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3244301)) (node (node (lf 18143888236565) (lf 900822184887795752) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222612640) (lf 1053967664244621408) (lf 104466222612640) (lf 104466222612640)) (node (lf 15504007331) (lf 7969741114352389636108) (lf 15504007331) (lf 15504007331)) (lf 3244351)) (node (node (lf 8412526040113556504708) (lf 918828890439909420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1103486372243030036) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411765419) (lf 7969741122048971030554) (lf 131407411765419) (lf 131407411765419)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 1080963974583681078) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 1130514569895690302) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 8191264197013148352568) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 6862963500321660567580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 1080976069211586636) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350219) (lf 8191147077034557440008) (lf 122610379350219) (lf 122610379350219)) (lf 3277079)) (node (node (lf 121506840682637) (lf 1035944469373550632) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1035953267077333092) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 6051252713483388846100) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162443)) (node (node (lf 57727649128487) (lf 94566456492076) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490495625) (lf 1130491477735243802) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 7305658340891777351716) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 14227767303))) (node (node (node (lf 1122436) (lf 13690994764) (lf 1122436) (lf 1122436)) (node (lf 12148170899) (lf 1080966173606936634) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1130534362850115672) (lf 1761367) (lf 1761367)) (node (lf 1810621) (lf 8781650087062056714310) (lf 1810621) (lf 1810621))) (node (node (lf 7822230220957683957892) (lf 963856088607408156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227823600260169882) (lf 9150639019429028773972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 999873891047030792) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 6375858207) (lf 1035953265466703912) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 1130493675550572552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108012517094375590) (lf 747678908983590932) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490135)) (node (node (lf 1400875) (lf 9150503893848021368884) (lf 1400875) (lf 1400875)) (node (lf 128656552321218) (lf 1130500274231050272) (lf 128656552321218) (lf 128656552321218)) (node (lf 1974385) (lf 8191246171619522560036) (lf 1974385) (lf 1974385)) (lf 10469769244)))) (node (node (node (node (lf 548875) (lf 16643981352) (lf 548875) (lf 548875)) (node (lf 1351104630041640972) (lf 1080962875072053300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480269) (lf 1130511269750145062) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 855775195645329446) (lf 2056419) (lf 2056419))) (node (node (lf 94568470126724) (lf 125358956118106) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424645268) (lf 8486529204579442917448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 85232590957989897477251082) (lf 1053936877918584872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564855) (lf 1080983764853325914) (lf 1564855) (lf 1564855)) (node (lf 6510288929) (lf 7010456379322219577356) (lf 6510288929) (lf 6510288929)) (lf 3473717)) (node (node (lf 55528357437477) (lf 810742499382820908) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 1130500272888872972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 7969849206241004863510) (lf 62129453998121) (lf 62129453998121)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (node (lf 1450155) (lf 981884780768084022) (lf 1450155) (lf 1450155)) (node (lf 5839167571) (lf 1130511270421233712) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 855780693203468336) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 981896875395989580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026697) (lf 6494001586253917896712) (lf 136903762026697) (lf 136903762026697)) (lf 3211535)) (node (node (lf 1279039888305635348) (lf 102263037575208) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 1053968763756265568) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 8191147079233580695564) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 10846928731713944436742) (lf 954857687458938924) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259986953) (lf 1103503964429336596) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224435015574619766954) (lf 7969732118148251156512) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506547))) (node (node (node (lf 73735) (lf 119859250413626) (lf 73735) (lf 73735)) (node (lf 1369155862660448272) (lf 900822188511789114) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1531270608053633044) (lf 1130512371275055172) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 7305793463174249873470) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981046450943836164) (lf 8486276978811053899804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 963886876946251860) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8191183105831576469512) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 8117414157133615939724) (lf 1026938369496236072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 1080989263351119972) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 7969714097152671875092) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 31339370061861) (lf 8855473077860397006892) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 7969759141945038684196) (lf 62129856929871) (lf 62129856929871)) (lf 837769590141796359))) (node (node (node (lf 1638537) (lf 14227865684) (lf 1638537) (lf 1638537)) (node (lf 12550824099) (lf 954873078608461896) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 5460866824533992112136) (lf 52232641372183) (lf 52232641372183)) (lf 8523604031)) (node (node (lf 10256632915856606773254) (lf 1080949679992864796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107357) (lf 981902372954128470) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001999) (lf 6051198665889813790732) (lf 53332690001999) (lf 53332690001999)) (lf 3408169)) (node (node (lf 1319068) (lf 1053968763756265512) (lf 1319068) (lf 1319068)) (node (lf 125907571875973) (lf 1130504670667014152) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 792714905257377812) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 10994736873683535806474) (lf 8043744285419708792884) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 1130525562998865952) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 6789167522324991524902) (lf 16175194289) (lf 16175194289)) (lf 136349911810076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266124582956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 8486340043499488362550) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 137999850209318) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 8191246172719034187814) (lf 1859763) (lf 1859763))) (node (node (lf 918828892453707908) (lf 14630764634) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 8634112164368642523208) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 6051252706886319079432) (lf 53332287348809) (lf 53332287348809)) (lf 3178761)) (node (node (lf 120409073885339) (lf 1026919677798285352) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308721) (lf 8634112174264247173210) (lf 12819308721) (lf 12819308721)) (node (lf 6778806339) (lf 6051252709085342334988) (lf 6778806339) (lf 6778806339)) (lf 3408183)) (node (node (lf 125906229436579) (lf 819749698637578284) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 1130525561656688652) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 999881587628425238) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 12080627764) (lf 2483200005) (lf 2483200005)) (node (lf 1400999) (lf 1035927976699232310) (lf 1400999) (lf 1400999)) (node (lf 14698586323) (lf 1130525564072607792) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 855785091249979448) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1080976068271931468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221000) (lf 7305658325498614562824) (lf 136354006221000) (lf 136354006221000)) (lf 3326223)) (node (node (lf 88521223397517) (lf 1053952271081603112) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1080992560946430048) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 6051207677487115059220) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260741)) (node (node (lf 15503646887) (lf 963864886713696300) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 1130494776001740822) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726093) (lf 8191102054232423186464) (lf 15906726093) (lf 15906726093)) (lf 3187075))) (node (node (node (lf 1122313) (lf 128655343566906) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 8634058113476532584506) (lf 16174686381) (lf 16174686381)) (node (lf 121510599237829) (lf 1130534361507938372) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 891817186803892286) (lf 2056379) (lf 2056379))) (node (node (lf 99516339626117) (lf 8486313007608072929308) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414162721943142426) (lf 1035944469373648980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675162) (lf 855758702970912776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473693)) (node (node (lf 2214846487) (lf 1053962166686400552) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 1080992561886003306) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 7969732111551181389844) (lf 131407143526599) (lf 131407143526599)) (lf 3490125)) (node (node (lf 57728185999397) (lf 1053936879261270060) (lf 57728185999397) (lf 57728185999397)) (node (lf 58829979607107) (lf 1130512368456482842) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 828752498369429540) (lf 69826438324303) (lf 69826438324303)) (lf 126450683084811))) (node (node (node (lf 352267) (lf 131955623329876) (lf 352267) (lf 352267)) (node (lf 1387139475112869924) (lf 954873080621727816) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110881991) (lf 6493884492663606050824) (lf 122610110881991) (lf 122610110881991)) (lf 1040497)) (node (node (lf 84023517546408279781031942) (lf 8634112140179386712092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 981902374967394390) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451359) (lf 6789068428839538032652) (lf 69825364451359) (lf 69825364451359)) (lf 3244331)) (node (node (lf 2886000675) (lf 1080992560946429992) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1130514566271811592) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243881) (lf 972858890352525332) (lf 62129454243881) (lf 62129454243881)) (lf 3162463)) (node (node (lf 12550774955) (lf 8634058110177997701172) (lf 12550774955) (lf 12550774955)) (node (lf 1495237412451287052) (lf 1130500274499485732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 7969786164642314584102) (lf 811059) (lf 811059)) (lf 12214255656)))) (node (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 900819989488533558) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1130511270018580522) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 999890383721447462) (lf 2007269) (lf 2007269))) (node (node (lf 9961593097067841011718) (lf 16107044960) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 101717107957927) (lf 1053952272424058952) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 720650714149552136) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 119859250954395) (lf 837769590141796392) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685090977) (lf 1053962168028708954) (lf 12685090977) (lf 12685090977)) (node (lf 15369789635) (lf 7969714092754625363980) (lf 15369789635) (lf 15369789635)) (lf 3440955)) (node (node (lf 810742502000967812) (lf 837764097147093036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126458200129735) (lf 1130491477332590612) (lf 126458200129735) (lf 126458200129735)) (node (lf 1630363545429098570) (lf 7305631313796454940698) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3162479))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (node (lf 1958055) (lf 1026920779055136822) (lf 1958055) (lf 1958055)) (node (lf 14430134467) (lf 1130525564609478712) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 7453376419664914595896) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013723795) (lf 810733698323644444) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1026932873683042380) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275530) (lf 6789194527430081380360) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277077)) (node (node (lf 88521223348365) (lf 112158642372648) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 131949851967584) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 6493947549655459119124) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227975)) (node (node (lf 22542605918217) (lf 1026915279752134700) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270279) (lf 1130512368188047382) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 972865487422292000) (lf 16175177901) (lf 16175177901)) (lf 3539327))) (node (node (node (lf 9740205138888510980100) (lf 13422559304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 102263037886522) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 1130534361642156102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 8191327254005001420868) (lf 2007277) (lf 2007277))) (node (node (lf 810733704834072708) (lf 918820094346887196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150620029098) (lf 116556689047636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 7969885227341442498568) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 4228112411) (lf 128649974775848) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1130484879457419272) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 6789149498030877360148) (lf 135805189808295) (lf 135805189808295)) (lf 3473749)) (node (node (lf 57727649128457) (lf 8412535051706494795828) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 1130534358689366042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 7969876235535350530084) (lf 132507192090855) (lf 132507192090855)) (lf 102265050841116))) (node (node (node (lf 42334217805837) (lf 14362083414) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112755220) (lf 963880279876485192) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631495) (lf 6051198663690790535176) (lf 122609976631495) (lf 122609976631495)) (lf 925793)) (node (node (lf 14362787991) (lf 810742494416699432) (lf 14362787991) (lf 14362787991)) (node (lf 69823216705591) (lf 1117010363385905238) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967062742) (lf 7453151215494289850380) (lf 14967062742) (lf 14967062742)) (lf 3522861)) (node (node (lf 15235063971) (lf 136347898544168) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1130534357481406472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 7969732112650693017622) (lf 66528037642341) (lf 66528037642341)) (lf 3514795)) (node (node (lf 15772115115) (lf 1080962874132398132) (lf 15772115115) (lf 15772115115)) (node (lf 13758980237) (lf 1130511269615927332) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 7231952430489609371686) (lf 2056437) (lf 2056437)) (lf 14227767336))))))
set_option maxRecDepth 524288 in
private def p27357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aac2ce8c129f1b08e46024f8b8caa194c20c841d1f13304c7558c109f0f140c60a4f8580a2027c79880f69f0702a40528b691df62e2a7bac0ad01663dd27c0c65508ce11bc2838c149eff09dc76482d49efb1ef438e4f7b8a9a154462e4f79840a08e46114f77815202947a28b5c9eeb3b545e54b938caa194c75583e907fe2e4a7b9c0ab01522d927b8c15702ba2f1a79dc6f51e76092a7b7c20517113db6609855118b13dae3dc86a49dcf3b9c1254f699e8a2e2a7b3c6550ca62f2c5ec85511d562f5a780c5fb1e021e027b2c66b163d3d86022808e9eaf01e47b080531d46309c0b08f571dd13d8605480a516d63d845c64f579d46309c25e816100f2014c77982030d12027c05480a516d62e347ab83c11ea91a26101807900a61abc35886890d1a1b3c3a486e70362004400a810d07b204941f7807f012a2e327b1c7b90de93d8601d83c100d13cbe79786e69ebf014c7a34f5d8b9a2c6a4e7cc1316ee3d1c0548ea6939b194c4e689d10b9a273a7adc09f01063d6635687b70d453d5e01d808e9eab01a47a9c65d0cb600ec01e81509e57106420e8c588d271d1404f86930d6d1a4637186eb0d0a1a4434b87431e553d463468f4f8d62027a7a6c09f0d5a1ac4342868d0d2e1cfc795cf2b00c13d2e3d9873e9e931bac3be87429e8f05dc0d84f458caa194c77f4ea38caa3a8a5f3cc4117cd3d0e32a8653083210744e9cc331d5630c24e7c653139e274c2e989d89e833aac62d4f2d80a23cb279fcbd71d562f6279ec05d000603ba79dc7b90e053ce623385009e6f00f40334f3580a203ba796cf2d013d3cce3d986c49e631b14797c7b30d613cb63598e9b01dd1c1e34887069e57001c1c64f2980ea01dc5e64f25979a05745dc4edf827e3b7a790c7b70d813c6e02e8ee3813e3b8c34b46d38f421b4a783c65703d624bc2e9892a8d07194c48789130ba624320d4c3b906f9041678d81050352197432c8245047208921c3c0531dd1041611e8f210352086461d8f2516fe02a410a8c2b183205dc0298f07070e049478c8bdf008a024403b820304921c04342840b07fe1a0c3798c5718ca07b40178333020a005a785cf0b0dc53c1e79081a9043230ec022823d183207147834387861e0e1a620c1371e310e1e79081a9043230ec7928b7f0152013c1c38bf1042a30ac1018319047a310460c81db02ee092438087050d0a1a34371869b035e0a5c5e280f9016a2ec4793c02b00b90e1e1c38f2516fd0e1e79081a9042a30ac11e8c1902ee086461d8077070d3c96790804500cd3c8e3db86e29e4306a4119874c9e271ee4367474d8cba196411c8228835308e46158f13063630ec0d48207173208146018045011e04dc5ef8125035208e46158f13063630ec1038b99040a300c022808f012619543a683ff18ca12f4770473b8f6e1cea3a6cc3b040e2e643a683ff18c93c7e04f86cf1e3b1ee4357474d9876081c5cc813f176202c403b83ef0caa140c2058c6b18ae3b740b08333021a0f6436987a10e993c6e1198c3a9e273c4c78b4f198cae195408f4f178cba3be278ac6850d2e0172789c1a9047230ac03b823d0466306461d8177040a081c6018b99008a023c092831917e20e1c7834eed816a03e21c3c1c501563bb402981690db61b7c342868d0d5a1b8c34d809f0362019402e8549070e00bc62f8e9118ad3c4636387a10dd13c3e077805d1e1b1b04785c7b70d2d3c263dc86ba9e0f019c5bf41a9835208f41198c19187607140dd8b7f18063c1601f80669e070fbc1ec4f018f7a1ea277fc3ff07d13bf634886ea9df700ec0334ef984660cb277bc2a101f13bd6375809f0d221ad2779c6570caa3baa778c6550a0506a632a8907122624242768ee08343068400d81a89ddb195c32a815502ae3bb2777c177035d3bb65e28bdf1dd702f40914ee984923b9e04f8ee58e023b8e3db86ac9dc3140c6354edf8086023a76ec6550ca6106c20b8edb98be3aac6324ed9803a008c0cf4ed780823a3276ac6570caa048a769c60f0c0e158a768c62106ce138c22e4ec99d921c720c1c1810306186a3ddc61d095e1922385c7bb0e153b3e316838908e13b3631b861d05921932765c04503451c563de87149d931ef438447ab8f5617ea3aec7b50eb91dbe30e864a8d2b1a543b784be9d8f1d6c762c7bd0edd3b0e30e86489d8317ec3b887b50f551d963de87649d7f26fc33c89ca8e1b1ed43864ebd8866130273ec60f0c0239f275dc2f50cd13ae630f853f0cc6117275bc42f08953ad600c802106f53ace0be817b1d493ac617082391d493abe241847f018d3ab619f83e49d570cfc1f64ea981be007c0d24ea784961b8c3db870085cb195c17682e49d4b195c1724ea3890613fa391c7b70e453a8617986689d3f0e6c31c83989d3b1d0474dc7a10d8d3a66175826305113a5e0be817f0c3535d614280de9ae70f2c0344d399aea34e42368d728c9f18cc32743c9879201a23bbc7b70eed3a5605a80e08ca318743284e9396ee12f45bd4e8b86723a2a748c3b9066e0e6a747c3c107353a361e380689d170fe41f24e8987820e62743c3c108553a160ce819700493a0e2e286110c063a0627382fb0cd139fe30886031cfb0bd473dc4e70cd11e0e3dd87829cf30f4c2624e77818a047273ac6150c1639ce2b3823f0ac139c621c843b004939be2758433097d) (q (ReplayFast.packedGroup 6 0x312a7e7c1c51873073461c4d75809235d27e6c04f037e00b402e4fcb85a20c0a7e4cf270e093f1e05381c5035d3f167a28c2297f316746304ba1805200ac5c58bf917413f0e027802f076a017a5ffc6550ca62ffa7e0c3a907193c3e32e8328835f013c79e877d0dd606bc00880051e1d3cf6027869f0d923cf276ec41f1db93cbe79781b29f7f1e843944fbd985a0a645dd4f1d802e027c78e86869f771ad40f686fb8efa1bea7dbcfb717bd3ee623c80fa9f6f0b4461547358f661cd27dac17b04513ece1178c048e8b1cb43a24fb18efa1b527accf59013d3ebe0bd819e9f5b1abc04f4fab8d7603327d4cc1b05a230b27d3c35f1d093e967ba81689f47013c050808100be3e8679386a69f3f0b440f64f99886613ac2604f1789d62cb2749c07703d92f4676a80b702a52d2632e8659141308b4117822a8e3b19d445a464b85aa1c7430385ff0ca622d433a864a8d571bec3be86aa93ef08647b048b386362f3a42bc67514151c76164871c90673de445a464b8c9622ca38fcbc30ce22f12378c70f0f4e1bc238cce9316b10b5638c82d50ca6212417f88b48e33195c329885685ab194c32b88570ca6212416a8f990cba17fc32a86130cae1c7c4198bd3187a1c6409180b7051520ce78b831b047a20cc5e88bce90670c6c32e85ff0c262e7476a8c410516007c00c874d033d1c7e7cc860f0c0e194c38f8317047a09040a681ad0ac622b238fc71f05aa3e645e98833185a0c8c3dfc6550cae048c08f865d0cb6007c00c80b70f7e067a419c65d0caa196432b82450652048c620801f0032067c033822916e2071411b8c0c8f7f08640a9471f85961c767cf86531ef105360a68c0685ab3e6432e85ff0c260b54144828d0e3a2e7418b8bc9179e074c5ee471d8c2619742ff828d173a2f4a16ac2d50e333e6432982bb106519ce33c89fc85ab3e7c315825f1f3217fc30786590ca619d433982d50e3a1c7c3de87b50e121c6413b829b032207040dd87bf0a822d223dfc5ff0c0e192c6258317187119ce7cf862b04be3e6430786070ca60b5438f87210f6a1cbc38c87bf053606ac0d689f7141219cc2e4856293ef195432989f709da27f27cfc65311693e663298f9912f13e7635a809e9f372f4c7798bbc9f3319e44af4f9784ba09e2381c1f30dee1bd43d987b90dce1c0c7cacf471f1315247c1c24f0bce17927bfc67b16ad3dee12e82769ee3194c32b8f709ef319d44594f7184023dbe00f8ed49def0ed401780609d2719f459d4bf98caa195c05b813b02411aee35d87b90d31073e1208105047a073c7c14683979a16745ec41cf847a073c11e8683181606ec0e28bf91e0a2dba0e7c1c3039e076c5f98f0516d12f465e581c317a130fe7498b62976b30fc0e18c1489ef042427b8bda8d071a0c5da4bff8836105c7c44bb5848205325cfc1d117e52e7605b8ed4970f2e1c5ce8b83024e2e125cec12d02522e725c3cb9f178e04ac5c347cb850a067a341c2410d0a1a0c3e58ed517130064033490f97da055c5e047cb80ce006418c8ef717111f1612e8f7e8d07194c341890f038a1f12341c685020a08e418c89cd0d061f2a5c4cf71176605545da4683820a08e43428319139a16740d586550c1e181c7798b8902c205545f78b650a0e120c0e28682971306ac32a860f0c0e194c5b18bd9038a3aac341c56b0d0527365f2815502ae2f347798bb88f9706ac02986550c1e181c329859d0f96071434189130a9215ac2e68eab139d1f2e32a865316c22ddc0ae83ed16c6008476a4685848a1a12379c1ef013e3c7437a468d8f6e1bca342c105029a014c11e860f0c0e1f2c055868d1f2a273403c809f0d5a1a143518beb0ad63de4013803b007e01043a6823917ea1a0c0dd8b8917fe0fc40424bf597ea3dbc5c64f7980ce1a324e6c68d17d6053411e86070c1e15ac08286590caa194c033801d007600fc3a685f31ef627341f68f789f2b195420f841d17d6140c62d4beb878201ba346c7cb020a05343468beb083210741504beb820a05343e5868d015608e45b58077070e1f160e38b7c8d1b071432987c50d1a20442eb880a97c319543298c231d563082346c1c50156014c329809f0d5a1ac4342868d0d2e1b9c02e8811101600142e981b0870f014c04f86b10d1a1b9c35686850e02194c7a383870a923c1c7ca47cb829a014c082823d0caa194c307860717c20c647b98b65038a3e5c5f68eab0ad62fac20e85510f9625bc4ba82390b9a2f947838ee69f2f014c03c8419013e1ab435886850d1a1c043738f9704722f927cbc0530ca616747a38f9592f23e4e2e8824e9f23195432983e917260fbc01480829f1f05dc2a881b49f1b1ecc3734f87815202945ae4f799ef230027c1c60f0c0e158c3414bf58416081c5fa4be18632019c32e865b003200ec01f803d1daa1d345c3814f17c22e7c5e3812b041606ec45e4f758dbe3c9e3d9869a97c7049c0b442a18caa194c5bb8eab16e905b602981c51e4d0536082823d02da0a8418c8239180a03e47798bcb17c6197432d86550ca6008405a83ed1742053460981270b3a23a425e8f8682db08f47c68f83176e05b40ab8f749f1b01dc7c6416d847a2edc02881051f16027c35686b10d0a1a3436d86c5047230140b68f7586322f8a0b6cf7500a2195432980f108ce05b42808c1508de13ac2788c11163e) (ReplayFast.packedGroup 6 0xe1c27b892c8d6b1c0c0438c6b0d6a08dc7f48c268d6b1c0c0438c6b083201d40af804f013e1abc3dc86f5182a1ad4613859d05a205dc0f946b5810e30543818c6b083201d40af804f045e30dc0e285eb1dc9021e3818c55010e303c35a8f69014208f47ef4f69810e1c0c62a8c0f0d6a3b740b08075009e1954329809f0d5a1edc3518f69047a30b47a88fde9ed308c460746b582c201d416882310d6a08c476e804f013e3da4359867120313da676e804f013e1ab43db86a3187619543298fd71ea3081c7f99022981f021c62a87031ed2303c0508fdf04661ad2607c70318aa021c7b48c4d0caa194c1f68339065e3aac76e816100ea013c04f86ad0d621edc3d986970e7e3e441198fc51ea21544603814d181e302c01783a903b601827c8c703189a013c7fc8c0d1f82310a7b4c6550ca60fb419c832f0c0e3aac307856b1dba058403a804f0cae0b447c8809f01422e4c7eb867114c615447b44f918c0e183c2b581610cae1acc3d087291f2219c41848a63125e06b46088fe58a96305a7c8c6b30f421ca435887b30e7e181c307856b1dba013c60c8c5f18ae3e441d484f307153f166268c1118a230c27c8c65714c60c240d6892e810f021c7c88237047a30727c8c703010e313462a8edd02c201d432a86531f2208e411783ed1ff2303461683390aa202a40e2901d188531360828c4c9f23021c60e8c550caa194c11983ed06724032043cc550e063b740b08075009e197432a86590ca60fa41f683ef004600741978339010e08dc1188ff7183e306c01783a901523f1404f807b0d5a08a43db86a30e6202141ac8bf514a714ac0d1408798aa195432983ed0046195c7f2822f0402021c35acf452049021e10187030c0e194c32a8c551d560fb419c80211dba058403a804f0cae184404f86ad0d661edc3d086970e52409c3388f45010e0c241488a5f09d6294c07c848c810f01d4027809f0d5a1edc35186530caa0fa41f78107010e3e445c58b8f0aa21ad2813c04f1832317c61d8c57038a00bc1d480609fcb1c0c6158fe501423f12811c02901093f9633887031dba01d40b0804f013e1ab43db86a30c0e194c32a8c551d56183c2b586571fee30142a88a63020e3f140148ff30105315625e87031dba058403a8c651fca308c8118c47047a08cc62e8c54a0471c0c25e8c650ce23f9461182d10cae216280fc67105a2058435990198f421ca4182500f88ce03fa7f2c7031dba01d40b0804f097a08bc61980a9046e304c6328239188e19c435a8c638a9a318a35ac09f0d6a1df43d185eb0bb9317605380a920322fb2525cc650c1e181c32b8a4a98ab304c6198c51838a0e1a525c56b1eda298a381c075009e1954329900f14961c0c755823b07da316c613833918a600bc1d48f45172e028411a823f186e30541038177038a07b40308f270ded1c0e525900f00ea013c3298c61046a08fc120823b186e30546248c27015205dc0e2815f18a2316c62a83d50e053156027809f1dea1ab42a487b71d221a5c6298ef718d1314620a8ef50a9e31a2627c0a9082a3f92527ca4f0d59292e03a8161046a08fc1208a4b1ff230b460690211895292e11d823f046a12f40b0900f00ea19543298c511d560fa47a283f907da0cbc8069025203e10845258c55189e0ed462e4c55875e0ea462a501f809e194c2f285491ea2304461881c5203d3d46027841b1ea2408a812c0a901422e3a811c04f0e7e1b9c1c683a9181e30bc0bb81c50361403625e816100ea013c7e28c1b17c2301460f80a10052106c0e2900c98a308ec11f8235009e308c6198c130152071480f85e70bc6318c8108c591d22314401783b500c21a6e34d87b30e0a093a810c0a90836153c7f2501f82ee194c2f2854903623bd437384f50f661c9c182500d8752403404f501d87523d3280dc1c51de9293e3db85e50e02404a525c657149e13b45255019863630ca80bc38b202b119c07d50138bce093a808c205039d403e807901104823122808c2d10476309a807d011201e09047fc500fa02212f4083810900ea013c32a8653083609047ef900f188d4046168901104763fda808c2d1097a041c0848075009e1954329841b0476308c7e2900f87d2028401483ef1eb540363588f2700c1402e635846f17892bde3088607070a123432a8c1d1772309c615846f0ce22bda804cf45172d3f7e6248b91097a3f7a7e2cc27171a12f47e250079eca311a802cbbd1782400e7f38fee97f319c45fc50018caa30746138c2b1fff19c444b46b78d6e027a7f4c2d10ca6195c7f44ffd98d612f476d4ffb97c210646154edb8caa194c76d4ff98caa194c6228c491d5612f46234ff797c212f46134fb788de03c238fcf290caa195c7db8a59022202cc38f4fb79f6e0b445dc8c270ce211bc27e4ff58ce20c227f9c3ef07d13fc602780f08d07192c3418bde9fdf16741ef4fed88ce3fae05980f09fd316743368a649fcf0b44009801502220f5c0f94fe583be0ebc7a6c04f1e991a4e34983909fc73aac6304f2b9e56317c20a8c649fc31ab404f4fdf9e8a311a7eec701049d3b96772809e9fb73ca45e681771de93cfe32a8653082e106c79f4ee59dca093a7ecc6550ca6105c20d8c471d5631127ebcf4517313d067a08c609fab158c1cf4fc18aa23f027e9c59d14ad3bd677a81b09ecb16747b24fd18a9a))) (q (q (ReplayFast.packedGroup 6 0x2c663038bf30c1e0e142b58f611376021c03a804f0caa194c32b8b19181a307462681c50aa22c5c77a8b1b02e2173410082031dcd2c660438bf30c0e183c1c2856b0caa2c6460c8ef11fca305258ccbf31ec201d4027809f0d5a1edc38089bb038a404c303860f070a15ac04386550ca6312c2a88f5d1631312e03a89bb1de231ac8108c6c97e73d844dd84fb00ea013c62a8f03013e1ab43db869717e6311460681c502ee3d347488c431dee312a5f9c075009e027c35787b90dea1b3c4dd84fb010e0b44088810f002204940f68203040e08145f9804f013e1ab43db87010ca607147a68f829e073d8462a89bb00ea013c04f86ad0f6e1c0411d8be1180a3e240e283a3202601d4027809f0d5e1ee43a484fb010e194c2f28f4d084e00547814f619de23f3a62acc551376021c03a804f013e1abc3dc86cf0dea3e5460682d10222043c008812503da080c103820517e72e2c7b08bf29f2b1ac43d986e70d5a1edc380804f0ca607147ca4c55937608ec60e815f1f120ebc61449bb89f6021c32a865318aa3ea461d823d180e26ec4e98feb847240b460d49bb847a301c61d865d0caa183c30386590ca6195c1c285510ad62c5c52a8feb03ce16740f58c3313763d141144feb8472306a7d4c24118ab13ec0438075009e30b40af8fa91876027c35786b10f721ecc36786f50e921b147f58c3113a6315411b9003183531566168c3b02be021c32c8c0718aa30dc7f6c6710be619543298b1f0c1e181c59085cb0ac62c6a7f5c4fb185a057c03a804f1f52027c35787b90e92021c32a8fed046e306c7f58503181d3fb677890189f5308fc27d8c2d02be021c03a804f0caa195c603809f0d5e1ac43dc87b30d9e1b148048c31047631547d48fed186d402627d8c2d02be021c03a823b18363ea48048111021e0eb41d480ad0162049461a8c2f174a012c22c80e093a7195432989d2829b076c0e2814d181540b62ce8c3912ad40ae233847d09ee2f12814c075009e027c35787b90e921b3c0438027000e000c01483d9021a40a45cc83ef024a080c04b502980ea407602781c51dd1315632a85070906119c62a4f5d9eba2c5a80cc3850c0e183c2b58655185a301c61d8c370ce2154458d500980ea013c27d809f0d621ecc39f86af0f721b3c0f380871f520444056801301660e2c80a8bba9f1301d4027809f0d5a1edc3808653180a07147c48fc4963b30dc2378bba963319543298b21163a174c58c4feb985a3f9c61d44fb846213ea7f3c6550cae0b443388a589fa7119c0278c2109063fac5dc4c5b8caa194c32b8c5b184e31ac75582d11fa631827f1c5031891303e043807518d6309c6078c611fab0cd47f74fcf82be05846244f2f809e3cba032c04f00c93cbe34b806489f708cc27d4c259e5e027a27dc4fb184a3d967788c48984b13ec04386550ca608d46268bf9188a3aac623822f1ec92fe66268c0d0caa183c30386530cae0e142a8856b162e295458d85cd045e2c6460e825303d626ea27dc0870caa13ec28186550ca608d476e8c6b083a10647f18fce89f73bc404386550cae08d427d8c15183219c452c82d11f6513ee0af8075009e08d404f86b30f421dec04386550ca6195c80483851d563f9c27d82d114ae2fe452c44fba01a057c11a80870c1e181c33884fd09f6119c1178c2507463f52612c0870caa181c54183bf184a3b0c24c8b229fcf057c03a804f013e1abc3dc87490dea1b3c043892b1db60b440bb8fe707b2043c0f683ef00fe049410180951731402604386550c1e181c32b856b1f9e40242a88a5516360b44338900d845e309a7f2c6711fca2c6a804c0870caa195c635892b1fe70b447f6c66f14b13f7e39e8fd78f721d227e7c6550cae316c62f867114b20b441178c209f8b013c04f86ad0f6e1a5c03080051de93d967b28c1c89fb19c427e4fc19832153c6364f91845e3072798c09f1e6203c27b4c6550ca60fb24b7c96f12e217344ba4f4d809e15247e78ef489ef057c03a84f69dcb013c32a8c111d462edc7f6850698d30804101824898ab013c7de80f51775314e19a804f013e1ac43d9873f0caa15445f7cf390725021e7788086976b119c7c2492b845e30aa381c299035d13de059838785323e12043c6550c1e181c32986570e06021c63583871d56316c62a8c69181e312427b815502122fbc18d8319186e08f45da8c150ad6154449544f798d613dc20e8075009e05dc119855118a63bd2607cc6900ea057c6074c6981424022607cc6b0ca619547558c5b083a013c04f86ad0f6e1a8c6078c371e8a3d445cb4c0f8ca619547558c0f18d6316c20e804f013e1ac43d9873f0dce08c46358c5b083a013c60a81770aa206d41c882910532119c07f8bc298ab1c0c0438c6b0ca619541c38eab18b6107403a8c27046e30542a88c69047231240af8c5498d3021c61380a9045e30da62ac237182a303c32986551d56316c1178f4d18a7071461b4c0f8ca619547558c5b07523a2c62943878e06021c6358c61070e029c0548bef186e0c6c624822f184e1674168823118d63054607854d18d1303e30786070ca6195c2b18a60925b3054635860f0c0e194c32b8c5b0ad61ad62a88a60870f1c0c0438c6b18c2106435a8c490472309c2ce838709ef08f460a43878e06021c6358239184e01d408186530cae08cc61b81c512f2) (ReplayFast.packedGroup 6 0x43a4ddc0ef010e2f3c32a8503010e2f2c03c810f17b640845ee40ef810e192c32a86530cae08d40778bd3189a048c01089bb0b3a2e4e1f68c4693773e44077c231010e19543298657137603bc7558b1787da2f5c010812281df26ec11a80870c96013c32a86130c0e195c58b8ef302460adc056822f01de141c2338959172616746098bc102ee0a6407986c70f421ba463181b497273bcc6118bb902c62c624acc04f178a30ac60c81630532256436387a10dd23bbc0e68c6c81df08bc32a8657024602b477980870c96013c087884f16322f8438f8c13178205dc3388299143a03bc0f586c7132e1e8412986e9148e172c0da4b198caa195c09180ad1de6021c325804f00f210642ce8c0517720a6407786c70f421acc04f80a701422f946208b8c909f021c08786550cae048c0568ef3009e30ac635895900ee3b7436387a10d66213c04f49bb8caa140c30382350c1e0e142b58087009e1954329810f13760f3c1f68021065e0ce476a8bd517be2f6c7b383a9083a19c41c687d90e7e1ecc358809f01423d145c249bb8c0e08d430783850ad6021c32586130c223cac58b8ef3056e123411783dd00ee2c642ce8f6d18c22f0433889ba9633195432b8123015a3bcc043810f178a402c60c82991f0a213e05380a1109d2c5e1178af7810e1a0a52cc0771f0926ee2378b0487bb181c30783850ad6309c34483dc92b3013c5e289291831255e0b18bc5178224ae2ce8bb892530a64077484f97e231045cc46899856154460243dd985630145dc86710532290a151c54f17b9053639d8696821f058c0b38bc31de62f6a043c6550ca6021c08780a9029a0a8c8128f4518ba0904082823d1fd6301a151c233029b0f74043810f0142053432a865305463bc45c88c4d18923d1480344fb981a313432a860f0c0e194c2b58c450aa22c5a151c2a307bb021c08780a9029a19541ee8ef1185a30ec60d8c37046e19c46038959021e02a461c43dd810e053432a892b1de23e441ee82371ffe309a1eecfb31de2053449580870caa4034338822f12b20734614414d846a043c054814d185a0a8e16880870caa195c427410f810e13ec08782a31252041411e83dd083a3e2c11c8ffb038a1a22494c24105451d266198417186d0a8e08780870caa194c32b82a30e923b7449482d114ae29642eb8ee09253043c3a48edd1ec91d2611f87490546043c04e804f0caa255c4948fd9181a312462281c50a0e120c2338bbd01663fc436086c70f6e1e8434b86e900ba3d1c017854917e524a632a85031376195c32a808705460b443a48c15038a24a24ddc10f0e922ffc0e282a305a2195c04386551251255e3a482a3021e195420d8fe3021e106c20a84fb010e0b4477881e70cba195432c865718c23d141148b9712ab081c4cc474989f6043c32a874913a6105c2818c368e93043c27d841b1de230da151c10f05463b74367841d08323bc438fc6550ca63d02367c6551dc10f767a18c3a8547043c11d83dd17c2105c15143dd88360a8e7788c26829b08ec60d410f89f6021c4dd810f0546041411e83dd029a1a2602780570caa183c30386530cae24a44ac89570ba607ac2ce85cd12aa273c755856a87bb043c151823d020a26ec04380750206013c32a860f0c0e194c11c8c05038a25644ab85d30b9a25542b5838517c23d5c792809f0d123b9a151c241021f26ec0438075009e19543298f61163208dc04f86af0f721b3c37a874918aa0a8c57b810f189a31147558c470b3a3fbc1ee8013002a0fbc08681ef024a080c10380951721043e7b080750caa194c32b82d114ae04440878011016202cc09281ed0406081c1028b930e3e40147f3859d18b63a8c62c4af7854631547b08075009e26ec04f86af0f721d2435687b70d46021c32a865315ee31347ea8c471e8a3d445c84af7854631547b08075009e26ec58c8237013e1ac43d9873f0d5e1ee43a486f50d9e021c32a86530cae0b4452b8a590222043c0098011016204940f68203040e081438f8fe70ba62fbc607471f97622e646018049011d0a8e62a8f6100ea013c4dd84fb163208dc04f86b30f421dec35887b30d8a021c32a86591856307438f82a315ee141c62d86710be630a42f48b2095ef30ac04384671fa613f462d471f8cba0c92151cb19046e307462a8c2b1ec201d4027809f0d661e843bd86af0f721d2436780870206195415185030e3e303c80784fc854708dc03a865505220a8c57b8bb90a0e02cc5da4c55847e2c625f9ce9118852c6658c8f6100ea013c5f9809f0d5e1ee43a486ad0f6e1a5c4dd80870caa194c62a8c45181a3aac0e28c471da63a44621802f066601841ec83a318af0fbc2124c5596323d8403a804f17e6027c35887b30d8a13ec043865918aa30647728fed1829315658c8f6100ea013c5f9809f0d5a1edc38089bb010e19540e28ef718aa152462b8f9312b1315e4dd81c500ea013c04f86ad0f6e1a5c76d8c5f20523a440308c5707460ecc1cf902b18cd3bde5f984fb0485315604f86ad0f6e1c0432986571dea05c46344b199ec201d40278bf3013e1ac43d986e70d5e1ee437a86cf0d5a1edc34b89bb070a2c6462a82d1181a31340e285511e8d3156303860f0ad613ec04380750caa194c32b8a5714b204440878a55002202c409285d303da2ec48138203040e012c625c08f1731)) (q (ReplayFast.packedGroup 6 0xac45c480f8854712f404386550cae3fcc5b840ef81de05b60438b6b00ce3d4c0b740ef984608d46158419180a014c0438b6b179a3ca45f280ef013e028c77d8b8c820b00ec03540ef9856106460280530caa1ac43d9873f01de3a8c2838c2108ce0cd4344839281df309c25e900080e30104038408781de08f432a86530cae0a8c36780ef010e041411c8bcc820b05b40438bcf17960714329865505463aac1e780ef0c96183c30386ad020a15ac7b38f07121a3d143a642a381de08e432a865707ba048c00c801f1de605b407780870c961ab40828749091231043a681cf17ea067c13a82a30b3a081c5ca42a38caa195c09180ad1e3204945ce816d054602645d18bdd00563eaa2e7c7a10d7d122615180870c9627342ce890e854703bc244823d054512262e780ee8547122432a86530cae1b3c244816d0ca6195475580ef010e013c5e58bd7179e07141518105083a154411c8fda891303bc11e80ef0912173e2e7823317cd173e05480a701de021c4598bc6891303bc11c848902da03bc043864b009e015c32b86ad020a1d2420e84191f1617542e785d717c2071449781eb139d1ab612080ee891303bc11c848900ee01e46114489810e192c0b680ef07ba08e41208749020a013c04f86ad0f6e1a5c5ee859d18a2304a1eec0ef0472090457b416d846603be04386550ca6195c1ee8bd3024600845c9808707ba192c0778c0d046e30742ce823f189903be04383dd1f3603bc0b28f6481df03bc1ee8c2d010e3e6c5e986550cae048c05b8ba917ce05b434b87b70d821ab403c80ad009e027c078841708ce141c62443dd81de021c32a83dd091208dc11f8bb50ca6195475580870cae2c5c32986550cae1b8c3678087009e19545e78bb31e522f7c054841d013e1ac43d9873f1ed20cbc19c8bd507520e2c233846f0a0e2f6a371c087009e3bcc5e78f2917be02a420e809f0d621ecc39f8f6900420cbc19c8bd50752405a244cbef01de194c32a83dd1d560f3c043848913a62f5c60880a91de607145df448981de0f7432986550cae1224367c1230d4700841f6448985460f3c043804f17be2f3c5e58f67083a02a40e28f6906722f541d48fc50d2200340d842a38ca619547558087009e08ec7b4802106723b545ea8bcf17ae2f2c5e6802f075202a40e280610d2e1edc37182a31e8d0f76043864b09121a8c11b8af71de6255c24486a3046e2bdc32a8657024602dc056802101de2f9c77983dd009e1b3c62c8bc1175a308c01580771252027c76e892b8a063182494c04f0d5a1ac43db87b30d2e1b1449446cf89121a8c11b8af70caa195c09180b7015a00840778be71de6021c325874907ba013c03c86cf013e105c20c8ee08d9f021c3258237109e013c35686b10f6e1ecc34b86c50d9e16746108ba3005624a602f80f107461f4e23383988d9f1ab43db8697009e2ec4015805d03be31b2351c0870caa2ed4077848907ba1f4c5f38ef30d462fcc4e946a3891203bc1ee87d312561a8c20b84190d9d1a8e7b8820300f2195432b8123015a3c640928be71de6013c04f86ad0d621edc3d986a30d2e1b144948959174202045c5805d042a2e7a4acc079137524a60278bbb1252301a495c6550cae048c0568ef3163225623e9c08717be2bdc5e78bd917ae2f2c03c84190fa6058c0878ea317651f4e054804f013e1ab43db86970e02071405486530cae1f4c00f8c688fa7021c0278fcd00ba2f24013802f02f6009419b8bd487bb122407780870c960f7411b8af71de62f9c4ab86550a062bdc32a8657024602b477983851e56021c325804f0fa601e404f86b10f661b14427892b0b3a402c078492b809e3edc613484f92562f123e9c04f18462f04630807708de3cc23a4cc331836167461d43dd97de1954281848901de1d247798be70caa195c09180ad070a3cac02787d3013e1ac43d986c5176e122407787491de61f4c32a8657024602b43098607056e2f9c1c28f2b07ba213c7b889bb840640723e9c6110c0e0e14246860f0ad601e46328bc118c23db423787d2909f30cc7de8bbb163a01e47c243dd8e923bcc5f383851e56013c5cd83dd109e30cc03b81771eda406a3a4c3850c0e183c2b58f2b010e19545ef8bd917962ed42a88079010e2f3c0e280a918a62f6c3388974891308fc5f786550a0603bc4dd8a4f17ce08ec0278489180e30145d08c1500ee2ffc04f8c170d5a077c78a448981de26ec5278ef317ce195432b8123047602b40108749038a30a45df848917861c0c5e04bbf8e062efa244c6070c220e6c1d083bf09112f0e0bb8077009e15247a68f47082e1bac5e1877d05323cf23a4c0ef186630c47de8bbb0e9201e47c28c0f08ce0e82614c7031771303e60d874902ee3d32527c0870caa2f3c5ec8bd7179602a40e28a4f0a0e120c5d981630e05293e043823b179a05dc03c8bcf038a02a40278653021e2f6c79f809f1e9a293a4ddc23f13763bcc5f780ef17ce08ec5cd8c3317e7304c5e081c50e052fbe043865517692f9e05380a917ce40925cdc335082a01e432a8657024602b4779804f013e1ab435786b10f6e1ee43d986970d0e1b143738bdd17362ede5db8f8101e12e6e32a8657024602dc0568ef3009e05dc00b802b174a2e6c0e282991ddd2f7632a8657024602dc60d8ba302da30124ddc08717b208fc4dd4bb58a06) (ReplayFast.packedGroup 6 0x1b8e1e781088543021c15046cf8c663b0a366c6231d311b1e19f8398879301041e446c5810e2dfa360c08716f51afe0438b788d6b021c5bb46b3810e2dd2358c08716e51abe0438b6e8d5b021c5b646a5810e2daa347c08716d11a260438b668d07021c5b2464b810e2d82324c08716bd17fe0438b5c8bab021c5b144fb810e2dc227bc08716f9087e10f866889eb01d405881270215122638783dd8f4e1bf21ebc5c10cd10f562e28224861312b418443c3889220f2184c6350c9109260558248860f140c282843d09b507b63be872a835f02a40d7416d9f621baa087c15f05a23bbc18486e70f661c9a084c23300d1027e396874e80fb1edc366406980fa01a404386550cae0424091801900ce2ddc5b880791e3204d40928c411de6021c32a8b6d16c23e1c5ae8b5f00a2058c018810f01021a943dc86af013e105c2818b7a821f021c10182071ee22daa084c65d065201f6118822f00d23bcc3098607056e195432b81230032040c16a8067010e2ddc5b5859d046a2dfa034c069046e01f411f868280fb01f40348231185a021c5b88237183a311c32e865b0cb23c140338bfb044a00f401d8f53008208145d48b91021e310a03ec10902da0b44034823700fa057c32e85ff0c26196432b83251e0a01bc0338225003600f401d8f53051a0c1c1e182911f961c943dc81ed18662eb45ca8bf50256231a0f6cfe91876300c0ba81ec878717fc3078607059a06e432483c30ac10426034823702120c1e11f80688213021c32a8b7f0a0604220b6c07d00d208dc0438b6b1846306c32e865b0cb23c140338225007a00ec7a9804117462e345fa8c1f021f104c09583f1119101f611880699de201a45ec807900fa2f2c5e9810f179e014c5ed8f3f010e2d8c7828bc903760f5c77d8b8480d301f432a8069188e140c6068c49097a30b40438b711e0a2fec0dd816d185a2fec32e86550cb230741128205120d0a8e01f806a80d31954281806882db194c32b8f0507ba019a084c08716d630fc7f38b7a80d305b403e815f00ea021c0348b77182630cc6308f0500a63b7460081bb07ae3bec5ca406980fa05b4043865500d20a8c1838b69182a12f433887d51df60422183c2a300a6042477d8087187e2dec3388655112d042620c83d502be01d432e86590ca6195c1838f05045a042410043d7841602947744307810e30fc5bd8f870ce2027c35987a10e521dec18384fd0522119c07f83d685470f540af8075010e2dfc6358f051dba0a8c77d8b988547300c052820b05450f5604386530cae2db478283d507bb006c01d8b4904010f56043806716d90a8e60c8c0300a606ec77441ed85a201d437a8fe903da081c5cc416d847601a603e815f00ea021c0348b771826308c029817705a23bec6118c330cba195432c865704522e5410380a5133207b44cf86f50f721abc04f84f5125501a603e865507ba140c0b6806907aa3bec32a8503010e0a8c5bd43d585a201f40af80750cba195432c86530cae08a427b8489040e02944cc87cd133a12f41ea8c15013e05dc7dd44f7810e195432b8c3f12aa2d72034c2d10caa140c043865d0cb2195c3088b6d186e12f4782822517ee26641048b8f0076024c76f80691d1a35cc7688ba5185e30d42248a508913197432c82290caa195c5c78b97097a26647828bf487bb01f478743d7810e19545b48b6116fe30fc5bd8299091101f6117807c8213006c03340ef9eb2021203ec60f0c0e194c32b807d046a1a0c0af815d1f9e311c6068c1d189a2ef4751859d0ad6311427d85510212298203ecf290caa184c30380ef056e08d434183dd0baa01f46238c0d189a2ef42ce83d7052e30f41918503010e2dc41c286550ca63fe41e0806b007a00ec7a98b8711d10f5e059817700a60e1432a865314623fe4283846701ee1b1c3d086e91fa206d203ec6130c0e0adc32a86530cae0b4403e8c1317823194029817701660a6450e8a190ce2174c63081b50a0e1bac233877d0d9203da03ec6130c0e0adc03e864b05323fa45e2407d85a2195432986570f9e285450c83d5097a213c2ce83d70166306463581770a0e119c27b80f70d8e1b143d087b30d1e1be4368801703da042c013807d0406049462545d587ba08d43418607010e183c32986570ad617545b88c47181a311462685510b3a1ab427d45d58c0e08d4307856b07ba1a0c30980ef056e195c16885d518262f046328f6d0532285a2eac3dd046a1754341464b9fd230621eec2350d06184c30380ef056e30746028bb918560a641ee83851de219546138ff7091319c451943dd9856183c3038c210ad61a243368a4281df03bc11a868309120f7407782350d06192c75183850912195432986b1188e2fa47fc8c4d0b3a0f047aa810511d204a45c846b19d460e143418f290d623fa46098bed0e3e014c76e901f0782027c08280a317291ac61688ea3070a195432b8bf11ffa0f047aa810511b604a45cc43dd8c26181c1ee464b8c0e183c2b584890ca6195c3258c47181a31146268bf90aa21674356ca61020e23dc7a980668c97195416885d518ca292c338892a8bab195428182d10ca6195c2ea859d14ca19c449645d58c0e183c2b58c5f18d612f432a865705a23f9c7e08a548913021c32a860f0c0e194c32b8b6916e22ddc5bf82d10b3a295c61f8ea30ad61ad45ba43dd8646)))) (q (q (ReplayFast.packedGroup 6 0x2fee28a81eb0b412fe62558bf78c6a3b0a5fac7130ec52fce39f853097e3063c5db4b938c462e4a260c4ed09812fbe21e84da8f0b00a402f8fa10f092fb631a864c97d304ac68f4be7876a0764297893297cb011c0494185830a061c30d4be180ee3e725efc09305f602421efc415066a0e4c7ef83de97bb106419a855107252f6e0598bc697b30f9c1f68bd789be03a25eac079082e1dd25e9c1671e9d2f3e109809283b7076c66481c91bf5076e0ee81c303b632f25c3c43d170d2f3628a85368d57081c3554bcb80920392355c0810d563a4a3e6c0390f991aee1d9844900be1aec0674bc9881e024c2df8428978f01447984bc58a4a18ec30d4bc382ea08140f74bc1883a152c1c64bbf817a04025dec477073d2eee185826905bd2ee6273808d02a52ede2898532976b10bc248844c97671554399c7330f0103a621e84d681c703a400c80e2976310dc22e4bad8b6619a23ecc33f07351f5e3ec86790fad2ea63038ec297171dec3cb41958a4206542a0438397160fda1bcc379003a0e0a5d2c33906f52e8e7618ba18c1215025cfc71304ed2e7630b854497371d241fb4b9989ba10dc22f4b97886a118219dc6150a8214fc026833b06f52e5621a845e97270bc43344b9185e20a2a5c7c3710a892e362708b8697171ce43a84b87822e135a5c2c36b1d712dfe290802496fb10c43b8875d08992dee290851f00492de621b84d496ef0bb43344131819604c25bac25706510b5e12e82d696e71dbc18b85f296e31db42624b6f8a2a168a262c43109891b5e1fa87490dad2db602987431e963bf47a7800d03612dae03c84190ee92da600c819e96cf137c26d43bb866e0eec1cc4b65808e02425b1c285009206925b0c38d029a01825afc02f0152077c1da806096bb148c2d44b49805e0ea41c6814d00bd2c7601d8090963302f408d44cf899e39da58bc2951e692bde0b182991e69299605b81350235298619b8483073124a62da8928823f046c08f80c509a91ef610281750f7926761e5806e8ab717bc215455789761402190c5570ab6186a10ec32106463b7c09f8043043a0864048899d09c6188450e4a5789ca19a252ac299060529461a183410c35293e17c828894973c2c0d84a33881a051c0484a3184420dea50ec3210cd128661df839e858708741614a17803e037a50ac31d0cd1274e02f89cf9f42020a4e6c5b70b5d26ee28e853e933f17c4334499d81c203a405c828893330cc41c54959809a0dea4abc0fb00420e624aac16b01063dac36e492f84420dfa155c74907e50a9e15582a70c3524b62a685e90bb124ae241839e925314742d7490f8d7a1a9a483c3c70849089e11386e691ef01f408647af9e4e1af479987af00bd1ec601480a10f6123a612e82d291b7138c22f48c9881610920a4c1490cd1052e0a5840d0121231e011837c91673a5c0d1484f8c3a19a23e2c7c501991f562a685e91d4e06c22cbc1b10dca1bb437c87450e560d6c1c784950b2d1f3e23780f68f9b112406747cb9d66067a3e0c47901fd1bf627186688587103c04942278dd21bf41614223844e199411147bd9e7607ba3dcc3c105451ede1b485c11cfa14fa3b3c7670de91ed67d2805e8f67102c04947b181021aac0f747af819e124c07847ad828a051c3344221867a0cec30d421f8442087a3d5c7150e1118f617a814e856b03ec31e82b0855f0abc30682b48f533d241c640ef80e603ba3d3c0531de91e960298c24835f07140d747a380f2313a348c0550d21043e029810e8f4301dc7cf479f80f23fba3ccc0791fa913f620f84fc8f2b01547c7479380e63e8a3c8c0491d511e3e32b8eb08f1b055c7f8478782ae3f1a3c2c0732045021e0438c3e8eff01243e54061809e018202ec04f00b9018e027806280bf013c02f410b80ea042a042c07301090226039808883df01dc0f7410d80ea0432088c07502210e3e02a838e871b01541c6408180e602021edc07907b50e2e02a838a872701541c9439180aa0e420dac053036906c602981b08367014c0d940f780a203da078c05101e103ce02880f281eb014407a43d980f20f62041c073010507ce03b81f287bf01e41ef41f180ee07c2184c61d06111df63da87aa8ef71ed43c240178f66005a3b5c7b30ed51af63d986bc8eeb1edc7f047478f6e1e7a397c7b70e8d1c8639787208e271cbc38946ff8e5e1bfa36cc72f0db11db63bf87748ecf1dfc3b347618efe1d823abc77f0ead1d563d387988e9f1e9c3c747498f4e1d5239fc7a70f0d1a2e3de868a8e731ef43ca47338f7a1e32396c72d0f491cae39687928e531cb439c47278efa1e8a392c77d0f211c7e3d0877a8e371e843b646fd8f421c6a370c7a10dc11a1e3dc86868df31ee439946818f821a022fdc7b10bf51bd63d785fa8dd71eb42fd468b8f5217ea00bc68b002d1a1e343801686070b440af83028dcf014c77744f582aa13d2327c61d0c9d150630f8540851b188c14645ab8ca616aa170c65705c1117e310845e89af195426b45af8ca616ba26cc65509b1136e32a84da89ab195426a453f8c3e14fa2a3c61f0a8d150e30f85428a8b187c2a244658c421192230c62108c11176310845c88c7188423145ad8ca616b22d8c6530b6116a632985a88517188c145428f8c460a3a144c6230511193630e864c85cf195c17342e38cae0b8a16fc65705bd) (q (ReplayFast.packedGroup 6 0x3d5e010801d01c93d563aa8b6e9ea300740d24f4d885e1df27a4c635090d3d1e3b087889e8b0fb4763c347067214fa5b8cb710f35061e0c3817b0a812a1e24f84a1150d3a0e05e811c984b39bc7638bb496fb146c6124a69893a2df45344e7d8c6a12b42434c258c6615825c5c70d04fd2d5606587f094d310c46124a5b88621314763844a941b2e2c298485389e62bea109c5fd0cd107d61098f45046e3cc404682fb09be0f8432a81e7079e08e411d8a0d045e08b40fa8e8302060454012819b16aa0bec046822d0312213c3348e7d064a17f415c8ec90ac6214c28a85a30f2e1dec52d86790cfa29a252dca5d1e1e296a5aac65505f6213c5aa4a0d8caa137c17d884f1e622832741c4df1d053cc61178f309d930b5c7648f7a97172e2c2d1425384a608b27a2c4df022e3a0e74184d68427084c26f84d70c06137c32a8ea096ef135c301865516ed3d0e15e8c049e830dd40cd854496ab3d0433b867516a93d067bf8b589e7f1df43cb4a0d941a19dc33d8a1096532cb433b8b289e7b18747504b37967619dc59b4e5b81961f9a10bce5b08a1084e0fb8213042d3cee31a84b29e6308ec2f9421789be195410b4f2b877e159210bcf2b05e619a430f822f042d283650786751419085e17982169e57006408d4a7d893a127c2488a7c9e531274248885c98cf12644364217845a05ec0d242138426085c6334f2595ba19d456f4c678472319a78ac67511e5398e33a8a0298cf05bc1944bb38ada2eca37dcc670df52f4e0298bd28fab029c0b54085838e1f52019c0330109344e7318d12989f05846274b1782c62c5a772c0ab049d1e7e20c879e8f3310543cc44fd82ce13f23c9c0290f250a7e26e8ee48303060414f4e9780623a5a62dc0bd18b53c3e2b68bb6970f13845c34f0b817a03e23c1c2630f05052e021814a9e0f16fc2d985bd1e07024c77bc01d07cd3bd62a886909de3045c26b86191d493bbe03a807705ad0eee23b83ba9dd3083c1fb86ff0eb13b9e0c9820e9dcb045c62f4ee184d20ac276fc4a908b93b7622e8bf18c163b0a3c1c2eb05bd1bbe2b98bf083cb07945db87830ddd3a6600f801903490a7e14f81b89b4305e40dc4d158a3a16d42a04b6186620e3a124c20504911a465b0869097d305dc0da4a9f8092039a54dc35517992a5e68a8be91b41162e2c0858a8b9b173454d85cb153d17362e885cd152d16362c58a930b1a24ca2c5c58f0b1625aa07acf1101e9343e0bd81a298bf10dc26b42218c360884293c5270049233619b8398918b343c0e28e989187134428148bf85ee317a45ec8bd117e23140c888cc917f06340c788d4917b22f44618193117d0ab62b28561055a18e40804bb38a262edc2e88bb29db715440d84ed389c6118a767c13701213ace218844a9c4305cc7104e47833e151268ac12d024e3452712ce4b1c8e16747124eb182ca11bc0784ea987f23a2c753cb9906f53a8e22280ce9d3306fc6e84e97825a028c0414e938d7a1b42746c3f1010539ee761860b08bd243e01880a3121d399e29f861508c51e1e14c87869ccb18e424640858416021272ec5bb1855396e3b1871304fd33661d583b119b1344e6898e5b076e3972689c3b31a25398e1d483af075a398266fc1770f4d337667083a519b9336e66d8cde9c4306ec3d340ef806a081c0774d9fa0221a9268ec6e30d69336e66d83a719c9344e1da8e629937146c2a04c93993632f22b4c3130cd115962b486090ac92e562718b94921f04b44874c7d98fa367c0958d1c98fb04b40938d1298f70cd41ec4bdb82ba2f6a639cc7118fa31bc0948c7a98e331c4639812b192531c6096812718e1243e041890f019d387e2de85b307cd2d8600a800516c1383638682769b8f16ec29f4dc1805e017c1acc3591b771be434c4db78a2614c26d9c63705921dba6bdc5c30cd1347e2368d7a96930cc45a44d0f9b8e07446fa4cc5837606fc6624d0984b606442898bb70c5e3c02664c1b51e2203da651c2f502dd327664e8e1f1c2e152c7104c9d993a39942a68e66993b153c2a88e6c993706ec6644bb985f62ee2636c1c7194531ae175866898d332640e38c9a98cf07340ef8db298cb36dc64e81cd1b81318e270866898c335bc64181cd1ab9317e2e18199173a0a2262ec51b0acd1d9e31687671d9d1a4634881b098b711f407d4c5986620e941c54c5582e606c2629c4e508b91e8600e80231ce2118237dcdbb038a36e2369c4030d570ce41f2410b85a2081c369810b0006004435546d38daa1b4c37d86a90f4200140404c5185de39ea627c4bd022131360b38ff49897057405980f6989313447564c4782c603da622c5a518870d1c1f34c3f8e721c2261ec2e9177530ee41787e9019621c261cc65705d219a261bc3a1079930d601e806c986712bc7684c3186a630be28a8530985b10f426a87d90919111e2fa84470a6d30ae28d853e98531d5c3c44ba58a8214fc0268ba4984f099c06a828c984b13b425f4c2385f61714046822898430d7c1b78024983f011c04b4c1d996237fc1d48e00983737bc701859d1c152e7e28a8533173e1e2a525ca4b00c130661788288982f12b45f64c158c661dba609ce351b220a5c70646818eea1a02608c6350edd303e2dd8668981b16cc2d64c078e7e1c3a602c25b04f1300e6a3812919dd30066848d0d0532343a5ffc5150a65) (ReplayFast.packedGroup 6 0x30f41748ad511f2064c553807f16ea213c2658a271d4a096c30689950ea60fd24cac70d04ee24fe15c876e8eaf21ec264c0e70dae13243ab88ea9237123c3674757880a391c20280e70dae132430183cf11962374469819306aa2a6c3c4875707e52446335859e9197234433c88ca8daf13841778ef089931014723840501ce132433980cb079e27a4470807f122219e461e8b2703260d541fb875314721c3436b491181962d2c1aa8c3d156123864eb8679138513262028e4709911e764ed8679138918060c48c9a8993238406580e714ba10141e7891b1222265433c86010cce132426582e31d4a0bf412c860d0c2e09a43ce807f127e28d431589a704f21c3c38487550e2a239414d8b250356159a4d3c2bb12b51e7633c8ab90d0228845d38515032618ac38787090d161cfc2178bcd15560d4c73e8a6a8c03101407388e1132a24441e7891b0196195c300807f127e0ba442789fa8c03039c52e8657079e269c28a8193187a0ba461c884f0bfa1804511825b04fa1c3c3aa88e50b3e1e7456049a78cae1d6455e499592220f3c20280e711c2246c0658a5d132a199c26484cb1d4a096413489a700fe24fc51f89af04f21c3c4e4c74907e926be15d896c934f2b2455f8abb1656064c38787110e7e1d845e68bb506a62ab473e8a6c932b24441e7840501ce238448d899500fe24fc4d2c6d916a1265636c8ac892230f3c20280e711c2032c4b389110cce132c752825904d2265433c89bf1322269413c870f0e7e2a6c484c1911211269615d8908932b272c4cb8355134a263615d89129223101407388e1079e246c4b380cb0cae26341aa8c3d05d2213c4ca825b1222269613c82ab0e1d244615d8910931b195c4e4875985d2213a36cc61d187104c606583f70ea61d643ae86d9089e04c4216810309ad259e4d386791349246e065867d0cea190c48d807f165a24fe0c9835516ed246e55f8c3d0a2a064c595870f0e7e23d62998587127d190e33a80cb1396269c61e851506aa265c7a1870f0e221cfc3b0864291c3101472388e091db008c00e896691cb14642e9859e91c3039c20283cf0706238433384cb05c63a943068a0111fe262c28a8355131201fc1fb87510e72167c2e48b7291c30e0c2028657079e0ba44278a0513ce26341aa807f07ee1d4c3bd8a9b031e246a3cec5c90ac10e0e33e8e62841f2dc477b8f031e61039e073820f07061bfe472867911c1083e07384051c8e23b41078ae90cf22b62107c1e7079e23d45b7879d0dfe23e40c9820f00fe2aa433c8aa691f326bc33c89aa91eb2b8c33c8ad491db039c46fc9ed0cf227aa073c4051c8e079c1e780e70706237c475c8f90cf223b246fc38311a62dbc3cb877b11ba22f645e8a9a91bb237c33c88dc91a723d433c88ea8c07236433c88d287071384099c1171872180c26b412f8cfa3c52073c40516e2391c77b8f0303ce29741e7812501ce0e0c4f180cb025e27542658133130e27a41aa8ab10cf2270c0c9807f1dd12ac64eb879b00fe2e6c38749e9956a19e456249d585d2195c4278c3913aa27a4561479b93ae2ac4522412f8196079c2f383cf025e132c4c3813316de1e5c3cd870d0eae2e9c1aa83f2974f2cac33c8a2115622692595c9a7144a2ac60c986d784b609f2337cab90cf22b22099c3cf0d0204cc33c89bf00fe340c337830d19f104ce59689cb00fe340c28686d7026527ee5a8867916551a065588679157d04be0f38c3913f6180c5d58baf17022dbc26b8055083601cc3ce810305ba1b640978ba70a1a028c0ad866f0d0127ee1748657109e30e44e48abd13d301fc5c049e393c619ce3398a0a93c70f3c47f8b6f0f361d5c4c5835507ee01fc4c4c98f0cf226224c5c9e90cf2278a47fca070cf227ea1c1c1e7079e0e0c47f871c930f0ba4134830b05c123fe0f3867d0cea2cb45b787970ef6271c55d885783262a6a1c1c85711fe19d44f48a0700fe0d541c18b6e91ff262c4c3835516de1e5c3bd8c2f0b0e23fa798c2ef022e03940a84e479dee0f9c0118967868e0ce4723440585da10144b381f71e611eae14d87ab18093d663c4878b0e261d845dbcbb704f93d1600e80909e63095c792c225045230a60228090976f17e42274b77953630a41fb4b759e4a284633c867d15d923f65ac86791671190e298864308a123c647e867911e12806508867914012dc601083e695e30ce41f341198886046426b4aeb83222eda223c4470895299e1aa8eb694bf195c1348bc494bb0cfc1f3496789c2045c5bb42e583ea0b94202c1f512cd0b96176865704ae08941148405043e0fb43028021023a0b924b3c4df05da195c7508605061a0b7a47dc2f316e915e62c8857912cd23ce27984be91df13c45784721803a0ce423182d7816e037a0fac1f505ae139c17d808d03ee1a8c0918f5902a10b5e7988adb03ee3cc40f383cf13fe2cdc7a288fb16522dbc3ce872111de19dc52f8b1305ae23ca477ca5d11de2c3c16bc10705ad23ee33c867f11f62c845338b4f020e2dc45b74adb95d619dc33c8ada95d72bac33f8ade9eff3d9c7b8cf6d0cee19d459e4f6d9ece2cfc33d8b409ecf19e433f867d16b53d961fd884e890f18d47558487087e0fb27b0c67916af19fc45c4b37966e283e33c867f16ad27fe50789ff0cee280a507c6790cfe283a7aec66b097d3d665e5822f0459))) (q (q (ReplayFast.packedGroup 6 0x12bc76e479d8c3e0bbc32b84e50cd216ec33b879b8cf2227a3c4cac907a60fca3abc5bb109d1d0e30584531d851ce60c682768e430b0429f471d885a11722fec61f0b8207d2107c4e10bfa083a375c4350dd5134e44e867911690a7e76383e681cf039c14f84d307d11c662758a2c8a1313b4477429f81ce10dc26e84d70a120a7c39083e68dff064c48446eb89563d22339c5e30aca190e11885f28c072c4433c8b228b27008400e80de8a13039c269c6210b7a138c61c44c989e62be2202c70d0ef609f42028536895b012c1be44878c8a2f32202c3490192118a1c1cb4111ca2cca1a6c63b0441039e1a685bd01ce195c1748f6481cf039c5ba43758e7e1bba0c2c60d0edd039e0c280e70b7a0fa20d3c7270e8506160d3861d030a0d340fa83fb08090d4e15d827683eb195c62841a7830a039c0d3861f03ea23b41f58c3909ce04ba0d3c18501ce07d432b812f05de0b941f484e70cd23a2c21083ed004600740d383750f3a27ec0c98bfd06a62a9433c8a8a86eb19d433e8b2d151a271c0c9835317f90b961c18a0083eb095c07383e905ca07d4611418581ce180c0c288ed07d90616301837501ce12b415884c90cf206144fe80cb090e2c3451c81930862096c4af827d0e1e1c4439f87610dde113448d8b2e89930f3c58f8b4b141610c4065879b0e121c447628761097e11342848b3a895b0dd47bc83750e31121e1e789bd1386309453489b5134612b42434375869a190c1a6860305d2134c1ba86570b2619e41fd8421109e1bfc54584c913f5197e33c89b9132226fc218825b0c561454375877d0eaa1dc47ae859e8b270d3430184d306ea0fec2c986fe89a70dd4073860307d2134c321c61f07f630e2269c67d0cea0fa459689c70326134c1a989ae8c07049407382e507d1164e174865707f6108442789a5154a13260c9835309a50dd632b8383069a0ba41fd88de869b0fa4073c0e7026321ec33c886e8233079c5b740e781ce16f42df83cf0e3a046447585bd0cc619cc098834d099227a21a6c5bb1696061633c8b26826316fc470411981ce16fc2de871d06ea04640c2813103260d5454d87890f161d843898bb716aa19e472d413181ce16fc2de871d0b76234c0c283750232039c2df85bd0e3a297478386630bce0f3c065807f02620d341a786030cea19e432182b10cbe15240718cfd1a06341420d838d0b261a0639287428cbf16ec51a8b25150a096c315851911ca0c243cb8f4d15f1190e2dd89fa8c07039c3318375023206141e7807f02620d3c06585bb152a180c5a88309165a2c0c5da89c90ebd180e07385bb0cfa2cb20c2c0e70b7e16f438e88dd06ea046407385bf0b7a1c742dd83cf0196061434085150326180c3218633138a068438780e30eaa24446ac46438cea19ba301c5bd0b7e180c158867915662e9c61f88e48c0719d42de866e830b032c2de85bb0b7e2afc0c981851592134c1a98a6d06122aec5568bb50ec60ac43898b2a89a7032c7ac8bcc830b14541e788f50f021e2c39c871316de269c595411981ce16fc2de871d1196134c301835501ce0dd41e780cb023219d40c288d9042f1d4c1f941858b7e1e7208cc603079e039c33184d306aa0dd406585bf0b7a1c743ab81190b76197c0c289970c86276c367848f131a235410b46438196190c7a181e71eaa1c3a301c60301cd134e26980e68eaf16ec2df83cf09a6180c3ab88cf117a23423abc5bf079e032c3ab86750cf21e7447887810e7223944e048f186aa16fc54d819111b21e5c472890c91b31c343ae8451089e123c2fc8651057209e23abc0cb0b7a16ec2df83cf13a21d5c4ed82b1132e23643c58713131a301246cca9b11ab064448942b184d230f41858637059208dc158475786aa1454321856f03ce2832301c5bd0b7e259a269c5bb0b7e3afa1bac0e70b7e16f438e8603079e039c2df8f070b7616f452e871d0eae0dd446a84d306aa145403f83f70ea61d443bd873915362dbc2cf818f040a17242b2891d0cd608c469748d593ca235403f81a1122e038c61d8cef1a0a074c0e088d799ea1d661188cf086eb16ec2df837509a61d6446c88d7117b23943cb877b11791d661aa807f07ee1d4c3a8877b0e722a6c0c7891d11ca2462269c5bd1315061631d8657130e30f42698ef7030a297c012475781ce16fc4c4471d8cc6083a1bac5bb11fd04ce2a3854106ea2dfa073c13301ce137c32b875916e91b5e12d82768c8b301c13f45fd85de137c08b86d709ae186411c82e08583185c3c7413381ce137c099861f187104ce07384df058204cc202c6d9025f04bc47842c181ce137c160871d0db223f2160c40501ce1d5c26f82c10c8a17f437f819309be1b6406589d50cf228ec12d827d0e1e1cfc5e6835308422a2a4eaca4904b609f4387873f179a0d4c2108aa48bfb032c1e786ff032617f24e2c93f04fd17f661c8c3d061617f40f3823716de3b843cb82b917151bfe36c879c8c8b137c36c89fa8583032c33a867d165a19144e3819301960b04387873f0dfe26be2108a8c85833d0c13f82c11249191628a867d0cea271c0c989af0e1a1dec13f86450a6526be1e7879716de269e0f38c3c91bf213c50047578706137c36c8a008dff161461844c986aa01fc09843f5831a256a073c0e70dae132437f84051c8e132407384050cae0f3c46f87570cf2) (ReplayFast.packedGroup 6 0x1dba286cec11cdd130e46a898e8983222c7cc87710eba2ed443d43f789ce0b92163c637058e1dba1c1c25b1e010d3e27684f115e90cee27684f110f90b962de884e858314145c64279831e1fd2137c1ad0aa904661e983551d66296c3af81030eaa0464752418794a20e8209cc3551d663d1c29c411385de195c3ce85fd027209e40c3883304c618043a4878f0206044c7b8826f05822dd4172867515720e0c54542e595760e0c54642c1962619d43014279827217f43ce82b105820b9408b8279069e2b6c56c8aa7144e2b4456f89eb06760f4c12d8ad711ca250c47a8797057638321a7c27905ca045c16082b1027217f43ce830b067620b44468431113a219c4518843103a201442f889b07a618ac12d82bb069e14641fb427985ca04e43ce827885cb0bbc09c820f05ca0c2a160c2b1027217f43ce82c10206045c13c830b10de223444e886707a6130415c86510ede123c3048a5b0692371a260c4311cf21dc4386882d1086207426088048617227c15ec677114509e608b81030bfa0bbc32b826305960a2c328876f019204f424786330eae2cdc56d830b086211343af875b0eaa3b1413c867705790b0617782c1041e130c33187210a820dbc3e544c385de083c286878f09860612286c01b003e1312261c2ef05821e3c1388c210a861f2c022877f02a10c2e5898677161d083e131878e827317f43ce861f05de19e43378187041e233c56d88f915a62aa457489ed0b7630e41f482e507a60ac408181391452096c4a582bb031a09dc3848ec50616130c184850d14ee0cec6de857d15c9233e33785fd041e061c33c879d119e225c46cc8b510d6246c43148d18cf2262c505891b13c1233e15886790bfa0bbc1848f6105ca040c46788d10ee20c2c45a48d18cf21c3441b884d04b6234415d881091a309dc412818d1021233e33c88968f1319e445c47398a7e01340cf466f8f3a19bc56d8b7504de1ce2337c6010cfe19f433c85fd119e19bc5ad860304de1e22467c60104c619fc33c85fd0f3a0bbc32b82cb0e720a2c184878f019204f43ab8ac7160e2c8450783d318491dce467885a8927124c42f460185de098c08b878e841f1e74107818705de045c16084e10c3e195c2828635087a186c26d82710c0110fe305876e84df0bbc131874911b216ec1378dc70a82044c7d3438387a60d3c4898a5b0ee6128424d8755087e0e0a3a8cf090e7910fe28d861f0c72186c21f87508927124c43f48cf892e21b23a8c37b1d0a150a3a4c0d7033a0a3239cc2cb0c4f1dbc79d86508c030f9c00e84c581ca1312260c25b0e710cee2dd86331cba0cec64d435384b606341a9430b9f322ab44898ace85cb0b042dd87210e92150215ecb0f156e2cc41e988e484f32aec4898b12830f061c7bf84e105de195c465420f822e138410784d8830f0b940c386030cea19f458941878bfa180413c818684df16ec3c7872104de09c461041878f3a0bbc30f8b75106619bc21883d3057a19e47b385bb18720c2c524825b0c4e0d241b7835f030e2344752810309820aae15587728c4f16ec72e88f10c5e2d4a15ec8330cde0f4c3ce8b7508620bbc30f8b410cee2cf42dd8c39061628ec12d862b119e23c464d836f06be06240c388d11d4a040c4b18919057638343b842798cfa19d43ce85fd0c020bbc30f8b7510663db44e38abb086216ec61c83d3061628f412d8627057a23c41a4836f06be09e41fb88d1030e1254288851905be2c0459a823d0c721d42478c7210a7e040c2888ec11cf10c2e17789870616244461e48bd8a36150a3a8c3950acd180617285fd1212180433e86030ea21e2621886790cfa20cc552849d069e1e2448b844a8ea319f43374601921217f447e879d0c0228ec4788b111672096c45e43f78d161df438487510f2e09dc1fb82090b4522f655c83d315160d3c1778b410c5619dc59e85bb11fe126c4678e5d193618e419dc04d067622f40cf48cf9666233c1c148ff8b760f4c2258a5b0ebe040c3aa83831cba326c3a4c04d0f95180633a8601162509e61778eb314b61d7c3b181030e921c4c16083f704f209dc03d80c90312054433185408c0310c433a8833147a2a3447f8f6d04b6189c15e84a11d6616ec3ad87630d161c4c28c82770c022cd248dc43107a612741a7844b07e6245e3a4875e91fb17f447e879d122e20cc301866f130e0f4c08188eb14b60d3c4304919957223c45888e79167113160498150898313042628ac907a62d6248bca1115b923f62fe89870206242433a88330cfa2c4c47f8abb11fa0f4c52d4913886239e2488c139045e0ca2484c79d16e9130621884c091ff2aec1a78a8c91b3148428f88d891fb128442f44a395be128c53b48f5928606344d548f1962210c456e48eb9142218424e8878830f061c46c449b893629f442e88788937126c47888ea89372b2c56e849b14dd23c624a84a114f523be1cc856491db218c33a886091d72a2c2498afe91c3098c06d82cb0515237e46f89f909d627ca46fc4f109da27ba46ec8d105c1217624c84a310b9236617788d1004a044c3c748d390be126c43f48d184de09c40124865910a0f4c43248419f322102171c3ed0825079e2d181e705c5233e28c8f3e9197187c60748bd8c3e195c13785210c351e7627282ef0c3e195c2fe86690b761e7445e836b084522f67b684e50846)) (q (ReplayFast.packedGroup 6 0x17624c8c5b51321270e05a80fc9383032c60249b5830a0a2433289b485d70bac14643978a4a0e5c2b344db8c2a310c26d49bd8ca616dc42749b98a46158a4dbc66708bd26d65d0876e91df01343cb41ff8aa2153472141f783fe07dc0894183830606e2152c02b0162049c053810d11de017a0c3c1810742061c01182a5037126c60b2846b0f0126be20d8c589357105419a838a934f0ee453049a58162055408649a387660fc44e947d58a16056c3ea46bb80561aea18ac3150cd11f3e0b287ce932f0cc41d2844906ad26561ff8091003a0f924c8c51d0b55263626e8c5e93173e5c5fa8bb4931302a40304987832209da4b3c69d00bd1ed605387b492bf139475d494b852a0a4c6c249398b7e095c2f946298c522eca0d7c297035d233e2d988ce926317147a0491b8b822e3a019c0a5006504562708114832b170c0ca483385d620ca48cc4dd1761245e05a80fa8f5315443d48eda9227055c3c049118dd21a7402e80050361242603a8bda91ff012c75a80e091fb0bdc334437b80960dea47ccd1319b523d6305860d018d23ce28f83650a7d042e052810a8ee71dcc2a348f1863601a2477cf130d3123ae1f5806891cb09b409148e187d201a246ccded19ca06fc70e48d5902219e440242b5833a0ad2106c1eb0419234e024819e91a307ac34a8c3f0b41073e35681cf0bfd233e2ef85aa916b22d47118d2d0412374a45ac8b5040a082c69548b59a42081c6e747578d5a01a43ab868889172fbc28284d8822b04542454405880a23ba42ec22f046a16aa169c1eb05a5215e2dd8540839f08e40e782070d491ce60bd820082fb185c0be87389067098c14547f58fea228c33e88ba8feb19d433c88a08f97007c5b447b3809a14fa3cecbd1029d1e5e19c80248f0302bc078477d8cea19f4451477386f6147c2a0476d84ae08943aec23906511d6e250867511d51d5e11c8d9e8ea716740f747219ed201a21a2c34507c90ace07d82b2856b0be439042af856a0aba221c4e1088604541f384da8e9319e449847219d0a197c068828a8e3b00ac02f46f590ba234a0f1c18d03c51a560c68f7a8cdf0acc060861a8cbf0994133802484d709ac32f466b808e1eca32fc26d0049180e7178cd7038a383a300c6011bf2077c65d4601838e0734663459f984e0a3413280248aff036c147452799a238b40e28e0889471394738802501a6117a250c5270942128a293caa515da12745a044a18942127c546433b86762234279887e8a1b3ca43b944c5912e0776275888a83b7076c0f081dd039632ba261c5b90ca619a2243c4871be2073465f44c189c2135225fc3f7109e13841f2448b8886135a243c1c703be32c221ec68d0db510c65438874885b0ff433444058c72158a1f9c33707390f4e2c285870afe24e21c1cf011e1d0d46272845e860f05ec76542778d2a09da160c2550659096629285268227044c33a825885630d2438e425984b2228a155c58712c909c6026837d0046068a12cc67d0227044c4508113041f19e445d41e78ade161c4ae413d892a21fa08bc1191131044e08b81131132045c08981198cf222aa08bc11717f204f444e811703ce140417782b1087a139409e81130cae145418583f701ce22344168119085a17e421989b116022aac0c983d3080a1e5c2cf866b0cdd046608c8a21132228f451583d3032613cc33741198a2a096c08c86f50eda21fc43388a307a623ca08cc62b0c622c0208bc13d113a044c08b85fd04b209c409e82b106160c241bc888d105a21bc43383d30e42064c32f89c6822f04f444e82b1027a096408b82710232083c1558a21132227745158a2707a60d540c984f30866122c5e642ab856204f412c811704e2083c08c862b0a2a20b412d886f08621a2c3be87810ee20aac4d8885715550aae21884f3097e0f4c433420f8a2a26e45778ad1145e27d43018631085e0e0a08ccb0116762c4c5018adf0866145458089c7147a2aec318819304b63c0454d411784b204f417782630596083c08b8651091e2274446886f0232219a12cc65705de139c172830b027b04f45fc813d087a139433c82b105de195c0f38f6107ee20dc44b8259116a19e41608a25145a287c1e982aa8583145433c825b058221ac12d85150cf20f4c1a8850d07e613143a942c18cf229b42608a7e84b31eec257860b0ca2117422f82b90692032410b84871169085e0c984c283cf10dc160413d8cf20ac41778657027a18d42fe81e71ec20fdc1848259112e085c33c88d8842f19e451488f915d22aa453b825b03260f4c1a88995042d096633c89ed11a227e20f3c5fd0c6a19fc33c82ef0cae045c2708271170e0b94183878f13fe283c4ec83cf04b214540c98995061a1e5c0f3413d85620bbc32b813d1ec20fdc3008679116a213433c88970a2a20dc12d886b111613061e9850c827b1874177865704c60b2c107828b0206045c064813d026a0cb44cf867f0cf21304590472188620d541e98bcd0f023b1425f84e901ce0d541e981a11bb91a566038bcc8cdf06846f442ab86a20aac737450d8c6210cc286448b8d2a1e0221ec2ef11c109c615882ef0cae045c2708601170e10f4183878f04e203e4245460393ea215c557460185de045c16086190f1d13164db8a2d0326096c4ca860b0809122e31a8a5d07ce122c00e84ab098917f631a85558596) (ReplayFast.packedGroup 6 0x120c1d083990a920e8c7e24b31817a33ac0608099013a05840aa815f1a0633b467c824102e608cc11e8d0718de33d467881c5165e33f450083a3075a0ea46808cfb084a11e41fc8b670a0d2cbe0428d048803100433445a582be02b4010817705a22bd47af8111082a1b9425d8cff1ec60fb42cd81f2890b0e842d284849657120c1d0455f817e02f420f841d0832340c67e8cff1d5e271a181cf9d03da0c0a2acc5590abe186a573c31719e916962d28bd895bb0c64676449d88de154424e4989838a262254ec0a700bd29263768f230e8a1a5c1c6800700c503d614c80f5036527be77e8be8938b0734682492d839a2b022d3c5230b4e158a3d3c0ab015233b40b98c6e8e5b107420f841919fa340c67f83bf14511a0611b8cf28bbb17a412740058f4e1dd40028a48810b08e411e823319e633c467a81770bba06c405486ed0e5a24b42ce808519fd075e0338c6e82e7075c5f58cfd02e6341476b8cfb06623c1411f82311a0e1a0467a48cf846233d20ebcd05119e33dc0eb8ad2919f34147828cef03a60c8c67a4727878227bc747459785321b9c376874508da2d820b9ccf11a0a05cc6838f0500de019c67780410382267468083c10f510eae6778a8b138905ce678823519ea05cc5f58cfc82e734140e3899d1a023b5c67d83310756153c0338f05004e33bc54581730b2d1a062f486808d270e8c1da839b066e33ea2eec54d15b900362a4823719e608c467a823f1a0e01445f08727001a17740dac5e91a0900363388b268017058c028829900163d3c7c28f8d002206d2005c00b001a33222ebc4670a920e8c1ca8cfd00aa1a4a250c231046633c467c8177053212760da8f11189510c6683841d083e106467e8d0319fe0e5423b8d010862233c215443188ee0e5452e8b950d9e12842eb8431153a2ce424e8ae68553055c0ac8ce9055233e2593c5051a050e461c883af1a092c8e4f38d04963f01dc7a74b13867e3a22588c54f1a09242e6798cef19ea088c10281d312152c3620e8b01847e341a57fc24119f12be61918cf68d03152c67d8a8b074e2f04340859495eb01dc66f4aef838e3412576c551083a3d2c7c6838d002a3b6a574c3f915e12b961fc8cfa95c716f42f94ae1847233ca560c54d14962b02042c5e90a9a071c11c8cf302ee3d7c04286ed1e460814396869719de17642cd8a5d07f233ec5af87b918dd2b7e0b3815f1a0613446754a4b8002003452547038e0633a256ec2411a0d2b6605680f895af0c6467c4ad59a0a0704569cf0519dd2b462a88331083a0e4a565c04901c111ee0ef81d11bd911d623d84750c352ae655c887a890b121430d4ac990321f6c0658812958f0cc45e04ac58cfa256a561c04d07011e160508784958307347e24abf87fe297255ec6331373177c4dc4abb80260e2a4f4c94b1bae38240df8cd09297252c0e681c11949252e6e281d9196107560ea8dcd03c232820eac1d503ae32f2293c2b91296304a243c4870a4e31dc0e38c748a4f07340ef8d22890f34c44f48c7883b7076c24385268df71bec6348c9e95732d5441b4ab7933a288a55ac40d08492ace5598dad039a325a559c1d903823262556c5b315652a1e6308a87191607146b34aa78186046a543caad038e3202511ca23156a2a9c5434a718a5e29c255aca2303a607640e08cae90bb16cc42e8ab38bc217ca558c6350a092abe5c982f501c5217e431867910bd12ae2558504952f2e941bc46ab8802131c35549ed952e27b2556c1cd03be35724fec5c51d011cae30686170ac11666014859913fa1cac3504aab980634ea554cd171b3204ac6a34aa7839a077c0ec8dc289131a54244820c953704ac68c49df98fa277a545ccef0a5e33ea543cc6d194129f6094816a826717040994273804600841394a778b8214fa536c5bf109d209e413883d01961f724dfc0af02ca03c237fc4d109fd0fd637f83f5137d29ae39d876894d3069c1c8414d829a26aa52dc3ff084d295e7b58e9694931a5c02e4a3f829a018a51dc3cd1473102c5b2499782c61e02107c20f114120ae41587e3019621b2262c039132d0cee19d84c5114509be317826e946b08fc32146f19c12362c14c8e3683c71bc40f14a2f8c420bec52b4a2d83220aec12d8b9e945311dc36348c78036231a513c26505112896271837108b9288e5118c931959288e51181c5037e3752511cdcd03a237ea510c65d0cb208943ab499b8cc6199c11449838076024a480c99b130606444804a1f8e420ce40344a1180961172467c523119d283e2e08546817702dc05d84d6941b13942314a0b886a3b7a502c12d024e3432500c41d1de927fe236891286b300bc19983f106b227f6050806093f3138c23249f393e604ac0938d1a93e734440968d9c93bf277c67e4993932633c24f7c01d00d527b66808d450252353a4efcd4d0252350a4c9cd3d025235223d4ccfb19e233f420e817306620e943d449819302277c0c68992930306440c7898093d716245a649e9838a34a24f3c1df00c91e46142879093cb071448849e380520202455c675115502ce05980f08f6b055c3da49e19e3217524edc2cb0ca127661dc88cc93af00a402f49d5803200841be47ef8fde19ec3f649d3817a03ea4e8c01900d527265928ae1093e2d124e3c33f074127162a68c550dda1cac2ca400f801e00543d341a7834e))))) (q (q (q (ReplayFast.packedGroup 6 0x33a42a8800b07be33e42ce8ae083af027c0628d03017e33a405680990f4e33d40798235045e03dc6838cf30d863f5c0f6409f88ce0314593400d818a340c05f8ce900a208dc11e8231047e33cc67c8cf51a0e01dc0b187a70d6e027c0f68f39001a33b40b98c6f03ae152405f8ce900a208c467a87a7046e33cc03b823d19f2058c7a78f4b00020e4467e400d83ae0314681823719e608fc6838077046233d43d380bf19d2014411e8cf902c61adc04f81ed1e9e3ccc05680191e721e340068c6f0bae01b20ebc0c51a0608dc679823f1a0e01dc1188cf50f4e02fc6748051047a33e40b186b7013e07b4056801f1e72075a0f6c0c119d6000467e84bb09a21e6467f40c583da33c411e81ed19e205b467c800119fa02b405f8ce9018a1f3c79981ed19e205940288b1f0d0103160f68cf1046233d43d38291017e33a40b2800109d2030467580c5003e06e4732800c83db0c0c67a800119fa0e4c6838551000233f405f8ce9015a08bc1198cf319f20a640f687ce87270c0c11a8cf4860702fc6748165000233f423780ad0f4e0c0c6838bc700ee08ec67943038f4e02fc6748165000233f4237800f8aa22bbc00741119622003e5b6800f0725030606083a1018708d468340c199ea1e9c1d08d07018633c405f8ce902ba000467e80ad048208ec67c8cf305320b4406083030222106c25d85031a050e860618cf1017e33a40ae8075000233f42a8841d075633d43d387a5074231bc14c855919f10eae0008cfd018633c42a880bf19d20574056822f046633cc67c817709420b4414c849d08ce1e5468186e51e26155c08843a1800233f420e83a08187030c0b6c7a7119d030e06183ab003e08dc11e8cf319f205b418143ab80022c3467e43a1817e33a40ae8075015a3cb2181c0bf19d201d40ae80510605030e0818001017e08fc47a872b0ac218540634001818602fc674844119e20a6414b8cf919ee00040ab8adc8003110467880bf19d2030c14c8cf9052e33dc57380bf19d20eac63783a10002152405680210f4e07144888e9b01e2119c1cc83a314963f122acc233047233d467987a7038a2bd2220c3ab18de0e8400080bf19d201442ae8231046e341c6828cf519e608f42f487a703be33e40b18be10e0e093a1d5c3c113a10e861d0844119f10e861d08c6f0002030c05f8ce900420a64678855d046e0eaa220c3a118de0004010823904820eae2188e8887430e8468281df039a235a1d0c3a1013602740008549017e33a4056802100ca0e8c1cc846701e23a6c4888cf10aba341c682872d0b290e8601080ad013a02fc67486971e4203c42338399077e34042358b2681e702fc0798ce8800302fc67480ad00420e841cd8467078231bc000809d013603c4786848485cf08c40e68cf08003030c05f8ce9000233d4079c23319f208c414c8cf0800300841cd83c118de341405f8ce90f4e077c000816319f209040428d06800300841cd83a30742119c05f8ce9015a03c45e38e9b0002259a061c0190756030c0368c6e81870b9c67a802107560e642208467073602fc67480ad01e611dc681816501ee3a6c3d38549017e33a45c18b8113ca33c42ac855d0186341c675841f121103ce1738cf50f4e00841d583991a0203cc74d869d1a0a0edc4f343ab87460eac74d869d078231bc1738cf50f4e2c8a242c3b91a0a3f0c67d43ab817e33a41d581651a061414079c0bf19d202b423380f2875702fc67480ad1e690b9e05f8ce9015a08d41188233045e341c6788cf919e634142a68be91dfa1b2457b41ed9e222fa20ebcf8502db0a440dc40c18daa07b452a40bf815a00845c18b81017a02fc0608ceb00ea2cc41738d07046a090411d823f19ea33e46798cf10f4e0b44029816d03ae33f45958d03090a33fc62784171e3d075e1738d07047e33c41d5823b19e605dc00c823519ea075c58881b083af07140eb43ab85ce341c11f8cf100a602f4675824119f208ec67982d102ee08d467a87a7166201d405680210dca3e347b18f131e9e07cc08884150b361f020b6c2e71a0e08fc678823b19e605dc11a8cf50f4e090467c80bd19d6030405f8b83170215241908cfd1a0a071c2d2816d03610b9e1d58cf5045e08c46798cf1125a1b9417385491ebe2b544e28c6e85cf0eac67a823119e202f4675823319f208bc67982d1017e0b9c4ab8cfd0aa221524abc3ab19ea08c467880bd19d608cc67c822f19e60b4405f82e700420e847578d031a0a19c42a68a62925b02f467583ab19ea08cc67c822f19e60b441188cf102ee2cc405680211ec63c4c0f981110b3616743e0c4bb07da33fa1d5c3ab19e22e246378725017a33ac11e8cf9046e33cc16880bf05ce1fe2392c1df1a090eae57787a7166202f467580750756340c20f872518de05cc67680530f4e3e743838aec8f4b1e9c2a88e2115a51c965988053017a33ac03a8f4f1e963e7477e872519fa154476d87a5002a0a4480783928e4b2cc42af83a312ae341423e8595876e34022afc92d1a090eae3d380210032007c3e0841d0832157c67e8cff0a92120c1cc89a716260e8c67d8c6f1a0a17a45af83ab0d3e1c1c392824b0b2a080c52947c180a61e9c59880bd19d601d47ce87070f8231bc0b98ced15db06d477247c19662014c05e8ceb00ea3d3c0108b3719fa154457687a5075a0a443e08d00966f) (q (ReplayFast.packedGroup 6 0x18409e886e80c3127c633403f8c3e35ea013c257064900562df85c5084d003e1b2837708b6167a006c62311f9002e1558b2c800f0bd419440058b6e2d72001c26305d50006002800319fa019400a8cf1007e31bc0e287a7009e0004682823b19e601dc0038f4f15ea3c9c2a48b5f1d2233ea003c001000633f41208006800334140008cff1a0e000c67e800500ca0054678803f18de07143d3804f010a001c5b587010bb9001e67c816302ce33a468184830a0900066838005000633f4032801519e200fc63781c50f4e001c67c8001138e1f641d18d0501ea2b0424181671a05000600a800319fa01941228d07000e090c67c800519e200fc63781c50f4e00042a4800b07460e5407a81010abe18ec56f85a71d55002e00a800319fa0194683800719f20014678803f18de07143d386c708ce002c674847d0906340468181671a0a0edc5604007800633f4002803f18de019400a8cf1038a2cba002c00319fa019400a8cf1007e31bc0e287a7000a03d467c823919e6001c0068d071d2233ec017805d0d2e3414791854d1ebd00360018cfd000e341c20c8cff00ca005467887a7007e31bc0e2800501ea33e411c8cf30a9210c47af86c71e461a5c242400780ca005467887a7007e31bc0e2800501ea2bfa002c00319fa00fc6378065002a33c40e2800117062e0407c80fb0522120423e84831a02340c20f84171a0e33fc682833f076e08ec67986e71e461a5c4c48b5f004e33ec135834d1d21000e0008005013a000a002c03f18de01943d3801519e20714588810f1a09000e0019015000e10540028cfe800f019400a8cf1007e31bc0e287a70221001601f8c6f000a0e8c1d48ae508490016032801519e200fc63781c50f4e28046838d050476153c6798f5f0dda3c8c3a28697071e001c4c4400380ca0054678803f18de07143d38ce9035e33dc0028549001e341c68283af021e1e8c20d8cff1a0600340308ad7038a0a640d986e91e463a6c34b8c4700062622030c46709fe1bfc263831f02a205ba007c065002a33c467487a7083a003c233846f164d0016032801519e200fc63781c50f4e013c0308d070aa210743eb800480c3019400a8cf1007e31bc0e287a71a0a153c1d7823b19e63d7c7918f2e802b019401f8c6f017e1c9411f8d07036a08fc683823719e608f467c80610f4e030c7ee80770f4e00fc637804f0d1a1cbc3a387750bb6059c0af83011a0633ac28181f3118612ec00a879f19fd030e11f8d07007e31bc3d3841d19fa0ee46828cfb0d362d7a030c03f18de1e9c1d1859b0b3a33fc5748cfb005e018434f8707036a093a05fc23719e608fc68380650f4e00fc6378d0503be17a405f8cef0f7a03dc2cd859d0e0a33fc7938ae916be33ea05fc065047e341c682803f18de077c3d3800102f202fc4778cfb16be030c34f40bf82f2019401f8c6f03be08dc679823f1a0e000467f859d017e2d7c67d804d004a0cdc19e8cfd0b620ebc49b40c38e0e1772032ccf51a0a1d64032854d0185019601f8c6f05ce08d4683803f18de05b41188cf10aca08bc67980c5046601dc7af8cf91f1a3c8c34b8065007e31bc1da83b719f634041dd872d17a6340a0b6c759046a341c01f8c6f045e33cc0628f5f1e461a5c0b68cfd083a043a0b6c03f18de1a4c01f806518dd043e1d78690807f043c67e8d0502da33c42a7803f1a0e00040b98cf5038e3b5c67d823b04820e9c6798cf9133a3d7c68086ed0b2e1d14674901516c105ce01f80c282db00fc580410f807e341c11a8cf51a0a05cc676823f047633c467981c702ee1c9c2a481b11f1a1c1412487b919dd00fe682803f0a92152c3938cfc81ef0814125403f9a0a2fac76b899d1a0200fc6788f0519de07043d4403f807e1f5c5f58cfd083a341476b8cfb074e0cc41c6874500aa05cc67680f7055205b435b40f7846e33cc68282311b4233d41118cef03a60814486403f97d633f420e8d051dae33ec1d38331071a3d2c02a85c902e633b4000856501ee00fc0bc80250a4a0ab46748231046e055c67a8cf30f4e2c7a07bc5c917d6159476b88bd046e341476b8a8b0462242a07acce902c61c0a062cc6f0f4e33d404d8235046208bc6838cf119e615340e68f5f018a33f41d78a4881e70f1421240c598de1e9c67a823119e2073411a8d070a9a08bc6798f5f0dd21c7c7df823319f203cc00080fb01f2119c24182911a0619c462684fd021e0b3c25d80c481e7029c67687a719ea33a457c87a719ea08c467881cd046a341c2a6822f19e63d7c79186970dd23a6c1198cf9013203d458b84670006018c1d183b5119a33ea062c12319d503061d78bc0817f1a7c3838231047e33d468387a703be177204fc15b17a9003611a8ced19ea31bc11f824119e21e1c67c4001800233f40608ceb001a106c20a8d03118633fa006c09f001a33c40008cfd017e33a406280f303ae341c2a8800b19f208cc11c8cf519e62bbc7af86ed0e8a2f745688cff1d1633ea079c09f001a33c40008cfd017e33a405680990f4e33d40798235045e03dc6838cf30d9215444f741d7813e003467880bf19d202b4120823b19f233cc0b1829914b1031604f800d19e2031468180c119d602fc67480ad09a233fc03c81d703da341c1208cf902c60e1a0f6c1d7018233ac0628d0309a233fc25d809f001a33c40008cfd017e) (ReplayFast.packedGroup 6 0x195c32a803b007a054228bc04f1e3507b601681ec8a1b00d44d144fd85e6143225fc02b09f906ce2e081b283af056c0eb42b59ed212fa06bc2b501ad0d2e1a585170a6115fe4e180fd04ce2e4217cce5719ae0ea4728426585f215fa062c26501aa031432f42279c4e39241138e1c8f530864049478384b6286a177c65705dd190628484c88b0f07dc3c1457b9326281454d8d9a817f02fc276885283cf161c320857b03cd1cb60118021003a068c39641e783ce1ea2147c5bb0c3e3aea06bc2f9149e0a3c06b865e827b0a24145813d1595092613282488e931714337467d962a13ac581463b8e9224f21b1c36314ed178e022804902a5150e1b88a768983130458c4499902219dc406400b80160a4224ac5430a8e185441441b7892a12620b9c83500d1002e00586750cfa05cc59a400b8016146c31d85e3036e158a0bec61702f922f615180710a8d05f60be854090ab13ac59a402792720904013457b893e15ec4e445878ade161c0f3849f128d20e6011801d034515ee2bd89448f531ea44ad44c989922c223d4c57b16491d9e22f83c508c513c627887a909e21d9a005c675001520d668e81ce801719f40054499928212644a140dd8cca17ca06ac0dd01a920c6508845e8567198c2f940d581aa0092136c26d056520a6331845c8fdb02dc07047e1894213b42798a7a8f4f19e4542469393aa1a4a395c4330e551886310895e8ecf1e9c54742ef872a188427282ef0ecd110641c82bf0ff502ee05d8440845308ec11447cf89ca2e6422f843b02a3048c0a847c1922a064c481462d8c5a1f82124c249051918b606588288707144c31683828f7b171479e47b985ea0fda3d7c2f509ce26f23d4c5870ade24d23d3c57b1265123624684b28f4b10cc13447a39e1630b23cec665155d1e661b0834c8f2b0cc41ab47878b7a19ba3b6c25b04f51dae6f58ce3037e386a3b3c0f702251d662de8b928e9b357464181bf1aa51cb6070828c842301fc108472b8ae63422392c1bf1b011c7e5598db1193e06fc6dc46fb8df604b4243470589760432294c5291b211c0e17d808d0b8a08b2380c09900bd1bf678680b28de7036c17c8a0d0c320a2a006c5bf00191bb614a82931b0d18e631c8e0e8dd3074465c46e78a52363a33dc67b0dce2d142c48a988dcf15f42b98a928cf724ec4b5857112e5041e27984ed020e239a154c67b05511b9630b860d0ace08fc39546d58b5208ec2d746c984be09744ee46bb8b820dc42718e668d6f0da453b469f9d8618242a1469189ca11922c8c6090c1612bc5c2458d837214840bc85408b172aac554812d024e342a266c8df0d2227d21e9c4cd07a61634548859112d113362668aa113d625ea266c58b0b1a160c49d4345899a0d1234dc2ed05bd1a4e73884628a5314a4237846b1ca514a672a846d1cb10d6e224803906b5125624a849f129907ee2dc852903f616aa16dc2db154d14d628981910a691a4650184f313e113262648b2c8d0313b42758a7e8cdf188437e464585d20b7a31cc2971b25085e10b891d031e06444c745fb8fda032c41a45dd9d3a02ca0cdc3a90335176e37a8860833726640178a3e832b170c0cd81951841175e234846b1b1916de30686170ac514d62b985348b4f289430a891a8903125c21984eb0ecd066e29f8b7b0336151a1c7c15509010b9e26e838e83eb0b9c0fa42a582aa0a920eac02f03a9169605489e68217057c0854307882a31ea0dac6530369085610a8306839f1d340e745978142275a1cbc639072d165623489ae8b0b049c4d242538b7e094a2bcc4dd16f1158609f81ae8abf0f2c61a41b1826a06c22aec5b51375156632986070c1e17942b386551d56149612080688a1b16fc3b644fd815e1eba136c26d0cdd12fe70f84be89f319743ce421784ea085a129c2f304a513c62c28578898f0cdc1a08462894329e454184f11501127617488dc892706840d2817b133512161dc84248903028c53e444181be038c0258918816705740594431840e278a213c0470672100c1be43df89a20fb21d5c3bf08490e861d38ac6855b0364069825883530cdc0d440f58a260ab42b68f4701e90e562df8a2e83eb044c2e281f482db05b412943938c662df411f8c5c87230bec536438f92322ba45bc438d8b7e3a821c3c35514ce2fcc3af402785e6009a13ec533180e09f21bfc3691b8d0dde286849310dd0d36271845c80ef01dc379427384e6294213ec25d04f90c0e3228f0e86030b2c0c28c1885d737bc1688dfc8273064409c42e78b6e07d2156c49114cd05b60d081a50b7e3ed20b1c16d02c50aae23c89d2855319d44be42918c823dfa135cc211b8d09a6289862d0bf5092e0258f5706fd092600d801f01c1090e3f58873019620c204dc4a50ed21dac39d86df0716027404d816a840b106c2858469071629ac25241f38e7a1a641c5809b00bd07b60ec852f00c636ec1ad41d7882e142c27c41d587661f547ba8a9c837b02c435d41b58b723cf20d9c53f1376147c17141b1816e04720d7c043012105ce2bd8964801f198c333800f173a0a320b6c9e9039607520b1c9e903aa07240de8cac827b007c00c81a28223372c0e68caa821f0d544c340f78ca62eb207ac3550a6103161b98ed2818713ac58340bf95e613c45854085961e0d3c590406180c2228443c84911111019613488e480c3))) (q (q (ReplayFast.packedGroup 6 0x211407a88428553144c2a987330a6502fe05f82a8884f2d5c45144018fce19e43f843d3892e210a1c1c43307050dee78b8b14858b0b14042434f8cf22cca195c50509ad0c8633c88b0858b0b1405f856d0a1219f205fc0bf163613ac58242c5855215b426442a9817e2cd2146c81d0cf22092001c8ef00060a0e60887f4850319fc491427182aa055c2ea8ef30c95099635883a709ed089e1d689de842b1f7c17f87f081b70f4c63940d791f2344c66c88cc818b1bec543402d835a1faa000c9df18e60ea44f98001005a04a46a0402d9a960ea46a6400d98fe06ec640400380060034165802d09660cac379402d93b600367bf8003001a12dc165802d01ae189a016c02d0006003425b84b301aa0b2c17880db04ca031414582710c260e4206ac4e509ce0de2016c00d000612dc16586f3096500364ed87f480070bc401682a90596000c25b885280070aa416584b7044e000c02682a9050a109c01682f1001a117c30884390f0e232c1be400d805a138c2124003805a0aa4113842705960bc431184b7042a1afc3c3849b06f6000c22f88cb1726003406a8c1f066e003c35f85ed133e15942788440801f05bc374400385e200b41548427044e0b2c162866309ba116c007828d000623b430b8215096e276474586e50daa28d427888d90901089e1548227050a109c165802d096e1e8423086151b8e0e6473a8280844f0aa4165821505520b2c25b82a905e200b41418427069e0b2c22e8919044e10e4200428385e200b41548427069e0b2c311865b09ba12dc140822711f20e6423d84390f420a0c190447b84aa0aca113c501096e12841138e5f1bd62f9c671434f88f60d3a24dc2f10f0e006c01188c70b3e116c465447b8b7614842a2434f8b76151430b851f069d110669a8e331bda3394105847b0fe5109e15482cb1efd10061cc88f887a7162c0df857a86f7186421c834f81aa0a32195c2f10ede1944306845905150b76118823d06490b6e22088608583222444a84f311750aa6178842b02de0b0210ac2150bb50a46738834c851305bc195428193b613c448c8227042a1f82113c5db0942140473542158dea22fa097c6771599025e65b83a51969017602e854d0a9e391202ece010a96382a016c06f025e0bc431180970bce03dc11383011a2a12d424d82150566177c11f84f119ca37b470e8e33005a0172113c16f025e0bc4311809701ee194c10a8263065a0acc19484b509360b1414085df047a0e7c31f82270aba23e427887fb19ca1a0470e4227809a239a10ac255012f089c25a8097093604bc68a83d311ba0852113c301012f05bc04b42158552203a04bc291025e0bc43118227050a0a0404b8215045e1d7210ac55d0b6a147432982f10c460a2204bc49b096a0f4c4768dbf1aee1fbc0968d35008a085416d82dd0b5e27342dc809685bb194c3048523125e1f8216dc6c7084e23e2113c2f1044e0cb4097855d0b6a147432982f10c4608bc144c92908022a5a113c2db05120a4424d82f107a633941968e4904ea08bc11882270392387216dc4b505230b2c1a7426385e20b2c196412f80de05bc0974249847624e2097c12f060212d424d86bf05e20a44374824904c6000c16d878f04aa02dc1948a2301c20b7402188b50fe50b6e129814b00190926148812f060212d424d82f104921ba427e837b0e5a0ca410086bf0b6e0de416d87588b6f0a440978301096a126c17886e909fa0dec396832911da09042db472d825e0c0414882f10e590dee0978301096a126c35f829105e216ec2a388571196185c28f828d080e0dea396c49b096a23b435f86230bde267c3d385b791f20e7c2db872c8dd308c411e83288a3314646628ca9038a374a28ccdf70dd23722240c8090ff2200440588050fee200c28c825f09010b6e51c8407116a23fc14682db13da1f6a396c399073e3974396412f82de04ba09ec60d027904be09788ef85961fd2097c8ef05e20cb4193828b13ee0b6c306876f096a126c4f6812e91df0a1414882f10581239e2038a3091cb1b1c68e48df92ba19e44ba47a7880e0de233ac93d0cea24ea104cdc51a4a08246f742978f4e2a52127c2971971017605481c5049e3f2402e45278a4e304c6c482991c0d23766728ded11b207441188e3290ef0f7410847e1873e23e2340c1c51c650a461488876852f384c1d48e14844f39246ca8e1d052e089a144c2f10afe098414444a18fc212843408a8c91af00ac0148000919f19e45a348cd9a2633721b0ce6d1c52167473440c588b20d8406248bf9142125c444459f85e2167a45bc3710845214e61a82a300e20a3430c84608187214c544408581860212455c79b117121de43b82cb116e0b2c33f88a090ef3dfc1a7c4b30ca1021657e8b3f09e60212061c34f01860212429c67915450a26144828b0cbf012474a45d39c8a382c2a78e4c8a630b2c60a435f8caa0d7a1b7c5f5089d09be28c85d304dd0d7e2e1861f18c50bde32a8c628333066417b88bf05120d7c1b7865e8563145429882b10d150316062828a86cb064436b40d78de60d9406b48358372006c036482981b2034c5bd45fb8bf621da33dc3a919a11436050850c818b186406244f189e219ea218c0a108611e7632e879c82670d8c0994811915627ea221c021088513e632d84f886c7147c1b1480d9ea6006478c865d0cb6) (ReplayFast.packedGroup 6 0x10e62338504886b302460589ab0d1e1d1469286a117be16944cf8df086cf0cd423482050d1e36d42b08d24869f29ac25342c18362109210ec77d069d06c66048c0b043a381421c81b11c020b041b3804b08aa10241b88e911d3e19bc36782f3116601ac6588e0902c619d2160c34d1232182c326843509fe0b0470341b1843a381422281b11b6a1b146ff834d12320e941988435040a18e2362c1b11b6a0874702844508160fe46928e03066a3b5c65883ad0d1e081423386a58a0a381a347c3ad02991a0e25d85028c5b02cc6d241b1843a302c0d88409194619ba2eec3ad08da05360a68596836338146ff834d123210d427f81b1122e381c6d28d8308d617742ca421d87de1114605855f08b232c46ff802f0c5a1a0c7008c1d0f2a1ca4350859700be3494054821d1be11a0e1df842b19461e1a316cdff0abe32c46da85cd0c5919d61db86748c731404703462d814e18b4017805f0d2e1a6479086f90f2a0d5c700832f00260e64233847d0f1a360a316c02f07460efc02f8e010d321be43ca45ff80e237fa2f1ccb11c0217561d78e088b9b0ed470445ab876e38222b1c5631abd15ae3c28207047637ba2b1c12d02d1153e0ad81571c0e360c23c8504855736941558d828a9b11e46c145298596084c3b744fb9ab6322c0df8d6686d3183c49885c30a7e0da4205806b07f205ca138c2710d050f5e1eb825118450f5e1b1861f05f608e439083d6896f03dc4708668872f16ac1f3436f8a6e1d841b742db8c5a216a16ac4b70a310a4e29486e684cb13441f241c789be1e8c5eb41c38036285a0bbc6f10dda18e2077cdb30fe901de2f1819e80a7007403681c700a601dc0348d1d048219642f94077803a008401183cf00ed014e32e805305ba007403680530d5e1a3c07781c31a3a05dc0e584f68387007403680530d5e1a3c07786c50ca61ab40e1817700d21ad411c86a50b3a25dc33b897882ef1b1434786550c1e181c32983cf1d560a842b5855112dd03be32b8021048208ec27d86a51daa0a4c2ea823505a21ab40e1891e80a703bc2ac81c7003a01b4010802300a6347437180778f2e09941504053803a01b4077868f0d8a014c35682d500d21ad411c83190832000c3528a210d063dcc0bb859d1db209c4101807685ab1b1434786550c1e181c3298eab0ad6153427b40ef803a01b432a86530042008c11b8231047a1a9435684fb00d208fc7bb83cf0f2e3b541f486c505421ac42ea83ef00aa107452d815f01de17fa0e3c01d00da071c061860f0c0e194c27b82d50ab21b142b185cc85ab08c4356823f0bd21b120e3c01d00da181c0e386af0ede0b6a0e3c79d003a01b432b87a70d1e071c49383970f31071e00e806d0f3a1e9c34786550c1e181c32981c7062e08bc68e86e309f61a9475582a105a2159c2a7825705aa07ac4d041c78f3a007403686590be61ab40e38921127a0bfc12084fa8f4f196451a43978c1e181c0d581c7072e159c47286ac8f3b007403684f68f33284c49381ad14990e4e61583bb0725078e2bb8247035a078c1a9478f8f1e29fa244c24709111e3e33c8a7a89130634244478388d211bc6ca475d91ae017a3acc7330c721ce60e581e119651cce6658dfd039a38da28ec84d0cf2210a14fc5bb0a3a0a7a396c72d0e6633840e38cb68e67077c0e28e188e5b38c466181cd1be91c9600182cc8a3b147442e4215842a1f72301c6030e4a077c0e68df28e4b33040e38cb28df70bcc792451f9b8e147c28e83e68deb015403c84151e9d15362f4854d038e25c221dc04d008e2822219c4e517320d44348843b08651ba61568a0c831f063c3e04641999a333c25e8c9485831df4160437b86f6190458141f783ee1ba2379c39b01ad1ba61178aad0e71192e291822f0b55106e790873b08de106c55d8eb086f719041bd442d87f610b225bc64b0dd21bcc0dd84b708da323a379cca708da3232374c8c503a2071468f464b8c9611b46be87251921175e4458677110d14a62eb8528805b00b43ee46d5846e08c4111468197e2118233ec5c11745192e25b8dd08c7f0dc4507463789c20caa136c60b04d9185e700841b1c0d184e30f83d68bb7195426f87bc8267023c00c804502650f5e27383d6838307044b645c7965219e433f8b4e8b6f25fc2b98b528b6b16d43fa418f8322063c4c245b58c6e24fa2d7c677113d034e06981528b3f13b44a945918ffa0d543ff427984f21fcc0c888128b1b164c263458b8cf22ae2251c321113509b630a861904d9036621c84a306e60364232457b91b60df4230434f869e2d4a13cc19304f1154e2a9897c8adb3be419342138c0e084a2b2c0231ea1154e33c89608a6709743c1444f86aa113a148c37105210d9615d83648a43199c3ce443988721e62284c5910f7513f632a850300d223c40e78c41010d07b61da81ec8177137405d8b98800f08f400344f18c2a20a450644c99ab635bc0e88c8a85ef0bd417b435f85f60d7a0e0c67912b5044608881d9038232ea25bc8c5196e06ec66144b589be0f5a250c0450f51126e0dc8da1144d09ae40282bf1085065e0cb826a890316d42c641b7836e258c4a88491129109ae5bd826a88670544023843288f710242e342f985f211ec66983af1c9d11ee1da83a719a911066178db7115910ce049815080c3194403040f5907e20f442588471076)) (q (ReplayFast.packedGroup 6 0x10a47008c1d0662165c70486970d321cec03e8f6b018200f4705810d188a12ec42e83e8807b00cc6af812b02be37f411c8233007905a60198d5f07fe05fc69286a70d523dac03980a31e661b840b48da50346316c5898d8308ce244a0b4c0a30066357c096815502d1068e0198d5f03461344283846708f2244c6c141a39c020154703861702b63eb20a1c143034632c20a1c1af1c0200cc6af805703621a5c34e873b0dc2050c092812d1a4a02444ca8a39012a00742688dff183a0f9c70386170662106c1c58d8308ce2c645df81fd05da2eea0a1c0f31bfe10a470483a11c1617bc2a781428363029c0198d5f005638042ea805e835f00cc6af8da50162049c0aa81a3196200ac05381af0dbe1b747938f1300be04340a08c1c835f068c65880a70066357c6d2815517c5068e1e58424816700cc6af81270162381405987cd1962066e0208dfe82ff00cc6af83ef07fe3a5c692414b8066357c36884f5029637c4117823305d5052e0aa813a829308d40a1c13b1be1010619c8041078e3aa2059c0331abe02cc05387d5037a381c6ff89a71d16380425d83ad054902ce0aa80331abe02c46c180b31962029c25f81bd0da237fc086814189763a2a059c0331b06357c0588ed71bfe1f3435c8f2113fe02cc7008467162504ee0558168825316543a887cc81d30ec470440e181c6038402486cc81cb00bc54e407f9dae32c201ecdef086237c201aced71bfd00ce25c83a30066049403f83ef007a0ffc69280e51bfe00d416080b58b2e02844e7407f807a10a403f8d25006603946ff84b90362302460580b51b6a04d40a1814102523cdc21486511c0a302c604899f1b4a0e8c65883cd03b6165c75681b70d2e119c07484831e4210d2094c99f0abe147c0ed8128816b382401e842900fe3494019812501ca37fc25c83a3016a3804198813b1c0a157c65885970f261a5c101873b1782382c2f78df10416081c6e281f71bdd04ee0728dff097200f4019807f016a123c79b83cc816b349409283a3077e0f047028cb10b2e075434e8e070dc231246d2850f071d01fe0a48033807a00cc1ff81ae80670b046928033016a02dc6d284b90746165c34c8f6b014203946ff8035007a06c403f84210a3e04a62c88806816b02dc6d284b90746165c34b8f21016a360c05984670042382439d8057007a03946ff81db025210842f785f107ce382c32583a1138e3802094c0b71b4a12e41d185970d323dac05080e51bfe00d403fc42907de020c094804382de36d2019c057036200cc56581628067349401e80e51bfe12e41d181b10066012454f8287008614ac03f8785040620e468781a31bde05fc1038df10276108470f85ef072d04ee6048c0b085a10a203fc3ef06aa10a4460807f004e2412021ce090746165c34c86f9014237fc01a804307de10a42f3851f158a1662021c3a31b820d7419783311d0a38044ad83bf1c0a124424f894f182e25aa019ce09074634942cb86991ed63714297804307de1e14019820900c308bc6f8404388521df42f38598807b03946ff84b9074606c4701803d016a3cdc6588e0900c203840218049053e3492030c0e51bfe3cdc658802f1c0612e41d1812500c234942cb80a107e2273a030c03d00c2381405a8fb91c0e380c25c83bf1c0210547048f37196203946ff814b027e04ec6da8da509b2029c25e8b49100601742bb81db0bde224a030c0611a4a06c401e819b00c234940a4c0431792052c6048c0b0291066e0218e9480c338240d8803d1e6e039425c8cb11bfe380c19983a30a1a02841f881251b8214bc32f8dc4807b360c70180e51bfe12e41d18e09033638140308043007a01246928cb1053f37140b1852f06b1066e0728dff09720e8c2af83bf1962380420a8445029a26ac0cd8d250e82076c0b18e9b053e27da222c4b9077e0c3e700846708de1a92130c2351be101861308467091e06c403042619b06380c0728dff09720e8c13083c11c0226ac39e87411ed63a6c0598da5061e049409a813b1b6a349401a80a31d190c3e25c83a3078238044d587411d3602cc6d281b10fd909866c18e0301ca37fc25c83a3036232c40178261055e1a5c79080b30fda3692157ccb100c6165c0ed816313ee3492130c0e51bfe00bc25c83a3024a1434692813f027636d46d286fd1539039625c83a30362012c1e283c7077238146588e0101ca360c23682611c0605344d58d250e8228e474d829f827618b2130ccb11c0238146c1846d088a0ce4214829f070103960d880b500963bb40728261061e0aba2bcc77d12c503c639d8f210716004c07844b98362189c25c456f9e4e13fe7e18e08897313fc0d884b889ff38140d8875b17da38140d88376888b102c1fc8d250d1e380a21ac0b31b050d1e2b788a085833cdc65841b18362109416083471c06111421a891906cd12a6432887c888b0e8c6ff8333088a119c505814b1a4a00d41f883570e621ca439d86a11356165c70083c1196110d61a384a906ce14142bc4347868e38140d88425095e1fd21b3c5010676381a1a3c1b108520b04247891907ca0fa41a3885c858306c422c84851c0a380416083a31c120d9c5748429086a11562f3859b1c021784705805d083a29a221ac46708d21a921b3c2c11c120f1c65883a30362121470084591c0a116c02584451c060d9c7038429086a) (ReplayFast.packedGroup 6 0x4947058c1b1be21d4c58f81f1178600440aa87c480eb0e8c082405d80ea381c02e8e0100f601f46ff407b9c0e01d402e8e010792175465840759c0e01d403d80a3014e349404cc105196101ee0128e0300ba380420a833500ea01ec04c805500f23eb40aa8157055502ce0828d2481333f5c0128e03084a0fbc2ab83d880f7017470080251c0600cc03d8d5e80eb0f1403a407b88ce11e44d580991b0501d60128e0300ba380420a805500f237fc1e58cb11c12029c7e186970a9e1dd202ec033007b11dc1df842507322ef428084df098e30542584025804a00f41df80751452381a01ec07b1a4a01746da80331abe04b401e8dff007200940a183ef02d232c460e80b480eb01746da8025077e01d40d886c31ed605fa03dc3ff00f5026674e891280f701746da802502860cfc55f83bf03ee1f6202ec0331abe00f46ff8039004a3024605807b1a4a0ffc1d58425085238041d183cb00aa32c470480c11c163cac02e83a1083a1f5c5a48099016503061ff85ed0bc21eb47a283e6816732c47a587451e9e1a8405480631be212844a5409b89760fb203dc025133a026c03d803d1bfe009465880a1016611dc70381b11d361a7427f40b39962119c01e8dff004a00cc6af8e01183a1d7434b873b1e42266404e86170f02153204dc03d004a267404d83a30d8e307204dc033004a00f46af809b1b4a04ac4ce8cb11bfe00e405a83ef0345026e01e8dff0066357c4e98d83015e1bfc70380751c02185c758846f0d961d144cc807d874e382203ac025079e1b1c0f381a880833ac423786cb0e8a266201ec165004b00cc01e8d2500ea00ec04d80251bfe100c1de81d4804b02cc092809b067e00946d280411c0e05840198d5f016200f46928e050f9a1ae403e810d09760ffc1f240b3807a349403a803b0165026e01e8d2500ea00ec04d80b387fe024204dc0411c0e381470080750066357c0128da501620494094819a80eb0104703803d1a4a38141e78c09181632c406080a9014e37c46da83ff03fa38041d68075028e051404ac99f085101d623480331abe28e43be8dff08920d3c2ca4041807a34941ff80331abe00946d280b1007a3494702809b1bfe010404a80931306049400e8cb10f9a06f41f286b9013212ec47b40418066357c04d8dff007200946d280b100ea00f46928e050406010400e803b008a0f9c6588dc50b36013c1d981f91bde05d40f786f71e4e005c02f833103fa3802020c09b1bfe0d140198d5f004a3694058803d1a4a38146048c0b012204943e686b900fa01046da814701660fa422184db097604340ae815f1b0637f415380f8808300cc6af8e05004a369405887cd0d7a0102059c2fb1812130a04dc03d1a4a30245f286ab15e22d9417d84c2804b00f469283cf1812302c1ff88c31c0e02cc2658025024a2c7404880951962030400e80a9014e0f9c6f88db50b722872012c0b3099600cc5cc8c0b007a34941ff8e051abe009404880951472006400e8dff0efa046c1f3844911c60bb42dc884e804b02cc01e8d251186381c1ff8e05079e04dc08a8db502b6026c1f380251962029c06040258b3600ec4c18025040607e40b881fb1bde07bc21e81488137142c0198d5f065e0ce419f8dff1c0211241d28469013502ce01e8d251186381c1ff8e050066357c4ca86d31d5a0f9409b8dff1c020cbc6da8449074a081201ec03d1b6a05ac70381b7007a36d40198d5f025a3814058815500821af43e680b31bfe1b747458f130e09010636f814a807b38140198d5f008232c405081af1c020eb42cb82011b4a04ac0de803d028237fa100c3cf008208044618e06835f0f3c02082011c0e32c470281af036f230c6d241af867e02840198d5f025606f40db81af1bfd010670280331abe01046ff844902de19443488b7482d70f3c10080331abe00c470280a302b604b4285895502d60fbc02086df1bfe3d2c2ca8e0107821092100ccb1014203020fece050066357c1ff8abf1d5a2e640fe83b9078237fc704855d196211240548df1094237144a5852f128907f61ff842483ef296c74f89b882ff05fc21241e7877e0eac1ff842b1a4a029412a8df083530efc1e080c19c0638140198d5f196200ac060842508520e8c02f86970d3a1cec3a3871b03522ba42428e011c1211a422a41a9884a0e8c2148e050066357c6ff851f089216547008a5d1d5a2e64704859b0bce1784705841f0bb215244e3846703ce129a060c0331abe00ac6048c0b07de0ffc1fd83f907fa34946ff83b300be02d434b8125025a04ac3918f211b6a36944d88d83143a0c5458c8df11bfa0b3c2b58167060a19c470540ad87660186224885a802701fc0198d5f006202d42cb879307de1a5c34c873b1e1202b46f8804d0066357c03081f71c1607f40d48e0101820cbc0098ea3158507f6705853b13222ba470181fd1c020ee419b84051d2107f619a80c083ef17bc21440ad840601340198d5f0062081c6f78faf1a1e05ec13a88330a7a14ec066823b040202b43cb85a883ab0ce47538eac836f00cc6af80310b2e02d41f78ead04ca12ec01e8da4836300cc6af846708fa26fc6c14165878a05920d7c3a302cb0fe4212407380e600cc6af80af02ca2f1a01ec0331abe04ac05886970d3201f47b5803d0219068e0198d5f1b4a04ac65880a1016237fc0de8e050756)))) (q (q (q (ReplayFast.packedGroup 6 0x26ac1d18335082a00d40198d5f015e015403c89971bfa0a8c6e2803700760f6c3a5801702ea08e46f7403b8482009401d40418066357c0128e03066a105439e87411fae3a6c1ed89971bfa090401dc239183500d66c18e01004a380c0198d5f196200ac01a85e3007626aa01ac30f1b05004e0198d5f1b0602bc0128e031c0210541f780131bfe0fc46928035196230740208e07087200e44cc803b8e821d1474d86a10e021e0201ac0331abe02bc0128e03082a00246da803b163a3b3c6b981251b4a38140ae83a508da1f3407886b88027360c1f78e010026349401a8907196100d60128e0301e6177470240139b060fbc0128e031c0210540048db50066357c6048c0b147219ac09b81471b4a05740098df11dae32c401580a9006a38141e2842307221fd201ac3ad08da017c0788696802728e402382c30f590026004815b004a380c0198d5f00ba37fc01c8013006a0e8c1e583bf19623804053805f1e4e1bd200ac40f002a024a01ac42b00ba37fc0128e030012105c0ad8079006a0194692806b00f632c4027856f1e9d01ee03280b280d7029c04c406580ba37fc0128e030012105c0ad80790066357c051812d07e21f0c05a403580ca01746ff8cb10b9a00d2032c05d004a10942de84e7020a104a009c0251c0601746ff8009082e056c03c80331abe3814224807b1962023c6d28065097601ac0098e830d2203a40048e050a1629ba035c0251c0601e402e8dff0012105c0ad807b196200cc6af844906660e8c1e082051c0101960128e0300f201746ff8009082e056c702807b196200cc6af84490a1602743b48065074601ac25240659c0a00cc6af80251c06002402e8dff011e369403c841702b601ec6588333002601940eb87791fae315c1ec406589d200946048c0b08ce11a45df8e0107320e7c1a08bc514be1304032409d804a380c03c805d1bfe002420b815b00f632c4199872f0eee0f640eb83ef00d61092047c0b1024e12f43e68e930b0902064ce8e0480d70f041e58e0108d2381202ec0090102360c03580331abe02bc02e83a3004a380c20b815b00f22f1c0538071196101ae233846f00d5020602e8ed71962382403fc3b7075e3814700807588fa2762035c9d91c01017603f8035804a380c00480331abe013c01580a700be027c34b401188ce2762004c0251c0600cc6af8e0700ba002420a8e01002200d4658802b153a1a5c790806b1bfe0ee453083371b061f4c489406b80ba009470180090832382c0088e050066357c01a8cb100562a7434e86e10d321be434b868d013a1124199835707de0fc41e88d25047608d46f781491be204945e18c291b8900d6703805d004a380c00484151c02004470280331abe0f0476b8dff0892004c241892b0732193c01087a11c1229d40058100802700cc6af8e05089200947018d83015e041405e8d24802338142d58cb11dae03a46ff400980ba381400485ab196200d402e8e0501d200260098dfd02b2009470180790066357c06780091c1601ac008805d1c0e015470080511b06120c70280331abe269c1e083991bfe1e8422487d080d702ac13040118012382c0098dfd02b2017470280251c0601e40198d5f1e9e3e743ba87350e0e1b6c0088d25007601d40928091011e0fbc10182351be209342f3806b1d0e0f1c70084c51bfd01d60ac80251c0601e43ba86db002234947a78735027637c42ad83c71c1202046ff401182b200cc2b14009802637f40ac80251c0601e40198d5f001237fc0088d250062028c03a807f009e030203ac0331abe0044692812d014600246ff80131bfa056402e8e051c0e00947018079074601d4658804f075a3d3c70084bf14c2360a03ac3a3001217fa008c0091bfe0174702801101ca01d465840e5875a380420584848023004c6fe8159004a380c03c80331abe0044067ccb1009e00ac05380c19dc62a72008c0091bfe102c4834009802637f40ac805d1c0a009470180790066357c1a4844900f632c40088051001201546c18e01017a349403a80c107de2c7434883c10fa103060128e03066600cc6af803906ae1cc439b872f0b9e0f6406784bb024a049c7418da4817b0fc44874011804a380c03c805d1c0a004c6fe815900f632c40198d5f002201d469280a307e202d652b8fac80230094701807900ba38140098dfd02b201ec65880331abe11241a48011014602ac6928df100760b0c70480810e621cec1d08e0107820a8c55a8dc50a8e11945384081804a380c19980331abe112401c835b06ae14bc1f784a11b8900460128e0300f2056403d8cb1066600cc6af844900723d3c7d68b6b0d7a1cd47b186db06ae0fbc1f88d2500762c744c18125040604ec3e68df100222f3c3a98dee80f7013c1d980a71dc60392009c05d1c0a009470182391bde004c6ff833300f632c402783b3014e039434b8f270e5e09047058b1f0f3e05540ab84bb1b4a360c77580bd062203e203dc07b0482382a03ec0b11b4901ee009823900ba08cc6f88def004a380c2ce85c90066357c7028dff089238241d885e900f638041e080c3056611946068a7280f70e842a581a6802701fc02e8e050b56029c0198d5f005608e454e86991ed601ec692812d010208240098e0880f71a6478486970d1a3c9c05380331abe00ac02782391bde0bf40128e030cd628e412082330406) (ReplayFast.packedGroup 6 0x15ec2118663011e067c5d1413780e230d4232406d8d9e01b45fb8882825306441aa827b0e1e1c4439f836e822b19fc59240d983220362036c06d022a04a430e8ec30c0e27f4211412997ee3b34082806d110e20fc053881a800f001c5114115861201b42eb40d58aca2b0c61b406d80da0c2403ac88b0cf221fa036cbf70a9201d40368549073d01b6328801d00da3b3401181b9022a04a43c782f50596187406a828f0aca267c51140d58ca2007403682cb09ca035c1bc833d011e3b6442b407580de152408a878f02520e7403a84e50cc603545d189590de503562a481150f1e04a41ce807501aa035a03ac2f50c3a03dc147806f0722035c1bc84ad00e904a676686530caa014c1f5806f09521ad208acba90f71043603786be820b19441658072808b0b7411e8231008904060d682bb000903ce2048422812f093c04b83b3075a3842078ca430cf228da074c6791609039e15d876c81cb032c3f140e18b1a0e6206cc18d136500363a6800d03a207146a840cf8c02365a066ca2311a9030605b8a65026a038205ec3630ac902d612d87aa8167216433c88508163126c00240af87d2021a047c0031b66023c21240ad85e20b2c3b78027027902ae30486b6815336cc018863f0d76023c3e58d74814f0aec0f140a59b421b52051c4e501b102860ce8196813f194c32a805311d50276399873919ae0724707403f92720bcc2e1808f084a065404e809f143e026401f409f848224e204ec939004e170c6e382cd0c1e3cf412080998032095c17988fb146608a2047c939004e095c17985c306d20b3479e840d045100e60c9851504ba07ac7bd8ec904ee1c3c384803907ba1d547be8ee7041a16842d188e9014a04ac1f8841902be3d6a044c25d03263dec38787090eaa3df45fd866d05a5020e2c181910a72301c13d40818b66177c3218abc80ff1c3c39f8441022d00a6014802f1a6501f617984c280f7160c29c407980e601e443f888d10a2226c3648383113d01e633f827f110e224c45785330e261e9203ac2f5022610ca039c02b106d01ae16d8243071220aa032c2db150d018e3d9854080bf21dc3af405d80ba3b641cd405d87363a441a18544802f005c49240098012001202ac21712da272c0c68a06809f137c2de804f00be018c32a805501ce0f841ef805d1871018e32a84df0b7a122c031860505b219a2005c2790015018e0278061861a191202fc5bd07c617842d6405d8cc2181475240558c4631aa027c22f04762b8a023c68b0a5a112a022c2f50511010e02185b504d62282021c04300760aec4024043905a010615c85b51146201460a876f0ca2000c17883010bfa126c44d860d0c12123c2578f0510fe0a2c43781db019210bc122844d0ebe1cfc1ee85af009206240018805004e207437788990d6e065c43380d104221f9a01ec54306e213c201dc5b50a3900de33c884c806b13540914033946a076a018c76f0ca2182431a837f0a8612ca015c679105900966ac8d65037e322200bc679124500565238a430b962912009ca351b9900462c48a2c8017207c417818d100d00260ff85d2800b00140058009077237fa004c0111c0a00141d180331abe004c658802b001236d40128e031812302c19984491c1207b46e280150d32165c1578d25008a2f243d640158066357c0088e050892004c65880251c060ccc002802b074638240f68dc5001236d437c8f0906ae0fbc1f88d251852049409b807d0f99004600283bf001500160098cb1000a37fc2e680151c0e00440198d5f002632c4015800b001236d46048c0b006206c474d869d0b2e34941d5840f002d00c600880051bfe00cc6af8e05172e018200ac011000a37fc0098cb1001600cc6af847708fe381423080ac8023002c0048db500660e641a080150022381c01e803102dd00560028dff00261734658401180160e6400e80331abe004c658802b001236d46048c0b0022165c6928015002f1eb415740118f1e0094701841718ae00146ff83330d2e1cbc1ec84f310c500160058011002632c400580251c0600cc7048e91002e360c4648d25014200141db8e05007a381c20b8072800b00cc6af8013196200942cb86971e42265c6fe82410466109401d81db000a24da00bc00b1d22276470483370066357c0098cb100560094701807914c201d403f8e0717da105c00b8dfd02ce00d411a8df103b602a428b40359bfa381c70586710efa2a9200bc013004a090411c8233080a306c0ed8523126d004e5f5800b804a380c0198d5f1c0210540098017006a049401b8ed71bfe2674702869108923164436873d1c122fb478488790f9a002c56c40379c0232c42ea80331abe00ac01a8125002e00947018e01066a01540048db500f23024605814d135607cc69287451e1204dc3508da500c61c7405880a90d0e03346f8818b0f5a371402282c2806b00240214017801236d400b816e80633814019835106ed005e23380131812302c07f89d304da18dc1b340139c02360c01a801308da0202009c035002600cc6af8d83015e00947018e01066a105402a80091b6a01e402089ab002e1b0c7eb8f6b060e0f6c25d80371c0e12f46d28047024a04dc69280310106029404486871be207a41178dee808f0e8c4e8811c806f38040128e030026005c3618fd70d060c1a00bc0251c0638046c180130082)) (q (ReplayFast.packedGroup 6 0x1ae00c8ecd1082210a02dc0730e1a1dec02c88450a6a211a02cc07306a60d9440f82570b8d01463f487e50fd61cac3ee40138d9e194401c82311dae0b2c00880bb0032119c1f988d50032119c76680130676217c095849711360e240d68e16807300e432882cb1d9a3b0c3a18633047a06e40b781c3136e0ca2025c61d0d9e061a01cced70199004601c84dd002100e65f88651059600e400c84670656004201cc4cf10620b5c22f402f81ae217a012cf050d3d003632882cb001a01ca008cf390031003632882cb001a0094008804b0341004601286cf001a00e401780110cfa01442108ecd0ca208c418b82cb003223540058467057203fc02c8d571bb237246bf8299104d0146012867d0d9e003401c802f0022108476686510596006446a800b0572014402cc059104e032a02cc0a70dae1244387887110320dd4439405191aa19441658059031a2b246b681d31aed00960068039005e004446a801908ce19441658ecd06ee009402886cf00b6355c12182db07120e7c6f2405b831a2b246b681d10376321c41a8d6280b3355c6e98ac9048e17ea028c011005e00e400680250032119c1bb806f11aa3b0c30486330462236442f85890afa10ac42b88a4804b0064233865106ee0b2c30e8ed903420a8c36785c10d7e009450a885f080e1bca012c01908ce19441658ed90d9e0e747668da10546016c46a400d80a20034012805880b71cb40358a8680b33b0c319865105963c1420380bd0de6217a012c051001a3c1400c84670ca20b2c76180bd0c66101c61b400d8bb617141798039005e004400c865105963b340068efb045608dc11d8ec30c66119c28080ff0e4e0cec64e82431a7100362e285db007200bc008801908ce14045d1800c8027235400c846706761daa006c8d50ca20b2c7668013001a3b0a009cc3b1572064476188270c66090c0d68573002618a42fd400d8c660bcc46a801908ce3b3402c800d032208c41bd802480b30064233833b1ab101462e282f3008f084c7614039805e004432882cb0c3a0bd427381f500a200e45dc85db011a0c8c0a88e990e0500e600880511d9a194400c846701fe18740fa87af005e235416582b900b2002c059825d1ef61c243888f7d0ec23bbc02d842f0072207440a881f104612443188047173d00e605981171ef61c247be8eef0e260974134807b007202243e4407b8d9e22b202dc871103221d43e3803880b30684233805b1aae34dc23585051ab100be00886510596038c028861d005e01ec79b82b90032235406481f500b61a243dc80590616124456d407b8c3a27f40468703064613e202cc6510596004407184e71e6e01641d180510c3a07d406488d500320ae45d4807b0f7a016a03dc61d0ca20b2c01780e309ce14845d4884f0f7a1ee43d7847b0215016e0c6819107ea24044c589ac80b3004432882cb01c6014430e802f09ce00642338377049630d435f87bd001632a46ef810b076a37b2028c01908ce02943db8376805f038c5e587cb1d320da44fe40118ca20b2c01780510386004414880490b4d0046328802f00a21e4408684e311aa00641658ecd0c3a217c02c819100162114179807d002202d202cc6510596070c5f8865109c604dc344801908ce3b344e188d50c3a0d3402c8409142a0b5436781b880b31b3c1f9405189c639ea017c61d05ea07d401783510d221f3c2088e7e805f006417a80970f5e043446a807b005e217c008c4971132004444e402f80f6096c0648ecd0ca218740fa80a302e2138c00c846705ea03fc04b87af021a04dc46a82cb05721afc05a87b9034200bc005825b0c6235fc65480e700a203b4075870f0e1202cc39f80591152207c24488a680b33df4777876500b2016c2c4834b056209f429c8f1d113a17d41d484ef08e100be32882cb0342032446a82b901860a5c0c7802f010501ee06482f5012e1ebc32884e3021a04dc46a801905960ae4766812b0d7e02d43dc81a1130209fc387873f0276030c14b802f00f504ee42288490b122ffa095c3d310bd04365f88ed08217377c017c6510032119c76689c31afe049446a8ca9005e1ed46d78319064604fc09a8dd90a32374c6908da3046e042c6e740cb909621141818846814f226c44f80a7103902d63a486110d7e30cc61a40ab97e2314a052c2f50c261edc08640978c261844512401980322fdc4a9867912990066367801880db15cc0f24019803201d2025c0ab1d8500661848018801b003411b81b9014a0f5400d8090804308dc0c0823d0c8900665fb839f1d9a194415c883f110618bc1658073035a006405a804b0f1e0084037809680970bf441f82370302222c322811c8043194415c82cb00e601b4766883f00323014387874f0e7e220c31781ad016a1e3c2be83490a6a22040108481111609bc44240218ca201c4766883f0f1e0b2c70e802119020eb46b0402185fa164c02580df111602dc17f849d016500664418ecd0ca220fc0d6806d0fc60b2c03980c9019621b409e8021027628e40a08d27025600646d34141846e368411880a5116a206a09ec39d07e61e82010c06d02de008208ec2ff01650086328878f0fc603241658073019621b4037811d004228e409dc9f90849047632887e301920b2c03980cb003221b2010c0c9044e31c200ccb990ca20b2c08e8e77003e006401088db08be) (ReplayFast.packedGroup 6 0x384019404985de108a023c025004d01062ba885e807f00340fa403d912e19e44464027835a008a00ec86f1cb620b2006c77d0c3a083a000c001001a1084001400d804e14141848424800336cc00083090a0a009a000c0010a06009a000c027000e00fc01e84b308e616ec008801d07260e6c51a88bd0c8e05f430f865505ee186c0718425096a013c26f831f06260c74099800d00820be420984d100020852020c53b019900fe0138ab10edd00ee01288d4804f095400380110b76009c0be85f300760f1411d85470a7e28d4304855d04820c243e580fb056e1dbc03082b90a2226742e488d50c0601cc01f8815102e0bfc412403f81662344269403b807600fc2038424807f00ec6d98027002216ec2a38e5d0a7e1f2c02e86150c12109407c84e3091900ee6d98425004e00ec2dd803f096617cc11f8647002205f44ce861f008230ac28d85670cd60fe40b98474808316ec013803b0db200fc25985f3047e191c008801d133a071c02080e3026606cc1fc81730482232c65188d50c06031410a40418f720bd415a8524807f009c01ec425007a02a201dc76f0c4e18242a18424804f16ec00183c50a7e18242aa401d803a3b6447983630ee500460778011011e004439280268023065449c84210482004417985c30c3e026425b401185e6195430f84b506be0924008403981d22bea01bc5511c8100ce71e867b1c8500c61aa8191004a04a42fb85f90a6e3d1c2274025804a0c2c0128f6080533c141804025807616d415c803100720bc401b8c15093601041808f05064206b40128cbd0ae60462012c03f007600dc01c8003000e12bc15c8c15008215543068b9100660c840d685b505e2126c1808f0503b60c6c0188049004e20e430380ad0f720e040498125074607840148024807f00ec01b80390bfa0ae460a8041064206b41808f050b6a15fc178849b191e07846c34033807200dc18082b9182a3c142da85fd0afe0bc424d803b02ee1d640e581e1006500de01d82bf041d00ce14a8c8e806316ec01d82bf006e0ae41078073006226d42aa800305e2066402080a11e0a18341458033019203441228401000e000c2aa86091b8e0d24257848f03120a3433c887b10d6017c228403980e600de01c82bb0b6a00da01cc2bb0b6a210a017c4ed09e628aa012c7b51b71008e17882cb0a6202c2010c1c511a9006e0b1849880330bcc00c82dd004e09440ed849880332674003401580e63e5c05940139f6a08b2008c5bf04ae1bea006c0650c75001e367865100223bec02b800711aa0b2c15c8ecd001a3cdc76b8f050026094c0058117094615cc0368ded1bc6356c0d683c2801b004400680139dae0092006c8d5001a004c2b985771151004e4528583115d003632882cb00e6001c00688d500323b3400a8013114a21cc434819106aa12446f68e610aca2b0a009c01302310056416889b1132004e2338aeb0f161c4c1b280f48023004400684288023004476186091b8e0d242dd806317460624306800711aa006432882cb05723b340098073002a3ebc03080b31ef61c443b08eb70261005632882cb1d9a00fc008401388ce03fc6e38e910b7628d412a84670a0a1cb4234846d019d0046003800d11aa0064233865105963b34008837901aa00540118012802b1944165800d000e00441bc801908ce035476688d50702006c009c1b904aa288a008c01908ce00441cf802e8023194400c8467001a001c46a82cb05723b0c303860d0c12035461b83cd067e012c511831d06460c5c2f882570bde08bc039800b0e3e16a416f80b304ba0044287886f113a226408788668023237465481cd1b91001e00880ab1dae3b34328801908ce2354006801100263b0c3048633002a1d0c1a880c909ca189407f82cb05723a4401c8a23000e06ac11b8021047a04d42b08223065614141498105008e1474233825b0eda1c2438a829d067637ac2368de6808f06344c0805505fe240201cc01109ca0bd47618607001a187404a40158a12215c21140138022139417a801317e2117429e804680270044055865105961594006804d0d9e06940bc817b02e20044272861d034201f410181891d9a006423382f501fe049446a82b91d861d0c303862504260d441ca821f04363b5c24385050bca03241a4846705ce0fac009801506c238a43d88ce6802b119c04280bf0f0613341bd80830552096c2e8801480270b14300401180263c1400980390ca20b2c00880bb0032119c76187430c0e016422f805b13b23b34328801911aa3b0c31982cb1b42119c74c80fd00e6014419d804d034a05ec2b2800d06fa06843068a3b1a72124c1918317046a319434d8c9d024e04b40908c01108d016e284800d0849016616581c30f22116c3bf853d1e7900e600986511d861a0430586091d721e42009c6510596004405d88d50032119c009833b0d02164c79b8059092a00e202cc4671bd6378465583b310be1b3c61b403980e6064408b40138ca20b2c00880bb11aa006423382b91d9a0d2476b8039063a0c5c11886cf002614241b680590192116c06f80b9016e0b8430e8073067602cc0888f9700fe06d407b800b00f2171a02cced71d9a1944006803904620c8c46a801306da024400c82cb002202ec367850900e6014406d810308ce0cec1a4805b0ee201ac02c870f0e7e3af444785351121))) (q (q (ReplayFast.packedGroup 6 0x1c00b84af00aa2764044842480071fd400b8007095e01c422b800d0006004c51c84f7004603cc79e4003804a1fd400d82c9000e005c25780710c8e115c229800306e20684009840909ee014401788d480371fd400c801a80471fd4003801705e612bc00180010b7e095c21d807a803700ec3fa8017000e004c2578003004600043fa8007095e000c00d40238026024400dc1a10016375a00bc7f5000e26743fa8007095e000c6d9800d002e182c30486330c8e006400d86630cce14fc16e81a102c6235200dc03b00aa118c01981c311a600a40dc801a802f1fd400384af08561fd400384af0ede005c001831d05e6000406e81a111aa08fc55b40178fea005c2718022802f1fd400384af00aa00346d980170fea001c257802505ca10aa012c7f50047001c2578424802f194c0428f1900a6155c04d8086801b1fd400384af00de36cc00b80550046003402984f70d620e6404a86b2804700fc024400d8fea188400384af084a0154282800d09ca0bd41fe840f00c618f4069808e801b1fd40118db30632001c25782f50c8e005c012800d0dca139473a8463009604fc32c8053013e0164215400d8fea01540118319000e12bc3238db300061b1c0348399075600fc00640258fea001c25782f500de00940148026805f015c511402980ca1fd2013c7f509ee0fdc21240258fea001c257842a80471fd427282f5004a001c25780230fea305402a80071432139400b876f0c16118c2af82f5042612bc21183fd0a0a15b40318135004e3d84021402780da017a012c7f5000e12bc01d806f0d5d005e3fa84e505ea005c4278007095e01bc00984f680470b9421240178fea001c2578409084900263fa82c700761fd40118241047a08cc00b85fd0a62098c282816f004a237c3fa808b0a6217f43b780090c16271c0304025804608cc012823d03b5008e17882dd004a008c04e40178fea14c400b402180420774451402189e601aa00bc7f5005200bc0108017004e00e2017c02100520262010c683004638d4119823d1c5600140128021199d005e3fa85fd002d00a62fe87f4802f1a0c01780231c6a08f400282331c56009466781c5002d009601487f480471fd417e82f10bfa14c419280ef006a271c282803d008e00bc12a823509320094011803701e100be01787191479011e3fa85fd05fa0bc4282803d01de03fc29882dd0a4e02640238038807b1fd40c287f5011a022c17882fd064e2e4409a843f0079023617e82f102de0c9a01ac2fd05e20c9c0b78035011600ec05140358fea0bf417883270b0e17f42828003000e12bc04680c1172218641338034811b1fd417e82f1064a17f4282825501de03fc16e808d014600942a980990a4e0a02051c7f5014617f428282fd05e20c9411a822f01de03fc29882dd0ede002430480390b62149c7128a4081471fd42fe85311432001a050cc150fe9027604e88d4813302642cf894c813313ac279896480db1904050806c80d713b443f406380c601aa026c2f5009901b67208dab097a38fa01cc03909e6215202acbf90fe90136045804c809f0ca41798ac9048e047471740418006235461d809709ed007e00185fb11aa024c27b40138fea004c00080908027004c02787f48027004c036805509ca010404c8259055a1d9c00f8089811210aa04cc7f5008218cc73940558e861fd2009c7f50082004c1e286ce80271fd400984ab0fea1b3c02040138fea004c027cbf913b1004e76b804f002601543298ae9010d015602787f5000e116422987f50dd601b402086331b661b9402a80ff018d013e3fa806d008218cc78c800708a6115c372805513aa0fe4204804f023d0226204867280db0db41b9842480d70224030404180820874051806b00da02641b588108147010410e867901460dac1a38810814719e4020821d013215e2020c0a50082019605180a700ca237a053c0010381028e04c80970002233c59240418082024405280a30932025c5a1409186d622da020c5e7014a0104048842306e20452052c3c5000d028e04c8498806f00dc72540a18752217a04cc57d10bd025e2c4885e812b0e9c42f40938b1e217a048c58110bd023e25d8122807b135c01e408d89b200f2045c4e10079022626e803c810b195401e408385e214a203fc0250d2901f60d084fb001631fc0e68d5080f716fc0b6405980b2013432a82e280f30bcc12b85bf048223ec03c823b1e4901e61798011009a051c11d899a80db1df42db406b8efa25fa032c57110bd018e21b803c80971ba4025406189aa00f2009c98d00790046008865905ea01841168efb0022196417a8061044a1c0c356801300c609c4194823b0d09018e32a865306322382030c65900220bd4504808d0ca60182008cf050022018a009c655007a194c17a832d064a073c045808d1d9e140c05740118caa194c008806500d23bfc03582f500d2196c32a86590ca6195c00986a316c60542035c65b05ea0c8c10c814f02a60a143df406586320c5c13886ad04821a12008c01107ae01940348319062e08f413886ad0ab21a12032c6550ca60fa2031c03b0d5d018632a83e90211007e00f869280bf38ec71c84bd1b510036006827280bb00341c6405b801a15a202cc00d01ed015e006818280ab00341104051801a2852027c00d1871013600686688097003430d403390be) (ReplayFast.packedGroup 5 0x412b807d003a19e45aa400d80060014004800b01c623540098a8680171fd4005800d0f7200543c487f5001600343dc830a8017000c09887f5002e000400f8007001a123c00c870f0e221cfc3b0800b00ba022c7598355022d002e3fa88d50036001c24780090016045c0188355088d00663fa80170002007c46a8005001a0b2415c801b0012006400581171ef602cc08980810b660134011857310420d4c4234019802e01e449c40179156005633f82bc800b1fd46d980a1002e000c00480050486235400d8827008a0402002c8d50fea0064012842f001200ec05080170036001c247844d0ec61c4c00a82e91b660b74002802d1382147200cc7f500321fd4010800305062b3c4a08029001200ec00b80e3003626a40c68d550342000409740298012000c00b802880431fd400b801b00420c2407287f500420c242eb87f500420c2446a80090076005c00180e30036000400c81a101b23552014c58b0039009e0018ada802f009c33b80170f36009e00b842680471fd400d8007091e04e2010c7f50006189a00bc7f50006189c3fa8c150612005c00f80750046009401084a2804b000c09840238fea000408b40218fea001c2478513070e15cc46a401f90d619e44334017802e1fd200dc00900e5005e00687b880131fd4165800880231994333801080271fd400182cb003a1fd416580030b1500463fa82cb001a36cc001805b00a21b6479e884f063e004446a8013104e02cc00b801b0bf6013c55c401b8fea000455c81a100160bfc6ed40178fea024c04b85fb000230ea009c7f50db202cc3fa800d00a20b2c00180e31e7a235400985f300b61b64008801700361fd46d9801f012617ac6bc401f90960bfc45c401b9ae2077c642401181661fd40088db30596000c07188d5150e005c00d84c903be074c63f401b9b4206843e58179184230aa00bca87046e35bc6418d6b1ad207641688d531a7e1f2c08d4013847e2a1a008c7f50596000c15c8db3104e02cc46a8ac904be2ae431582ff0c0606ac14d87170e1601fc015400d8fea000c32b86590cb60214041800d0612155c00880e300261b044f086490166041c55c40138fea001c1e5800c80230044406806680231fd40068309010a155c01086c0801b1fd432d865901060214329806f09ee004c008800d0d660254358866b15d213f427c40138fea000c07180130c92000400f401380060104324400d8fea183c32c8db30cb6020c303876f001a14fc1c28053002201bc0d082a1079e1c8418b8756801b1fd41c280850cba196c003807107760a8436083cf097a021c03489e11ede0c5c18c801100ee1d5a001c7f50006)) (q (ReplayFast.packedGroup 1 0x1c4ce800b000a0004008800b001d00063fa8003000a002400580e311aa003400a80270002095c009807c802b005c3fa80030012002c07188d50036) (ReplayFast.packedGroup 0 0xfea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27357 : (runProg 6 (evenMask 217) (s27357,get4 s27357 0) p27357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h96 h104 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s27357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u69 69),(R Z5401 u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1955,Z6380,Z1955,Z1955⟩,⟨(R u121 Z2951 121),Z7590,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z268,(R (R Z4870 u12 12) u76 76),Z268,Z268⟩,⟨Z1316,(R Z5680 u112 112),Z1316,Z1316⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5059 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1569,(R (R Z5801 u112 112) u127 127),Z1569,Z1569⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6897,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3545⟩,⟨⟨(R u65 Z851 65),Z5193,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6030,Z1763,Z1763⟩,⟨Z2678,Z7216,Z2678,Z2678⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4779 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z5457 u112 112),Z1121,Z1121⟩,⟨(R u104 Z2068 104),Z6468,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7631,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5705,Z1373,Z1373⟩,⟨Z2256,Z6793,Z2256,Z2256⟩,Z3359⟩,⟨⟨(R Z650 u69 69),(R Z5090 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 Z1646 96),(R Z5836 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2542 121),Z6955,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3596⟩,⟨⟨(R Z912 u84 84),Z5253,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6120,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7303,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4805 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5499,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u121 Z2125 121),Z6568,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7751,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4911 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,Z5745,Z1409,Z1409⟩,⟨(R (R Z2318 u46 46) u61 61),Z6830,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩,⟨⟨Z690,(R Z5148 u84 84),Z690,Z690⟩,⟨(R u65 Z1700 65),(R (R Z5852 u112 112) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z7060,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3647⟩,⟨⟨Z974,(R Z5293 u112 112),Z974,Z974⟩,⟨(R u104 Z1851 104),Z6212,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2815 126),(R Z7486 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3887⟩⟩,⟨⟨⟨Z164,(R (R Z4847 u12 12) u76 76),Z164,Z164⟩,⟨(R u121 Z1265 121),Z5577,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,Z6664,Z2186,Z2186⟩,⟨(R u126 Z3206 126),(R Z7813 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5014 u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1496,Z5774,Z1496,Z1496⟩,⟨(R u126 Z2384 126),(R Z6867 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩,⟨⟨(R u7 Z720 7),(R (R Z5175 u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5964,Z1743,Z1743⟩,⟨(R Z2660 u116 116),Z7100,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3713⟩,⟨⟨Z990,(R Z5362 u127 127),Z990,Z990⟩,⟨Z1902,Z6296,Z1902,Z1902⟩,⟨(R u87 Z2855 87),Z7543,(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1082,Z5408,Z1082,Z1082⟩,⟨(R u104 Z1962 104),Z6410,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2955 121),(R Z7595 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z272,(R (R Z4874 u12 12) u76 76),Z272,Z272⟩,⟨Z1336,(R Z5690 u112 112),Z1336,Z1336⟩,⟨Z2238,Z6745,Z2238,Z2238⟩,Z3320⟩,⟨⟨Z615,(R (R Z5066 u84 84) u112 112),Z615,Z615⟩,⟨(R Z1579 u23 23),(R Z5817 u112 112),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u64 Z2460 64),Z6901,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3563⟩,⟨⟨Z864,(R Z5201 u112 112),Z864,Z864⟩,⟨Z1773,Z6048,Z1773,Z1773⟩,⟨Z2682,Z7254,Z2682,Z2682⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4787 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,(R Z5472 u127 127),Z1126,Z1126⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112),(R Z6488 u116 116),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112)⟩,⟨(R u57 Z3029 57),(R Z7685 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4891 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z5716 u127 127),Z1384,Z1384⟩,⟨Z2270,Z6802,Z2270,Z2270⟩,Z3376⟩,⟨⟨Z654,(R Z5107 u84 84),Z654,Z654⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5840 u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 Z2551 121),(R Z6969 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3610⟩,⟨⟨(R Z916 u84 84),Z5268,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨Z2766,Z7354,Z2766,Z2766⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4809 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5508 u127 127),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2151,Z6592,Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7764 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4926,Z440,Z440⟩,⟨(R u96 Z1427 96),(R Z5752 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2326,(R Z6837 u116 116),Z2326,Z2326⟩,Z3428⟩,⟨⟨Z695,(R Z5155 u84 84),Z695,Z695⟩,⟨Z1712,Z5858,Z1712,Z1712⟩,⟨Z2613,Z7069,Z2613,Z2613⟩,Z3663⟩,⟨⟨Z978,Z5301,Z978,Z978⟩,⟨Z1859,Z6240,Z1859,Z1859⟩,⟨Z2825,Z7497,Z2825,Z2825⟩,(R (R (R Z4045 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4854 u12 12) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1274 121),(R Z5586 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R Z6704 u116 116),Z2194,Z2194⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7840 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),Z5032,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5785 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5180 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨(R Z2664 u116 116),Z7107,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3725⟩,⟨⟨Z1030,(R Z5372 u127 127),Z1030,Z1030⟩,⟨(R (R Z1921 u69 69) u103 103),Z6316,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2885,Z7554,Z2885,Z2885⟩,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5417 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,Z6424,Z1969,Z1969⟩,⟨(R u121 Z2959 121),Z7605,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4878 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1341,Z5695,Z1341,Z1341⟩,⟨Z2243,Z6753,Z2243,Z2243⟩,Z3326⟩,⟨⟨Z625,(R Z5071 u84 84),Z625,Z625⟩,⟨(R u87 Z1590 87),(R Z5821 u112 112),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2507,Z6924,Z2507,Z2507⟩,Z3569⟩,⟨⟨Z879,(R Z5215 u112 112),Z879,Z879⟩,⟨Z1790,Z6068,Z1790,Z1790⟩,⟨Z2686,Z7262,Z2686,Z2686⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4794 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5484,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u57 Z2089 57),Z6508,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7716 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5732 u112 112),Z1389,Z1389⟩,⟨(R Z2289 u112 112),Z6808,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3385⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5131 u84 84) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5844 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6990 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3632⟩,⟨⟨(R Z940 u23 23),(R Z5278 u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1832,Z6168,Z1832,Z1832⟩,⟨Z2771,(R Z7409 u116 116),Z2771,Z2771⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5543,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6608,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7774 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z472,(R Z4936 u127 127),Z472,Z472⟩,⟨Z1461,(R Z5761 u112 112),Z1461,Z1461⟩,⟨Z2336,(R Z6846 u116 116),Z2336,Z2336⟩,Z3445⟩,⟨⟨Z703,(R Z5163 u84 84),Z703,Z703⟩,⟨Z1724,(R Z5862 u127 127),Z1724,Z1724⟩,⟨Z2632,Z7082,Z2632,Z2632⟩,Z3671⟩,⟨⟨Z982,(R Z5306 u127 127),Z982,Z982⟩,⟨Z1874,Z6256,Z1874,Z1874⟩,⟨Z2830,Z7515,Z2830,Z2830⟩,Z4473⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4862 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1280 121),Z5666,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6715,Z2210,Z2210⟩,Z3231⟩,⟨⟨(R Z515 u12 12),(R Z5040 u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5790,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2407,Z6888,Z2407,Z2407⟩,Z3512⟩,⟨⟨Z811,(R Z5184 u84 84),Z811,Z811⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨Z2669,(R Z7143 u116 116),Z2669,Z2669⟩,Z3737⟩,⟨⟨(R Z1047 u23 23),(R Z5383 u112 112),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1931,Z6348,Z1931,Z1931⟩,⟨(R u104 Z2920 104),Z7578,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4774 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5427,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7616 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,Z5700,Z1358,Z1358⟩,⟨Z2248,Z6780,Z2248,Z2248⟩,Z3352⟩,⟨⟨Z644,(R Z5083 u84 84),Z644,Z644⟩,⟨(R u96 Z1638 96),Z5829,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2518 57),Z6933,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩,⟨⟨Z908,Z5227,Z908,Z908⟩,⟨(R (R Z1813 u67 67) u103 103),Z6100,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2692,Z7293,Z2692,Z2692⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4801 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5490 u112 112),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2117 121),(R Z6528 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7742,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5736 u112 112),Z1394,Z1394⟩,⟨(R (R Z2294 u76 76) u112 112),Z6814,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3412⟩,⟨⟨Z682,(R Z5135 u84 84),Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z5848 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7050,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3641⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5285 u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 Z1845 104),Z6188,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2807 126),(R Z7421 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3868⟩⟩,⟨⟨⟨Z157,(R (R (R Z4825 u12 12) u76 76) u127 127),Z157,Z157⟩,⟨Z1235,(R Z5565 u127 127),Z1235,Z1235⟩,⟨Z2177,Z6632,Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z7791,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,(R Z4951 u127 127),Z484,Z484⟩,⟨Z1479,(R Z5770 u112 112),Z1479,Z1479⟩,⟨Z2345,Z6856,Z2345,Z2345⟩,Z3458⟩,⟨⟨(R u7 Z713 7),(R (R Z5171 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R Z5871 u127 127),Z1735,Z1735⟩,⟨Z2655,Z7092,Z2655,Z2655⟩,Z3679⟩,⟨⟨Z986,(R Z5311 u127 127),Z986,Z986⟩,⟨Z1893,Z6272,Z1893,Z1893⟩,⟨(R Z2848 u23 23),Z7535,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4866 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5672,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2222,(R Z6729 u116 116),Z2222,Z2222⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5053 u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u126 Z1545 126),(R Z5796 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2423,Z6892,Z2423,Z2423⟩,Z3522⟩,⟨⟨(R u65 Z840 65),(R (R Z5189 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z6016,Z1759,Z1759⟩,⟨Z2674,(R Z7172 u116 116),Z2674,Z2674⟩,Z3752⟩,⟨⟨(R u87 Z1053 87),(R Z5396 u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u104 Z1951 104),Z6364,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2947 57),Z7585,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R Z5402 u112 112) u127 127),Z1076,Z1076⟩,⟨Z1957,Z6400,Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z7591,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z269,(R (R Z4871 u12 12) u76 76),Z269,Z269⟩,⟨Z1317,(R Z5686 u127 127),Z1317,Z1317⟩,⟨Z2233,Z6737,Z2233,Z2233⟩,Z3317⟩,⟨⟨Z599,(R Z5061 u84 84),Z599,Z599⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5806 u127 127),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z6898,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,Z3546⟩,⟨⟨(R u65 Z853 65),Z5194,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,Z6032,Z1764,Z1764⟩,⟨Z2679,Z7217,Z2679,Z2679⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4780 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,Z5462,Z1123,Z1123⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u112 112),Z6472,(R (R u104 (R Z2077 u103 103) 104) u112 112),(R (R u104 (R Z2077 u103 103) 104) u112 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7639,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z5706 u127 127),Z1375,Z1375⟩,⟨Z2259,Z6795,Z2259,Z2259⟩,Z3372⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5095 u84 84) u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u96 Z1649 96),(R Z5837 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2544 121),Z6960,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3606⟩,⟨⟨(R Z913 u84 84),Z5254,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z7316,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1177 87),(R Z5502 u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2128 121),Z6572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3088 64),(R Z7752 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4915 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5748,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6832,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3424⟩,⟨⟨Z691,(R (R Z5150 u84 84) u112 112),Z691,Z691⟩,⟨(R u65 Z1701 65),Z5854,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),Z7061,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3649⟩,⟨⟨Z975,(R Z5294 u112 112),Z975,Z975⟩,⟨Z1853,Z6224,Z1853,Z1853⟩,⟨(R u126 Z2816 126),Z7490,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4848 u12 12) u76 76) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5580 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,(R Z6668 u116 116),Z2187,Z2187⟩,⟨(R u126 Z3207 126),(R Z7828 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z489 u76 76),Z5019,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1497,(R Z5778 u127 127),Z1497,Z1497⟩,⟨(R u126 Z2391 126),Z6878,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨(R u7 Z722 7),(R (R Z5176 u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z5968,Z1744,Z1744⟩,⟨(R Z2661 u116 116),Z7103,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3715⟩,⟨⟨Z992,(R Z5366 u112 112),Z992,Z992⟩,⟨Z1905,Z6300,Z1905,Z1905⟩,⟨(R u87 Z2858 87),(R Z7544 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R Z4742 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R Z5414 u127 127),Z1088,Z1088⟩,⟨(R u104 Z1963 104),Z6412,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2956 121),Z7596,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R (R (R Z4875 u12 12) u76 76) u127 127),Z290,Z290⟩,⟨Z1337,(R Z5691 u112 112),Z1337,Z1337⟩,⟨Z2239,(R Z6746 u116 116),Z2239,Z2239⟩,Z3321⟩,⟨⟨Z620,(R Z5067 u84 84),Z620,Z620⟩,⟨(R u96 Z1580 96),(R Z5818 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2461,Z6918,Z2461,Z2461⟩,Z3564⟩,⟨⟨Z866,Z5202,Z866,Z866⟩,⟨Z1787,Z6052,Z1787,Z1787⟩,⟨Z2683,(R Z7255 u116 116),Z2683,Z2683⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4790 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z5474 u112 112),Z1127,Z1127⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112),Z6492,(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112)⟩,⟨(R u57 Z3031 57),Z7694,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R Z5718 u112 112),Z1386,Z1386⟩,⟨Z2271,Z6803,Z2271,Z2271⟩,Z3378⟩,⟨⟨Z657,(R Z5110 u84 84),Z657,Z657⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5841 u112 112),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,Z3611⟩,⟨⟨Z917,(R Z5270 u112 112),Z917,Z917⟩,⟨Z1826,Z6142,Z1826,Z1826⟩,⟨Z2767,Z7355,Z2767,Z2767⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4810 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1205 u23 23),(R Z5525 u112 112),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6596 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7767,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z4930 u112 112),Z459,Z459⟩,⟨(R u96 Z1433 96),(R Z5754 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2330,Z6839,Z2330,Z2330⟩,Z3430⟩,⟨⟨Z696,(R (R Z5156 u84 84) u127 127),Z696,Z696⟩,⟨Z1715,(R Z5859 u127 127),Z1715,Z1715⟩,⟨Z2619,Z7074,Z2619,Z2619⟩,Z3665⟩,⟨⟨Z979,(R Z5302 u127 127),Z979,Z979⟩,⟨(R u104 Z1862 104),Z6244,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2826,Z7498,Z2826,Z2826⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z4858 u12 12) u76 76) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5656 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6708,Z2196,Z2196⟩,⟨(R u64 Z3219 64),(R Z7849 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z509,(R Z5036 u112 112),Z509,Z509⟩,⟨(R u126 Z1533 126),(R Z5787 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2402,Z6885,Z2402,Z2402⟩,Z3505⟩,⟨⟨(R Z780 u12 12),(R Z5181 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1752,Z5984,Z1752,Z1752⟩,⟨Z2665,Z7119,Z2665,Z2665⟩,Z3727⟩,⟨⟨Z1032,(R Z5375 u112 112),Z1032,Z1032⟩,⟨(R Z1922 u69 69),Z6324,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u64 Z2887 64),Z7561,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4768 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z5419,Z1105,Z1105⟩,⟨Z1975,Z6428,Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z7608,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4880 u12 12) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1346,Z5696,Z1346,Z1346⟩,⟨Z2244,Z6764,Z2244,Z2244⟩,Z3328⟩,⟨⟨Z631,(R (R Z5072 u84 84) u127 127),Z631,Z631⟩,⟨(R u96 Z1633 96),(R (R Z5822 u112 112) u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨Z882,Z5216,Z882,Z882⟩,⟨Z1791,Z6076,Z1791,Z1791⟩,⟨Z2687,(R Z7263 u116 116),Z2687,Z2687⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4795 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5487 u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u57 Z2095 57),Z6512,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),(R Z7728 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4899 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5733 u112 112),Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u112 112),Z6809,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3386⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5132 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5845 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7014 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R Z942 u23 23),Z5279,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1833,Z6172,Z1833,Z1833⟩,⟨(R u126 Z2800 126),Z7412,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4820 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1212 87),(R Z5558 u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2164,Z6620,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7778,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z473,(R Z4945 u112 112),Z473,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5767 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,Z3446⟩,⟨⟨Z704,(R (R Z5164 u84 84) u127 127),Z704,Z704⟩,⟨Z1726,(R Z5868 u127 127),Z1726,Z1726⟩,⟨Z2634,Z7084,Z2634,Z2634⟩,Z3674⟩,⟨⟨Z983,Z5307,Z983,Z983⟩,⟨Z1879,Z6260,Z1879,Z1879⟩,⟨Z2836,Z7518,Z2836,Z2836⟩,Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4863 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1282,Z5668,Z1282,Z1282⟩,⟨Z2216,Z6716,Z2216,Z2216⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z517 u12 12),(R (R Z5041 u112 112) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5791,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2413,Z6889,Z2413,Z2413⟩,Z3517⟩,⟨⟨(R u1 Z814 1),(R Z5185 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6000,Z1756,Z1756⟩,⟨Z2670,Z7155,Z2670,Z2670⟩,Z3738⟩,⟨⟨(R Z1049 u23 23),(R Z5389 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6352,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7579,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4775 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,Z5428,Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z6452,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),Z7627,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1363,(R Z5701 u127 127),Z1363,Z1363⟩,⟨Z2250,Z6782,Z2250,Z2250⟩,Z3353⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5086 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u96 Z1640 96),(R Z5831 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2535 121),Z6938,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3585⟩,⟨⟨Z909,Z5229,Z909,Z909⟩,⟨(R (R Z1814 u67 67) u103 103),Z6104,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2719,Z7294,Z2719,Z2719⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4802 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5492 u112 112),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2119 121),Z6532,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7745,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1396,(R (R Z5737 u112 112) u127 127),Z1396,Z1396⟩,⟨Z2295,Z6815,Z2295,Z2295⟩,Z3413⟩,⟨⟨Z683,(R Z5136 u84 84),Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z5849 u112 112) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z7054,Z2596,Z2596⟩,Z3642⟩,⟨⟨Z971,Z5287,Z971,Z971⟩,⟨Z1846,Z6192,Z1846,Z1846⟩,⟨(R u126 Z2809 126),(R Z7442 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3875⟩⟩,⟨⟨⟨Z160,(R (R Z4839 u12 12) u76 76),Z160,Z160⟩,⟨(R u57 Z1239 57),(R Z5567 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z6644,Z2180,Z2180⟩,⟨(R u126 Z3198 126),Z7799,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z485,Z4971,Z485,Z485⟩,⟨Z1485,(R Z5771 u112 112),Z1485,Z1485⟩,⟨Z2346,Z6859,Z2346,Z2346⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R (R Z5172 u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,(R Z5872 u127 127),Z1736,Z1736⟩,⟨Z2656,(R Z7093 u116 116),Z2656,Z2656⟩,Z3707⟩,⟨⟨Z987,(R Z5312 u127 127),Z987,Z987⟩,⟨Z1894,Z6284,Z1894,Z1894⟩,⟨(R Z2849 u23 23),(R Z7537 u116 116),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4867 u12 12) u76 76) u127 127),Z247,Z247⟩,⟨(R Z1312 u58 58),(R Z5673 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2223,Z6732,Z2223,Z2223⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5055 u127 127),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u126 Z1546 126),(R Z5797 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,Z6893,Z2425,Z2425⟩,Z3524⟩,⟨⟨(R u65 Z843 65),(R Z5190 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z6020,Z1760,Z1760⟩,⟨Z2675,Z7202,Z2675,Z2675⟩,Z3754⟩,⟨⟨Z1056,(R Z5397 u112 112),Z1056,Z1056⟩,⟨(R u104 Z1952 104),Z6368,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7586 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,Z5406,Z1077,Z1077⟩,⟨Z1959,Z6404,Z1959,Z1959⟩,⟨(R u121 Z2953 121),Z7593,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,(R (R Z4872 u12 12) u76 76),Z270,Z270⟩,⟨Z1328,(R Z5687 u112 112),Z1328,Z1328⟩,⟨Z2235,Z6739,Z2235,Z2235⟩,Z3318⟩,⟨⟨Z605,(R Z5063 u84 84),Z605,Z605⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5810 u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z6899 u116 116),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,Z3547⟩,⟨⟨(R u65 Z854 65),Z5196,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨Z2680,Z7224,Z2680,Z2680⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4783 u12 12) u76 76) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1124,(R Z5463 u127 127),Z1124,Z1124⟩,⟨(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112),Z6480,(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112)⟩,⟨Z3018,Z7649,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4889 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,(R Z5707 u127 127),Z1376,Z1376⟩,⟨(R Z2264 u12 12),Z6796,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3373⟩,⟨⟨Z652,(R (R Z5101 u84 84) u127 127),Z652,Z652⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5838 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2547 121),Z6961,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3608⟩,⟨⟨(R Z914 u84 84),(R Z5261 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1820,Z6128,Z1820,Z1820⟩,⟨Z2757,Z7322,Z2757,Z2757⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4807 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5505 u127 127),Z1182,Z1182⟩,⟨Z2136,Z6576,Z2136,Z2136⟩,⟨(R u64 Z3089 64),Z7753,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4921,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1421 96),(R Z5749 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6835,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩,⟨⟨Z692,(R Z5151 u84 84),Z692,Z692⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z7064,Z2611,Z2611⟩,Z3651⟩,⟨⟨Z976,(R Z5296 u112 112),Z976,Z976⟩,⟨(R u104 Z1855 104),Z6232,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2818 126),Z7491,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4850 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5583 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,Z6672,Z2188,Z2188⟩,⟨(R u126 Z3208 126),(R Z7830 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5020 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1498,(R Z5782 u127 127),Z1498,Z1498⟩,⟨(R u126 Z2393 126),(R Z6879 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z5972,Z1746,Z1746⟩,⟨(R Z2662 u116 116),Z7104,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3716⟩,⟨⟨Z994,Z5367,Z994,Z994⟩,⟨(R (R Z1919 u69 69) u103 103),Z6304,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7548,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5415,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1965 104),Z6416,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2957 121),Z7602,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R (R (R Z4876 u12 12) u76 76) u112 112),Z293,Z293⟩,⟨Z1339,(R (R Z5692 u112 112) u127 127),Z1339,Z1339⟩,⟨Z2241,Z6750,Z2241,Z2241⟩,Z3322⟩,⟨⟨Z621,(R Z5068 u84 84),Z621,Z621⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5819 u112 112),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u64 Z2464 64),Z6919,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3566⟩,⟨⟨Z875,Z5206,Z875,Z875⟩,⟨Z1788,Z6056,Z1788,Z1788⟩,⟨Z2684,Z7258,Z2684,Z2684⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5480 u127 127),Z1128,Z1128⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7695 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R Z4894 u12 12) u76 76),Z387,Z387⟩,⟨Z1387,(R Z5724 u127 127),Z1387,Z1387⟩,⟨Z2276,(R Z6804 u116 116),Z2276,Z2276⟩,Z3382⟩,⟨⟨Z663,(R Z5111 u84 84),Z663,Z663⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5842 u112 112) u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2563,Z6988,Z2563,Z2563⟩,Z3613⟩,⟨⟨Z926,Z5271,Z926,Z926⟩,⟨Z1827,Z6148,Z1827,Z1827⟩,⟨Z2769,Z7398,Z2769,Z2769⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5527,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6600,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7768 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4931,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5758,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2332,Z6842,Z2332,Z2332⟩,Z3441⟩,⟨⟨Z701,(R (R Z5158 u84 84) u112 112),Z701,Z701⟩,⟨Z1717,Z5860,Z1717,Z1717⟩,⟨Z2620,Z7075,Z2620,Z2620⟩,Z3666⟩,⟨⟨Z980,Z5303,Z980,Z980⟩,⟨(R Z1868 u116 116),Z6248,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2827,(R Z7499 u116 116),Z2827,Z2827⟩,Z4197⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4859 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z5662 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z6712 u116 116),Z2198,Z2198⟩,⟨(R u64 Z3220 64),(R Z7852 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z512,(R Z5038 u112 112),Z512,Z512⟩,⟨(R u126 Z1535 126),(R Z5788 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,Z6886,Z2404,Z2404⟩,Z3506⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5182 u84 84) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1753,Z5988,Z1753,Z1753⟩,⟨Z2667,Z7124,Z2667,Z2667⟩,Z3729⟩,⟨⟨(R Z1044 u23 23),(R Z5381 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6328,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u104 Z2907 104),(R Z7562 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4769 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,Z5423,Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7614,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4881 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1347,(R Z5697 u127 127),Z1347,Z1347⟩,⟨Z2245,Z6769,Z2245,Z2245⟩,Z3341⟩,⟨⟨Z632,(R Z5076 u84 84),Z632,Z632⟩,⟨(R u96 Z1635 96),(R Z5827 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u57 Z2512 57),Z6928,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨Z897,Z5220,Z897,Z897⟩,⟨Z1799,Z6080,Z1799,Z1799⟩,⟨Z2689,(R Z7288 u116 116),Z2689,Z2689⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4796 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5488 u112 112),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 Z2112 121),Z6520,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z7738,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R Z5734 u112 112),Z1392,Z1392⟩,⟨(R Z2292 u76 76),Z6810,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3388⟩,⟨⟨Z679,(R Z5133 u84 84),Z679,Z679⟩,⟨(R u1 Z1672 1),(R (R Z5846 u112 112) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),(R Z7032 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3635⟩,⟨⟨(R Z943 u23 23),Z5281,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1834,Z6176,Z1834,Z1834⟩,⟨(R u126 Z2803 126),Z7413,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4821 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5561,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2171,(R Z6624 u116 116),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7779,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5768 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2342,Z6849,Z2342,Z2342⟩,Z3447⟩,⟨⟨(R u7 Z707 7),(R Z5167 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z5869,Z1729,Z1729⟩,⟨Z2635,Z7085,Z2635,Z2635⟩,Z3675⟩,⟨⟨Z984,Z5308,Z984,Z984⟩,⟨Z1885,Z6264,Z1885,Z1885⟩,⟨Z2837,(R Z7520 u116 116),Z2837,Z2837⟩,(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4864 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,Z5670,Z1288,Z1288⟩,⟨Z2217,Z6718,Z2217,Z2217⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R Z518 u12 12),(R Z5046 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5793,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2415,Z6890,Z2415,Z2415⟩,Z3519⟩,⟨⟨(R u1 Z817 1),(R (R Z5186 u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨Z2672,Z7167,Z2672,Z2672⟩,Z3739⟩,⟨⟨(R u87 Z1050 87),(R Z5390 u112 112),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6356,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7581,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z5430 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6460,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1365,Z5703,Z1365,Z1365⟩,⟨Z2253,Z6790,Z2253,Z2253⟩,Z3355⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5087 u84 84) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u96 Z1643 96),Z5832,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2538 121),Z6939,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3589⟩,⟨⟨Z910,Z5231,Z910,Z910⟩,⟨(R Z1815 u67 67),Z6108,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2735,Z7299,Z2735,Z2735⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4803 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5493 u112 112) u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2121 121),Z6536,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R Z7746 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4904 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z5741,Z1398,Z1398⟩,⟨Z2310,(R Z6816 u116 116),Z2310,Z2310⟩,Z3415⟩,⟨⟨Z685,(R (R Z5137 u84 84) u127 127),Z685,Z685⟩,⟨(R u65 Z1695 65),(R Z5850 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z7055,Z2605,Z2605⟩,Z3644⟩,⟨⟨Z972,Z5288,Z972,Z972⟩,⟨Z1848,Z6200,Z1848,Z1848⟩,⟨(R u126 Z2812 126),(R Z7477 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4840 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5569 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z6648 u116 116),Z2183,Z2183⟩,⟨(R u126 Z3199 126),(R Z7801 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z486,(R Z5005 u112 112),Z486,Z486⟩,⟨Z1487,(R Z5772 u112 112),Z1487,Z1487⟩,⟨(R u126 Z2380 126),(R Z6861 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R (R Z5173 u84 84) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,Z5956,Z1738,Z1738⟩,⟨Z2658,Z7096,Z2658,Z2658⟩,Z3710⟩,⟨⟨Z988,(R Z5320 u112 112),Z988,Z988⟩,⟨Z1895,(R Z6288 u116 116),Z1895,Z1895⟩,⟨(R Z2850 u23 23),Z7540,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨Z259,(R (R Z4868 u12 12) u76 76),Z259,Z259⟩,⟨(R (R Z1313 u30 30) u58 58),Z5678,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2224,Z6733,Z2224,Z2224⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5056 u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1553,(R Z5799 u112 112),Z1553,Z1553⟩,⟨Z2427,Z6894,Z2427,Z2427⟩,Z3531⟩,⟨⟨(R u65 Z845 65),(R (R Z5191 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z6024 u116 116),Z1761,Z1761⟩,⟨Z2676,Z7204,Z2676,Z2676⟩,Z3756⟩,⟨⟨Z1058,(R Z5399 u112 112),Z1058,Z1058⟩,⟨(R u104 Z1953 104),Z6370,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2949 121),Z7588,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R Z5407 u127 127),Z1079,Z1079⟩,⟨(R u104 Z1961 104),Z6408,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2954 121),Z7594,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z271,(R (R Z4873 u12 12) u76 76),Z271,Z271⟩,⟨Z1331,(R Z5689 u112 112),Z1331,Z1331⟩,⟨Z2236,Z6744,Z2236,Z2236⟩,Z3319⟩,⟨⟨Z609,(R Z5065 u84 84),Z609,Z609⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z5815 u127 127),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6900,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3550⟩,⟨⟨(R u65 Z856 65),Z5197,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z6044,Z1771,Z1771⟩,⟨Z2681,(R Z7225 u116 116),Z2681,Z2681⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R (R Z4784 u12 12) u76 76),Z35,Z35⟩,⟨Z1125,(R Z5466 u112 112),Z1125,Z1125⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),Z6484,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨(R u57 Z3022 57),(R Z7683 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4890 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,(R Z5710 u112 112),Z1379,Z1379⟩,⟨(R Z2266 u12 12),Z6799,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3375⟩,⟨⟨Z653,(R Z5103 u84 84),Z653,Z653⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5839 u112 112),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2548 121),Z6967,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩,⟨⟨Z915,(R Z5267 u127 127),Z915,Z915⟩,⟨Z1821,Z6134,Z1821,Z1821⟩,⟨Z2761,Z7328,Z2761,Z2761⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4808 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R Z5507 u127 127),Z1195,Z1195⟩,⟨Z2145,Z6580,Z2145,Z2145⟩,⟨Z3107,Z7756,Z3107,Z3107⟩⟩,⟨⟨Z436,Z4923,Z436,Z436⟩,⟨Z1424,(R Z5751 u127 127),Z1424,Z1424⟩,⟨Z2323,Z6836,Z2323,Z2323⟩,Z3427⟩,⟨⟨Z693,(R Z5152 u84 84),Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z5856 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z7068,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3661⟩,⟨⟨Z977,(R (R Z5297 u112 112) u127 127),Z977,Z977⟩,⟨(R u104 Z1857 104),Z6236,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2821,Z7494,Z2821,Z2821⟩,(R (R Z4009 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R Z4852 u12 12) u76 76) u112 112),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1271 121),(R Z5585 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6700,Z2189,Z2189⟩,⟨(R u126 Z3209 126),Z7831,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z491,(R Z5022 u112 112),Z491,Z491⟩,⟨Z1499,Z5784,Z1499,Z1499⟩,⟨(R u126 Z2394 126),(R Z6881 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R Z5178 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z5976,Z1749,Z1749⟩,⟨(R Z2663 u116 116),(R Z7105 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3722⟩,⟨⟨Z1023,Z5371,Z1023,Z1023⟩,⟨(R (R Z1920 u69 69) u103 103),Z6308,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2878,Z7549,Z2878,Z2878⟩,(R (R (R Z4744 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5416 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),Z6420,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2958 121),(R Z7603 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4877 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1340,Z5693,Z1340,Z1340⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,Z3323⟩,⟨⟨Z623,(R Z5069 u84 84),Z623,Z623⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5820 u112 112),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u64 Z2473 64),Z6923,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3568⟩,⟨⟨Z877,(R Z5207 u127 127),Z877,Z877⟩,⟨Z1789,Z6060,Z1789,Z1789⟩,⟨Z2685,Z7261,Z2685,Z2685⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4793 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5481 u112 112),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u57 Z2086 57),Z6504,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7703 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4895 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z5725 u112 112),Z1388,Z1388⟩,⟨Z2282,Z6807,Z2282,Z2282⟩,Z3384⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5114 u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R Z5843 u112 112),Z1659,Z1659⟩,⟨Z2576,Z6989,Z2576,Z2576⟩,Z3620⟩,⟨⟨(R Z938 u23 23),(R Z5276 u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1828,Z6158,Z1828,Z1828⟩,⟨Z2770,Z7407,Z2770,Z2770⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4818 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5531 u127 127),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6604,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z7769,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z4932,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1447,(R Z5760 u127 127),Z1447,Z1447⟩,⟨Z2334,Z6845,Z2334,Z2334⟩,Z3443⟩,⟨⟨Z702,(R Z5159 u84 84),Z702,Z702⟩,⟨Z1723,(R Z5861 u127 127),Z1723,Z1723⟩,⟨Z2623,Z7078,Z2623,Z2623⟩,Z3670⟩,⟨⟨Z981,Z5304,Z981,Z981⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨Z2828,Z7508,Z2828,Z2828⟩,Z4313⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R Z4861 u12 12) u76 76) u112 112),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1279 121),(R Z5665 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6713,Z2207,Z2207⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z514 u12 12),(R Z5039 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1536 126),(R Z5789 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2406,Z6887,Z2406,Z2406⟩,Z3509⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R Z5183 u84 84),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z1754,Z5992,Z1754,Z1754⟩,⟨Z2668,(R Z7126 u116 116),Z2668,Z2668⟩,Z3733⟩,⟨⟨(R Z1046 u23 23),Z5382,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1924,Z6340,Z1924,Z1924⟩,⟨(R u104 Z2914 104),Z7568,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4770 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,Z5426,Z1110,Z1110⟩,⟨(R u7 Z1992 7),(R Z6444 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7615,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1349,Z5698,Z1349,Z1349⟩,⟨Z2247,Z6779,Z2247,Z2247⟩,Z3351⟩,⟨⟨Z635,(R Z5082 u84 84),Z635,Z635⟩,⟨(R u96 Z1637 96),Z5828,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2515 57),Z6932,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3574⟩,⟨⟨Z899,(R Z5221 u127 127),Z899,Z899⟩,⟨Z1805,Z6092,Z1805,Z1805⟩,⟨Z2690,(R Z7290 u116 116),Z2690,Z2690⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5489 u112 112),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2115 121),Z6524,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z7739 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4901 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z5735 u112 112),Z1393,Z1393⟩,⟨(R (R Z2293 u76 76) u112 112),Z6811,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3390⟩,⟨⟨Z680,(R Z5134 u84 84),Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5847 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7039,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3637⟩,⟨⟨(R u87 Z961 87),(R Z5284 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1838,Z6184,Z1838,Z1838⟩,⟨(R u126 Z2806 126),Z7420,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R (R Z4822 u12 12) u76 76),Z141,Z141⟩,⟨(R u96 Z1223 96),Z5562,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2173,Z6628,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7780 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z483,Z4947,Z483,Z483⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5769 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2344,(R Z6854 u116 116),Z2344,Z2344⟩,Z3455⟩,⟨⟨(R u7 Z710 7),(R Z5168 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R Z5870 u127 127),Z1734,Z1734⟩,⟨Z2651,Z7091,Z2651,Z2651⟩,Z3677⟩,⟨⟨Z985,(R Z5309 u127 127),Z985,Z985⟩,⟨Z1888,Z6268,Z1888,Z1888⟩,⟨Z2839,(R Z7529 u116 116),Z2839,Z2839⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4865 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5671 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2220,Z6720,Z2220,Z2220⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z519,Z5047,Z519,Z519⟩,⟨(R u126 Z1544 126),(R Z5795 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2417,Z6891,Z2417,Z2417⟩,Z3521⟩,⟨⟨(R u1 Z823 1),(R Z5187 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6008,Z1758,Z1758⟩,⟨Z2673,(R Z7168 u116 116),Z2673,Z2673⟩,Z3750⟩,⟨⟨(R u87 Z1051 87),Z5393,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6360,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7584,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4778 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z5453 u127 127),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z6464,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7630 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4886 u12 12) u76 76) u112 112),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1369,(R Z5704 u127 127),Z1369,Z1369⟩,⟨Z2254,(R Z6791 u116 116),Z2254,Z2254⟩,Z3357⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5088 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u96 Z1644 96),(R Z5834 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2541 121),Z6942,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩,⟨⟨(R Z911 u84 84),(R Z5234 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6112,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7300,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4804 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5498 u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 Z2123 121),Z6560,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),Z7748,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4905 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,(R Z5742 u127 127),Z1403,Z1403⟩,⟨(R (R Z2316 u46 46) u61 61),Z6829,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3417⟩,⟨⟨Z689,(R (R Z5147 u84 84) u127 127),Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R Z5851 u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),Z7057,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3645⟩,⟨⟨Z973,(R Z5292 u112 112),Z973,Z973⟩,⟨(R u104 Z1849 104),Z6208,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2813 126),(R Z7484 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3886⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4842 u12 12) u76 76) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5571 u112 112) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z6652,Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z7812,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5011 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1495,(R (R Z5773 u112 112) u127 127),Z1495,Z1495⟩,⟨(R u126 Z2382 126),Z6865,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R (R Z5174 u84 84) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z5960,Z1741,Z1741⟩,⟨Z2659,Z7097,Z2659,Z2659⟩,Z3712⟩,⟨⟨Z989,Z5321,Z989,Z989⟩,⟨Z1897,Z6292,Z1897,Z1897⟩,⟨Z2852,Z7542,Z2852,Z2852⟩,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4869 u12 12) u76 76) u112 112),Z267,Z267⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5679 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2226,Z6734,Z2226,Z2226⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5057 u84 84),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1566,(R Z5800 u112 112),Z1566,Z1566⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6895,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3534⟩,⟨⟨(R u65 Z847 65),(R (R Z5192 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z6028,Z1762,Z1762⟩,⟨Z2677,Z7211,Z2677,Z2677⟩,Z3763⟩,⟨⟨(R u87 Z1064 87),(R Z5400 u112 112),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u104 Z1954 104),Z6372,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2950 121),Z7589,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27357 ok27357)
