import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s40156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 7453340371076686266388) (lf 57349)) (node (lf 990878240020267148) (lf 1008911876090232839) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015911276699) (lf 837769590141796392) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987481624) (lf 1053947873035337792) (lf 12691900407449987481624) (lf 12691900407449987481624))) (node (node (lf 106507) (lf 3473755) (lf 7231952429390097743908) (lf 106507)) (node (lf 55528894341157) (lf 123154362843232) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021381) (lf 819749698234925100) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 1103466580228128776) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957257) (lf 123154631229464) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125925) (lf 864793387331960856) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495237412451287052) (lf 112158239719476) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 1103492971728814136) (lf 974899) (lf 974899))) (node (node (lf 18143619768341) (lf 981879286095626284) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 7084369465202851627036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586579) (lf 1008906380142968886) (lf 6107586579) (lf 6107586579)) (node (lf 3162383) (lf 6789095450437302304780) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3244351) (lf 7969741119849947774998) (lf 1597573)) (node (lf 10671579287) (lf 963882479503720524) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 105559827677224) (lf 106115691405487) (lf 106115691405487)) (node (lf 120960977617050) (lf 8265105231896812109908) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 81000834017453136398098442) (lf 3359083) (lf 7231952430489609371686) (lf 81000834017453136398098442)) (node (lf 88859811120685952352403462) (lf 8053899275) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 7896161321232462676012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 1103483073171226636) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1543675923) (lf 954848891969896476) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 963886874261880856) (lf 4228243499) (lf 4228243499)) (node (lf 8707800064226900869260) (lf 1053962166686400564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007253) (lf 134704670687320) (lf 2007253) (lf 2007253))) (node (node (lf 31338296188937) (lf 116553870114827) (lf 31338296188937) (lf 31338296188937)) (node (lf 135802102669479) (lf 8633941003393546321948) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 954865382295502906) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3408153) (lf 6789167508031340363788) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7674611231267590848538) (lf 1409392645)) (node (lf 123708011454623) (lf 1008922871206674443) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356228145) (lf 119853479051304) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690034767) (lf 1053958869091172436) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 253969) (lf 3506547) (lf 7969822198936891752496) (lf 253969)) (node (lf 10920724719606218145828) (lf 3489988632) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1613961) (lf 1008900882584829996) (lf 1613961) (lf 1613961)) (node (lf 1941739) (lf 1103472078994309146) (lf 1941739) (lf 1941739))) (node (node (lf 46731190542357) (lf 94567328481320) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 1053965465221333016) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448519) (lf 8633913996089433210934) (lf 14027448519) (lf 14027448519)) (node (lf 16376496348) (lf 7453223270889304653832) (lf 16376496348) (lf 16376496348))) (node (node (lf 102814874558611) (lf 918834388870463542) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813337) (lf 1008892085149630492) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232641470535) (lf 7896125303430559924288) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211553) (lf 6789095454835348815892) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3391829) (lf 7010510435711887654948) (lf 188423)) (node (lf 11208532131) (lf 117656804851798) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 954857684640104492) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 119853613351002) (lf 6510223393) (lf 6510223393))) (node (node (lf 1433739) (lf 85770966892568) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 100059182432280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 1008908577555300404) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958095) (lf 1103486373450989606) (lf 1958095) (lf 1958095))) (node (node (lf 30238650343447) (lf 9328967720) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912544912) (lf 8264916049926136627228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206733) (lf 954863183272247350) (lf 15101206733) (lf 15101206733)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635348) (lf 102261292744715) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524816023577) (lf 981879282806915112) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076770979996205891734) (lf 963875880085143616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244331) (lf 7453232284685629177876) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3359031) (lf 7674755343157132083220) (lf 548869)) (node (lf 2214846487) (lf 105559827677195) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454618) (lf 1008906378532012072) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272277) (lf 954875279242330188) (lf 15101272277) (lf 15101272277))) (node (node (lf 1155211) (lf 3277151) (lf 828752497698340900) (lf 1155211)) (node (lf 94569074278532) (lf 1053965467436007520) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295802051) (lf 7527136367765052981292) (lf 14295802051) (lf 14295802051)) (node (lf 1603336999258325028) (lf 1103475376321282056) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9731940489) (lf 9060679704) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 102261292744728) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 116554944118836) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 1103489673596534846) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619768329) (lf 94564711235595) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638441930775) (lf 819740900799725596) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916691) (lf 1053942376416755766) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 6051252709085342334988) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3547567) (lf 7969822184643240591382) (lf 1204363)) (node (lf 35736342732825) (lf 112156897542155) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 1053954470104891432) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 8265123246295321624660) (lf 15101305051) (lf 15101305051))) (node (node (lf 112710479126669) (lf 3506539) (lf 7969822193439333613606) (lf 112710479126669)) (node (lf 100067236438150) (lf 128652189565034) (lf 100067236438150) (lf 100067236438150)) (node (lf 1630405) (lf 954857685848326188) (lf 1630405) (lf 1630405)) (node (lf 131407546245323) (lf 1103475377126588436) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10403094675) (lf 981870490002604060) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 116555078336536) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 1053965465221333044) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 5903624711100845686792) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210772) (lf 123154362794036) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 7896161312436369653788) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237781) (lf 963872581550260282) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195163) (lf 7453277316283856453644) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 6789140497428692369440) (lf 4630814725)) (node (lf 123708011454609) (lf 116557293076564) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592289) (lf 123152148201512) (lf 4362592289) (lf 4362592289)) (node (lf 12913153249393756454942) (lf 1008923970986836054) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 385035) (lf 3408249) (lf 7674728341350577111096) (lf 385035)) (node (lf 58827831877675) (lf 116553870016536) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777801) (lf 837769590141796404) (lf 1777801) (lf 1777801)) (node (lf 1941677) (lf 1103473179177041956) (lf 1941677) (lf 1941677))) (node (node (lf 83417800140907063963435012) (lf 100059182333963) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941055115281) (lf 128650914381848) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714439) (lf 7896071254737473241142) (lf 16040714439) (lf 16040714439)) (node (lf 2015422) (lf 7453232278088559411208) (lf 2015422) (lf 2015422))) (node (node (lf 120409073901723) (lf 100062269456395) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023607) (lf 1053928081826021404) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151126) (lf 918839883945574464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3359011) (lf 7674566191972782178324) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1237127) (lf 3539285) (lf 8781397866791225835556) (lf 1237127)) (node (lf 11476983971) (lf 119855827943514) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 94564711301164) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844560) (lf 123152148234336) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1695879) (lf 9328558104) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 117653515960344) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 954868679756480564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958125) (lf 1103500667102363686) (lf 1958125) (lf 1958125))) (node (node (lf 84022336846697872777953286) (lf 9329115176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 819740897712701468) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 963870382527004726) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 1053944576715079738) (lf 88521223397525) (lf 88521223397525)) (node (lf 12886417590) (lf 100059182432296) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348821) (lf 8265123235300205346880) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375405) (lf 7674611227969055965204) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 6789122477532624715798) (lf 286739)) (node (lf 4228112411) (lf 1053947874981527616) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 1008908577555300392) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 981896877006602316) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1155085) (lf 3375461) (lf 7674728330355460833316) (lf 1155085)) (node (lf 1368103) (lf 6845923339) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 8265006130714777223212) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 1103489669972656136) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715081) (lf 774704907143184412) (lf 10805715081) (lf 10805715081)) (node (lf 1062944631225090188) (lf 954868679756480536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 981902372551442484) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 1103490773510832196) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346057) (lf 94566053412875) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 7896044218846057807900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569923) (lf 8265006138411358617658) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 6272631652368769122316) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3342661) (lf 6789122479731647971354) (lf 1597587)) (node (lf 53330676293657) (lf 112158239719431) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309471) (lf 116554944118824) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 1008922871609426004) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552966797) (lf 3285391) (lf 7305793449980110340134) (lf 112711552966797)) (node (lf 22542605918217) (lf 954848888546885656) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382921) (lf 963864884968865836) (lf 14027382921) (lf 14027382921)) (node (lf 131407411962027) (lf 134700107284500) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 85768618082315) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 1008923970718318616) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 8053882932) (lf 7449747535) (lf 7449747535)) (node (lf 2023639) (lf 5903633718300100444168) (lf 2023639) (lf 2023639))) (node (node (lf 50031738740763) (lf 128649974415371) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 954848889755303964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 981886981401952314) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326235) (lf 7674674273965792755724) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 7674593220167616217120) (lf 13221568645)) (node (lf 8265006124671624773776) (lf 116556286296075) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 8053882920) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 117654590095446) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647215) (lf 3506553) (lf 8781541992974418231352) (lf 647215)) (node (lf 102816082665643) (lf 8053391384) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 963870381587218484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 1103486373316771876) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85771907383428) (lf 112159514787880) (lf 85771907383428) (lf 85771907383428)) (node (lf 11215908654132681310224) (lf 954848888546983964) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1513262256791076880) (lf 864791190858891318) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 991297) (lf 7305739390291907379208) (lf 991297) (lf 991297))) (node (node (lf 8043618172539944263818) (lf 100063611633675) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35737953542185) (lf 1053928082765594652) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415303) (lf 8043735284817523802176) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227943) (lf 7010501419716539875348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3178841) (lf 7231889378995314442276) (lf 22541666230281)) (node (lf 15235113123) (lf 1053962166686400523) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 6863008545114027376684) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 123153356210272) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7600842271574581133446) (lf 112159246352408) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458404) (lf 128649974415384) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478159274122) (lf 105559827677236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040730801) (lf 1103489672657010736) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517546408279781031942) (lf 837764098019508268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 963856087936040988) (lf 12282388627) (lf 12282388627)) (node (lf 15101206673) (lf 8265123229802647207990) (lf 15101206673) (lf 15101206673)) (node (lf 3293449) (lf 7674512144379207122956) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 918839886428602432) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 116553870114856) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 981890279936835648) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522861) (lf 7674638249566820237332) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 6789140491931134230550) (lf 1106053)) (node (lf 6375858207) (lf 105561169854475) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893935505438) (lf 954868679756480552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558295504352788506) (lf 112158239916108) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 42334217805837) (lf 3506533) (lf 6789194543922755797030) (lf 42334217805837)) (node (lf 56628540203047) (lf 8053882891) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664488512300269574) (lf 864785694508711980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13208400238163494748198) (lf 134699301978120) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14027071633) (lf 864776899422322716) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 1053947873035026456) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 1053959967663112244) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1103496271203270726) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 105562176487476) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107957927) (lf 7822284264148849655836) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 864793391090106426) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227927) (lf 7453223273088327909388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3260743) (lf 7453232287984164061210) (lf 872488965)) (node (lf 87046201075363972919787536) (lf 963886877550231636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819292335) (lf 117654455762984) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1053958868151599188) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 7674755355251759988778) (lf 7527046286980976582794)) (node (lf 31339370061861) (lf 85768618082328) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712325) (lf 981879284820557868) (lf 1712325) (lf 1712325)) (node (lf 1071986469458690218) (lf 1103486372377247766) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7748434236364146507923) (lf 85770967646236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 1008926169741606936) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 7822257256844736544822) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264353848) (lf 7969714090555602108424) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85232590957989897410068490) (lf 9329115188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 8634040082585348653084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 102262635266106) (lf 1761367) (lf 1761367)) (node (lf 3473693) (lf 5903633724897170210836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3260753) (lf 7674674284960909033504) (lf 11074183301)) (node (lf 2617548835) (lf 117656804687958) (lf 2617548835) (lf 2617548835)) (node (lf 106115624206496) (lf 819749693805723692) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510338081) (lf 1053959968602800214) (lf 6510338081) (lf 6510338081))) (node (node (lf 1302673) (lf 3416479) (lf 7674737355146901635140) (lf 1302673)) (node (lf 129205167038635) (lf 963864884028997656) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 100063611633716) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 1103500666968145956) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954848892909928580) (lf 119856096297000) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766673) (lf 774704901304713244) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448525) (lf 8633995060882726027318) (lf 14027448525) (lf 14027448525)) (node (lf 3195139) (lf 5534689831825006821388) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 864793392365174842) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279119913) (lf 864785690750451752) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 8634031095177303195712) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408169) (lf 7674584206371291693076) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740061028098481635332) (lf 3342681) (lf 6789194542823244169252) (lf 9740061028098481635332)) (node (lf 55528088969251) (lf 119856096542810) (lf 55528088969251) (lf 55528088969251)) (node (lf 8338874188302428700867) (lf 8043600165833586163756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 128650914381926) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288473613) (lf 119855827861528) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510409228) (lf 963870381587218456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 1008918473160097844) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712305) (lf 134701986332720) (lf 1712305) (lf 1712305))) (node (node (lf 963857191810515078) (lf 918828891312324652) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 29140480991253) (lf 85768752496668) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 981884782378696758) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 5682272791614206427148) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 963875882433953856) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414164371814629402) (lf 6711312424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865689) (lf 1008911877701107776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 7674674278363839266836) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3473717) (lf 7453367392674450538516) (lf 90117)) (node (lf 990879889489035404) (lf 1008911878707740736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015911211163) (lf 864791188308672552) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509781) (lf 105561170165824) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 221195) (lf 3490139) (lf 7305739405685070168100) (lf 221195)) (node (lf 88253503491431971867082756) (lf 123152148201483) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 7084387488397454164012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128658095751330) (lf 1103469878763061256) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 3288604689) (lf 9060515864) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125901) (lf 954865381221548056) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920055308) (lf 963886874261880884) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 1103496270263746616) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 1008900883591462956) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387139475112755220) (lf 7822239228152575868956) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430150867) (lf 100062404050998) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 7305604284502109274124) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3277119) (lf 7453250300183650320406) (lf 1204359)) (node (lf 12819095707) (lf 981896878013235276) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 1053947873035026472) (lf 106115691405471) (lf 106115691405471)) (node (lf 120960977551514) (lf 963886875201421396) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 86321394720901) (lf 3391851) (lf 7305739406784581795878) (lf 86321394720901)) (node (lf 819750800901554310) (lf 9329115238) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963883583311200390) (lf 8043735273822407524396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098538) (lf 1103492968776024076) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812111379) (lf 954848892238331932) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 981901273039798296) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132620) (lf 119854821228596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233353) (lf 116557561364532) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841255) (lf 864776898415689756) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522401300) (lf 954865383637680186) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3490073) (lf 7231889365801174908940) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 7453313352777456877594) (lf 2483134469)) (node (lf 106113677893777) (lf 1008922874092453972) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356228129) (lf 1053962166686400552) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332690034719) (lf 8265123247394833252438) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 385041) (lf 3539315) (lf 8781478938181588418608) (lf 385041)) (node (lf 10920724715757726105608) (lf 100059182333976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1777873) (lf 94566053871660) (lf 1777873) (lf 1777873)) (node (lf 15906726093) (lf 1103472079396962336) (lf 15906726093) (lf 15906726093))) (node (node (lf 29138736029701) (lf 9060122664) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416622125) (lf 123153356161048) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 837769594302578742) (lf 16040730831) (lf 16040730831)) (node (lf 16577847487) (lf 6494001586253917896712) (lf 16577847487) (lf 16577847487))) (node (node (lf 120407060603027) (lf 981884783653765174) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 1008892085283848220) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 8043699256020504772672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244321) (lf 6051252713483388846100) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3424597) (lf 7231871364596804927524) (lf 319495)) (node (lf 11476967587) (lf 117655797940235) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 963864884029063212) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 119854821310554) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1695883) (lf 85771235328024) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 105557411659800) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439491) (lf 102261292744756) (lf 120410416439491) (lf 120410416439491)) (node (lf 1958063) (lf 1103489671985922086) (lf 1958063) (lf 1958063))) (node (node (lf 47830836387863) (lf 128652189450280) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 774704904525938716) (lf 1466419) (lf 1466419)) (node (lf 1712333) (lf 8634031089679745056822) (lf 1712333) (lf 1712333)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 102261426962443) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 66524279021593) (lf 1008900880973791272) (lf 66524279021593) (lf 66524279021593)) (node (lf 1108004270018969750) (lf 963875880219361344) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260715) (lf 7969741118750436147220) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 909808494898135060) (lf 155659)) (node (lf 4228128799) (lf 105562445217856) (lf 4228128799) (lf 4228128799)) (node (lf 104466155389082) (lf 100062269456424) (lf 104466155389082) (lf 104466155389082)) (node (lf 123159866687700) (lf 8265105227498765598796) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 1269899) (lf 3318163) (lf 8781478931584518651940) (lf 1269899)) (node (lf 11074289796) (lf 123154362990688) (lf 11074289796) (lf 11074289796)) (node (lf 14295867589) (lf 7822284272944942678060) (lf 14295867589) (lf 14295867589)) (node (lf 1603336999258325028) (lf 1103478674856214536) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10805715085) (lf 8053260299) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 102261426962456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 116555078336564) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023669) (lf 1103490773108179006) (lf 2023669) (lf 2023669))) (node (node (lf 31338296188951) (lf 94564845453323) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772698647) (lf 8633895967397272535068) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 7822284280641524072506) (lf 14698602707) (lf 14698602707)) (node (lf 3326223) (lf 6789122472035066576908) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3178821) (lf 828744801116946454) (lf 1335435)) (node (lf 53328528777241) (lf 112157031759883) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 112158239719464) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 981901273710936148) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552868493) (lf 3539307) (lf 828753597209968678) (lf 112711552868493)) (node (lf 819750800901554310) (lf 85764591550488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13356277897) (lf 8634031084182186917932) (lf 13356277897) (lf 13356277897)) (node (lf 131407546245291) (lf 1103478675661520916) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013707411) (lf 1008892087498440732) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 1053958868151468056) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 123153356161076) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 6051198663690790535176) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 123154631229492) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 8043735265026314502172) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 963872581684478010) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 7231952416195958210572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 7453223284083444187168) (lf 9463472261)) (node (lf 864779649745649808) (lf 116555078336523) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362477601) (lf 1053965465221333032) (lf 4362477601) (lf 4362477601)) (node (lf 12913153249393488019486) (lf 1008923971121053782) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385031) (lf 3424633) (lf 7674737348549831868472) (lf 385031)) (node (lf 90067113590792198824411146) (lf 117653515862040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882010476680) (lf 864791188308672564) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906480301) (lf 1103475378200330276) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 102263909990440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91880723694654925561987088) (lf 774704900767809564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 8043645207327418089526) (lf 1712209) (lf 1712209)) (node (lf 1949886) (lf 7453250292487068925960) (lf 1949886) (lf 1949886))) (node (node (lf 120409073868947) (lf 1053942377423388726) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772715033) (lf 85769960849436) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511405016791359471638) (lf 8633995066380284166208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195173) (lf 7969714097152671875092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3408215) (lf 6494019616045590200356) (lf 1368199)) (node (lf 12013854883) (lf 119853479051275) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 94564845518892) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 1053965465221365856) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1433759) (lf 100064618266648) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 119852807651352) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 963875879145439284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960177) (lf 134701315244070) (lf 16040960177) (lf 16040960177))) (node (node (lf 84023517438318590189256710) (lf 94561490010123) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 837755296490618908) (lf 3691405347) (lf 3691405347)) (node (lf 1843409) (lf 963870382661222454) (lf 1843409) (lf 1843409)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 102263642062906) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515702) (lf 102258474123304) (lf 1515702) (lf 1515702)) (node (lf 66526426882133) (lf 981890278594658368) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440941) (lf 6789194534027151147028) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 7969714098252183502870) (lf 548883)) (node (lf 6375596059) (lf 1053947873035026443) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 102261292744744) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275530) (lf 1008918473428697164) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 42333143965709) (lf 3391845) (lf 882795693226885156) (lf 42333143965709)) (node (lf 30239724216359) (lf 128649974808587) (lf 30239724216359) (lf 30239724216359)) (node (lf 954875284410613892) (lf 864785693166534700) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 1103490769484300296) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456905) (lf 85770967089180) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693858444) (lf 963875879145439256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 1008923970718318644) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 1103496271069052996) (lf 2023651) (lf 2023651))) (node (node (lf 48932092846103) (lf 94567329103916) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 837755299309240348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569875) (lf 864793389747929146) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 6789140486433576091660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3162439) (lf 6272631660065350516762) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 112159246712908) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819325111) (lf 1053958868151468072) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 8634085149367948017748) (lf 15101305037) (lf 15101305037))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 7969876236634862157862) (lf 6346382602072256233604)) (node (lf 31339370061863) (lf 963856087935844376) (lf 31339370061863) (lf 31339370061863)) (node (lf 1777863) (lf 8634040091381441675308) (lf 1777863) (lf 1777863)) (node (lf 131407411765419) (lf 1103469879702585366) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 85768752300043) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 117654455762968) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 128649974825012) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 6789077433839769534472) (lf 2023607) (lf 2023607))) (node (node (lf 85231410240267290920763402) (lf 8053489671) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 8634031075386093895708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1008908577824047162) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375389) (lf 8781478918390379118604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 7453250305681208459296) (lf 10000375941)) (node (lf 1008911880453079184) (lf 116557561659476) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115288670369) (lf 128649974825000) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 117655798054998) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 7674755362948341383224) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 94561490010136) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 1008906378532012084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 1103489671851704356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954848892909928580) (lf 116557292929064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751783085) (lf 1008892084880736284) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791060496) (lf 8633941017687197483062) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 794689) (lf 7969822176946659196936) (lf 794689) (lf 794689))) (node (node (lf 8043618171440365453450) (lf 100064887242806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35737953542169) (lf 94561490010152) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 8265096213702441074752) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260711) (lf 7231862348601457147924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79790579942186610048679940) (lf 3211609) (lf 7453250307880231714852) (lf 79790579942186610048679940)) (node (lf 8338730055520019054755) (lf 1053962168901124186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 7084369473998944649260) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1053965466160939104) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 116557292929048) (lf 1187857) (lf 1187857)) (node (lf 11068262641749675245580) (lf 8053489688) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 105559961894964) (lf 1679437) (lf 1679437)) (node (lf 1941713) (lf 1103490772168654896) (lf 1941713) (lf 1941713))) (node (node (lf 118209782145171) (lf 864785690750451723) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 981870486713958428) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 981884781036519478) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7969660049559096819724) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 954868683179196480) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115755) (lf 117653515960360) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882073) (lf 1008911876358930496) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178801) (lf 7231952420594004721684) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 7010501420816051503126) (lf 1138821)) (node (lf 10805829787) (lf 105562445381696) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 963875879145439272) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 121510733373595) (lf 112158239932492) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 80999653353768227677749252) (lf 3539301) (lf 7231916401692590342182) (lf 80999653353768227677749252)) (node (lf 88858040197222780681601030) (lf 9329115236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106338197510) (lf 8265060173910305767468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1103463281961631756) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 864776894657298443) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 105561169854488) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 117655797940276) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 134703462727750) (lf 1859763) (lf 1859763))) (node (node (lf 31337759285257) (lf 105557411659787) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091751) (lf 7896071240443822080028) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 918836586618650682) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 8781388846397831544844) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 6789167515727921758234) (lf 1409359877)) (node (lf 87046201075363972785569808) (lf 981901276059746388) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12819292319) (lf 117654589980712) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 116556286427220) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980775231620) (lf 3391859) (lf 909820589526040618) (lf 7527046286980775231620)) (node (lf 26940786647049) (lf 1053928081825431576) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027366537) (lf 1008900881242652716) (lf 14027366537) (lf 14027366537)) (node (lf 1071986469458493610) (lf 1103496267982045206) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 85769960259595) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 119854821228568) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 8043618185729653817398) (lf 7449731143) (lf 7449731143)) (node (lf 2007277) (lf 6125057697579801018376) (lf 2007277) (lf 2007277))) (node (node (lf 87421711769747) (lf 837769595577647158) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 963856090218020892) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 102262635282490) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490077) (lf 6789077440436839301140) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 7969822190140798730272) (lf 13221666949)) (node (lf 2885984291) (lf 117656804704342) (lf 2885984291) (lf 2885984291)) (node (lf 869299194036617376) (lf 837764092583641132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510288977) (lf 1008926170010091610) (lf 6510288977) (lf 6510288977))) (node (node (lf 1433745) (lf 3383707) (lf 8781541999571487998020) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1008900880973791256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509478091) (lf 864793387331960884) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958123) (lf 134701181026340) (lf 1958123) (lf 1958123))) (node (node (lf 116558702747780) (lf 123154362794024) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953460909) (lf 6715389547731715719196) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 918834387595395126) (lf 15101206735) (lf 15101206735)) (node (lf 3227907) (lf 5682263784414951669772) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 954865381221548043) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279119897) (lf 918828887084204072) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004270019068102) (lf 954868682172563520) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522857) (lf 7969732111551181389844) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740061028098951421958) (lf 3359067) (lf 7010555471708161441828) (lf 9740061028098951421958)) (node (lf 29140078370853) (lf 123154362826848) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 1103458883646619656) (lf 6913024067) (lf 6913024067))) (node (node (lf 5435957261) (lf 119856096296984) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 1008906378532012056) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 112156897542196) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723101360) (lf 1103486374658949176) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 963870385950048390) (lf 954857688062918700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638464533) (lf 1053928081825628188) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 1008906378800791606) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 6789077436038792790028) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 963875882702389312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814563866) (lf 6845530152) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769369) (lf 105559962189888) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326257) (lf 7969822183543728963604) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 7674728321559367811092) (lf 155653)) (node (lf 1302559) (lf 1008911876090232843) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 954863182198259752) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 1053947873974894656) (lf 14564384981) (lf 14564384981))) (node (node (lf 352267) (lf 3539291) (lf 7674674287159932289060) (lf 352267)) (node (lf 94569074278532) (lf 1053965467167572064) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940561512599404548) (lf 7822257251347178405932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 195719848542276) (lf 1103472077786349576) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 5436088337) (lf 128652189450264) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 963872580610506776) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 981901273039798324) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 1103500668310323256) (lf 811059) (lf 811059))) (node (node (lf 31337759301653) (lf 1008900880973791243) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 100063612010550) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 7453178237092054122508) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3309887) (lf 7305739397988488773654) (lf 1335431)) (node (lf 12819095703) (lf 981896878281670732) (lf 12819095703) (lf 12819095703)) (node (lf 12953575611) (lf 105561169854504) (lf 12953575611) (lf 12953575611)) (node (lf 990912328639266970) (lf 8634040113371674230868) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112709673787525) (lf 3441003) (lf 7453313359374526644262) (lf 112709673787525)) (node (lf 95668720124038) (lf 128651921129578) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027382981) (lf 8265096202707324796972) (lf 14027382981) (lf 14027382981)) (node (lf 1630363545428901930) (lf 1103472078591655956) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812127763) (lf 963856091224653852) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1008922871206674456) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 123152013983796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 7231754255613330292744) (lf 8121147495) (lf 8121147495))) (node (node (lf 48932092911641) (lf 117657073008692) (lf 48932092911641) (lf 48932092911641)) (node (lf 105015642841239) (lf 8633995046589074866204) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 8043744288718243676218) (lf 119311307530389) (lf 119311307530389)) (node (lf 3522841) (lf 7453250294686092181516) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 7674674281662374150170) (lf 4630618117)) (node (lf 123705863938193) (lf 116557293060180) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 119854821228584) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909938767) (lf 981902373222563926) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 647185) (lf 3252619) (lf 7305793459875714990136) (lf 647185)) (node (lf 1400875) (lf 102258474024984) (lf 1400875) (lf 1400875)) (node (lf 14564335753) (lf 94566053888044) (lf 14564335753) (lf 14564335753)) (node (lf 15906726061) (lf 1103483074513403936) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801155093) (lf 3489988619) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 8053882904) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893198023) (lf 7527136373262611120182) (lf 13893198023) (lf 13893198023)) (node (lf 2015470) (lf 6789149491433807593480) (lf 2015470) (lf 2015470))) (node (node (lf 120409073885339) (lf 1008906381149601846) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 8634085118581622439964) (lf 35737953558569) (lf 35737953558569)) (node (lf 65427317907527) (lf 8265060184905422045248) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277089) (lf 6789122476433113088020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3473749) (lf 7305658340891777351716) (lf 581639)) (node (lf 12013838499) (lf 1008926169741606923) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 981879282806980652) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 119854821326938) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1302663) (lf 9060024344) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 112155286732824) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 102262634922036) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943823) (lf 1103490771497566246) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832447000599) (lf 9060679720) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 8633850931400998748188) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 954863184614424630) (lf 15101206733) (lf 15101206733)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 102263910350906) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12886417590) (lf 94564711235624) (lf 12886417590) (lf 12886417590)) (node (lf 1108003719927611542) (lf 8634040102376557953088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309867) (lf 7231889370199221420052) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 7969930269934786052116) (lf 286731)) (node (lf 6375612447) (lf 105562176798784) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 100063611633704) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 963882477154910284) (lf 1794139) (lf 1794139))) (node (node (lf 1400971) (lf 3342687) (lf 7453340379872779288612) (lf 1400971)) (node (lf 94569074278532) (lf 123153356161035) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931077) (lf 7896071249239915102252) (lf 13758931077) (lf 13758931077)) (node (lf 195719848296484) (lf 1103483072902791176) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11879456909) (lf 9329115160) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 102262634922008) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 1053958868151468084) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1103496270666399806) (lf 2007267) (lf 2007267))) (node (node (lf 48930482233367) (lf 1053936877918584843) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 819740902141902876) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 7896071256936496496698) (lf 14430134467) (lf 14430134467)) (node (lf 3178773) (lf 7231844329804901122060) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3195205) (lf 8781478923887937257494) (lf 1597579)) (node (lf 53328528777233) (lf 1053954470104891403) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575583) (lf 963886874261880872) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 981901275053113428) (lf 14832853197) (lf 14832853197))) (node (node (lf 95118293049477) (lf 3162479) (lf 8781478932684030279718) (lf 95118293049477)) (node (lf 26940786663461) (lf 774704900767711256) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564335815) (lf 954857687056285740) (lf 14564335815) (lf 14564335815)) (node (lf 130307900137643) (lf 1103483073708097556) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161191059) (lf 1008892087766876188) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 116556286296088) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 6845923380) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 6789068426640514777096) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437673631771) (lf 6711312395) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 8265096193911231774748) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 963872582892437562) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277083) (lf 7305739392490930634764) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 6789149504627947126816) (lf 10000343173)) (node (lf 1008894837821505680) (lf 1053958868151468043) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691389105) (lf 123153356161064) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913148743045081579550) (lf 8634085150467459645526) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 385055) (lf 3449251) (lf 7969885253729721565240) (lf 385055)) (node (lf 90068884478223274941366282) (lf 123151745089560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 918834384642424884) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1103478676735262756) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 105562176487464) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 85765396955164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502292496) (lf 8265006136212335362102) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16510730430) (lf 6789194527430081380360) (lf 16510730430) (lf 16510730430))) (node (node (lf 6862900449933387776138) (lf 1053942377691824182) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524279136297) (lf 1053928081826037788) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441748167) (lf 918839885153534016) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162407) (lf 6493992585651732906004) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3424599) (lf 6789167521225479897124) (lf 1630343)) (node (lf 15235080355) (lf 119855827959898) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1053936877918650412) (lf 15235326147) (lf 15235326147)) (node (lf 123709823778976) (lf 123153356193888) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1695903) (lf 105562176487448) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 123151745187864) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 981890277923356724) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1958097) (lf 1103483075587145776) (lf 1958097) (lf 1958097))) (node (node (lf 84023517546404981246148614) (lf 819749699509993516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 864776894657495068) (lf 12550856883) (lf 12550856883)) (node (lf 15101206673) (lf 8634040096878999814198) (lf 15101206673) (lf 15101206673)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 102262634921995) (lf 121506840682651) (lf 121506840682651)) (node (lf 12886417590) (lf 105557411659816) (lf 12886417590) (lf 12886417590)) (node (lf 48934106603545) (lf 981890278728876096) (lf 48934106603545) (lf 48934106603545)) (node (lf 3457325) (lf 7231916391796985692180) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 6125057705276382412822) (lf 548899)) (node (lf 4228112407) (lf 1053947875249963072) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 102262634922024) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275482) (lf 1008918473562914892) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 42334217707533) (lf 3424613) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 56628003282983) (lf 8053882887) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 864785693300752428) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 1103496267042521096) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14026940553) (lf 85771235524636) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 1008911876090232856) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 117654455762996) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 1103500669115629636) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 100064618266676) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104703966975552176150) (lf 837755300651417628) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 864793389882146874) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 7231862344203410636812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7453223280784909303834) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 112158239719435) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819325103) (lf 116556286296104) (lf 12819325103) (lf 12819325103)) (node (lf 15101304989) (lf 1008922872817385556) (lf 15101304989) (lf 15101304989))) (node (node (lf 7526974222789667537028) (lf 3342703) (lf 7453313361573549899818) (lf 7526974222789667537028)) (node (lf 26940786663433) (lf 981870486713761816) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564253833) (lf 963864886311043116) (lf 14564253833) (lf 14564253833)) (node (lf 129207851638955) (lf 1103478675795738646) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 1053928081825431563) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 1053959967663112216) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 8053899316) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 7969669054559328321544) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590831888008332066826) (lf 9060679732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 954848890963263516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 8634085135074296856634) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391773) (lf 7305793435686459179020) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 7231952427191074488352) (lf 11074117765)) (node (lf 1008911880453062800) (lf 981902375571374166) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115624272048) (lf 8053899304) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338129) (lf 1053959967663243350) (lf 6510338129) (lf 6510338129))) (node (node (lf 1187979) (lf 3187075) (lf 7969903268128231079992) (lf 1187979)) (node (lf 102815948431523) (lf 864785690750451736) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 100062269456436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1648378493627121710) (lf 1103490771363348516) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 116558702747794) (lf 117656804573224) (lf 116558702747794) (lf 116558702747794)) (node (lf 11879702701) (lf 85768618180636) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 864791192066850870) (lf 14027448525) (lf 14027448525)) (node (lf 3162371) (lf 8781478916191355863048) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 864793392096739386) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524816023605) (lf 819749693805658152) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804250415255) (lf 954868680830386240) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309863) (lf 7305649324896429572116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3227993) (lf 7674611236765148987428) (lf 9739988966106397196292)) (node (lf 1351717) (lf 119855828107354) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 7822239236948668891180) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 8053899364) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 116557561364504) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458380) (lf 864791188308672536) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 1053947873035026484) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941681) (lf 1103496269726875696) (lf 1941681) (lf 1941681))) (node (node (lf 118209782210711) (lf 864785695783780396) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 1008892084880834588) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 981884781170737206) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 666609716973174796) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 954868679756480523) (lf 121506840682645) (lf 121506840682645)) (node (lf 34638576050203) (lf 119852807651368) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 1008911876493148224) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 7305739396888977145876) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3162431) (lf 7231862349700968775702) (lf 1204357)) (node (lf 10805829783) (lf 954875280248963148) (lf 10805829783) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 981890277923356712) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 1053954471044661324) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 7453277330577507614758) (lf 81000833945388945089052676)) (node (lf 88859811084653856798556166) (lf 128649974824971) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 918828888695078956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076604459) (lf 1103472078054785036) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 918820094950866972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 1008918473160097816) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132676) (lf 1008926169741606964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 1103500669920936016) (lf 1728691) (lf 1728691))) (node (node (lf 48929945329673) (lf 105562444922932) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091735) (lf 8265006121918684200988) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522516036) (lf 7896161328929044070458) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293463) (lf 6789149493632830849036) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 7231889373497756303386) (lf 2483101701)) (node (lf 106113677910173) (lf 981901276328181844) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084410014100092207262) (lf 1053959967663112232) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8265136760400524181660) (lf 1053958868151615572) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 139275) (lf 3424627) (lf 7453313364872084783152) (lf 139275)) (node (lf 31338833158153) (lf 85769960259608) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777861) (lf 1008900881376870444) (lf 1777861) (lf 1777861)) (node (lf 1062978719843958954) (lf 1103500666028621846) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 46732801122323) (lf 85771236081692) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 123152013983768) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 8264979114614571089974) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 6493992579054663139336) (lf 2007261) (lf 2007261))) (node (node (lf 102815008792731) (lf 864791193073483830) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558581) (lf 981870487385358364) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775720983) (lf 1053944575440011322) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 2886000675) (lf 117654589980683) (lf 2886000675) (lf 2886000675)) (node (lf 106115221553312) (lf 864785690750517292) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 8634085152666482901082) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695889) (lf 9060024331) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 94564845453336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 954865381221548084) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943823) (lf 1103478676869480486) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 123154631229480) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 7084324429206577840156) (lf 11879686289) (lf 11879686289)) (node (lf 1712335) (lf 7896161326730020814902) (lf 1712335) (lf 1712335)) (node (lf 3252619) (lf 5903624713299868942348) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 981886979388424203) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953443865) (lf 954857684640038952) (lf 35737953443865) (lf 35737953443865)) (node (lf 972895731106496662) (lf 8043744292016778559552) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162411) (lf 738671709057744916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3391835) (lf 7453277329477995986980) (lf 79174032212100)) (node (lf 55528357437477) (lf 123152013983755) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021443) (lf 819749696892747820) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024035) (lf 1103463281693196296) (lf 6913024035) (lf 6913024035))) (node (node (lf 2214731785) (lf 123154362794008) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 1053942375476805656) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 112157031759924) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974947) (lf 1103489673193881656) (lf 974947) (lf 974947))) (node (node (lf 963870386419851398) (lf 963864887317676076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1387139475112869924) (lf 85769960456220) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5839151171) (lf 1008906378935009334) (lf 5839151171) (lf 5839151171)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 981890277923356683) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1414162721943142426) (lf 128649974415400) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691792317210438565912) (lf 1053947873035321408) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3375413) (lf 828743701605318676) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 7969885233938512265236) (lf 286725)) (node (lf 2214846491) (lf 105562176782400) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454634) (lf 963870381587218472) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272279) (lf 954875277900152908) (lf 15101272279) (lf 15101272279))) (node (node (lf 614411) (lf 3162463) (lf 7969822192339821985828) (lf 614411)) (node (lf 11544076450) (lf 1053965465221333003) (lf 11544076450) (lf 11544076450)) (node (lf 11953940565911115702276) (lf 837764095402262572) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 195719848542244) (lf 1103473177297993736) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 5436219409) (lf 8053260295) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 1008908577555300376) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 1008922871206674484) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 134702523203640) (lf 679987) (lf 679987))) (node (node (lf 48929945346069) (lf 1008900883859898412) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638441930791) (lf 8264961085922410414108) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916739) (lf 100063612026934) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 693631314737446924) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3350935) (lf 7453313350578433622038) (lf 1597575)) (node (lf 1318945) (lf 1008918476045942860) (lf 1318945) (lf 1318945)) (node (lf 106115691372703) (lf 112156897542184) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410617757850) (lf 963886876543598676) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 95118293082253) (lf 3457387) (lf 7674674288259443916838) (lf 95118293082253)) (node (lf 100066766635142) (lf 128650914381835) (lf 100066766635142) (lf 100066766635142)) (node (lf 14564253893) (lf 954857685714108460) (lf 14564253893) (lf 14564253893)) (node (lf 1630361895557480490) (lf 1103473178103300116) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10134659219) (lf 981870489734168604) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 116554944118808) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 123152148201524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147479) (lf 5534689829625983565832) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846089) (lf 119852807651339) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 918820093944234012) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 8265105217603160948794) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162395) (lf 6789194529629104635916) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 6272631663363885400096) (lf 4630683653)) (node (lf 123708011454621) (lf 116554944118795) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592305) (lf 123152013983784) (lf 4362592305) (lf 4362592305)) (node (lf 105784551419033653416149022) (lf 981902374564741206) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 253963) (lf 3375481) (lf 7453367412465659838520) (lf 253963)) (node (lf 58826892337187) (lf 105557411561496) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712265) (lf 1053936878858616876) (lf 1712265) (lf 1712265)) (node (lf 1941709) (lf 1103500666699710496) (lf 1941709) (lf 1941709))) (node (node (lf 46732801187861) (lf 100064618266664) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 8053899288) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 7822284278442500816950) (lf 16040714443) (lf 16040714443)) (node (lf 16510730430) (lf 7231871349203642138632) (lf 16510730430) (lf 16510730430))) (node (node (lf 120407194820755) (lf 1008906381418037302) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558553) (lf 1008892086491807772) (lf 35737953558553) (lf 35737953558553)) (node (lf 52232641372183) (lf 918839883811356736) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326241) (lf 7453205263087864905748) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122439) (lf 3490133) (lf 7453232293481722200100) (lf 1122439)) (node (lf 15235063971) (lf 1008926172627337306) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1008900880973856812) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1053962167626055770) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433735) (lf 9060122648) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 116553870114840) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 918839882200645684) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 1103496269055787046) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832446984211) (lf 8053391371) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 774704905868115996) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 8265105215404137693238) (lf 123709085556881) (lf 123709085556881)) (node (lf 3547567) (lf 6789068428839538032652) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 1053944574500093963) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12886417590) (lf 94566053412904) (lf 12886417590) (lf 12886417590)) (node (lf 1777753) (lf 963875881427320896) (lf 1777753) (lf 1777753)) (node (lf 3326251) (lf 7453250299084138692628) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 6272586621870053474326) (lf 548875)) (node (lf 2080595991) (lf 105559961894923) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 864793387331960872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 963882478497087564) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1663115) (lf 3514795) (lf 7305793448880598712356) (lf 1663115)) (node (lf 11544076420) (lf 123154631426144) (lf 11544076420) (lf 11544076420)) (node (lf 14295801989) (lf 8043645201829859950636) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365639) (lf 1103486371437723656) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14026940557) (lf 85771235426332) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907596) (lf 918839882200645656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849485) (lf 116556286296116) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 1103500668712976446) (lf 2007251) (lf 2007251))) (node (node (lf 31337759301641) (lf 94567060668460) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 7084387479601361141788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 8043645209526441345082) (lf 14430134419) (lf 14430134419)) (node (lf 3195157) (lf 6125057699778824273932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3227973) (lf 8781559988681230073878) (lf 1335443)) (node (lf 53330676293661) (lf 1053954472319729740) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309487) (lf 1008922871206674472) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853149) (lf 1008922871475208276) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552835717) (lf 3260783) (lf 7453340380972290916390) (lf 112711552835717)) (node (lf 31338833174565) (lf 819740897712504856) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712327) (lf 8265105209906579554348) (lf 1712327) (lf 1712327)) (node (lf 131407411962059) (lf 1103496267847827476) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 85770967482396) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 981902372551442456) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 128649974808628) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7969660047360073564168) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 6845530123) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 954848889621086236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 981886980059775034) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293467) (lf 7453313345080875483148) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 7453232291282698944544) (lf 11074084997)) (node (lf 1008911880453079196) (lf 116557293224020) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691389089) (lf 128649974808616) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 1008923972329013334) (lf 1843297) (lf 1843297))) (node (node (lf 647199) (lf 3473785) (lf 891813887597920312) (lf 647199)) (node (lf 90068884532267569981440010) (lf 6711214104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 954863182198259764) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 1103483074781839396) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117108525670533) (lf 105557411561483) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681342992) (lf 864776894657396764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252525584) (lf 864791190724673590) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 991329) (lf 7453277314084833198088) (lf 991329) (lf 991329))) (node (node (lf 8043492070650799079562) (lf 100064618807350) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 66524279136281) (lf 85769960865820) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441748119) (lf 7896161332227578953792) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211559) (lf 6789140490831622602772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3490135) (lf 7010528450110397169700) (lf 1122313)) (node (lf 12013887651) (lf 119853613269003) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 94566053478444) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 1053965465221382240) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1695919) (lf 105562444922904) (lf 1695919) (lf 1695919)) (node (lf 11068262641749675245580) (lf 6711312408) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058123378647646346) (lf 1008911876090232884) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1958065) (lf 1103486374122078256) (lf 1958065) (lf 1958065))) (node (node (lf 84023517546408279848181766) (lf 837764092583575563) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 954848888547082268) (lf 12282388643) (lf 12282388643)) (node (lf 1712273) (lf 963870383869182006) (lf 1712273) (lf 1712273)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 102263910498362) (lf 86322065875085) (lf 86322065875085)) (node (lf 1573049) (lf 112155286732840) (lf 1573049) (lf 1573049)) (node (lf 66526963769431) (lf 8634058116775067467840) (lf 66526963769431) (lf 66526963769431)) (node (lf 3506477) (lf 7453277320681902964756) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 6272631657866327261206) (lf 77978150488493595035746308)) (node (lf 6375596055) (lf 105562176946240) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 918839882200645672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224209946) (lf 1008918474770874444) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 42334217674757) (lf 3457381) (lf 6789167522324991524902) (lf 42334217674757)) (node (lf 56628540153895) (lf 9060679780) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 8633941012189639344172) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 1103500665089097736) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879587985) (lf 819740903416971292) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 105559827677208) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 117654589980724) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 134703328510020) (lf 2023603) (lf 2023603))) (node (node (lf 31338296188949) (lf 105557411659783) (lf 31338296188949) (lf 31338296188949)) (node (lf 93696104730989123407757334) (lf 7527136358968959959068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 8633941019886220738618) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211543) (lf 7305649320498383061004) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3227975) (lf 6789149501329412243482) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 112159515148364) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819325087) (lf 1008923970718318632) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 116555078467668) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 8781478934883053535274) (lf 7527046280383705464964)) (node (lf 31338833174537) (lf 1008892084880637976) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630345) (lf 8265123224305089069100) (lf 1630345) (lf 1630345)) (node (lf 1071986469458690250) (lf 1103483073842315286) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14161240211) (lf 1053928084040663068) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 117655797940248) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 128650914381876) (lf 7449731147) (lf 7449731147)) (node (lf 8120901689) (lf 6789122469836043321352) (lf 8120901689) (lf 8120901689))) (node (node (lf 85232590957989897477251082) (lf 8053489675) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651826838) (lf 963856088875843612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 1008908579166224442) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3440925) (lf 7674737324360576057356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 7453313356075991760928) (lf 13221601413)) (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 106115624272032) (lf 128650914381864) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332689952801) (lf 117655798071382) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187975) (lf 3219847) (lf 1071957873766678584) (lf 1187975)) (node (lf 129204227498147) (lf 954857684640038936) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 100062403674164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1648378493358686254) (lf 1103496268921569316) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 116558232961156) (lf 119855827861544) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953460911) (lf 85769960357916) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 8265060179407863906358) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 864793387331960843) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 837764092583575592) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 954868680964603968) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326247) (lf 7453223277486374420500) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 765702102915039268) (lf 9740061023700435124228)) (node (lf 29139809902627) (lf 119854821228555) (lf 29139809902627) (lf 29139809902627)) (node (lf 15235375299) (lf 7896026213243641315372) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 128650914381924) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731789) (lf 117656804573208) (lf 2214731789) (lf 2214731789)) (node (lf 1351104630041640972) (lf 954863182198259736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 105561169854516) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906513073) (lf 1103500667773452336) (lf 15906513073) (lf 15906513073))) (node (node (lf 819742003734659206) (lf 918828887084204043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 837769598262853778) (lf 85768618278940) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107603027) (lf 8634058111277509328950) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 954868683447631936) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414164371814629418) (lf 123151745187880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332377) (lf 8634085138372831739968) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260721) (lf 7453313349478921994260) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3211583) (lf 6789149499130388987926) (lf 1335429)) (node (lf 12819112095) (lf 954875280517398604) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405495) (lf 1008911876090232872) (lf 106115691405495) (lf 106115691405495)) (node (lf 120960977617098) (lf 8043744303011894837332) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 7010591501604692099110) (lf 81000834017446539126980612)) (node (lf 88859811120685952419553286) (lf 9060679782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504854511622) (lf 918828890037256236) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 58830516477995) (lf 1103475376589717516) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1204243) (lf 918820095219302428) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 112158239719448) (lf 3154468903) (lf 3154468903)) (node (lf 8117504253868195217548) (lf 119853479051316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019663920054450) (lf 134704133816400) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48932092846101) (lf 116557292929076) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107859607) (lf 864776897073512476) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257522515988) (lf 8265096210403906191418) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326231) (lf 7453232280287582666764) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7453250302382673575962) (lf 4630585349)) (node (lf 123705863954589) (lf 1008922873824018516) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 117655797940264) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 116556286443604) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 139271) (lf 3473779) (lf 7674674293757002055728) (lf 139271)) (node (lf 31339370061833) (lf 94560953106456) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564237449) (lf 8634085127377715462188) (lf 14564237449) (lf 14564237449)) (node (lf 1071985919098699946) (lf 134700241502230) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 29139004497941) (lf 94560953106443) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 123152148201496) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 837769592960401462) (lf 14027448523) (lf 14027448523)) (node (lf 1941725) (lf 6789140484234552836104) (lf 1941725) (lf 1941725))) (node (node (lf 120407194837147) (lf 864791188308672523) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 981870488727535644) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 7822338327135587500096) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 6051225691885624573972) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3375445) (lf 6789149506826970382372) (lf 73735)) (node (lf 87650737709102135901454371) (lf 117655797940231) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1597507) (lf 918828887084269612) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 1008926171352268890) (lf 6510288929) (lf 6510288929))) (node (node (lf 1302667) (lf 9060532235) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 94566053412888) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 963872580610506804) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943791) (lf 1103483074916057126) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238247673875) (lf 6711214091) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953460881) (lf 7822194192156302082076) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 8265096208204882935862) (lf 15101206735) (lf 15101206735)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 1008908580172857402) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023593) (lf 963864884028997672) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108004270019068054) (lf 8265105220901695832128) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195179) (lf 6789149498030877360148) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3440987) (lf 7010591500505180471332) (lf 1138699)) (node (lf 55528894308389) (lf 123154631262304) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 8633895976193365557292) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 1103464381204840456) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473609) (lf 123151744958475) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 100063611633688) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 1053954470104891444) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 1103490772705525816) (lf 974931) (lf 974931))) (node (node (lf 7896026205551422750854) (lf 981879285827190828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387139475112869908) (lf 6863008536317934354460) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107586627) (lf 8634085132875273601078) (lf 6107586627) (lf 6107586627)) (node (lf 3326221) (lf 6272586616372495335436) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 981890281211904064) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911276715) (lf 8053489704) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601495457816) (lf 105561170149440) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3391797) (lf 8781478922788425629716) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p40156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c03e52478f9a027a921d24302ed49160348179248700748b8479391621e4a119c4450465467e8ce87688f03034c8cf8780a483017c0438761244148fe3d48834a47b22ec44f523b90a619542a8523988ca486214fc29f01a545f618f917ca46f046c91a484191ae210291ac08d065603c2276c08f09d948ce02f80d30f0223543b48077000e45fa918c35d01e148be08b824ca40f195432451b781a646dc0b544f1811e13c2419d207106548b6035832d01e148ae03d9229a3ba08e2912c21101064892913c38d0fa94896092838d23ad1e263498788a44700e404f478981a61e2436bc88b11661b5a910c52b00be119424d521f80be126a3c2c78501a548762b480f08f0b1e148ed80768f171e2c069521b80be06240b552198d3a135a90bd1db10ad1d7602f875ca42b1e04069517fa2fe0a72906d20d01a522ee46c88bb0e11484e1318312a423017c158803d00e5483e1ad8458a387476c3fa51b5888a0d428c6c6570aa11f5602f91b511161f5414d8011000e46328dac05f0ee21e748e1429fa36a0a7a906c787104722c4411519381a6464c11c520b85ca0d828cbc01701a6465c3ac47e591161f928d0c08d2341482610590fd8cae43f2903c8d510a61542417c8c5105d4816131830e907b209c41e5167a2ce47923e6c7cd01a5480e02a920185fe47fe13182848f071e0c069519987ea034c8cc81b2a1fb14bc069855121fa1e028fed1dd046546a613091a8a2e7049c0349172a3f7017c07a809b00ea47e68ed877885970fd416551f78af618fc30a51f5810a0b2a409c8d910251f8e45887e2a3e7019c0269170a3e32174413877ea3df2e843a88bd0a3a30224086830523a12ece8f7813f028a2eca8f7cb2b028e2aea151c32d054521f646c887c9197233446551ed8f12034a430c8d910c147ae1b3837ea3d30d9c1fc51e7848e11628f2c36706f946be08591ae8f1f1e3c46b876aa3c7150c078476382121d8a8bac0d901be45d28f0c1af23a946060348225230147561b391d48fbf034c8cb87de8fbb23543ee51df84ba1a4c15047d1918a1f428eec7c323b723143b651d9831208ca8ebc06101a646dc0b851d586fa458c1fc481191b620423bbc8d70eed45e68bc834ca3a71a1c8c2c709230a22428e8c0550165473e46b87dea36b46d43e851cd848e11728e3c063238d46c6069809d0f9b1e0446a87748ec7022402580b28ec320f406987630f151d5e3e687d50eae1d843b4883b236120de3c280d28ebb034c3c087850eae1d743b48837236346c403b51cb918a20da8e4c7d5111620ea8e3c25d0539471623285c709411e6603080ff057e063c06987810f0a1d5c3ae87690f32470e039800502d14706026807ca37f023c8dec53f01e146ee8db80d2a36746cc06951b9918a1e628dbc799236b23143c251b38f0e44440b4434f869e1fe63b087f8a363002424d51af811207cc8ba479591aa1e528d6c061007a03f40c491ab80e645de06991770ed146a619c806b07360a8a8d3c8b10f5946268c487cca34b083c0b451a391aa1f323d4c8d70f51468613182e2a33f1d5c429854ea33b2354419519b81a646663d4919791ae1e0a8cac0d3232745dc3df41d1811607428c8c0d906c1463e084807c8fa7049c0bb479b8f3622c43e9518d82d201cc8c5c795231323543b447c18f82461e46b878ea30b236c45c428f811a0a3a8c1c7610fa9228e46c88a2a3030e740bb517f8faa034c3b08788851f0cd416f4287850e007c14741d5811607528bec25d0535075609781d4a2f70d2c8bcc0d30fe645de46a8780a2eb014c0595173844a05da8b8c11100f945be04581d4901f1c8424586370b5d1d9e3b3880ea2c7458c408516d84d609b438f51338c7644ca8b5c0a90a4d45a60d781e0a2cf23243ffc8d90ffd459613380349013236c404516391b61ff28b0c5770b3d457e3168740a2bb05941c9515b86ca456614b8390917b22f438451578ad21bea43dc7b710c7233443147a390f6236c3d947658eca1e8a8aac61507f2454e441888f1031454642f914f91b621ea8a6c11706c1452e3858740a293091c33851478e1221fc46688bca28b1024205837305b9450e89c871ea2831edc400c8cd100144fe1af835701e144f62bd8614a2771ba43a05139805e00c434151378c7602a412281fea26b09c419b82dca267090c05481fea2631cbc2f881650b9144be38690f6a25b0cd416d512b86660b72894c5770b02120c00b882b11aa1d52893c5750b3944962128408a247019c089807ca24304ac0a845e388de178a88fc08f0a8a11bc278511d824e054288dc151005e0a2a88cc31b069e10643f9881d91aa207288bc0dd01da093288ac009000a000429685bf093205ac889c839222322c43cd510f81c603a401a426784ca099c38f510d8c66148a885c7311c9d4426088821d0499441e088910580ce01f2443c8d5110d440e093815284ab18cc293424f84aa036412751018d961d0287fc54d106643f646a88528bc7023c2a284e88bbb178c38a85dca1f712942ee4505811e11a4282853f09d143e6365870f21ef18ec3a050f5866e0b7a879c26905b543c626786a49127236444950ef8e1e43b636590eb8c661d02874c4cf0c31156e2ad856d01e1439e09b81cea1cb161c2c48034a1c70da420983f6a1c309a419982aaa1bf18fc86ec57b0c25) (ReplayFast.packedGroup 6 0xa2a990c77710694c7e24d931da33e01da98dc0610b8e23048898170a6330c6c2228416a62f0c6c22291ed104a105a98ac63504054c4e8cf8074a623012c05a5259825e4962987c58b0c3d4c36110812f03994c2e3658524a6131cc43a353078b9e187a982c22102ed47f6222820b23f94c0e10a838d02d14c0624984bd0c5616c297fc58b0c52187a97ec129043607a40e652fb81f6011427d809ea5f307340e881370c3d4bde3b48076a5eb08742288252a4bf1a0492f52f38062128a978c6830e3d4bbe3758740a5db18dc975c7210e814ba60448200a5cf18e43a044738e661d12238c47308e21c7a972c83d09314666042832123311f7e042832107ea1f7a971c1f70ded145e1838516a5c322b443f8612a5bf1b843a252dd865e045c2288360a5b709649089189a3120a6a96cc52f111d4b5e0148176a5ab01a411280f0a5a71cc43a452d1807213ec967c075259b47e404e52cb80ea4b263b9885d0aa14b1e37a8740a58b1b0c35e52c38dca1d12960c4fb0a9d4afe31a92bd8d821d0295dc01d22094ae6112832f089a0e7421e52b78d821aee36d86baa1eb01a487a52b581d6092a37bc6f70e814ace1918836a563087c12552af86da1032956c6c906214aae21180f0a5531b1c87b52a78c0a160c40752a588c21262951c6dd01e14a862dc8178a53f1b1c3a0529d824e05fa413c8270da54996112806924c94a6e8ee8234a5330d9c1fb529789f6027294ac57524ed4a4e32e82348de71bcc3a05291821e07e428a80b487cb0f9414d528f911e1e2c3b4883d00ee4a360048498a517171c0b8528990361c22943c59b029549ce44586d48f2749cc21e40178f26005a942c46709454a0e1f8843ca50300bc00e8284a4ff16e4251527d87e206ca93dc267051949e68ed8076a4ef1d7c3fe43e5870a0f9293ac43d0e6249ce19e8744a4e3113c1f245178a2e02da937c8530a9921be43788b8a4db0fc421f843ca4d7043c28980b6a48f1b14187446d83ee1d02235c46d08d61c7a920c0550612146c05b52398426223a915c07323164692912c51b0e81488e3988744a43f20243fe521b86121d0290cc04d220948560ab863903fd47ee1db8178a3bf06248d243b78e6a0ec21d7c3af0e2e0eda8e4d1c90935471602f922aa3830204923517f80c645fa14fc063053d44a62bf9128a36b041c2a751ad8a6649023abc0650ead463610491ac85970214165511b8202153246dc52f2319236618d91b491af021c90c48d5810e48e2466c53d0c9923161929224918701948ef48c18a6a471245fc08123f522f602c911a916f082490d48b58a5a487a459c081244501de02f807680e7017c039407980be01e203ac05f00e901ee02f807a8367020c0d9429b80c60a6a04fc081013d0b3604282cc836b020c0da41b9810606e224ec0650939126e032849a8137020404d44d3810e134a24cc0650931128603284a0893f019424f41b7810606da150c06305410a76031829c82e301840b8416b80c205aa0b6c06102d905be030816e82d301840b444d1810e134226ac08709a90276040809c8143020405042cf810a0b3a26bc08709ad22c603491c0915b233445e486d919a21b2406c8cd1019225646688948f6b23643da475b918a1d6a43ac8c510e91e464628790911f235490a475591aa1d5241fc8d5115920a646a883e903720a440d48079052201a3f8c8290fe11f6e41487da8f7b20a43de47a590521e92441c88f110521be447886e90cf223c433484f911e213a3ddc88f0f75229e45b88a6909b22dc4264897916e225a3afc8db0ebd097e46d825e9143236c450489d91b62272413c82711692236413888c90f3209c43c485d904e2172418c8271061222e44588b2911322c44444877916221da3e2c8b10f891d6646b8758905b235c41647cb91ae1f2a384c8c30e1122e646087088f9322fc384475f91721c2212fc7c904bd005e3af80168eb71d6c00b47598eb2005a3aac755002d47f607e805f23f949a61fa82110642105a933c3350db61094171517d80c645f28d2c12500c24692151c06b054544d60469134a2570234895512d811a44b2890c059224113a604784e88177022405d40b7811202da275c08f09d513be04784ee855701ac15542a780d60a9a154c06b05510b8e04682e285b7023416d42dd811a0b7216fc08d05bd43ce04690f285c3023417045b18e4216c20bbc06902ed05f6034817c82ff01a40bf40b5811202d2059c089016502e604480b882f701a40bd417980d205e22dbc7210b6d16ce39085b28b5f1c842d745b58e4216d2873c08b21cd073e04581ce839b022c0e641d38116074a870c06b21c1499619e91e2a2e301a48b85263834608d28fed1fd00e5498610e87d380d21f4a915c65d2455497e33f80348feb1b0c3a0476d8eda23143fa8350a4bb0bdc92dc8030fdb22dc3f6525980d208740bb52578636040c222834aa48701a410e9242a2e3012c8b8520d8d9614723d6c0830f591916322920d0839128e03684a2904346e441052558b52056a3d6c1b90f5a0b3a3f1c6db0e951eb63f187ac904b222c412525387161f52928c7150e91211e4138846a49f158c28e47a791aa1e9a926c26124970cec152c06b054943d610e80f08fbf1f7c1674787811a43d2069c78701a5463e0258067231d49260279106a247013c891407d804a)) (q (ReplayFast.packedGroup 6 0x3de67c08f7907163df24b1c9630d7629ca4b1c3eb0d7628bc82283cd12c53f0639f83eb125a3f043168a67035e257435d8a8892bb023404582c912ba40ea7e0c3eb12ba24b4513809914860224016801b14fe124c23f8faa92f3268c4e389791346290c4e383690e52023c0468901079e17e47e0873f0c7618bc5138a670aee50c454482c9099e42d2a18c08f011a1af453f8673285f11fc9f6c8b910ce16727e0c0890052006c0458157040125e64d187210c7224041e789ab003602340158a7f051a0a0483682c90e821b04544496d8c76148a4a0c297206d24464b683eb12220f344a04911a7da24443a7942f12f126067e28fc103b63d9a4bcc74f130e25e482281af283e2602822c08f0112022c7c0904309ee15ac822542f930e50b631994178d8e505a9f6c9a327d950ae30485aea8531a1ca13c89710054fe6044808d06b64fe2a12c365027e0dfaa11c36506fd268e044808b1345508609d8200a83f18a4a00541d8c62180c550541b911647b2a0cc6290499289648f81af1449505e04780890aca148aa0ac27d27dd5006047808b0c4529ce5398936934718d412381fe92470b243514915899e184a47ac5f722c123a6047808b0c565002471c8e3122a23a40a388f4922b050409f89a291c7238c48a814512454576397915ca82715d42f6859ea823133c839540f8d8e1b0454d8a371552503633b82c92817133c35354098aee17dc0a294078b3e50161bf9403900e21a290ac0890052006c045921503f550062c28624a7ff15ec87452d781be4b5a9fec0890036023401593fb85160c429fcc6c9061d4fde16483fd0d464fd64538816a7e7225c34253f184fa4de29f7c6770d0d29ce0d78a728d77023c04686baa7db1d3c4c353eb9026202a4aec3cd12b94fa63b388d2921f0f3448753e78b1618929f2c6db0df51d863b08498a7c70ccc9f0c26905494f7e8c58168a7bb0cb49e953db80ae02da9ecc81107ed4f5e13782710e3d4f56042831723d94f4e13082a4a7a3018c12c8754a79f1a4c24f53cd824a46da9e5c4eb09e218b49b653c9810e14d444753c7864a086441b53c5874a05da9e1c05327794f060c8816ea77f194432553bd821a0bf405b53bb8446100c0e653b9822e4ede10f80f0a76b0cac17d93b384c60b6a9d8c21f065e114421e53a180d24e829d7c58b135d4eb633b868aa7574e64078808b08194ea627b84f51ed54cee99d86a2a74f218c45253a5a62612629d1cf7303223d629d0c06d0bb94c7608c810b1ee10e5e296931d093d0e3e1c78701072d4e7e30784d0a73b01640ab41b3841e04940d9539b865e10f2943c047250d4e66046833501e14e5e88f85e30d861ae23c7c59b0f1e01d29cac121024a3d6a3c7c78f029546de03091b6a727017401a539186b21b2c9c7c0ab061d4e3618b825b05ce0b329c5c5d327130884097817ea37708248dd816ea70f088c201833508794e16201912ca7070c1c9c0c10d016d4dfe20f836d080d4df631d80b104054dee05a830ea6f319d434353778aea17a42cf5375913a22429b9c8930d0d474e33a91d2a6e318c43a0536f8c6216ba9b6c58b0c41056e09481cc82ab056c00e8154a6d7161440753698b0a16ba9b3c68526cb225445253638232094a9b0c6c50e814d7e403837ca6bb22044268500a6b718ac2c285b0a6b31c14342535790c2224c34287030b394d262c285b4a67b1cd42f253398e6a0eca918c5830b653e1e2b586709f07229c3534aa18b0616c2541c8a10fd129be8b191ea94bb0b642064a4b848e115a507c62d09c2187a4f1c62f135f0714310498b8106021c998857710fe218c2cf4933905a215246fc5850c3d1a961aa923087f71a941fd888510361d2c5078aa08d4b0fec44088a70d490fee041808707f615cc46f861914dd237e99e8a8307f61c543a286db0dc21b8c3a4934911be01fc0418087010202142c8858b0b26128c52e89330c4613ac2b2866d043e4cb47c38f830b8e05e47bc49338b261c543a286e10dc61d2430e8223266e03c40e68571080619b49968fa487f74cf4541934911be01fc04180871316292c4d78933266229bc31083fb037e4cdc3a543fb882226bc499933d15064d2446f807f0106021431081c5037e278c99b87450e164ce41fd53378dc61b840788a2b153b15c433649afa67a2a0c2b589ae95231b8c07849afa67a2a0c9a4866d044e2a444d793369523020c040870b0e8a2a4436d81e3153a1ee4453933ea66f4cf454193490e8128ae122823f01e1262e99e8a832692262a507c751141d26be041808701021b1c99b8a2b115622a43de884f09fe078c2a582270cd9262e3908081010a1d0436493371522262c45587f105ee0a044d75339a67a2a0c9a49339102d4d56996866ca6a7051c0f25351844e078a9a7c7f105ed4d3625285aea693020c04386290c6229bc9988a4a941f4d24507534b85b21ae29a4c083010a10441fd842513c54d1e16c8406a68b0d6c37d534386ce0ff29a0c26305b94cfe043808526694cf63a78aa0a677232c45246a5810e021436686db0d494ce64538741266f021c04286c115222a7499ac6770d4d4cce36487408d4b1a9454e53318aee1862997c0631076472c8c18837001a0a72996c089021603c2995c62d0c4948f691e8696a653015c05a532787ea1072992c4ed09e211a412a532380b2) (q (ReplayFast.packedGroup 6 0x17dc2a6493389f6011407d85ed0be2120c499854ca32f020c092820f232d52d62f685f10be638d2a59d1cb0931295e52b8a3f0bde28e252bc5f50bd6295aa1bc693286d52c631d8202a95f18dc2da54ad83d602d2a55c5770b3950fe12c943ea7ab47d43f293d4a9530e149c34f9f8102021c7cf450b8a161d02a53c217294b171c0b542858032009414254a38c5a148aa46d48d140552860ef80f70139527e31b85830b695276176809ea937191c446879ea44b1464912549984b20a6a871c2c921c5525e4348807070552563cf888d0c95524e12e917ea923509c34651c7863e471a96dc2b125b550fe156943ea91f1d0401180190e42055a4a1c733128552363a88a8aa9171ce43af88c6a91320e48e59111106e002c0b55487864a489aa42c6371541520e27086b6a9031d3c484547f8d9602c4293547781d2009ca3b53cd841e4f32a2fc73128bd51f63a78753142d51ee13f91e4a8f30a04346545381ca035c1299452a8ef1b1c36084eaa63f0054003931ea8eb13cc24954738cea1a12a38c35b08b9514e034806728a5057e0b0815f232d51be3b4919d093151b6990809ca42348443b48299111d51ae4cc827f140d51a693b837ca8cf09fca32c93726f15186035806900ce5182a31c36504fe19d49bc872d2309518679d81912029517e03680690b061782a2ec82d0905516e4e28a81052e256aa2bcf3103263cdaa29cfb928a6515c796945983163c9aa2bc06900ce065ca2ac1811e65514e0348fb900ce3cc479481851e6d3ee67dc81a1031206547dd4fb9a8a63f140c78fb8a8a7060c0cd9010a8a30a843cd8170a89f18bc0e281fca89b0bec1b04913884a1162470c91311c1512e3178740932b05148f5880510ce504a4a3d40323d5250e035806908660db41dc48ed80d6019c7a290990576417a475c2b5056241e2472c8ed288e23ac4a188e5077e239a4a1c3c10796250a475c8eb128e0f5c4ca48ed91da512c4a683d31285512e1ee83d7133123b647388e507a223b2a24c06b28920afc15e905ca89301ac0338f4305723ceaa23c06b00d210a41d75445828a4ddaa21d105003e0aaaa20c76f107212640048074a633082c98c543f863245fa929c18f24a550f63ab829c84e71c6438e8272a87708842e98178a8730964a1bc327053950d60ab8151286718e42d754318a9a49e693c8856a83703b406e8252a82f1434a07c46909d150063998746a6cf02cc87b80b6a6bf183c0dc5359841e04940b8534d80c2085c8f652d7821607ac059515588ee1c7a878c31f054142060f7815a904f18b426c930e8fcf0b3441387e6a0c7506c369506187ba0f4c5ff50458c0e19a49d0855aa08309242b3866ca07704a48b750238a8e1abc23b84eaa01f180c3348583269a176a7e0c567145628f27d2c8a70d413e8e8788fa1914e22027bed32522193de645087fc957305e41dc499f900e234c39c49219242267c55c8145175d267e09f8147164d24865778b7702823422470c8e111e6051c4734913933e244c0a28920933f050409f899e925f29140a0892e951f01ac152802b01e129e63d181e294e7160c533c7350e3d290e33b86848dff1bfc3809406947b18d43364a2f8e6610a43a44a27843e4e62512c73f143f07fc0fe8053016d27962708524938f213c44c49c3900222549ac837e938319dc4ddd3670d4125e633b889111421a824b8c6cb01620c3a4b1c27d068e0be24aec0570175252e33b893d8d0e24de9af889a923f4fe4487c3eb121e27bc4dd80e100560aac4a583cd123e0a5c4f2491f92e2022400d808d0056425c7ce82eb0512417a1c4c38920c124460a09412921f247c4d18911121e0fac4c9893d285a4b5c07080890056022c51b8099283e24dc53c491f92220da448783eb25ae023c044808d1326247c39088e914f2254451b86bb15520b2426790231f4a42d41c4809907ee24f440b86390e82229ca0749518c6e1c8494f491f921e294c48f8951151e264c48883eb25ae023c04486c70ac6148c316863b14f224f40d7895d0d762aa24aec369011a022c16490412076403c32a838922a925664dc814712792546047808b0ae615dc9958a78923f4b5c1f5890f1222247c4b48a3714a6264c016801b00562a6c249828908fe09f4496d081203a0e2c8314929811e022c3178622923f038448bc02b055524464e9890f87d624443a78979121e245c4e3891f283e270a48fc1af0112023404586bb139a0b247bf8099285a2702487d2d707d624443a7891f12f224a44968631121d24a6474872112f224a43a0863712a124a647486c10d8e24a248fd2d707d624443a78979011e022c4b1891f143e256435d8a89059225740d78a670c4a1c3c3a08089005a006c04686c714fe124c513847f01323e8a4acc3eb25ae5004a0b89518d7624a64a8892914e60b244ac4951811a022c5128951145e0b2481d492981c20224015808b013224a250fc0e1011200ac0458a43282e500450f8a3d013224de0d7892985563de248fc3eb125a243ea0b9401123e24a448789370d771b0435d490f811e0234164890e92c70fac488874f12f2023c0468fc10c5218cc4b182c91efa24a448f890f899e243c85a4f7d859202340458959144a40ec4a8c3cd12a125660478089011a02647d28fa1099e0f344ac496392221d3c1f589791f8218cc314873f12c5) (ReplayFast.packedGroup 6 0x98c3528312aa0f18b40e29505a1f21882a7ec8ad114a1a9a9afd35f29f9540e3a987511ce553f631694f98c4253b63878740a9970ef4a1154bf8786508aa50c80728455276382837ea8ff086c07854499c6a1d446e954418ea237da8ddc06123754d969b28686a877468418954318786354aa15c3c307b60f645615419a92e168a9d7c7530e9e376a9afd3af277e4d7a9e7c26906660b8a9e3c3eb08ad4efe06d80d905c600bc0e6535f89b218b49af53b98bde2c829d7c62d08064c9a9afc08f26be4c9e9938740a6bf0cd49dd8223004603c2993c70b0e914c6e2fa85e91a354c162fa85f715e54c0610d824ca5eb0404a1852f380ba4c028ccc21123311f7e10887dea38b04048e252d18e764fea94bc1012881494e15b925286a3041c1a8529180c64f1a931c0fd24c547fe29793be872f04041cb51fd842e4c6a8dac321264d46b62a492f2a26b14c48da50f3820246b285dc21b283142e636294bea15f045c97a509d80865272476d44911d923ae15b88ea91cb0eec472508d84264d7a830c3e120c1279631689e494e71c84539507d8a764f3a83bc0fb252d41d619793b8a0e703ec96842cb86420b2a46dc10511b5236608188d891af14dc46b48d58a662352466c2191199230e19188c29183019446048bf807222fa833c63128553e7e3178f9ea0a718aca7e504f84d653b2825c05d23fd411e29594caa06b0104a50500f8c7651fa7f0c21d02f13e6e398900e9f2f04bca1d4f918c5e4eba7a5c12f2609145e0878516916703d44594f4180a64a424c4c6b12269251619990f28d5b1ab42888303128925de36486c10d8e25144bb80dd017202dc81e802109dd25de36486c10d8e251427684eb207a008405d49459e92262405b40a38d82028c4bb8081010e1b244a28f41050e3e627a0c6c91fc126be23485b4930b3ea44f042e189da13ac0198475135e0b824bbc9770146020404289450d920a1c7f08f9092ef2514364897709e626144c4c01f00420b7407784ea930b2514364912b014625dc2798081131203bc19b84eb006611bc1468984931344ac4bb84f301020b74019826309d6151c2a289859fc23e5c7cd95051f1d25be39f87450e961c5449fc4030c4123fe349943c814725144b78f41021e1cfc085866d0212043406d88ff0d9225dc2798087010202144c480a3127e42ec85c90530cae26149a78a7c927f036c47f912b05ba0b7c131893e931302f40018087010a02ec00f805505ba42ec8398f4b2172414c4c4927911b53d06364897709e602dc0298055009602e40eb80bd0006031c0418087010a3d0485d903f20e63d2c7f381eb1312414c0ca80730ede1f1432c82349e8313cc05b805300aa012c00f80b922560b7419a832b1fc2075c0418087206a41f47a08fd720ce42340f582b523fa412a7cfc1c50c4525be4a2897709e61cfc7cf80dd021e13b42758033004211a423a86210d923d2405d81ef0b6a25144bb84f301760a344b74f9f92ee13cc39f86c927b602e405b801f004201547cf84ef09d603bc29f82dd12dd40f639f9033838a2906310871d081925be4bb873f010602144b78fe1206641dc83a81eb0cda411c32b8a7d08fe29027f0cfe1131309fc13d898892df020c0438081010a140481e884910a2071440887f11f5225ba47fc977010e0204042950315260a0417b87ef109e140427f847f0a9629347a788ff0e9e2a9a81ccf9f016e02ec06e94fd09d93ea6041808526853e7e0108053269213ba7a7c73f2a013d2606d80dd05ba00cc275493f810e02047a7897709e6020c043810901763d240f78403127d3d3e7cc8f9f1f520ab47f04f49a07240d47a78fe0927f075c0438081010a07ac7a48f4f12be24fca7c8fe192be0a0449f4f4f9e9e3d0415a907c9e9f0ab41588f4e9e93419c8578fe1213a413c7a482bb23f9541634983faaa071b244c64a878e2e101a4b7c081010a27844b78a6585020bda47fc9770e7e021c0408085150e1b144c28a7d05020bdc3f587e90fde20048a7884f0a0211ec23f8a4114ca16d409d8a8d11fe0f6c1c14a658106021c2b985850c322992a80c6090cd153fe1238a3ca9fb0714a6654fb84c20aaa4bbc9770d8e28a24bbc6c712ed4d3e99f8281145b4d3c45549778d92020404289770d820a0451694f985ee2a0c99f54f786da0ec24d8c145282525ae30285ae928b1b244b589ad0d8226c499f88a5112a19dc343827d128953d62149400a9e71044a0054f1865a0aa2161c2c326f21f6644987d8a9df00bc00e828aa9db0e6415354eb84c20a9aa74c88f001e1262a73c0ff2879539638e83b4a9c71da403a54e1a31601d28fec195007647f2a6fc10f017153761739256a87b4c7ca1e50f184ba43c2a6dc7310b16176aa6cc05902b1535e23f93aca9ab18c42d84f27833e3c9aa69c11b022e19baa68ce3f08fe386aa67c65d0aa14c460849310a207013488151ff85f647faa66c5850c41532e23184f509a144ae134912aa993068407e8072a98f11cc21e5181825e460226fc6c30cfe137c35b54c5a98a531c5ac827f16c5531e13d827d16ed53165a58b5505022d32a0cc1ed2832073aa61c1170496094c1b094c18c6a4ccaa5fc2d9061952f6389870d0e3245b4a5dc32d054952e602b80b2a96f3cbc0c78fbc926713ec02280fb0a5a118449992a5106a472c41688570906)))) (q (q (ReplayFast.packedGroup 6 0x56cc0a3956f2ad253e426695bb2b7a31dc6e6847f2b8a200c43285a30b42179c383857529b60e041408c8c9f4b3e944014c77aad253e4ae1847f2b8a200c43285a30b42179c383857529b60dfc1c083bd050231daae2c8971485570e33b9569099a570664f82812b7f356c70d8365077a1cb41be88030ffa229c3af86a10aea1b349118e0eab7b133449f95692ade56ccadd8dff099a55a4ab7893f2b6656ec70c8cc32b3b02640a395991cea3614ac486790e5a0d94a1186292b3956ee0a387512b0e18a4ada86772b6e11fc428809918e652fcadcd427148556de6a28c89297e0a04a1455b5828e353c6498dc71bf60d9439494bf013219e4acec7fd100a1d7c3dd959cab6755bc26695b32aef33fc6368d2f1a6611fc04c86752aed56ce26695af1a62340423f8c6f013256aaad8c7450d9a1a82ad7c75119ce33c462e95ad813211fcad5c501138e290aad4c6cd0df5569e02a80ba927b19dc1408365078624f2ad2c28106ca568e1e1893729ad56861b283c306f940ce3179032a2ab11d48aa559f84fe2f8a428c1470a02212c42888630f7a1684aced3530ae606ac310559b912e1a1aacccd85077a37faacbc5eb0bea39229aac0ef01ba4d52acac0990a0155de28095771095564e1408365070156361b6841f0811560638a8620945b28b499a535586c25412520c055016924fe52093fb127e5604ac68a872ade10dc9d793552891563652093fb127e5604ac68a872ade10dc9aa954aab1b4fecac084cd150e55a4ab78411086e4d54aa3958d2b2355f4ac7c74f0ea22e72ac6c1472b0e56246aa8e0306ca1cb46128297077e0e4490f9422ab17509c1c05589828e1d4c7388d810cf21cb41b283bd2846200c3fe88a70ebe1a842ba86cd22161d12ac3c1470e9e1d446a68df506ca1ca4a5f867910061ff4453875f0d4215d436692231bbd561644c889b100e219c4e18380a8630f54a185355811e18a4a8c84eb004e03c4352857126aa0c3aac1c53f0cd1560606d80ef06aa13ac18780210169270e38385a0927f270cab7893f2aa555fe1df8c2493870b1452093fb099a55a4ab7893f1386552eaa594418e9e51024e1d547138655e4abd81472afb2f1c3a98ba2aaf755ec6fc8d811cda0d941de93351ef20dfaabdc7531bfe4cd423f88a51152218c42785a30cb613f2abccdcd0ea6385a49fc6292aea4c9c387893e93871d443a795471be62e746a68dc5266a11fc0a383c313862292abbc8950d0955d63148740aa0b14fca8255738b26072c310557184fe4de2ab7c425264e1d2430d956d8e2e4492ab5c53f09d552860a394a0aad310ccab3c7330e91556e73685e91ca5556623f9126a9f311bc2a284eaa7f718bc9c7c1c529f1290631684772066246623b891901d22a1c0478435086e4e3c2ac95192ab6143ca778310923311dc31687410e22101caac870b1482072430e81ab09b2023c21a8433271e01a403680d728fa4fec2f280910a12558c48c875115165596125866c9233281c50b8919142226f44f989f90cee4d4c1b287290aea1eec45c556393321d444da555b950e10dcaad81cf2ac34b7c38b840c950f2a1c3a4555f8bd63932aaec4070446073a9fdc019004a4feaaadc6a5271e0cf437d55598c5a1364047874106b64e443878711061a0c3c3108407015e072421080f12aaf0094145538f8d4a4e3c07855558dda1d123d1c7a32661544606c9510aa8721ec9bb55418e621c7aa96d1eb06fe0d9469f552989e214fc29349af811e00d40a889aeaa23073c06e803109e15426452889514854d7e31b848b26be04a42da535f8c6e122c0a885b488ef4d7ca84863b016211dca94954122de550c10044778c761d043858476a2a7454c1fe5509aa5a5444a8484770e1643acaa9d3af289155460768176aa230b44a849511058a133423b870b0e461cc439990eb2a9f553c3a787511a9a377c6fb8df506ca15d433c94fcaa9f552ca9187531cbe39c46c085770cf20d94a7e55239be2380c6fc8de71aaa15dca91554d86ca451a23bc2d101d24b7c3a484f107fe10dc23a847708d21c7c9d5873d015615a4293554b9c0a1d4c739551181d2551c31985650cda5464a8b932d2a21551eaa395498e9e1d4467755479a561d4c67b55459a6e1d4467a5543a73a055c189801f06560b8aaa0c02f00620b8c07784f0aa5303ac0769528aa7f00c40108156aa7b0084145553ba8061672a9cc3d50786353a074c02701d213c2a9bc433280154d63858744aa67458c94c55318b4254be4338898aa5b54ac3a5833505c600cc27880ed0ab24d14a63552b8a8e0cdca94c2e3006613c2a93c3b32a4b088409781ceaa47437ca90c3650cf2451aa8fc8c90ffe21841bf87070b3d4e9e9d3859eaa3b163c38f551b8aee4cc48a8859caa33452c96f5517886e4c9aa8ac6751cdd1e060838780aa270f441ea8c56aa23159499247a38f464d4a7c1cf831101542616a82d1011e0d6ca8484f1004e00c423495112a26545428386fb24ce102438b8748aa2b1d0429387110ad24aac204551386b6542404780ab0a1e03c43a084230e221022a88c403039e086c22c55098ab254162a386faa6bf54149af4fc1866a3f049cc40e7804a039c171550786b20c4aa82c0b109b2023ca8395090c5a5412a84c1bf2a120b8c19a950f866e1d2aa86d3432a17458c8f25509804a) (q (ReplayFast.packedGroup 6 0x1d1421a84370e2e1c2c16e80f121ee5444206509383e2168c23b9547212310943a58a870a8e1b8cabd84f0923318ec8b544778d8e168c074808f123211dca8b95190d4907c6ab485a3099a13b427780ef0a8e4b7c019874b0e2e1c8c39884252a8e07c436482dd081a06ac84786772122424ca9187531cbe36042bb954d2661424e3a787510bd6377a848d0912a4655e43a9847f2a36397a848c74f0ea237a480e8dc4a11f41c473687532a4541c63a787511be5407623f951a83e3168c27685470e961094aa384ef0066008426695052ad24b7c39884250e461c2c38b80dd01de0d843a0863d051607c418882c52a9d07c60f882fd081904f67e990712126423c7ca901d2122425409e8145064603ec10b85c7236d24b623f892caaef0f045a35367877e0df248cc63b12314b5e29f95769f8303a404784f1264a0084085936725ae02cc388840d081208fc7e055af83560b14206535788fe4d5aad6c47f2b4b5714432859c88ef246423b8970ab3b158c807559b88fe16744328897109a229ca6b8501266a09d404882c5062155ee01982dcaaef1594276556f81ba03bc1b054778132079a9d3c10b016547be1ea8c2092df18cc63b45a38b461cfc364896f2ad2578c7a4842510a240f471f8d65195a38ecae38ddaa07b1d446458dd51bae351c819c28106ca2f361e1946492ef3de41be496f8b461b1c364873f099a578c7a4842505c225bc4bb91ef2b76387473b95bd198d25deabb8b7a92df168c36486c705c21cfcaf18f49084a55a45e6903312ee25bc5e58ba7171a2e8c14094d716cf509cacd496f8ea256945cf42e18e7e40f4170854712dd25deab486c712ee51dc364873f011e1334ab78c9f16ce40f40e28201274e0b1409d957aaadf1b243a8874f16ba4e9c64850338e7e578c7a4842528ee023caa39033274f1cfcaf1903d266e25ba5e6c5a30e7e578c7a484250d8e55a4a7c95730d9213349d38bcd2ade567433b82812b7a56fc6e6559d9c3256746ff556f828e1d44ada86772b7a56da5e6c147179a330c64f8c81193211fcadc94ca979b1d445e6858b0e62558e0bb85e4a74f1b1c36493a72b5e3404ad68d309e931b1ca3b86c9011e1d2c54385470dc63d2407853a798de31a462f847f2b5e290c2128891150e228471ec2c5266938e60a3958527592f2623f8a42927f11fc34245a38b4618b49d3956f1792576c366893f099a38e46ea8dd926ca322a71cc5a3274e2f24ab4893f2ac632ac71c8e3d1ac60a04acd8803112e4fc461955638c5a576c36684cd2bbe558aaf1c1c9086e494431055dfa6ca1d4471d53658cee0a049b255638ea232b29d3cbc90b4618b4aed86cd127e13346308d0d1a1619e435088a5112a342468593f117e14a561b281470cf21cb435088a5100222b4a5f85751bcd3e966aa8d511a9219e42ba85eb274d2f360a38c99192a31cc64694bf0e5219e41b292949793168c316938f2ade55a449f8fa52ac62dec5b28bc917422f34ae38b8aaac718b4aed86cd271e55bc26695632bc619dc35088a5112a5794aef8b5cabcb1d44aef8b66abc74e3c5cf87511795558e2668b7716b22de433b86a1114a22549f88b4c9f4b168cab79569127e1334ab181471f4a578caf28c971c02354c14083650702579e401889726f15796ab4862d0ea2552c6c48cc70aca19a433683bd0502179c1139418abc737f43a88e76abbb0d9493b94ca9f4b18b4aed86cd2ad23e929d3d3a70d41564e1b2872d0ebd3e960a395dd1f4a19dc35088a510022254af18c992b263552af1c147297e577c6394fa59bfe37ec6a786791f4a52faaeec1470ea2577433b86a1114a200444a94cb2bc33204aefc28127dd577673a95991b0a19e47d29422abb7452c3a25563aade558caa255d9914a22549f88bf6aac755bc316956909b2023c26695470aca19a433685e72ac633dc678899919e6332c33b95db0e4a1b3435088a511961ce4aeac3cf15c5558eab7808f099a57543a895631a6234d433b95db0d9a1a8445288952bb1576e3a590750df557669f88bfeabaf17d469355d58ea231baae9c36506f95746a138382ab9f36045d28cc0ab9b19dca145419828e0e0ca0c880508f61eec293809103cd5016a0289b0a6cb4d9435055cb83560782ae4c5650cd931de2b286688f4b059443487a5035124de14086792b85168e49f956f0b4655a449b8c77195638f46b18e391bb2571e14086752b8750a4acd4c77aade55a4ae18dd51916351c140836518ee200c1be83bf1831570eab495b38ea238ec656828118ee200c6b2959b86ca0ef41be4c778cee566a5d2c365077a0a041be4937aade168c428cce90ea2343a2d1c93f10a255bcab485a32b6631dc5d28b65179a2e2c5e48ba108fe0a0433a8365077a24dc3454c7790a255bcab495c317461334ab4956f10a2570cae38677174e31dc23f81452b8a2ab414094d71122228435086cd0e8a1c8c3988b8d17760d942ba87c8ab8f21445e555c38ea22e7c5ae95a5972e56945c055b390a255bc819cb6d0ea22df2428c62f2066546417045a3aade24fc26695b30b4621446e58c971bfa380423f8281013219d44e3c501138e1a2a428c4cd2ad255bcadd81470ea639dc70e847f198e026442885010c52212c6bf8801299556eeadd87512a96372c64b86292b7b11fc04c8850ab771d446fe45a3927e) (ReplayFast.packedGroup 6 0x1d2c21295470f723d24277803109da03b4ab492df0e6205fc2a3874b084a1c5c8198021006604f439095230c721d0436483e9051a3e94a4e908f0ea62c6c6aa8de719320f0431f82812111423e6fc8cc11b022d0c88583bd211d553e65c8df1174a35e2aa6d5cf1bf1548e27784ed006203b426681cf081a0b147d28677266a229444a86872a4309fca8ccc250ea63132a8bc6791ce9527672f87531be140e6018802102a140ce3dc813d20723d2427684ef0a7e151c019847508d24b7c3a58717084a551c318866d206616d40f493450d9254629b2d12b080d4d7e1ef8bf2a68b1034204833505b940e63dc813d20722544276853f0a8e11dc84851598e52267c1be509387860f6460550398f7204f481c8f4909da13bc077853f006600c4010847508d24b7c38b90930c6219b481985b503d21034a8c86c905b9424eab480ed25be1cc40bf958f0c72546436483e9051a1d443a790711a9a2c546ef8c910786423e0b2828120312f861408be0a0731ee409e84cd03ae40e47a484ed09de03b42a390330062073cab492df0e961c5c3918411081a0b1499a87510e9e22946fa8d4d183e20341b283c322b140e60eb87b9027a3d242769071206703b431890929f1303bc16e95609e93254409e47b9827a1c842c2862b0c4207243dc89bb93761d026e5c801112a0e04847868a937710947a447b9827a414c6e585850c5655cc31081c920664d143dc8f890c5626ec81c8c989377133431590530b0a18840e489bb0ea6330481cc6c7099a576c36693649f1304f482985850c5655cc31081c920664254abe813d0b0a18ac82995730c42072484a87b90cee372c8199345099a4d7c6e68df91932026414089c708f640e42da824f163605441158f88a6bf04f42c2862b20a655cc31081c9212a1ee433b8dcb20664d1426687531982385c1408099138e11ec81c85b5049e2d0c0a882291f130e4c7c447b9827a414c2c2862b2ae618840e49033268a06ac2668bcb1bfe4d7c3638fa50aca19b41138b45049604fc1e9811703c21bec3db87b90d9a2004453949d0d414d7e84a8fa4a68b133469893452a8e26ee36386770aca26ec3365355aba24eb24ddc24b022e042c37d82550d9a11ec4dd5033827a18ac390929f027a161431590532ae618840e490951b964d543a890710e9e55a46488df5206635329aac13d20a616143158621039255cc9a286c709164d7c2b185b500a6149a9a2d547212b424c2758033004e00844d7509381ba14fcab2508f88f604ec2da4fc1a8520e0a700c36d085e101a6e5c6c9027a231e31592ea90a3179c2d843938c56161402e80590b6907c63a88dd8827b04f41c98e41072604f43a881f11bb11d9e3ec82c0872707c41c945a38af6328223bc6c926890e4e09e88511b96376c09e95691a8e0d946eb86790786168c1c9847720790e4e3948dd1099a13b42a392df0e961cc42088dcf0af622e4384875f11061d9c4638613072616f439c4dcb90a255a409e85a31b9611dcad94dfb85022d9e5b393ee9b9755a426684ed25be1c5c39187310ea238b471d8d651c4e19dc1b2857b117222b444188a50c3256bc99a492d84fe3b3a428c851027b168c09e86c708ee372c96b86330cda54647e0413d827a07c4ab485a309da13bc07780ed0a7e4b7c01980310e2e1c2c3918731125a0b746e592950cd2179caa28dfb0ea250c464b8dfd1c0237bc6a982810cea15dc80ec36528d137ee72c8e791b1239dc70e85750cea0d94a174dcb827a07c4aa5492d89da03b4277803102fe03bc01982ab08d20084364874107ce0a2caa5863502b255146fd8dfd1846354c6e5827f125937ee3a895131cee38745e8847f028e3fca09ec13d03e3168c21290910e9611dc847413d8b4607c496b813d0d8e18cc23b866d26aa3f0209ec5a303e24b5cab4911f099a13b427780ef01ba03b4294854725be00cc018802108d2488c38b872302fe424c05b828d05ba407494a866d0cd2179c9aa80a3081a06ac0e781e9212a37ec33b8bd90d0e04f4448847f229e4cc46e14dfb9bf637aca8b8d4ea12b1d44a90909508fe04f4a8d8281197154867318e751b0a545e2bb952126614a5631a9294aa2311fc71c516b8aea391a84ac6770ea2570280ed2df0e2e425439f8669081a179c0d5901d0ea245aa80ecd311a4640746805095a5be1c5c0769095252b073c206516b99e233b480e8ce6a12b18d4a8c50938b4613b42a3956901de13bc01982ab25be1c2c38b81f1244611a4010803101da133436487410c6a073c0ac83e7081a0b14849916b0ea2425433b9335114a2254521868708fe09fc60b50959bf6353c6108b9f2a7242528b5d16b0cee4cd4452889514861a1c23f827f185545ae73a8d85179656646289095828e0a5c7ef509387ce424c67b8cf119d6339c2ba85eb2b35424e3a88d311a6a33646808bff078a11fc14b90a0a11f151c2764bd9850209fc5ec41f18b4655a488f81f10e621d2496f843709e200c423a95629f4b39b448cc7531bfd07c684985a303e211dc848956901d213348b584f1212a00cc23486cd0dc60b7448c908f0cee1a8445488832a223e945dd8bc721be2efa7d2c1472b123e9494a8e02aa23561cac7508fa0e2423c73a872d1b0945ae363935492331b1c87b863b150e1c44a8b93ab0ad2246284ac4f100661b1c074808f0e96))) (q (ReplayFast.packedGroup 6 0x399c33b8e47197218e4ab28281084a55cc2038d79058a58dc45286a30d9a1d2a9b2c4330e664d92abfcdf107a23112ab2c01720a6348aa97d5cf2bd2418467b5515802e414ca4e55098c0a2a829ead5730b06559290ec709100e0df41df8c4c91eb1b1c2934017802e23d49ea8e6b1c5e3494a84836b038a396ca8a921d1af554562bb84250e520d9473486792bfa384c31d86c7264d542600b907111e94f563a788f4a43b57fcab94dfb8dc2592247ac0171cda38ec6988fa506d606ac0e28e631bf621fc43188f5168937ee8fb95ff1ca5005e00b87312ac237ec90e9469243a4f546fd80171f22552c3a895470cee37a414085772ad240766a690950e524072a34c751192151268f8854ca7ab005c3989561243a51226fdc0170e621d2490e8e73198210942198df91b0237ec695521d8e9e48749698016a75f57fca4e521d884a17243a98433084a33dc7028d5505020d949f7957f113538a623f94d72a5e52aa4ddc8290ee922b637e86868b931d4c64c4481aa1258b209ec31727a9005e9d7836b038a55cc00b84810b9255f409e8e4d195e344c6b38e430cee0a041b283c30aee51a209ed573002e1724abe84810bd615d4456813d1afe54544d9413d802e12042e488ad0aea17acab9957d0cee26ccad295ad08f604f46ab49b386ca0f0ca4548ad8aea17ac69495a52b5a11ec67c813d8c761b1c09e45c989024ebc1b581c5002e55cc7398e4f2bde360433b872f1a560d9445c886713622d0a240d3af06d6071400b95731c6638d46528e211c52357c33b957d0af6341c140816786ca0f0ca344017a75e55cc1b581c50356075c3a78167002e12047238d6f2c062cda240c36b038a06ac2408e671b12580c5a444818aea19dc24091f710fe2254b1a95e0890315d465c8d790e5e0d943af8e6511224fc462241678e9e48746b240179a36348c4db89b31a6e336498d85750c7e47dc33b872f137657e42e4887f08fa12040b38863115a005c9bb5659ac6a21fa9d7d3af2a965124aa386772ad24254b2c87512afa32446ef8d4d050215d480e56599c9e15d4aa6cd812c7655329d7d3af2a961d3c3a995470cee379c64c8575050255a46aa83650e5e1c24abfc8072afe0df2b2bc72f27d959562fc85eb166126ee3978165137548767138e2d165a52d490e565387920f1c59656518bea17dc57f564f899a4cd2b26d4030b415816b0287fcac9749dc1c056498dc644fca5f80f0ac8f133cb19564586ca0f04a025643aa5e535ab20d427275917262e48614ac7f54bc9d656338e5e15ecb1954f781a62224323536586da4d94a7b55bb805e56eab1ec28106ca1d7c44893eeac771cbcb1cc36524ed58de1b296350ae6372a5f0c27f17c158d61b2872f115958ce8a390deac6319d445d562f88f61a2ab16c6770d4558ae14082f724b60e0ab14c2f72c4f1fc444d56258502252a3d0c7ff0f41588e14b8696ac431364311521d82ca1cbc2bd89bb8c7e47dc2e4c9bb0b9115562aa921cac3f3e84350561da432132ab0dc5a12a5e290ab01c36507825022afcd6032bf158660d591f6ac2f133c27e551b8502574a71ec4cf08fe52aca8d88650356229c71e840c9e9315ec31f8f4923ed585623884a2ac2755e4b08c7511b89501e1b28577280d583e0298156ac1b04cc0bd560b9376437ab04c4cd08f61472b03d187106958168a78614ac0721fc43194aaa6cf0d9413d9366ab1357dc02b8200a26315ec31f9130a80b0514a02436b884a562200bc36b002e052247ac14511e9566e131959a8eab1d544158484ac031b343a255ff8e625582ae3d5c70c3157f6456887f2b8e43a2afdc84d10c957e62bb8614abef07f4100810b016d57d62bb90e8abab57d41e495d4abeb2fa41ef8ccaabe733bc1e48cd2abe3447c2ed50fba4c243eaaf7ce5f0aee38d2af6c3d507b22b1aaf5c3d115a157a6ae78ae115c60f2457955e587aa0f446265095a12a567aaefc08b00564d12ae7d5af2aff0ef4abf413d827a493aae3c1ab2ad95716394872719a15706ae08aed0be6344aae0c5fb0bde2ba2adfc21f03f956f6045808d0815485606a80df04a64852addc1c1268955ce84781c1211e55cc0de8178ab7332e48fb8cb4ab6f0dcc1ba8034a5d3022c97455b58e521c9c6a455898816102404687172b11554688f84ed2aa21792ab6d56d2ac10ef61ea83bcab67109422b43bd877a0f4c57f557faafe3552ad7c3c307b60f5457a5529aa521492acfcd81077a37e2acdc32b05b956662bd8d66ab1310948a2840b2b0f0cdc3a3557d8e4e1ca46b3557b88f200d2ab9c36d08661ccc9b283b8aacb0db4a9b84330e66262620389890e3d55862128748aa4711a42754afb87860f6c57d54bf84861162a10c27b06f942561e183d51a992ae62038409225606f40e08ab8a1230244a10508f86da10cc2044f8986da10cc2034f4990fe21b489849bb90da21fa059c053016503a609e8721137603a47c489bb1e921ee484784ed0a8e14fc23b954aa11f26ec3dc90912a9526ee09e87210c56161431081c9137604f4390862b211e161431081c92ae6414c94f9094a21704fca5f508f827a18ac2c2862103921c844dd87b92a9540ce140959e8f7304f439087b901d240cc7c4c63125ae19b44a884ed09de00cc018802108ea11a44d785b503d21d043648f88a0671ee47a484ed0a8e) (q (ReplayFast.packedGroup 6 0xb863a88ab905c224f462e8c8f18e615dc4d9493d9572551417080172bbe24f42bb8e3d28d226cc4de8c8b1a8926ce33b89b2a8d3339c4cc8c8a927b33b449e8d4aa68b0d94b124167871e059c0f84ab98e6610cc9698ab882cf0e3caef82e12a8a19dc3a8816699174aa4385938e82cf005c6748dd1191627cc14093451b9e1c9c2bd81672ae6351a9a2c731271d37764648738974b15dc2ba8ddc871f005c31a838f0e221c5c3a08ba5048e435621284590dd61d1a5d2c71125520db41ba871706c61c7400b89e32b0e51a4aa88ba5268a4b4c21b90d4974b331c70e8e671b12381423f8ba4a68b19dcaa68577268a32d464f954f19014d162bb867705024d1423f8d5b1b9a55f470755519a0234dc66c8d2308fe19dc2bb93ed0e5a34d2a34c017149e294c687955128d24b4a86ac63521aa4112aa6ce470aea5532aa8ce27195a39046b28ddb1c5a15ecac5554f88fe595aa9dc71d13c5435600d815725d12e965d2940329550e3e86a838eaa2b0b142405345ac7e52aa86ac0172bbe551486a8635208940be630827d17e1172e39785ca954b22549f7498fac4e0be2406c84110a9172e33b963c871f551400b95bb2bbe18d41c78247084a1164203832b05ba007c01285cb277a055c10145cb8ace53fa1c7c98f0e66553c5528f9f071e54ec7138cad1c82376cac58d64871f553c55295151f3e1cccadd954502fe389c6568e411bb638246b28e3f099e594c1c781ab21d221fc44a93f118690e3e71f87331aca390439182e108124d1420684110e8600cc16284ef266a2cb44528165101a21b42e5902f0d260e3aaa7c70b2551551621b81bd081154eeaa28cc71c0a38746c4847f2a762e92aa2c6771c7a373464f8e0f2afa356aa8acd011c7a5512552c2e11cce38b465c8e471c2219dc2ba847f0b3a219444b868b04fa31124c7d5df002e553c7cf95512aca54540de9573002e4e3c552898f139e2984ac5c6772af9561e21a86e30e8d55f6397963917495456aef8017268a0094a8a5565802e577caa78f9f2aa232647028de7050219dcab98d550e5e0d943e4889726f2380aaa8c9b52a2a06f49c7554f85c2399c7168e470cee15d469195732a9b35e4b1d954eaa2b1024a34c437271d49de2bd9276a71f18d499b8744a1ab10d4a8784068b4715dc2d14f9f8aee15ec7134f83886a561c20345678ace155c07842e1802e577c31a81c508124d14af18f9f271e10d401282e1226e58840784a898c7216c21b9cb3d0be6392200bc373151239ac53d8a7f1cda005c390907106d6109495489870356071470987170e6239a472d84cf080e392433c82c50af63e0a849cfa121d12a261b98a890e9e39da6fdd09319aa0f3c5774cb78bde32da544c74f151132de2fd8b32993717bc7114a8986e6005c54d8a970e4234c47d2836b038a4aa44c38e631c321cc43998e75099e394c6c2867912ef0d94b19437392ee1c5c65b8373150a2a24aa58987884a0dac3a381bd1bf50dce65b897706ea0dcc1b1871d002e18e464d85e70b6216bc09d814f08f651a490e8983130e122401a4c9b92ee1c5cab08c9aa03b59041be4c9baa2a1d44a348c9b002e19dc65b897706da0dd438b87110e3a42546488de925520a04b09901d099e55441f4860521a951a64bb87172ac2551a64dd515196e07141b5954d193651a2aa6c1c506d6551aa8ac977196e34ac660828106da36041b18b43078251947384cb7996e25dc38b95612a954f563a78d36a43b0a04ac593aca0a744fc22e4cb78e9e32da72ec6a11f42185a65bc977196e1c5cab04cb7aa8e1d4c64c8c9b92ee0d8c140836d2b9e252a4bbc0170e424f54ad2951512ee326c65f8281002e414c72e8e731c9a15ec39395731afe39bc33a81669937005c9ea87212b4a487433b8977002e4f5482995152ae655f4aa68caf196e31ec2bd836512a257f464d4f839f0643a2aa6d515243a25dc57d95150502005c9ea86392bbe10948928407037a0b14a8782dd004a5534ab287eb05e20cfcacfc3eb08a9553638a8dfb0e8d487600b93d50e425694a8a897719820a0400b90531cbe19dc727857b2ae63604397836524394f56aa5801720a654544bb86390e4219dcaa68751192237a495482812c26133c80e85830e624f5484a95b0a03b1d446f495691bbe15ec80e554d8cee005c829951512ee18e43908cc10502397c9548e17099e55342c1873127aa567cad8554d9cbe19dc72795690af65532927c6c70916493a4d9c729136556e656683cf181154564bb8d29002e1c844bb8c672a8e109489292a9080e071467c82c51a4e347426795d9266925de3a789768c2b1c1c30a53d58e424f524c4c5ef0bea32824bbc0170e4225dc2c189892ad2005c4bb85832a2a18e439095472b9e552c3a986770e624aa464c95790502133cad8d565114a56c2ab2c89510020e0c1be813b0e0a58bc2da4977aae65594a8a860d002e44940d595e112ee331c6408cb52b7219dc2bd965892ef06ac14095e91cb235bc33b842506ca25442038e0f058a133c59b86a7078225daaf4d1f710fe220445395e91b123d245a455e98af619dcb1a842512a2101c6ad82c52815578666c8d1b1e922bcaab2d5692a2a552caa380170e4219dc3a992a91bce3554abc83652c8d545600b87212a2a5594ad2c58313131094398898926115596a8a801720a6) (ReplayFast.packedGroup 6 0x271454087250e96104421289df06d20e44405889310264de41fb892384ea0b1418648fd950229ec3928019004a260c14493f104fa224444d88971142201c467936912461ce4a2d946111f9248ea7a892b12861b34542892313bd24ae035806908521ccc4a183b913be26a447e87112bd247ac0a28983027e28fc36287410c7224aa501c3bb07be0f34501944713894d2e362934a94af16e452b8a4f0bd22a2a96bc4ed0d8e4b5c99252978a5a4a5a1a8c31d06a146d610891b4a74b02c4ad14c8b8c5e322a9b4d47d2919493e31b924ea62f1acca95509d81f242724f2c6c313c94846314936c838718bc0e151b38c564da27cdc1271fc13d3e3188f9a9aef018c908415f80c2057a6b6c0612365358e10593168a430184a44451f8a421cfc28f4d598d264724a1b4d53807e01d245bc189252e444445b8013000a4e9257ec0832799272e813801686a70d641a980f091a33d3c2b589cd1aee362457e89cb1ab218c431a8d63171617e42bb81410b3e219c46887511aa657fcad98d6d07761c9c39c4d599e9e35062b5866c93973d3c2b589cb1ac618c43364c7f933e47aa4e5cf4f0ad627346bb89cb1ada181c33749cd8c5219b24e5cd410aea36243938afd0bf215ac7a789cd139619b451e86332d0a2e2c6ac8d53028206bc2cf886910ce1ef446881e5013231fc23b86e106b659fc2168458ad0f109422c835906d55a1631886351ac62e2c2f6822910f55a0e378874aad03051c8f5567fa0a60eec39c567d8232478ab3dd169228247aab3cc747066e3e0c2058135039d59de12496709e9f3624b378f4f048209244e689cb0e962a463708a90ab971b8c3a54f4f848e2e2c57e8241044e10942158d412cee1c5438587311ada3d3c6c4541389b2187a7a7c5f31e9e358c0a0887b282635dc43486290c421ef4ae54f4f939a272c31887410ab63d3ab3bc9cb139a0924b3ad2df2ce121ee2bb81410b3e21ec8b456738e9259c6216842b01e159be3a88d52acdb52dc7fd8f53030640a2b35d66b07b60f8c5f8566b95ce0f645645669a6fe107c17d8458aa0f029ca8345258112023c29256678116023c3125665821202daaf9d0952be5598e3d4876aa62b091c98a56618aee1682b2fc5850b1245baae7c21b22dd55ce10181ff02524e722c6c05b02ad11e62c6847898e70c44189835505c506ee63981bb2ae6573ab2ec3cf158d55feabf8d22924719e4491565b99da0f6460e56598dbe58fc37d42f185920bc2a2acfb91e6e51547965657859257a4b29cf790d4556e6045808d081954ee04795b894cf559453341c3838654ea533c58b14cd58fe19583310d7158f619582daac7708840bc519181d6464283bc04520ed0f2e1e583d719b152dea5b819b030a3cd2b19c22322dd5886164950c85c3391c1708e58ab7311a401a4afb95f65884adc4fcbac663f2c79781891f7958e6090816aac6f0d6c1895633ac663cd40ca9012ac6706040c18f38ab3356646b8562f87d651c2b10c3e315d9584e19a82e2abbf577c63755fd8d3a0b3223ac47509d157e61da83b1044a05e28fdc339054906eeab98ae307c62fb209cc1bb03fa087409c516b8b8e4f32562c3f515890ebe8fd83aea21f164c317958b0c4213ac0e1910e9f3f3e7c8b58e2cabdf06fc31055edaa0a13b270fc03b00e923ae70f8f3f11d6417aaf5cd1b187e0f446f3535fa6be33ac1ec8c1aabd309ec8f255e5876a5786099871eabbf33941648d36aa3b1cd4a8e55d98d7a1b7c16d556586de5592935c05724d53d362c5958a9c3f387c7a6556586e200d29afc3d526bd5546ab29550abab1674a5585751c85387e15d82ad1e89370e70f8dc2a0c318e48728035029a16c24b6c0b112d93d3684c88eb1e9931ce63995d520c257aaaeacc2507ae2c6aae7d06107be2b02addd5bb078a0f1c56855bb95fe0f7460655b187c20f241ef8ac2ab5f05d499e55a5825604b438f55a38c764c2aac5c62f0c3d34f61b383651a7955ce1ed95ecaacb57946fc83d9183d55466958bf707be33ba3efc25d0fbd553e62682971ce1553605381feaa77164c310552fa2b254baa34c57b0c3150c63ee87bea757029c18752ab8db61ae28acd5af2ba9435621092aaa07b1b14813c6350e8138960538359061d370e6e18dda9c3f38942f58e250bf22c4a597ce1f0bd617e45974e3d8032009c033806d0926132a714c59109d52cae59585eb0bf22cd2712cdcf0be62c4270fcb230be6387a6e1cde70bda2c6a63bc1670bce005c31a8c76994332842f585f915b1328665085f315ad2cae71285f3165532b66568cb50bda2b7a6a5d49106f933d61df83c115a1325e0b2902682cf059c39080170c6a325c3798668992f182400b4ab9858a2ae2645c1c50c4931ce67b906115e52ae626686a6936733141408d34930f0a0413f8be6927b157c2b893aa871f19dc3504357884a101a170c4cf1c1d059e0b38017048e18d417087110e2e43543a042e1802e268c123842505c2101c22c870b06ae261c01282dc85c3005c1238635084a116437b94fe82cf0e3c0b3836d127a059c1b6871106c60e3c33b82e10ea24aa4a9d8ab9191615dc4d98c731a8a0a047144c8b991e352c6e182812b452ae66768ccb19ce15dc394942e85c3059c1b6838f0ea240f46744167871e2ae40b382e1127b1d4467a8c971aa60a04a18836522b1))))) (q (q (q (ReplayFast.packedGroup 6 0x59468c792491d3a131c25b8ed712663b52599c3ef1d6e3b14b538e8c925b04ec3908b33167e0fbc2cd8ec51d1a30d46878e3b249224b2982d7172e192cfe59983ef0b312cce12393151643463c74145999dfa1304746448d96422b44579848d03760efc5178afe891b179c4718721165a166c2cc8af3028e2af42468b43168a2b4413f8b470cea1a24448889b100e4794b288b0c891b2bcc5a28ad104fe242439e848d047e19aa246c73d2e361234b9483ee891b1c8477e8ecf050e53bc02e828b006612342494b2191c6179c3908b2115ce4c144738ae92cfa2bb2590c8e30bce1c84599972b16421c843a7967d16492cce2f3873d0bea2cccb7e8b311f0e091c3a88b12966717d42cc859b16665c14566827f167e1c9433a86890ea22244b7a875f06ce2c1ab82c5e72e0a238cb3e4b3391c6179c3908b3312062c9c2fa967d167959465a286752b2655a4b28519fa33e5202b95c7212e0a28e2b3ec73d25a6488c334866b067a5c4cb3e5729848e19aa8c2c675230a1a12822c73d20895c5e2fc814502822df25d4c7212dfa5c5c2fc8ba9027e340ab93c0ab062520ae8ce882aa1ff14b487f94808a27144c99457258cea564ab91c0fb290213dca36572189523bf2b8fc1011aa55c76131953aae371cf42af8668ae2f5c5c68d57199522488ab8bc7211c4e051c5dd57158bee051469557138e161c3c10e85de965338c42fd8b28ae232bccb87c28116895c363908d0f165a04fc5da570b8bea17e459f5709976a05145be48e382761cf439088e2ae0f05dc01782aaa5d31d4c7384a538ea635524acc13b0e7a1c84974895914a55c16385870f00d201b42f057039a36051459b57018bf22ccab7fcb47028a34d2471d2e911c55bf63908ae91566051c590547d808e51f2b7dc5bf0b7a3c6a72ec4cf1cb95be61b396f785920ff2b11c72d2c455bd658a96f3884a1d2c21286ef08aa55a41f556f1843655b2b77c0a706254b9e39092e6addb09fc1df96eb86ca252ab74c42508a95b9e20883f6adcb09fc56656e380a602eab70c75116295b7e088824cadbb162c23a56db852e0da41c842378cae08dab6cc05f01fe0c5c069532384c24c8ab6bcf5305760d2ab6ac6290c6a073ab69c73f061d439631c90e4accb012cb3256cba83a18c4301903180b616ba48ac57b12293e06b658f8103ba40c2b68c129025a1882b67c6390b6925ae2c1896aad9b1cf40fe56cb83be3e02b64c339055523fe29d88fead8f03d403b56c5866e0b8a6d1c2c503560fd42058da2ad8718dc2db56c18cd204643354d599ed63d847b6853b04b211846ac4f819f1607647c056bf98a22ffc1408be6ad6709ec13e8d3098fb5acc66a827b18f95ace13f827d18b1245e48b80f09ea700f4b594f35807a01d23fbc2370f8a1fda0c5d6bf1e6a06340c58f529e6b5afc79981a51e695afe0d181a1031240a2b5ec2a9054a0e848b652eb8c624baa092c12502d55aee25c8670ad7304940da56b7a7ae0b6a8e1c22308064be21a5d1c306955ad68ee8072a3270c6c8c956b3857601cab58c5bf0bf95abe232853309355ab601c8074ad57026456f56a988522b821fcc36907f151660cb82271f725164a2a4f7f810a020c7bf4fb78a6214ec7db517b810a0c5c173917aa02b40641c39014906320c43bf56a7822208741295293820a4a4ab1dc12f2c755a960268156ad47151423784a2ad434cbc24d969f801e00548bf569d8a7a1b62b4dc6c906195a66270932aad2f18a43105695824e05eab49c33b05515a46112817cab07560c30f4ccdad2235141ea8cccad230f241e18ce6ad1f051ca11568d86ca0f0ca02568b8a56153a656c6310ad65402650cca119595a2631b8526a1cb43942d75685858a4a62a82d5050dba1ada2c7c58f0bc1248e33b8897114e248c343448d8ac61b1c3528971201e02c4246831304c600d2a9dc05d2a75539e18c94e6a28b1024388840b011a43dc36186cb228946f610d808b023246f2b3fd0eb0499598e10d81cca62f07bc0e7478580be1e128afc6b301d24c5c8af870f0e7a18828afc6eb066e1acc2a3931705c600cc8af84ea8ff7041c1a6854f10ba1feaad1c03b0246076407e952b836a598c03a504fa09e128cb0a803307420a9aa66c2170b7a58e2a46c5392549522629685bf25495206299846509314b3e27c92ce84e30b7c16d82710d6d498e329820d24c51e3e01d878ea517085c945547d88c251862cd8482a8b7043c29f8509016a008427454478c56533271ec8e501ce38f43a78a60a7a34dec8f553cda8464deea0193769c7b039c71e9480a6d310443a452f781fe01da71ece3d02ca0e1451f92f700d601a403383eb12ca3ccc158901ea5ef05941c28069003200941f5828b203124ae158892a9ea309fc80e4e3d81ce28fc4e78a2f28f92a2e3b78074950b0c9420b4a818d6613aa53dd333002d28fe3a780e694071cc403680690b1617924efc5c7215527161b3875e93073d143498f5092b74dd434c492b807a4f4497b40e792b62a2c50180e726d123f62e388b681cf24ac37686cd11fa0d6c3648a8114f619d439280e501ae1b6c54289a9113e232434b873928b6179c2148943130611640738971049926a644988a326f2248e491962c9307035c03680670032132c71e847b0e4212043a082c50c724dea495c8fd06b61b2453d94f528b6) (ReplayFast.packedGroup 6 0x5d262dd974789923dcaba2c10100ed5d0e19b85470d6613ac27680330c364ccc16e47e786461f9aba0c46508c63db42558f6aa9270214a49573f870a5cf67b193871eb55cee15682b51ebe3c8cb9cd7352e6f131c7b857358d2614ec08397311e4613249248f731eba533c42b91cb093e5cce2dd8f74ae63041c19382b511fd489e7ac93a3244d5cbe9f18f62ae5b0aec7af51c99e963d6c10382111f6f3d749388f68918713047b584b7098e3db47db869308c2472404283270d26230c29d838524863d742608f6b08c2018c2638f71093604148e58837041a3dd2141c25b05ce0a0c8fa925794de47a23fbd257088a082c3fb56e1860a49aaa2bc0a7040528963638a24a0274b7c0784ae595622adc2fa8abc87c32b941f083db07a637321f0cce707c234027f6c5f90bf638ba7f2c75316353e963a796e09f0341c47d245c98b9233024c0cf81130117467e98fe505ce3fb22e6c5d10b9a1c7a79cd4571e72416c0c79012a8af515c0c881a7202157be33a8698a3b303f48ec4b5f8bb21c7a5acc17515af1cd42ef4aad955a2b5c5af814516b12b5e09f814118c12ab656b8aad028e2b4a83dc62f2bdd2b9658f8ae507aa2c3a802d3a9200941be837900909f23dc2837c4fb09ea3dba835d07b20d60c6c837507b862e0c8483d568b86361e1293cc10124f25a2ab95c18902dd4b0629692c0ae471524925803309455c6e10485bf02dd533e29694ceae2f1be433657158a7a223ab89c74f188d5c3602e84929e030fbc0dd8f00ae0b0fbc0dd8eceae071bbca9a56fd80a60562b7ac54f2d9b215442084d2ad6b0e14461568b89ea5a2ab54c3e72a5e3c12965c1012595368e0288b218e42368c59085e90bde343a590cda32d522c826d1cda3164217ac736827f1899368e39085e90bde368ab54c5eb1a555a9e8f8854eacfb4f8c9ee8310a6730fbc99c5675a36e1484a2cc01309313ee62068223080d2aae5558fb9046208ac5a74fb9983e08a45a94aab959a2b1c1178aaa9e6304d40e64f2997da2f6461041859f725154a2c8f29030a3cc2b35c099028e079ab28c5750bd6167ab13c5770282167a50ac7510d762852b0fc6091f0d4ab6044808d255957a600d802b0515184e267961f0c25532636590f6a55f022400d808d00560a2c185523fabd242e692d82f0a08b038406f890f08793bd631486249d8f023404592ae9d67076c11a4e83ab7a247a460c8c1247e42324acc58b0c4d0dde019803106ed239e2bd84cf2c6a229435048e385b242e4246c311021a02d2213d3e3297a1ae21bdc74f1bbd08eeb5a823a83370f345a6419791ce01441bd819b032e3b1c2648e8286f7239c1dd8959084e239c1dd837b03762b0422b83cd2d510dee21388e711c60f641bd813b0e7a1c84b3581471556080c8c7848c91c7109c1ec88e702761cf439088e32cd60a1c0a3830504062aaa471c03b084e0f641ea837b11ce3b0c76b80fd29921dbc3e28edb0efb195c1068238891b1234742442791ce1df4579837b02761cf477a8203208a0434b6681ab12122d1447183bb037633d47598457083e109c208832f161a03c48f48815112a4fbc5a4868d168a1c84596873d0e7611ec23f8b1f09b61472adcc2f92c4e1a2a822c8e70776256622e81ba8efb239c1dd819b032e3a0c3be837b07a63b0c4ac912308b91df609d87211a1e05043be8b7c9deb5c340a28147157925663908b1b028a376a473c8e71dea41143908d0f0e761bec4ac8af302822df40dd89b5048608f4548504591ce1c84adc9045165956e61dd8ef511ce2564adc8145028e1c2c4848abd2ca22d0c3a98b1b08aa090cb3a5651921208fc1229718ab73239c39097031c4d40be8178d0e91cf239c0dd53058c0e19a2576c75115c52b0e26d86b691cf3bd4b2888e707860f649828ac291cf5944adc88e315d2239cb3e8aecaca3014477a95b9077611540cd83db079e3a5cb28842919a15946385870f096e176aadccef50e4256e430594ff2dfa0f6c681814116e156e630393052b7250ac576c74f15d956e630383db079e53163a78cd2a60b0eec2148454a5a30174145504587ae30d2819c121042e05aa817c47f1a013bd60dd86ef08a21c2c3a34ec583ae5c8a759cae115860f6457f4ea18e2200ac046801b011256e4968890e9d13040407f8ef49b4738ec13f8c3497532fdc692827d18cd2cfe8198cbb04f6311a599c27f16ad24b63a88de0891b0c14143419f8e0a0df20a1d19d10e101462f3873d091a067c0c38199033a050c2fc85fb00a23b147598e8307de0fac1ce845922463b0c59084c70ce101462f3848d028617e4b9585fb033a06640cf88e302761c8439d892d231e4924088805116422ccc4908ba92e26411412580ef167e0d4c1894b3f8e42531409f902e9667463c1238b3f07de3a8426384b71e0624cc77f4b218e4238bc617827f1a0d0146088965100a124b6246819d033e3a341f78599945e0faa1a7c1c52b19050e0ce8199030e067c09d8721260a24b4b8a8c351a1e38ec13f814316661df4121834f0b32114c0288e911d0a0a1c02e828b0066098c4b8849280a3441492480511da51df639e8b2104050d3e21f87211a1e38ec61a827f2ca23a34742844f08a63a3c1a781eb24063a046d18e88869f3a2c18d87211a1e38ec61a827f1d0a0a1c17281d71cf603e404d834f0ef9)) (q (ReplayFast.packedGroup 6 0x3d6403e82051e465d3c56280fd24563dcca2193c12f2744443b7807aaf134f4c7af518baf3e036400f91052f123c8c7ac81892456462c7b9578984c209a47b1826b00fa3d7410d821f1eb6103c7b483f50dde5d467b18f5f1eca0c2c1738bd6958b03ac1528f5d043e3da410d8f5b00fa09ac1348ac51ec548ae791807d01fa06249158f772f3e09841348f5f1ec600f403987690ee21e543fc97512f3a3da2ba8c20504465d449ca816aa4573c8cbc9922b27bf00f4bc48f5ea457062403e91bb01fa0814915807300164f7a915d74f00be01f410280fd237648ac8d58f5b0652088c7b454439ee616f47ba504f81b203aca2141a5834a5d1a03ec0eb00fa3c8c827974f1eee4f4cbcd57a1831a5d1a03ec0d901d601f2badc16d1eba132426084b7098e3dcc7b58f6d1ee25c6c8899488a09f08140758f2327a64f8c1548f5f2f363d8c1c282bb2eb60af47bb808506463d947ac8f6707361be48278f711eba5dbc080821b272a35b2bcfc0eb0549462e791820504c23d7c01e979b2f3e3da410f822504463d747ac93951eea03f42de8073231605aabcfcf2304c25e6c1348f6304d61044bcf8f5d04363d6c562c40f15895e7e1348f631e460984bcd8f5f007a03f403987710ff25e76a6e977eaf373d7c15d977eae9f5d3cbc6cf732746068c10e8f5cae9f5d3cbc68f5cae9f03ac0c481a11eb23d9cba78f612f230e7c154574faf2a06247ac84b31eda03f4102805f044a3da419482211eb6020c41b91cb2f2212f4ba7849aaf3318c42da57918d265e5abc6d795043a086c10f8f591eb63dd47b4978d1ec25e4446285c72f2f12cc7b657958a7a3dd2bc9c53b0a623db42568f70af1b06247ae80612f1a5e4607f81012e663d92bc7c5c7093d5e3610f8f6906523dd429e821b1eb6020c10280eb01a6208c15493e3070a46d47b151bb870a03ac154504f81d6413c1c282a8a09f3c8c07e8f6901da3a6cbc48f5f05760af47b28f670dde3ddc194978d1eda4f8c8278f630b7202147ba853d23755e36194853b2eea46ecbc5c0852e5d5e2607593d2af0f477c7ad5785a1c202147b1578382021e12bc0d1051e455d462dc80332e965dd47b6574b8a92128a0bfc22502fd5cce37c8f70a7c30cb49ee82a92eb63d7a924c11721e91df608081a10ef9490e295846309a535660b68f5d020a13242608f731ed6533c296885723965ccc952416d896e3db46ac8f772efe35647bb816d0a5a1bb47b8416d89823dacba88f611ab23ddc9f0974b254a05b441d8f592306490c1c2924904b20a6c156977f8dde3d92924d2491ebd004610a8061071a514441b91d70fa20044150545180160034a28535985421e6c9ac577d8412082cbbdcf592ef30ea47b455e182625782bbbc25b063e0ac414e577382365dbc7b8577182363dc4bb781131e46046c7b881171eba5dc47b080db2eee3db4bb982a4aeef045c7ae81131e46046c7b880f3116e5dd62e38f74aee703cc0898f2302363dc408b8f5d2ee23d84135826d0066062410480dd1d36128c2e685b91ee63cd47ba865d0ed2221c3255771810a0c7c158918d2edf14bc7ba576d831249b60bb8f58a3eb0c5c17396d724da47d2bb5c5b90b8e1f2a92cc217042608347ac8f5b24b23d72bb4c02f23f505be3ca90e1070a0ea41cd8f591ece063c0b75767895e3dc2bb2cf6723523d7abb1c69b05c55d260478f6f098e3dc425b97491ed95d86033811301e15d7e1f881d703995d760428321106d48de18c831f1eca48dc7b1575b857a0ac47b3839f1ec14e4e23593929ea701ac74d8f5300e63d7c01b8261007e00d42358f6aaeb3110410a974d9ece0e7c7ac57499eea13049d481050a56195c2a6885723965d24a4053e1862a0c5c18c8f6327c23d82b83c2ad04b20c642968065020e151c7ba8f6f010e5c1c7ae820d0cae223c429852d0a9a13049d45707810e14b4032974d1076472c8c188370536085c10983851eb249647ad568b80ca3d9408382bb007a01dc3b4919d23465a2c7b0831904b25cc414d8f77070a151c7ba8f6f2792520410b82130b723d649c48f5aad173d9408382bb007a01dc3b887f90ed2467429497571eee151c7ba8f6f010e52042dc85c71eb25c1cb1d83a91eb63da4108968aaeaf3d9415d8107063a4f8c1a682e71ec5465e088931d1e460aec883c03d2e891f2e0bf8f58850714e47ba416daea23d8418c8065099213047b98f6b08c205b47b39249220e3d7c01b84c704b20ab47b8852d020e52248cb883510763d6c8e787cb23060a6c1c2838d1ed20a0c22793871ec505b618c819305660e2c2638f71291220e441d9111230605b4008829aaea720f495257519ab23ddc088833b00fb01f41524d598d9a5d447ac8d592ea63d926acc4c11ed614ecba592a51076460c0889123220a3d7c00f94bb092a3a6c7b08d59064e1a4c12c82af05423d9c1c684531ed20cbcbaac21f29855d4e2608f6b2e9614ec2648f73098e4a947b891cb020e215c2a886511ee95d46b9b8f77022213047b58461043a5d2c29d8e9b093220e444497511eca13248838f7300365d4c07794c308a23da47ba821923fd5d4e033922d246a3d844618f62aea33ddc29d974b022213047b584610932472c42b821d020e490c2a8864f29ea094aba7c4611ed55d36a40974b8b725d2c7ac9245843a4912ba5c5bf2e8d) (q (ReplayFast.packedGroup 6 0x5d8a061c0c3062a032601782a481870c540118029005e00447b08319063e3d947b180c901861a9416e40c39eea3d8418f8f63064e3ddc3598f6f0d360c947b480c308063d6c1f883191eca0044014831501925d84791802320ea3d7491b8f7101a2047c307908d0f561ec48ed884709ae1354004846527523db425388c51ee5030e7b083191eca0044014831501925d8479183251ed2008c83a8f5d01e248dc7b8831f1ec60c9c7bb80d1018600c40178e9b05c644b43588359087a0dc4a8e977f1eea04ccba58f5911fa3db2064cf61064e3ddc2a38f6f0a923db42328f75004648dc7b8831f1ec60c647b283251ed2034406680cb01920c5408f802f0dca0b7417182fb07e2100c7af8f5b04b2183c84687ab0f621d6c446803d0c923c8c32b91baa46f0c9c7bb80110a8648dabbfc7430d621c7abadc7450e261adaba7c8890c995d2622683ecae8f151c35793caae5708648e4839d1ed15b3679186510a5e25142548f6b1aa646043b48773110e2174323911b0c1a13cc2f15181842e084c10c8f591eb63da4b6681a723023d9ab66c03f272f194429792caa46700440bc45cd80be19442978945111e214c88d923309e611bc2a285e30c1a49fca7b44d382f23d62135c4d31d363dd4135826d0b9a3dcc3288f7704d23d8c19180850a62251425484b71ed63c8c02f96cd272e162c8b685d91eb24e8c10b91771aa55b36298854b1ede41bc919869d08c65b32269c03309465a8cba585291ede3ddc7ba84d31ec209a47b1869d096612dc2548f731e463dac9d4865108c65b3488d44d39eea14a426950fd841a43f2269c4b3096e12a47b98f231ed64ea43288463007e446c97a8855056221047af84d304c61a747b15359864e171c3499358ae370854030894503125c6cba3876923b61e54b9581690b72002cb5a8f772e463db4296972faeba5cbaba3c94500e95c6e01e9715a7ba3d7ab5ac531065220daafecf6929bb08647ba53e1810a251415b838722fa1f449488f74a72b0ad497b530391b63dd2919c9450a963dbc837852b0a99478e19e816d1eba019c00881132e921b8407851958662478a462c0fd0ebb068c03a449f8a7601941918085093e08641068f691eba1df419780111d36530a24fc9450a760194191808501a6223c3c591110ed220f424f86931ec24f74a788f5f070a00f403b93e11eb2171ca2c928a893f0214191853b00ca25148f691830f1620f4008875d2f1e127c7ac85b927c23d84b5a817c8efb10fc4a28451089a3d747b3820d232a1df23f9c3232bf914869f18f60882f148424c40118fe63dc4bb7801080fb354c7b540118fe63dc410294dd1eba48cc79180111ed208941118f59272a3dd403e84171ee616f40b5879f0887217446d4417a46622da03ec4431eda063498140118fe63dc44a2841724663c8c00894dd1eba01f47b08063040a2312a70c18d1ee500463f98f71128a110c7b6807d1ec2020c0648f5b0442088c7ac8f691eea00442de9303896a3dca919d4dd1eba1fcc7b8894500fa3d8491980830006002c7ad822104463d647b4818929c24c0a919c07d1ec25c547bb923306325dfa919d7151eee1fcc7b88945082e01f47b0820524660ad4bbf57158fe63dc44a284431eda01f47b08063040a5d3c193883723b65b5e6a99442a9bb1fcc7b88945082e01f47b0820502da087410d821f1e463d647ad93951ed2020c192838d246635b415a974f299f3d94915c6ef1eed25160808105128946ee0b68f5c882f110c7b68417209f12dc7914417a09e01f47b0832505320a547b4922b2f26105a827c4431eda413c8dd944389523daa8ddd78d00fa3d840318205007e354c8dd8769052e1e54447808300163d6c0b482211eb1413e221979691b300fc7b544438fe63dc42218f5904423d6c041820500fa3d84031821d1eba04141128f69118b0c9487e8f7488875dd422148b789923c8a221c7f31ee223147ae852d020a22dc79184432e8d23163f98f710a5a01f47b0816d0436087c7918f5b1eea3da408085c71189110e3f98f710a5a01f47b085bf08863d740b6821b043e3c8c7ad8f6902022312221c7f31ee20414221879f10ba533a221c18d00fa3d84b8d8443209d1fce3f984c71e451fce3f98f69043e0894111922b1eba3d649ca8f7501fa12e42578f6b1eda00fca7094a68fe74f04a218f59043a3d7407e82211eb6020c7ba807d1ec20ad403e8f61064a018c10286ed11b23ddcb8a87f2a887510cba794a58dda3ddaa21c07d1ec2510c15a93c0a88701f47b08205290e4f7e07f93c18df23d92915c21f044a3d740c48f58a3775e3403e8f6100c608148d580831eb6088411191baa44f4f5c17151bba44e3da2827c38d1ed12b1608180ff128b3d740b68f228887081411282231eb24e54a528f74882f087c11282231eba5e1c7ac41a581fe110418d96d7082e0b941738f6307e2251203ec07d158a089410e8f691eba48ac791904f073e3d9c22181a5237548ae562821d1eba03ac91581a12f223d9a915d3df158a08747ae80fd00be3dd41128f6900fa081407580730ee2476c3fc922b055643841308f631ebe5374bae8f650a7a14bc7bb86f11ee148ae562821d1eba08947b4807d073e3d9c22191bb945e2b1a8c5c03d2f112b168c591bb1589462e7ac816d1eba5e8482783852eb63d62562d18b1eee) (ReplayFast.packedGroup 6 0x3dd44578f6f211a14d48cd429f819201c47bb833b1ec20cdc7b1825d003a036c1988f65053e04bc7ad833d1ed20fd4098840f045a047c01797510da606e43d787e508311b4e00e80c901b601c47bb833b1ec20cc47b280c3220a3c8c0318ac5045a04bc7ad80830c1a1b4c3b587830a6614b47b78f71272a141446c46d3819201c47bb8331067a04c40978337081e3d6c7b48f6307ea007406d8f6506763d8414f975104ba00bc8e7841985960b94144429f856a5e02038c4190f9e032414f8f65065a3d84031812f1eb60cbc7b4832b1ec60fd412e8131081e08b404180c32f2a1e0c3698f6d0d2650dc4618f2300e22c2a369c0c9053e3d941968f6100c608b40978f5b0106030c20c97950f061ac64a29766883304bc7ad80c9053e3d941978f6906563d8c1fa832d1ec2097411680ef0186047c01891cf0f520b3c0dc869b0d3a18342788f6e853f03240778031005e0a7c7b084191eda128c0b982a6883304bc7ad80c9053e3d8419c8f6906663d8c1fa822d158a020c06186b11e46017c29d80d310461b4c7b3844108311b4e017839f054d1ac606480db25750a7e14f82b52e761924791429f958a08b40978f5b01063dd429e829f1e461554324c4b71ed915565628693287e5ce47af429f845a018c0978f5b0106030c41b91cb23da460c00885551eda1a4ca1b829f002a0e1425085b902f91556116812f1eb6020c0618785007e510a285c4af1ed908b609780cb8a163d6a064c12f1eb6142c0648f6d0c923dbc0978f5b0106030cb5185d3095212bc25b8f731eea3dac7b885cd1e4503262aa8f77045a00a40118011019603c407980c91ec204bc7ad80c30d2614ec35846498aaa3ddc11680290046004406580f101e603247b0812f1eb6030c29b86491eda1a4c358c6b11eba081cb5046b181e605b447f8f228c93032c01884a30aaa3ddc29b80290046004406580f101e603247b08063025e3d6c04180c30b723dd4109860f2e9e034a116c0290046032c1168f6901923d840978f5b0106030c3248f6d095212bc25b84b31ed63dc47918f73056a3d9483a8f5d040e17347ba46498052008c00880cb01e203cc1168f6901923d84031812f1eb6020c061811f006215547bb86932e7614ec7b2976120ea046c7918f5d1ee20adc1038f6701a647b487992b9234e222c7b783f10372183436c869b09e11556018812f026204cc0658029004600440788e9b01923d8446680f3045a3da40318f5b0106030c3a1871f1eea084c06988890aaa3dbc35788fc8aab084c30786ed0c9219547b840cb845a3da40648f6100c604bc7ad8131018600a406e85290d62032c2aa86d31eda1eb47bb92650a8e3dc47ba8f6f04264f2491d47ad9ec65cec7b288c31e460adc7b3840d25711b4e2aa80c91ec21ac40658f6304ba14a41168f6900c604bc7ad80830186047c2a285491eea3dbc7bb82130c1e1a743c587ad108e0fc446b97411e460adc15a8f6725723d922aac0c91ec21ac40658f63025e3d6c09986d31eda15142a48f750c4e3dbc7bb82130c1e1a742aa8c428da71f7c7b880c91ec21ac40658f630a52018c0978f5b0106030c3698f770a8e3dd47b782130c1e034c44492068da714a40978f5b01861b4a3efc6b101963d8c29480dd045a3da40648f61025e3d6c06180290a8249947b68f770da73dd4349821329251ac64a28f710d624f7c79146b1928a5cda065c12f1eb6032c285c2131ee9032e29480c91ec2018c0978f5b0106030c74d80d323da20dc3c591a71116472c42380cb1eee1ac42a28f6d0d261f7c2308f6b0a161a6c369450b823e00c401782e305ba0fc40dc860d09de1b2c28547df8a52126a358c12f1eb6020c061852901923d8403180d3234e047c0178f6f0aaa0b8c1f8908d1ee915567b785290106030c031878b108e1a6c2aa860f1ee9155629484d708ca118ca218f6c819714a408f802f0a92151c7b68f751ede183c8468465019508b60648f6100c604bc7ad80830262030c08f802f0822084411684d5108a469c35885290a92151c3c58f6d1eea3dbc423860f211a11941fa855509ad1ac611684d5025e3d6c04180c3042203247b08063006204c409988cd0f16211c42291a70822047c0178e9b1eea1f7c7b7860f211a0fd47b180d10d621a6c38f84d708ca3db42ec974a8fbf3d6c3ef88fd89e213ac31686208fbf018c34d86b30fbe3d8a466ce9b1eea14e429a8f6d1ede22beba5974716bd211611684d5025e3d6c10880c91ec2018c04180c301a61ec67ba852f0a725d9c7b644d5804600a400880f3128a03c42a18f70845b04bc7ad8211082203247b081310186047c0118029005e00447bb84d501e625140788f710a8214fc7b68f751ede1a4c307822d115e2114b4e88d50aab1a6c0688f62845b25147b88f750a7e3dbc30780c5234e22240da864903ae193c11691171eb913567bb812f1eb608440648f6100c6020c061979501a620dc44491cb09aa16e42aa907d1ed915562dc812f1eb6084401180290022174c7ba8f73119a47fc306860f1ee23dbc2aa85e289ab04bc7ad8083018608440648f6100c65e543c5884723da222c8c18f7509aa1a4c7b696a3095e3dbc2548f710c1e411c7b544d5882203247b08131025e030c01780112d3a1a6c0688f6321e20e140be42a18542005424d40d188120b8a065c4d707e2)))) (q (q (ReplayFast.packedGroup 6 0x48f47ac83f32ef1193692c8555842e0864bbd45218a421524135c26b0549148626a8011151d13c60c481a12e99135601480110236045c7b88f5d09aa5db40d084a11ecd1356a7893dd1ebe00f408b8f5d02363dc402f80f32efa12847b382bd00e6476c9f1976f1ec65d74bb8977a89430e141cf839b1eb25c6c7b44419856a0c6456280290022476c3e8807b0f364e8c207c38502ed0b3e5628550859714ec18e8ac505963d8c04282cf1ec25cec47f42cf9ee646a4a758f69073e3d649d185bf042a59d2165c31d158a0b2c9f1973b1ec10b2e47f8520853f4eec7ad422d86762a3a0dcc02900224a820b5c6c5062504de10693c880fb046c8ca402980fa3db414180291ee9030e36c88b680e3193c2a6402981863d84bb480c31ec200bc20c8f69026e01f47b6811f00e23d640b5928b2372030c7b0821700523d6c09a8061005e5d747b1833305561ccc1d9413780fa3db408f80711eb205ac94591b901863d8410b80612e5e00a47ad81371d362b147b2832d2d7905ae0618f61070a00bc15340c380e23d64061838d053e3da2061c16b1eca01f47b681b91eee1a4c11680711eb2085c2e380c3023e1ac4a2891d6853f05ac7b280711eb20e141c597491ecd08b603e8f6d00e23d6408f832b065e3d8c7b4838d081e4a2a0dcc16b1eca01c47ac821700fa3db42e380291eb6030c08f8011066213540dc91d7045a0e141c68f5d1ed2114408b843d0382092a0dcc0291eb600c40178085010e3d8c0dc8f6e845b05ac7b2833109aa01c47ac821700fa3db42e380c3023e46dc8eb8189071a3c8c8f18f6882d701c47ac821700fa3db42e380c3023e2b140b58f2302da3d7414f8f77045a5e848db422d805e02140438f631ede08b4150c6b32d890a7e56280711eb2085c03e8f6d0b8e030c349973b019108b60148f5b00fa3db40388f59023e0fc42018f69071a4a2c410931882d72b140388f59042e01f47b685c700523d6c0618031005e0ad406486931eee05ac04280871ec63dbc19b81b98a8e1acc17181cb09e105ae0388f590186085c9298f6700fa3db42e3811f236e475c0c48385071a3eda064d32f2d3e1282014c0c902d63ddc0388f59010601f47b680c3004600a4008833109aa06e40789761022e046c7918f5d1ee20624296916b1ee906e60b58f7700e23d64107808300fa3db403080c30a52151c3c58f6f1eea20f40dc40c982d63ddc0388f59041e020c03e8f6d00c2030c7b28ac505961e2c41e80c90a8e3dbc7ba81b988ca171c24c40c99eca2b140388f59041e030c041806105961e2c4468783239e08b47b081b907163d9c1c68f69070a03247ba829f1ec608b47b0825d00fa3db40388f590b8e05ac7bb820f018600c40088e9b0c9a192c306860f1ede13c4274869b0d520b3c1f8843d089e3d743a086570a0e3dc214fc07d1eda01c47ac816b1eee3d947ba85c7158a083c061808300c20b2c3c5888d00621934306860f1ede1acc27841b980fa3db41418f65158a0a7a064cac502d63ddc1168f6100e23d64107807d1eda030c08f803101de0cf419b8f691ec60e341fa80c9053e06e4299860d1ede1b9c278416b845a3d840388f59041e020c03e8f6d01861a4c29d87890f3a3d94562855505423c8c1c6816b1ed11e763c4807d1eda08b47b080711eb20cac1978f631ed209741c693591ee91e2603e8f6d045a3d8434980711eb2047c011802900221e743c480f3128a2b1435880f11ee23d941c6838b0a7e3da47b38f751ede113494188c08f1301c47ac822d1ec201f47b6853b041e030c04180610f110a8603e8f6d0a7601c47ac820f0186020c030878b107a47b48c1822d1ec21a4c150479d80fa3db429d822d1ec21a4c0388f59041e020c03080c3070a1ac48f6878b230620f415046b180fa3db40388f59023e008c014801101e625140788f710a7e3dd48fe8f6e845b00bc1168419958a52ec7b2422d859600bc116829e859701f41418f6c853f01f47b680711eb2020c107811f01865dd48eb41718a823dc20b5c32f066a3d947b18ac5056a524a03ed7671eea25140388f59042e14bc827803100fa128c2dc80711eb2030c08f817102d60a7c8db417180e2106203ec0711eb2030c08f85290a8a15047ba8f6f1ee2085c043894500fa46dc1658f5880fb15047b8894500e23d6403085291eea085c06185451ede021c447876900fa05942de8f73094e12d47b58d531e4501f60388f590186047c03e85290a8a15047ba8f6f1ee2085c043894523ae16f42598f7280fb01c435891110ede12dc791807d1ec205c47b28419158a5b5a0b8c02f297501f625b8f230d6244443b7879d2306030c3cd807d1eca03140b8407d80e212cc25493a300f91b6636c80768f370ad49ca86d9800e0a6a358c0711eb21ac4369c2171ee91ac60388f59023e05a4165c2cb1e46106625993a2859705b425a94e11eb905c60388f5900c2030c08f803105960cbc1958f691ec6085404281710d6220da207c79b21e10b2e0388f590186047c0118029002203c4bb080f3022e3c8c7ae8189041205a46b6829fa222000c5454171a37249fc0b8422d870a0a9a064c7af104a1f943d587d104ba0e34165829b068e49a2038c0c3023e00c474d812f026204cc7ad8083019208b40388f7706620cf419b833b1eca3da47b18f61158a0fd4031829f1eda) (q (ReplayFast.packedGroup 6 0xad4562805f005200444478837251e1da43e885b900f60a6c0b284d2836304f47b0825d010a14b41488f2302e20c6415a8ac500be00a400881b1106e4a3c3e885b90b8a0a6a0d8c52d05223c8c0b8813d1ec20c6415a8029002208547ac81b105361f5c8d18769272a00240bc85b925c906c610a8f59027a3d841c28387045904f609e833b1eee05c41358f7106663d8c04283391ed20c5456282911e4606c47af82cb0a622b141488f2329d60c7cba287850ee25d643fc8350863f098401b828a85970a447918171057e3d9c562813d06760ccc7b1833903623d7ca7583a10e8d09ae09e83331ec60cec7bb8171158a0a4479181b11ebe09ac15f8f67095e130c1658f6c84d70ccc7b1808506723da419d8f77062a2b141488f23095e12e47b68f6b0a7600fca6e8784836300f415d80770ee21fe40dc413d80d605c41488f23002204f47b891bf1ede09ac7b681b1050b0aecbc4426b827a5d9a0d8cf750a66021c09e8f7102e22b141488f230dda3ddc18e864d23161e1209ec1b11eda05c419f82911e4600449e98f5f007a0aecba287710ff25d5c152813d151d06e618b834c836309ac0088549151d05c61488f231eca06c49e08f7102e23d84196852082e34f047b88f65036201b4008849f02e214c42958f771ede0cc404780f082e33d949158f6502e20a147b1831f27823dc44a282911e46017c0dc8085106e1f448788385093e06c4036802900220e5c7b7808f01e20cbc250cf69071a49b21cbcf6502e20a147b1831f27823dc44a282911e46017c1cb81b9893e0a147b1825d05223c8c0dc82b71ece3d940d8806d02e2004406795fd065e113407886ef06c2023c7bb82e51ede1a743f3449f850a3d8c18f82911e4606e415b8f6727823dc44a28f65036205c402f85290a8a15247ba8f6f1eee0e5cb9582171eb10e5e34e808520c50a161488f2303720adc7b382b11ebe4f047b889451eca06c4036805f002248d425085450a92114c2268f751ede3ddc7ae8f69010e0c9c90441b9a7823dc44a28f65036201b40b8801103723d9c1cb9235050a14a42a285491ebe3dd47b78f7704b2021ca1c83272306127c8bf439783723d9c9e08f71128a3d940d8806d02e20a44791805f00223d8c042831f238e1f448c1839712c203c429491ed1eea127eb95934d1eb10e5e7b18085128a0a44791805f06620cbc7bb8f692bfa5ad20dcd3c11ee23d940d8806d02e20a44791801103723d7c1428f63238e1f3c8e78397093e3dbc04780f106620cbc7bb8f690a624f8224fc1b91ebe0a147b18f6502e2471c3e791cf072e4f047b881b100da0a4479180110a564f847b4832f12c203c21cbc25d063e02149e08f711eca06c41488f2300be03bc29485450a924f847ba8f6f1eee3da43f9877d24150a169e08f711eca06c403682911e46004491a904b0a8a3dac7b7803f24f106e69e08f711eca06c4036817105223c8c00881b90ed2468cbbb94391ec63ddc2a4923483730a448838f2283631be40dc8f6d02e20a4479180111ee2251429682851ede48848e5885703623d8c046922d1ec21bbc2a78f7727520c9c1cb904b05623d7a0d8cf6d02e20a447918f71050a3dbc910883b23061aa40d88f61063e43c48e3849f21e60e1415b8f59045b47247b341b18d520b147b6817105223c8c7b882851ede488441a88410372004403594bd065a245c116922d0d7e4dfc7bb808b06461a7446a8f5b21e606c44f446a9850a3dbc7b68f71037200443548f61065a2a3a354c17105223c8c9108835239e097418f90f30dde3ddcafe87f3065e482a2e2c385071a1f2a24fc52d05223c8c4a2805f063e50f415b8f67089a3da4afe838d2eba1f44878428583720044047922d1ec23dc47b682911e461bbc7bb8327072e0ac47af849f06b60a1489f449f8dde3ddc7b882911e460c9c1cb82b11ebe127c250c32b289906e67b685c50e7e06e437786f91eee3dc4250967d1ec112861488f23064e0e5c1588f5f05f6127e24f8f62872f0a44791894511fd06e60b8852905223c8c3778f770df23dc44a284a10eae4c7ca1b8f6127ba3d7c01e839703723dd2250c2911e461be47b889452ade14a402f802900221aa47b093dd1ebe0af47b38453089a3d747b484a104164384bb68f631e6a476cbae46a985223c8c2948327056e3d9c2298f5d1eea236c36b885a8b8b3a6c96341b98b8e06e47ac41718dde3ddc0b88f610d2617147b6469faeda3d72324c6510b9b4b24ba245c582e23d843778f77064e004403684af1ee2173491a8f631eea02142e245cd8a8a3dd47b780870b8b12a47b584b31ee60a4479191810b9905c6b9993e31ec600443778f77065a2a3c0b88f6d05223c8c24fc49f1ee905c619682911e4614840b845c1a2da0a921a6c2e706990a46148973687e700a491942919ab219220b6d1cb25421262061cf6d1ec2030c7af82911eee5cc46ac8f2281870c6403289450a5200a400897351eee151c7b78f75010e11940b691ed111e20dc8c1876923961264bb585bb070a030c7b9416d8052004410682171eba3d640b681b91e46520441d883d23061dcc20786d885230cfc07780112e0e5a2c791413d9eee151c7b78f7508ca021c12b8065128a14a40148011052209841348f5f1ec60c5c173864d23da20dc09e87e523964e3424c849b0d3e5dac2e285c10b8e) (ReplayFast.packedGroup 6 0x45c7ae8209001703cc1488f2300be223c3b4807a801301cc0648f59018603cc1488f2300be0ad415882b71eca3d7c7b3811b022e11347b88f5d03120824005888f106e1da48e58d5301963dac00480051ada0a5c45a82ca801703247ac80c3022e3d7410482911e46062404280832e7e002a065c0c301e60a4403a8f2280e703247ac80c301e60a44791805f1ed208540398f65022e3d740c480cb1ec20e3496d813d1ebd032e03981691ec901ce06582911e4601cc15d82b503623d7c1308f6080e7030c07982911e46017c0648f591ed2085403988370fa2223c3b481a11ec20e343cd41a181960a4479181a1007a3d7c0d2c2610186036c15541a1819603247ac8f69042a0a44791805f018603cc039888f0ed2036c014801123565db47ae94fb034a3d7a039c0cb1ed203247ac80c301b6035c0148085010e000c0068f631ede06847af82632a763dac0d880730ed2468c11694fb1ec108b61c6829a8363030c06d82911e460ad41558f6080e7030c07982911e4600a4008825d00e64c7434f41a1819603247ac8f6905223c8c15d81a11ec20e344a441a1af0a032e7b480cb03423d820d2d19701850686bc5838501923d6410a80c301e6036c1488f2300be223c41b87690f7e46e40d2816903423d947b5828504b906960648f59042a030c07982911e46017c01480111ee24c7408d8f5d1eca477c2228d631eb65d7c8ec41a181923d6410a82911e46017c06180f3111e1da41c280d701aa00a474d854b02d23d9408e87991ece0e641d081a1232e3d7a0d0c261272505a611680c281970e140648f591ed2085406180f305223c8c02f80cb290e4b6c15a8f5f1eca04f6005888f1ada1da400280748017030c0648f5901e60a44791808500163d8c0b4904b22223dac3b78d5281970e140648f591ed2085406180f305223c8c9d181891eba4c7408b8f65056a032c7b584a71eda06c4001800d23124e52065c03f04ba1e143b4800d23460a6a064c0c301e60a44791805f005200441f985b90192045c7ae813d233a0b3c065976d0342068c2788f671ee63d841ce85d31ed23db4105832529d1032e1358f61034a0b3c09e80c30192045c7ae80f305223c8c02f8295056e3d9c1ce8f6904160c94447808501963d8a167c0c32ee60322065c26b1ec20a44791829505623d7c06180c901e6412c7b58d530ee62174065429584d63d840d28385027a207406180c9022e3d7414a843f059e0fc418f8f6904160c9420e431f873a06ec7b342cf84d63d8409e91a3034a0e148be8f63110e030c06481171eba046c7b883f30b7203cc1488f23276a3d7c96d9773019a3dd414cc6570c950a561358f61027a468c0d2838522fa3d8c1f987350186032408b8f5d02363dc406d82911e463a6c5638359052a58f4b5b82570b9e0a6c7b980cd23890a561358f61034a0e1409e881d0186032408b8f5d07e2107c7b4820b150909ae06180c9045b0a4426a8f22834b032406182911e46069406180c9022e3d741f9822d1eda3dd4106811b1ee214bc2e98f730cba0a4479194d3027a03cc02f826b189235f41fd8293111d09ae06180c9022e3d7408d8f7107e608b47b685d31ee61974a698f75027a16e407982911e46017cb668f6f026e0a5414c8c08845b04f48ce80c907e616e483e922a834b13547b0413d90a6032e06180c9022e3d7408d93031ee103261f980c91eda3dd42e98f7305223c8c7b2813d1ec2030c079841910ae032c7b881718a5e19442a840cb8a1603267b2813d1ec20c641488f23056a0fcc2dc80c90ed246748d1817101960a7400a849c82e30fcc2dc80c90ed246747b2813d1ec20c641488f23056a468c01480111ee214b424c8015081e0a6a064c029002205dc7b2813d1ec20fcc2dc83851eea0c641488f23056a030c29c80c9041a3d7498e97450f36002497287d68193030c07982911e46017c06480cb034a3dc209ecf6507e616e406180f301aa0a44791805f005200440bb873507520e7c1d38f691ece0c6c15f813d1eda05c43b48f5309e23dd47ae85390aaa4c740d2d28f00065d120b8cf65103a00440148177073e3d9c1d48f6908820c6c1c28f750aaa106a09ec2911e463d94008802902ee0e7c7b382bf07523da41d383f30e6a0e1406180f301b603542e98f731eea069c2aa8f530ed220740d29788818709ac09e83f304d6030c09ec6d31eb1030e1168f710f62030c7b6813d1ec205c41488f230ba63dcc7ba86510832215c167426b845a3dc43d880c31eda01b40b8813d1ec20c641488f23056a2b14014801104d63d8c18f8f6b007e09743c28769010e00348d18f6f053615141c2939909410c7e06182cb89523db2135c7b102e204f47b0831905223c8c562805f010a20dc1488f2302e204f47b082b5045a3dc48ed825d1ed6030c7b684a70831097601f9744845b030c2854161870a00a4008816124d9058e01480110b72058c26940cb8d265292061c0c31ee205c409e8f6106320a4479182b5158a23fca5240c3892a05c409e8f6106320a4479182b5158a0044b9880c30a5a3ddc0658f63011a0cdc07880691eb21b4c46e81b180be223c41b8785251e1da43e8800700f6059414d40cb827a3d841488f2302e20ad4b988f77092a030c0d88f69067a08b43698f5925aa022c065422d827a3d8412e80850a5a0a4479181710632))) (q (ReplayFast.packedGroup 6 0x11fc3d895588f9734dc3e586071a321c9c57886091a1a179c2b58d33097a2ff469783e30cea1ce4464889310c224fc9f88cff18da403c4888b7a8f9715ac334896f0c6218d43148cff1a1a2dec69085771a6634bc33a847f127e226443385a102822bc23e0c6332b911ec69f988648f5f0e4c93d47ad828e07823d0c687284e1dc23ced0b71f660ba486143af875e05da3a6c79d0c46187c11187150e991afe07886e50d7e1e7639f975a8d7f188c30f92f90e2a1c64ab095370e9a4e1c35f4799a58659ca3c9d58b09ce41ec07847918e6657e23c7c6370b5d1e2633490fb0cd51df60b2833a8ee30d9c1c045c187660ed419c85c08edb413480f81891e891d5e26790930d411c2633a893e8db31b0c87b46d786d222ea369c4950bc11ac6296854e8d530114241883101391a7e14088930ffe067e0cf86868d3b17a4aac4689850e0a2c3649204871b417c83f838d203119360a785ab2af5082610482348c970654ad145c5827e05145cc4555a0721a0c89c801f02a114a633a872b0e1114861b38d4a8a17045cb3f44f1ace24b4a26ac61f03a5134e06d92b48943042c05c40cf8db653d2062c5fd10e221d48ce87c30932033c0628234893f14e432985bb0932050c2fe449d8f261d22248c8350ed6126406280748883178c265841d8a7e13a220dd26323ba231220cc19925261f04943440f82461e3a1f9c535273d0f96ba2852d28dd0eae0ff805303f90ea602c80550401094606a80df04a10e9e23f961a87471a8c9fa83f687431b2446343998252073a1cbc129070f086c0e7435182160d3602980b4867704fc1e081a90f42508a199c27f1f810c7e162830e860357cc84a8d2a85df1b0ca4142cf8e164402134c27f04d20e0a165c4e1256d0aae3648a24853f263c343429d8d8a0b64188429badaa1d020dcc1b90e710a5636390ea852311fc7a842858db61d1a141c6df254509ae24894ae84d3509c34442618fb24fba12cc27f129508b63658312842b10a496941b98e4a1ca46ba8a2f0ea237b20d8c1b1175604fc68241b1828205145b94193a96a064c2fc85fb1c410696b858b28832752d40c98e4e8343158412a4193a96a17dc713418b84365b7a0b7c16f16862cb42f48b36805359b4014818b1f760674799418b8322061c796416f82de5954592416f8bea4ee20b5c35b08a905a60c58f3882c70d9c14096f9059229940ee838082c30bbc92d837c8297122cb61413d8f22052a08ec5eb2ab1032e0d59342819311ec13a93ac818f17cc39c40c38d8a0b6435e407789c24b12039c6cb12d900a6a5b8193034e3c9a008c52f0432223a006c33d276d002e0aa9454801304a498b4007820a4b62002c291000e001406180091eca047418e94a4801300240b48f608013001418c8327299d001e00280c305223c8c08b8f6506323d8400480050186045c7b2831b1ed20c5c7b183191ec203340648f5905223c8c0038f6d00161da4bba816e8017030c1488f23022e3d94002831b1ed20c647b080c91eb203cc03d9197031e5d92003c00506363da418b8f6306323d8406680c91eb2030c07980dd01aa0a4479180291d3643841cd83a307563d9cb0a818f0b723d4c0b78768800b030c00280072ede4c72003c291000e030c08e80050506142a004c00b2e59001e0029773018500161488f2300e6001c7b0800500120e6c7b382bf057a5c547b240098186036c1544005800e3d8403980c91eb20a447918005031e06247b38f5d073649c2002c00503421dc43fc80c91eb2083c7ad8073000e3d8400480cb1eca002c7af800d1ec609a4201938502d64f3a006c0c301e606e2005c0c301b64f4a002c073000e3d8400480c91eb2030c07982911e46017c8d58005007a35b47af83850349002601480111d36021404380831ec63dbc7ad826908064e149e7916f0d8a186c3a0400780e603247ac80c301e6036c1488f230052004400480071ebe096400587690ede1f748d187c505360e141c58f67001a04f47b291f51ec601dc21f844f1eba08248ec918d03ae020c14f407785223c8c00880071ebe096406180f301b601cc004800b0ed2468c14d8385001a1f7409e8f6523ea3d8c14e80c91eb2031c9c38d77041e3d6a006c0c91eb2001c7af82590012002c3b491a305360e2c7b38073018603cc1488f2300be06240b08f5d111e113c006400b800e3d7c1488f23007a002406180f300ed001e00480c91eb2030c06b82911e4600a400581891eba4c740d8876904ba3dac00387d70fa220f40b18085010e3d8cb8e8f6e82c70a4479180c301923d640c48f5d263a09747b593a301e6017c41b8163094e3db49469744800f002406180c91eb20a44791800b03123d7498e81b10ed2001c039818f1ece113c1f2400785223c8c0039744836301cc1488f2301923d64005818f1ece06247ae844f0012030c079805f00523a6c8d1800d111e0584107829b22fa3d6c12b8f6327764e140f683010e8100360428083001a3d8c7ad94a90535002e00480c301e604f47b2800b087e1db400481a08017002403980c91eb2031c369800a8343030c079829100f63c8a005c0090016030a063c0c91eb2030c07982911e46021404180c71ec63d6ca5487d4827b002403980c91eb2030c07982911e46045c7ae820924a61f547b38385089a032c04280832e79032e0648f590186) (q (ReplayFast.packedGroup 6 0x3a943a0494393d6250c4e747df949e13f42f38a9f0fbe181c53089bd224d1f7e2f387df137b219444b9473152d1f7e52787df295629845018a748fbf295c89344fd952e2a7c3ef80e713f2293c036806709fa132c23d94731132226c433880713f2293c48489bd136913f64b2867501ca01b403580670a96158c25c86ed0df228cca7a893f08fe273c44c8297109e219c8588f472166426c28184fd0d3a14cc232849901fe00e42fb931293f31f7c4fc8e3c8fbf1f7c9d08a60927317b489347df81ca28bc4e7856b01ca1f7449c80690046006487d8a4f1212054c0a087de942f18a495e491d943a2884843891c941b18ac9a440e587de03924fcc60528bd27ce8d187692729270e2968498937b05144e1837e851302c411640e585121d440728289136a0f444b240e5851203943a8890881cb0a24036806900ce008c00c80e50b2a055c01494530c0e1d444da8a61028a3eec7fa85c71ff903961448751149e0394461c6050c1238f2072c9b501ca035c035806900ce008c0b4802928be094c125813b03d229844de89cf1186250c3c8969713d60d8c53a91eb152e15ec4038529153d26f6034806d02ca409481485bb205526662fc85f3147125364fc908285670acc79e4289941a285c1f7806d00d60a244a689bd13e626641ec8a11a106417c4fcc693211527cea35894c93ab15ac37d49bd8032555a33ec47f0f610a2650b872507de01b40358069051226f4461899912861b6c4ea8a11267a0d9c33c89f9147e43dc50b856b21f627cc2ba88bb119219f439c50fb8c62540287bca170bce17bc2f580e713e6281e2b588ed8c6219a2144c6db142219e436683ef003200944a682972c461bbc37488ed113e281c4d482888cfb0f644a6467b8cf619f2879c6312c3d43c6121954c82c7224444d88110fe2201c0b150c38e3e1014b5b50c18a8e1d1285fc3351a6542de26690dea12b0da41b38cd2a11b18e42db504f8e66413a843c1412ca141f690f8394a0c710ec969504f802e10cc1424989931232bc2f58ca4a09713dc4594ba99cd60b246d94b3f967e2ea2820d3110ec618cc9064fc1811651fa7dec73d0cd13e9e7de8fb1020e3e9a7dec0f901f642fa7dbc7f105e13ece04c8004882f59d400784169f0b02040438f8495f3195c57c4f7f8a5613dc2a691f1013d207e30486310b6d05be0c9816e836f08448da83f5103e1ea40db4f778af63742605c5930b2200d21e2c3c51b0a302c1ef8d4e878b3ddc62883c51bfd3dde1e683c91841305e3a88c1695cb064c5724f758bd617d461b4f738a6215427b8c7490cd61f5c3344f6f8186151c9a54f6d8ae21bea7b5c6c50d020b5c35c4f6985b2491a540c54715013d9e686932125f53d9604192389ec700f415892f49e6316f40924af98a56041409b926e8803088c2008f3091bf459c39c438b81d2237a1c4c38b07112bde57b8f6315fe17ac57c4f638bda17e46b74af795ee35742f98d648f0314c43c04f6183f6080c31796329ebf444c0924f5d810a0c5c41b4c05981230342fa8c049eb70d1c13e829e9eb3148ca5c851c9e6709fcaf38f328eaf15ec0d787569ea70374076824a9ea3151ca074f399f3619c2799c3d128f511260d791eb0ffa201440887bb23d211248b44f2799da2db40d78cda87f3532c8b183f89e4709fc60f4eb3843e4b4a74dd565006a1a045394e27a10e430415690a88f6703ec3d94e218a8e13a26bbc21f093934e6044830a82b300c40108158999306bc3d6d68122821eb2591ccc916fe051c69c4aeb8106183c29a94f6836306c4591814715d51ece27b87b28f6f160c9b747b38a56470230ac1e10f6e1ecc400914f0c2a0dfa6bad67b1c59251e4a391609adb35b4b848141027e343a6b6cb2d157a051c57943f988260fe22e0c71b0b81358e7989143039909661b382589ab30d9c4a54325815e0542190c3250642425a6a9d0230c3d352ea0183809a6f1b6c9114d338e2e1c4438e922689ab135431248dd840e23723ebc1190fad222e36c888a8c97081c325441b807e106a697c0852db134a631495829a431b04a824a7b805e29ea68cc4f524850b3e31982ce9a1b14b49524cff8c52504a67ac0f52d5931b61ad969a988700e4b634bfd830e53325d5c5bb29192e6636092aa96f71b24b1b4b5f8c66410246fc62b11bd0d460f98350872f07a41cb4b298e624b7a592c0811efd2c2e2c196ca83ab08840ea4513821e144a578c4352cf12b1631a9336951f0dc4af24a8b8d825762542c6c918e529ee00e910e944b10aca8749e98c524a524c7c6c12cb125b6ad895ba92c30f0c67a4949a93658e24a2c2870516098cb69491782164ca247fc10b295923f602c916491bb03dc75948d982a2055402d91b2824b083c09248d78a6a13d432b9047101a446a46ac6330ce1233619b86b32681230e38a94e491830ce415447b18cea17ac3d848b78c56536ca7c88de916b18bc53d48af8d924b9a1e3c3c708262072445d4c9002d211e208915c8eab1c54ab0467d8cea19f43aa48458486117241dc72d2db51f2e3e593d51a5120c68d08e24904b1b241ad86892c6d208e31c896a8f631ec489348218356189240ec36922b91fe61d9952508111fce399908f06da10cca9347e78c6a45223efc1650bda3ef23eec6352e511f6633a96228faf150c00647898f124dba3eac6750f9f) (ReplayFast.packedGroup 6 0x17d45934a61891229825fcd1ef17f1459621d9142a2c7007405b5157847a18bc0df8a1ea2a7162c83d44d58b0a18ac26a81290c4945363a78b3ea2932f845fa51438aba15bc0784c9b993638ba616cc2d0bde30ba218c43901e110be217843101e10ec61d883b5085e4b52052c62d2946187c0528c0a87670db41d98408a1370c3484d830ea063157c07845b1a06216c2574d14d0ce12b9e5748ae70be6340a574c5eb0bf22ba23d7c5850f5d3d1e2ad8f4701e1405680a91ea8bb318a42ec513f8be617ac59351398c6a19aa896c61f19fe53fc27184e72ad5449e1b6908f086658ec1dc47af8e421eba889c31b0021443e09383b4a1ef18dc28e4a8f951e57e26a5c575028e352c2cf50e5aa164a6286ac5772c9a47aa864c22711a91e262c186310f111ede30187b68f135074301878891ab159446a50c7816218ec0ff50b3861e099c84dc05505153e86a068fa112290cee114833aa1270d7c8ab50838cee205440b88950fda229c3458a6509f21a9a410c4cd104141d631890618e424af25e6c2811799414e16494fc8efb15ec3be504586ca5192815c4cf0af606bc8a98618804f22bc3908639004d40a64da838aa04b17cc393813f18fd29e653c86188efb424ca0645f1845617c43be501ba43e207280ac1af2c09404e522830aa01f2244450962ca01b15ecb924e9b9d361d12803c2c926693fce10e817c9fc70d9cb124fcb88a21d227d7cfcb1f573ebc27b84f51f553ebe86384fb1f5d3f2e7d890d309f243221c4c429208a2a42100c38904013f0622c8fb788ba10a41f54f87a2de07fa7b8c2232b7d3d6e1af8f5a89e32ca42784f63884a56f422c94bf047a3d6e536874a9e8f09243384f3d821a02e2797c0991eb5006600c8fc0981700646054e9b80323dc2743c0191d3523f600c88fc8f2700643c947d780321f5a3ccc0190f31193600c864c8507006414144f1803213c271ec019237d38a600c953a80fb006403e400d803200326eec01920252b1600c9672953f00648724a9780325c621a9c01906a52a4600c967095070064b3b4a75803246f2536c0191521299e00c8a6694d3006486a4a618032418252dc019271d159e00c8566927b006449e4a598032559252bc0192c91295600c9052949f0064adb49af803226ba513c019144d292600c90748d4b00643524a4580324cb2515c019145528fe00c8ac49477006489f40f1803203c22adc0190ab500d600c803494731b34208930894671b6c9a587130e89288e44f9622944318d4a6092bd02cd287621992d287a726c41e99496876758ec1d946e78dce4d2a36cd1010db231da501d6971c52188a3a6c5750bd256b235fc8672ca10e4600c86c70db61aec27082cb072209c43a682d30d4a455c35f42718d8e1b6c27082cb05de09c43898335050927e6a6f80b9021a1bea4f5c62f11c10e4600c80ef01ba03b41c849cf80321ccc3a4843b271d26d636d87450d5e1f8c38a873317324e1cb4b499983564db24bfc39d2d2125f697c862292f74d5c6ee4965900e14a247cd42727e1237e1e188de8a0f00649fc835b0d8e1b6c4a986fb0e8215a42ac85072ce223e435b4955a9921c2cb81828912e2098c4aa895785c65b1419a874692ab53244a9c70b12871b6c3a2492f94ca2a0c99a4927858a1ae248ec91d27dd249636580b1062124767db889a86c30d8408681fe921346841874903899e270247cc713050923de39888f6908b00643a4842d2ce60d4c42248f7899e11fcb0089c091e71c54961847491e302ec4ae80530b69239638e8c8a80ef18b427080772386188a357c6290e321c4c30f86af0e89238636d86c12bb5230e373871e8fbf0dd40a846e78032497a2ecc019283e3dc43a244fd8c5a1fd21c8c4e70d7d0e3621a86e70e8d0a6eab0870b0e2a10943a58a872ada072c0e486290c3e0a6c36397428713573c10142558d8e095217cc35103e605440aa812d101d0a4e20181d081cf176425140e588a25d5206bc12702f101b6af0817880d70e341c49015203501a6230848280cf0ab47434027a57a005a012c369052610541c8401991ca0062011c09905f100663ef84fd0e9e039c2b5801921e6273401180270e4e1ce4464889310c2019c0348a4512a629249bc8275004a4fc44bd402581ca0094636847724ce483a034c02301ca45843e094ff004601a4aac891d11e101a6497890280cf21844498a6d1476255c47c8a69224e4d5c84393f108f6288c493900f12fd009e87980230ad628e447b8a5b14aa01a439284bd0e7229644aa88c9112621849ab93f12c4e28844be900f1249006627e874f01ce15ac3ef801921f6008e4cc88f70bd623ca00cc4fd0e9e230c07380e5048e00642b580d700da019c01384cb0cc628bc48480b5004600640a9806b00ce0094470828b07d63ff40028fcf1fe63fe47ef8f2d09f614bc7b14909804600640a986c711c20fac7568740804f039c011801902a615ac036806b00ce009c01284bd092613cc470828b1e5e401c7f1900d1fb614b47b148c389fa1d3c65680e680d343cc0348067004600647e58f870c6a054a3efc4fd0e9e039c30393a089fb13f446187df01ce293c27e85e712ca29844848a0314ea26d40a29603128e250a4b2c7df09fa16e430547df8fbe293c00c80251212259454b847f146618cc363948f136a0a2c0a2827f137b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224047851e9b8347ec1da4c8d991a375269dcdc10be62c3a648ce0d0bd6381a646c5eb1bc1280e89f87330c5255a43a2897d0a8e13ac501803103992e9644988a3148658241c74b9b8e4a1c9c6f14b1589162832588cdc508fe374a324c52f0c912bd68f28d3a95c718a43354ad58e061682559c5eb12f52aae3638aab15630234044831095571b1c3988b292392561c352972701e1265e316930e924b1b249fe4737a55a1a94b7780f084ab23548d782548c9b1c5cb62864d0e8d17668fe8d030bde341a23ec7890e3d0f3e5d28dce829709d44a54049829601244cb41f18ac223b2024c14b009217e40f883cf009217ec3a8814b1e9e37da1e7c0490be648b40a5c14b124a052c02485f9079e1d446a343cf809217ec2f9814b0ea235247a78d4c82971d441e7814b15aa012458b873715610f3e3a88aab009217e42fd8dd31b860f3c2f392230e622ca4b4985d912de11f2555c75115562c5c559873700912ace555814b15aa2ac69a28ae295571d4402485f3079e052c5558f4f19d632349a28de0955701242fd83cf02963244838934519dd27de23f8902916f2ac42f58ab288fb0fb4276847c8297052c45b45978b2e290a45bc75115c62b1cb768b16829701240a587510bf233a460c96ed1ba9052e905814a84f31c84999414b809217e4aa980490bf617cc1f4915913ee179c3a8824f1bbe052c6e288b7165237a427684cf20ae09e455549f78ea227dc4778049115e2c446e185f523862c524fbc0490bf217ec4578dc313ee470c6e9427999de5bb46f94049809209e4b3749978ea22c6213cc751009237f40248c2304f21ca439c88c90ffe1f2c4b6c27f2ba524963a88af4809301248ac87511a9e300c665827f27de226c44b8807119e17161be87010e7109e64b682788af353c4b4986fa88fb30646eb8dd1052e429213cc3cd2cb901263a8872922b21ce446488a310c21ffc44983ed124a421c99f93ef14862e6c02485b9244205542e28bed16da2b8c4cb8ce904f2050423e859f1ff615e426184b30eb23fe47fa88351385488639487391192224c3ff92210d924bac91e5087a4662c5a5cdc72922b21ce446487ff124a2e6c430889327de48ec84385c584fe508c2e28ac6a10f2db4571908719d148ee39491590e72232444987ff24421c8491d8631266548ee39491590e7223243ff923c924b1ca48ac87391192224c3ff9221124a1ca439c88c911261ffc910923d0c0e5aa4a605221a4423084649936719e148869f78bd997b23ca413e8c5c924b1ca48ac87391192228c43087ff112648f44928b17115e4882492c6c90cee4fbc521827508f62494975923b04fe508c60c8145158d48f63a7954720e2307c13f95a0a47733ac673811d19d148869108de0a4731d446a7523788c20f92759d2d30cda3acc93a49998c5a26626e8cdbf099e37428e1c635238548d67a79070a46733c485f8b9ea45b1d446f2522b89a62912910cdd52d1a33c2903c74f1a492e6e5898ceb217e2e6a24bc6790d9e125c34a413982f605f40988138957303d455c51c38e62481a8c6c6292385424e36390929ee71cc474d4389884a0e2236cc63b0db12d660838f72853314bc14c4237820a08da3c4c7172319169e5ac8788865b169c19650bf87825092149c223052509562b2825494f700c453d4f8581063e12326c3ff217d16962d2864ca43f0194947433387b20cca324c1010c911e0618e8780847703f411d4af181d62bc255cc045259d1e4e2c58792881f0674207479b86321e6a003c20d000d0a6610682988fef040c3fb48e38d8a238a11bc20d046d24964928ab9274936763a88ce696072c0c2f585f916092c0e58185f31b39482e36492ea89ab135427580ed02b6511a8c6c71d231a5a5a249c05b09253dde2f9857b2915373e7bb8dce9aef35dc3a44cb7848e18d498a812903fd0dce65b8372a2af03648ab520986d25bda182c3052701481e3038e9a9a5318248d9936b0b0a34a48cd848909d5359e5fb85f517e135766ae8d671abd35762fa85ef1ab947fe0a39650a3fb17d48fac5eb1a2547c6b418458864b150c3a2414b891618dc365880f02964dac2c38589064a54a28f7c605246147b624780590b6d360e39487251b05359e2f58d66a3c70c9c87e51df839218928eec0e90c45476633c93f68dd710b411e86eb08b1475e59484f101b2090c52a46eb8dd61d2a64dd5971935472621b92d29c9738c435f8e4a9ad71c946b54d0babae342a593cfed164d471ea158be9079e2b028e2d1530b16070cab151c3848219b28dfc059006946f66d385f3160d46ee3a78b86a0a70da48294d6b8e4e1ca46b551b5abf614028d5c6c7118d46a61ad8f629aa718a46a95169a2d20c326a9c7131aa5468e085830ea32b10448ca519b89aa4d6a8cbc6cb25d946561f58a4aa31b10043a4518b82aa00125afd2d316be2a423f3c7e724d64c5235fd681028e1afc40243c9aa7233541e48cf09aa71c646a98744a3131c9c39287511bc5460e3a8874f19214606ba58744a2ff04341a642a5a7c60a928bed5a502a545b602a8059040526064c0958e9eeb10e43719400865b04b42c642a5854a0cb41864c2d9eea30b25acc5830c062d628b5c74f16a5367e6ce85ef1b3d45a6520830e8ab315a42ac80f0a2cf19e4309513f8e6610ec3a44e23a27e5c047114b27967a) (ReplayFast.packedGroup 6 0x4964acf4b8999361ce446487ff0e9e4d5a5bbc09924b92d565178b5496c70fac52a4b55975e32446c18b7716c62f946098c27189e2d541b382c917123d3c61c902b1a5231025c4cb55186231a435f8c3896c7360c6568b9318d22e245b18c7f1c46267a63fccb10d7e329a634d3170bce248463f4b93990e34fc5c9899f0bce4c5a5bbcbaf192231a467d8b770f96335467182c906d234b47a78d15205634a468f4d2d975e32446718cd506d21f2c69686791b06342464e8d151ac3181c98b4c9d8bd615d4a454c91884a56f45178c911eb603b41f58e8299230facb744baf819e1b6c360922313f2471c91e92eb17262ebc5aa8c390d7e30c25d7cb8904da2eba5c4cb891ac21afc6b44baf96c6368464e8c91133d2d8e5b18baf176e17ac4cf4da19b421afc653930f1c6d3686658930f1ca12e4e5c98da11b5249a62f5931ea47b1b0497580cf0db6488cae28d151a1217ac39c88c910c22484b28512d934618d4896923c91c73a5c77b82bb1db10a7616c88e3053a49a400e8021141a3dbc38d955d14b93dbe0618f6f09d1445ea38816b222e042c51352a38e424d622f7d2a30bde17ec59a4abb957617cc5dc53598d8a4dc29abcb3f1a4a574c6bd53498cea0cca885cabf16962f4c8858bd496f3224c13e869f27e22de47c94e2788aa230471384c911d54d1613f90449d073a0c22b824114754d0e26488eb05520ce422a437786ee4552982c56b0c524c128c4d1890e713dfe07d8f7e9517014c545533d8e9e584299bcce71e4e57d4676532f8aea2712996c1b11569466e3998284a2c723cc35b45c18e32170226ad19b26b646cc23484d4840318e400e814f040132de8b18cb6943f091c31a8a1e9f0f33f45064cb7848e18d465b8f8688bb245c22e5321897a5aea512ca2505bd3e3e14b8f8ea63f051c37fc6ff2a3e1ce298ec55f034d4c0e1ad8b7b26224c0a98cc411241d4c5e96992232bfe2ca44878ffb071215c43375313828e5934b47530f852e09ec04c8f8ea6070fac47552f98e9e31ea4cfc729133e4d9a978c74f18cd471e21287e295c31d3c5fb43e3a38e0f341f183d915c14ba668881af16e13fee1208ffa99fb40e426a4b7996f2026467e52e588224a6296dc5e7283e18a47b98ae6853b238c02b829c95d31be4b1f8ae8951712341a680db05c5252610b8948931f00c40178a8b0d7210744c782daa5b323ac26484c123654b567298e631cee245470c446b88d6328a721ce432a314b3e35291c4a58f18b494f4431887610c2962c4390e9149468c79123061d19fe33f86db24a24ada961cb3b099e2c7a95dc5430e952f9e5ab8c2b01322f9a92cd2ef0e95484e377874aa38b1b6c8a186faa37b386473184cf1ced403e80793ee9be31d3c5b04ca99b9a38142678df09947099c97843a9875257da51cc731238a3d32437c72f10dd0c1602a83048e6f1b2439b483b907628e43ec45a3994e328c65485a324b130f636093e492b71cb414b895b27e130ce9eb895698531b2c1a993910156484c4ab45158d92036c1aa833522d20c3c28a86fa960b2c148de41f18c1207c2511cc33189e30a4629867d187926a633b89a914454ae63a78d5ea56b1d3c70a42a7854e3592956d55b1c750a9e1538d6e90df21bc8984b058bf617bc58252ab8ea23532721c74f0ea2307a705c7e30db6369e215842d228611da657ccaf1ade1cac6c34caf8e5a1cbc72b4c37aabe38ca616c74f15f52b2e61685fb0bde2b2a616cc370be62b32153c5e91b0109b615390e104da2e6259ccc2d189a30fc2f48c34963b10b40e64b079c0e116256dd2a327de22444508caf160e2b6c58e940d167132be70585f3195e369ca068e42a54739342f98b40a54344c46a1510d8ace4432605cc0b1ced4a5672b8e3f0bd239c28e2d4f923894a3eabc847f2aa54a3634593ad0cea39e2945c575285d4a0e9748e02a4ff38ec2fb8e6ca4f335540b28de68f0f1e1c1478746a4eb087c3a45271941a12f49ad526f9b6e104c6c0526d891e28320e8c1d104461d22934c8e300a60a723d8cb110f6237d2933c2830d71497e04780d50ac63d62910c6c10db648844a186fb0e2658f45cc522192861074910525189d246163a580ed298d1a5e33a86969b3f11fc8c246af9b3e17ac2fa8da680ef1abc507807724a1496633a86d6a1d71b0c87551fd9baa17e458b4231a3fa49641188bc6a4b32c6c8fe8ba2a4a71b1c2b1848b2d1124fe23f9531127d48f683d80f083431d8c25f81a0a3f747ec55e41c7838e188291dcf4b288d48ce3a88d44981736e41648cc2925324a46058620a45b4dd4343448d891a0c32910c713151547f611582291bf147ee5a1822f16352a2e3608a8b0d6d454e1c795170d410e9e2bb83a68323454c0c88f4ca3e311fc5964e0b8be617ec70545e58bbe12cc2f251c38ad2042c28f5087963a1d3c58f506f8e9e355a802c74f197d400e83790052005408604c84cf2b55374696f84ec89c72b446e88c0c834f2a448f8419189c603c20c7c18f2152064480f418f834e063c8104fb1af061e1407a8fb0903b1ce49f4881ca0bb1c4c3a34ffb849229b25f1c74f17c53fe682f8f9d05d6425a706c42b1bb9381e06d80eb04990afe17d959a856f0afc15e82b720b925e64bc93ee9bfb00ec01c8004847303f411c4dd38b8e43426e8c165187d373e0b28d809b8b)) (q (ReplayFast.packedGroup 6 0x11fc60c477daa9637645d08a0308fe051c86a8dee8eaf365c5c78d8b0cee11fc0a38269181d11f63a88b610f9619dc479899f133a2db466d873316c633a43be8c5d2a8e44fc7a7847d1eea4b7c35286c919d633b407887570d9a3db23beccdb2a8e3d3c23e8ceb19da3c9c3be4b638f962f243a7889119de453c501933688fb1c842c28d5308f92d864798b2b8e66250a479c99f22b21d444798b2b133e3514673827f06ca2d56a328dc891e71d445aa87291656267c0248b6104fe0d944b6874f28ca200c403889711a61a1c34687390ce611ec23f85e70d821b6c35b8df51bae26d4479936e96c32d54394899f0092551c36086db244633ac55992eb19d12d564cf80490e9e353436d92232b6a35245598cad1a8d2cae4cf91591656267c60b4b2b8ea2267c0248c030e521d3c60f86c10db6488c60d8ab325d6306233fc67f17312bde36080eb066a499a570d2070e7223243ff874f15c12bae5c38bc3179a2d82570cb3d178242fc6bd48ad85020f6c09f869f070623244018739112e22b256dd3112652132a4cfca2f133d2b4e5139012933f0f8c03143d3a7f21b2423b8f6d0abe2a443a54191828a0f4a016c02d032124a631789288c9b09bc326496d877e25b224bc72b092d0b7e15a82de8b4b05342d240a581aa02924c7c21315d520ee08290fc903b1b8452b47018502420a272c733224d113614d902881cb0cbc07242f980a60be216fc52d29cd06c60eb81b0851f07fc10181292c65018e5178063051e1b241ad93f92a0e567c2168a6d1b4d0a3e5698063051e1b6c16f844d09ca005c380883a89cb1b6c57042df851e1b6c0318ad3002e1b8c16f86e11656113636d8017123e1b848ab8af714d90a3e5698063089a005c3a5841109ca0a3c570898f0e03005c380801704fe1d3c69e881d129635fc56d899e95c3005c48783eb23ad263e3e5898f15c10a3e2268ad309ca2ebc0318ad3089a005c272874b051e2ca4595c4ed0e9e2cfc65d8e131cb639ac5d49410931f4bc43a7941519c2224484a82c927b113960318ad3089a005c4c78b2b09ca1c02595d223002e20ee5708d6b298a4bc43a78ce11a4e425441d498f80c618bc569844d0e96104400b9207131e06ac5604af784862d8a560d5810e89263e3a78b3f23aa36ca380cbe315820a043a7870089cb09fc3a78d3d0e022072226cad300c61aec36087e3085a10ac21288c1238a0d7c22693b10df213c43a284e50e164a743a081f9229a422c8248f932032417c8429089020a020403091e289cb10b435d8a3b084a1b044f5975b0e8a139438992211732263c00f93bd1ec12b4e03189a39346091ca7f857126392afe16c8a8680c728bc0318c6d16f6256c162897b157e2b4c5708ac10e9e304457b86cd0db65b14625801f0cee02d41d1810b26312bde9fc8ae79b4e1d2a569c06312f65c4c55fc06318da4384981497ba7f225ec7fd962e92f715ac23b495b884a0b4490796f1148a1b8495d84768e035894a328e6e80c728bc0318b550e02256c4bd8ac117c60a043a79465189125ee13f874f1a7a252ca32837d1006225c3f686870ce632f45118e1517862e6404c82c514c9256e0318ae100c62d5438092f10e9e338466990950e52349c41dc67527e20a5c4ad8891101222743af83951076170c6894701884a1f8c380897b17c60a043a78a232dd630224bdc4250fc60dac0d595ff1ad609fc3a7881d0d3e232439c897b1726288c9f796ed112256646b8914f21d2355a511cd7f208a39ba4bdcc372dda357240ecc7b2dda32fa380cae1084a1f8c3e5836b035657fc3808b9325e25054448874f229e33e468993ff1a391c06978941511321d3c4338cf91a26047468340639922018c3808ac116aa2074208897b1e9e288c140962516f251946294a2397ae2f545ef910b20362afa4bdcc9100c61c045608b551ac225ec140962516f2288a560c36506ce30024bdcbd717be2d2c35f8bdc903b32444878c128e03018c6488b5517d62fbc3808be90e5210444bd8f4f17e62b042f9881c92f72fa43948bf112f6179c98b8ae68e032d540318bfb0cea2fa43948c9117d62f4c3f1874b17121f2c366873905924cea031cc9116aa018c38087290e4a31f45bc88d11296335a031cc9116aa2b4c13f8b79121e304c031869f11921ce42f39317195a2cacb768af680c73244656842d121e15ac03186e11ff628ec33783eb2685018e2b588c12446309c79e844d2762417c8248f9300c6422a613c3eb1942389a609c74b1ff61bbc1f5845a96f3243c36d86c10fc627e4216842b0552471422693b11476417c8248f932116157c031c063064e03dc040908921fa4212569cb790f9632445aa8ad3282a225c46787390bce4c5c6568ae69713179c98b890f15ce1d2c7fd90f295a7317c56993171e9e179c4bd8c6095a7316462d83690f9619dc6318b891a522b4c7bb8c6496f32d54648890f0db61b0491189f925d62e243f1842d0856471422693b114762de42af88c90cde179c39c4be58ad630f25c4cc5918b631ac6318c6116ef0da433a8c9c96ab28bc5aa8b892e262f943a78cbb167e384c5e0935717522dda5f2c6db0d8227e43a78cbb167e384c5e080991af609b47c78e68971310943f18d832bfe2ebc5c98b88975f360c903874f1cd635ec7348e5b1c924d5c1b2867924ed2e4e39084250c56) (q (ReplayFast.packedGroup 6 0x1ce22d1cc6d12b62dea23ec3d3059e168c23e92b906ca1d3cb128ca488fb0f6c2cb847c87b719dc1ed91ba8b470f4c1c882cf298a1ca43a785a32bfe21422d1c7391192224c59f93ee87a70e4408e85a305290e4616783d307221abc479874f2dda30bc2cbc3650e5219dcb47931f10061ff444b85970ebd23ceb76916a8d5f0e441e982cf23764ae433b83db828e4c7c1998c0487230f4c1c8811d059e19dc34d94c50e521d3c4d58d0719c2425464e897b1a250f4e08e83d307230b3c1c883db0d5e4be4b768be28d5f58943a78d3c88fb46ec1b296251be10f6e1678391121e19dc08e94c50e521d3c6338d0719c20b2484a8c9d1a2613c484986cd167e403a1c8c391023a243c167867708fa1abc1ed872906ca5bb4b128bdd263e32742f385f9262e2b621edc11d07b65894140836727de2c8cae843db98f231c41ed8c751992179c86446af8d5e0d94b76962516951abe5ad8fe316fd0e461678677023a243c1c886af2b8a250423e88f318c233746818d0506d206bc2bd898891e719dc4cf836918b6337c2f58739119223cc5f5499f993a337c6318d1125d215dc4c4d28924112506ae28c59199e33442f5873911922fa4479c89328291abeae28b6b16d22dbc5b8836919390e465948b5e859f04741c886cb25da0e4408e88f30d5e2504167874f1c662f14511931f04ea2aac61b42cf823a0b3cab04941872223cc357811d12821d3c9fc8e33178a36d435f8e4d12f713c4594873101b230a24a0c11d07a71b2c9fe835b0f823fec1e944fd8c5a138427e870f0c3d23ce1c887cb0d5f141c08e4391823a25441c845a38e1655821c8c3910d5e23cc8e385a291e7471c3e546af8722047435788f311a225045b28cab2bfe4c7c2f58cb292831ca434f88c90e7224fe2f3896e91e70474a1685208d5f0474a1685210f950e4649f88f312820e442d1d00505021d3c5114391921e04744bd872907221abc36d909309e2262498f8739190a168c46446af86ca1ca4487869f05021d3c46494650e721b6c84984f11c961aba1c8c391023925ee487811d0db6424c2788d5d263e4ae24a0c93f121e04743e594c50e521b6c84984f10e9e341c6708d1316ee349a479c8f323760d943a78aea927f04742b28633127e1f2c5d988d10e52508c40388d30e72179c334493f823a243c290c5650f8230f412084511eb511f62b2847d1ff62732168c2d101e111f62b2918d285a18cc36390930df63d6426c8a3a818713840618719141d0f6e5ad931f18e90f266b38d0b0ac60f6a0f2caad07d60554756419b8f76079208ec19b0792047414e827508fa0d941e19465256911f60cd811d20dd066e08e819b199a0f2414e827524660d943a88b54879304741e48d9c87b711dc36687d8823b1d441ed915907b6047414e827508fa1d3c29087079a9a0d9437fd4651be9148602482870d8a09d436d8d37136a3dac501828b00b20174bcc852106ca51946eb92691bc514866a392691a9111f61ed8049053a332caa389b5050e53bc1f38bed146633cca758f2703a625021edc3db033630b21edc11d053a0f240cd828704ea1d3c1ed83a10a4235f41b2894b08f91486a3293790e0e0d9469e88911ae228cc8a795c7099e288a1edc74f07b635f4ae98803112e1a3423f8e3088fb11f473743db8e9e19d4a32870706ca357c0a3893e87930a7413a874f0336334c4d5828717ee349c33a937911222274b1186cd15cd066e14e897b050d04760cd83c9053a09d40cd811d07b6148223ec6bb1c160a1a1edc29d04ea0f6c37f83650e52574c4a5880711a63d3c55d873887b709d47a78b850e4e11f45c593ef112e233c39c85f3155d047608e83c987860f6c557411d853a09d408e83c9170114868dd836528ca1d3c5e1411d823a0f261b294652ba6200c44b868d08fe2ec208ecb8308fe14843468b7f113257fc433811d1709066e5b4819b079123de433811c87932da4394829d04ea0f243e593ef112e1d3c4678b750e7223dc4cec7210c624ccc14348f796de4b6c5598b7311ee2dc21e4cb690e520f2437f88f38e9e2dd237fc29d08fb4a8c14343c996de2acc69b8b70853b267c23e829d0ea2371a14ec75108fa267c678829d11e6267c37f847d1bc22e7c58b90252ad2364a14ec99f08fa2e7c67886ff1bc201241e489f91926267414e9025162d280e38c916293f3267c23e86ff173e0f24172809900922e7c36086db13f2353c6788de1162e0fa409f8165000a5a547bd499d9baa323498f46ff8ea21bfc4cf847d24690a7614e8d928dff267c23e8b9f19e21bfc479c3d918411bfe6ea814723fa1bfa456ca8b18e521468fa8d0688fb11f44cf81ba8b4311fc2d0447d88fa267c99e88510e4211f44cf86310ea22e5c6738f4f161e34ec45693331911214623e899f0ea22e5c6df8ce7263e17e4587477d84fa0bda3abc433233511f623e956911e511f63a8875708fa2d844cf874f0efa21446c883671e46252a428c99f0efa19dc3188f4f133a0d9c4a5827f169e280c52188911136225c40388cf23d604ec09f88510e4e2c4a428c9c50e7215cc4284a039e9e11ec40f9067027615cc8f587fd138a1c9c60d499d8cee2e3c580813f0666303a3bed54b1742365c7a78b19204a37923abc75108fa2d84479899f0eae0d9c3be894b04fe2d3c4ce8a431136201cb408c18933b) (ReplayFast.packedGroup 6 0x12840aa829d0c9e12dc6b68ae9179a00148018fcf1f9a3f647ee8f2b1fae3f4c0408be71462327c1f7844f01fe2d7c1a08fd10022214a419c6dd02aa0a7439f84cb1ada044498891050dde00740108313217613a45e68fbf20063f744198fd68dbb055414e86cd01ba15242a386dd1ea62b6c5bd8d6d0dde400c0028bcd1c32327c70e8fcd05d2403a419c60f1c21159e4b786690c523d443378635122e23b40aa847d053a1cfc32786ef062613042548d6d179a3f547e68fd91fb63f747958fd70a7203fc2dd8833290111f637786690c6a1cfc476896f0cde53bc1ed828729b25c3436182631502480c145804f09965d2c69b96c52bfe28748e4952f07de01240bb8faf00522c7a03bc0770d9618cc387870b0c421d143a48223067a11f42b380ab277e273408b830e87b30f646684bd9877e0f3468d4bd7987e0f0c5f949bb88c613e41f989bb01392f562d5858c8c2715ec3094bd3810a4aca5e6d6bf178a5acc4c38c6e978b3144b598cc2978754cc8f54bb3ab9a0e025d8c365052e41f49b34baf84ea018a5d4c2c92ca647aa5d0c347172d2e76a1491e4972f09ec91f4b93a4de37e2159c2b316f12e2e1578ad0971337f403a4b87971a3204a3b8d5a94cf05e453381768e3f1c7c13381351c512e1607e807a97071b0c9074b8180ca021c2998836855b0c64156949896ff080c0ff81292d492de65ec8f2919e209ec64948eb8ba605ea157c2af11d52dde02e805718e5137eaf484de96eb079402445238112023c2914b73a6f253443464b6f9cca35e414b8c44957f109455f4b6b848e1f0208ec3eb02392da6388840c96cb09f46064acd85020d9c33b81ab2cbe5be46e588148def2b7c1648b0c8bf71bdc18945f58bea17ec2fc8c2e8beb2b242fa8acc901b2d7c406904696c7036c06c843c96c303e47ae4b5f8a5613d488d4b5b822a042428f4b558f2a46742e3853928b2529a5a7c03f00ea5c7c07e90508753486c1d4447188e246025a5d6632d2d2c8e87094f106152c6629e853b219d2c4e81c815114b2443a587d71115bd270638a89c095d7428c29c90aa87bf2f2c6dc8e63237a302c0d7903e87a30f7c1e84ae982aa2b0c6b6900295872c7c5618c2a95cf4d7caf543d587aa55fa22bca4506250af615e84568d87468c8b446138c7e184a1ead65b07aa1b0a56ecadf163e05546b680b91f662af21e8cc511a620f446ff43df97f20f7c1ec8cf095b315642914ac580aa4e9a561c3d71a010f7670183dd168d2aeeac2868c956758646914aaf90221b34a799298955b5a145cc4aaba282079a54fcbd1028e3902547ce3f028e2f3a545c14718690af69178454857328bc0dd42b7a2922f8413e8c6485671d4c59f42af855e0adc1598f3a855f0ae415782bd1e8529a650e83b294c318141c8814f091e5b3a511c63903aa05e406b8589143f5624b674a0f89b225f2501c151141927e60a7926c93831c6438e8a8e9357224c9bc497b86ce25ea4cfd6430b4126260b98e8692f70a048e9495b9a564c6c6874957a7ae12324a0c36d08664d1a146c059051923ce08d903087671ccc21983b291ab0a1c14e485185921c04b7c4821905601a2383c43b0ab1080605682008d870f7c5fa46af8e22409a2cbc4cd08f6270223ec6332cce33fc0784427811a34e21c8ca61153d0d860f28049001618ec1b080b107223da4b81933287230d844aa800a86c3158c1b0438daa8a296a1b0c1e500160124361863b187a46441c892a922961f8c38692dd17320e349c3836087234e6c3f1411d8d864b9c08e839083cb0f8c0f2411d847a090c361863b225e452c08e8ac4872356cc48786c308ae44bc23e41e58016079439092a90721079600583910c76109c365914b2ac20794365912f27fa136c11e82430a16047454844db8c761b2c8a5956121f202c49be81ff02524c9c507963283cb18ec365914b03ca3f2c26d41e592e2079414444db8c761b2c058937d03fe04a426d4427884e002c1c8863b050e0fac2cb8741229a3b3a2cbc6c7072111f6212842d08fa02a408e838888fb18ec23e94b08a170fac0b544df87b623f226dd57302ae007c639447d83fe04a42c689e522dd109e00582470f820e421edc0332a790f4e7128a688793287c65b916e8723002c031814b2bd20d6c364959f1ec610ac21691c507221d0c6d343918d92377471281e584c6255a0d0c42d08562a446ee87131a41052e1438062823b1b0c1418ac280170f8c08e814b00921b0c00586bb03420b6455f92b7086e10d426d92ce834304740a5804909fa1b6c0d08d3703ca1d3c6b5811d029601243618d3d0ea236445ce8de91bea377c0d786750af622e44418619099a5d6a0f2c14b00920474aa481a18f8215943f193b11879002e0a5800b2306052caa387510e9e0a04383400b823a002c245860904aa207a005c11d0296012436186db0aca1bec69b842709be1aec1c883e72ade464425183c90342055455681e50a1605f47fa8fff1fbe002c3498adc879355bc31986c307910e4636186db0aca1bec69b86330d7655bc3a88391119246242f383c991aa2ba4524905c8723224c34f8bed27e233ca167c8212669052e0a589510239052e167839107a611f41e483db0e9e357c2d1836502950f6e1ed859711e50f2608e847d07220f4c16794c50e52168c13a93ef1122225c44e88cf0792)))) (q (q (ReplayFast.packedGroup 6 0x2043ae901f00c2085c447878b10a622342a684f309f613dc85090a50bc6183432385bd094f129c854475d8102045485390ab0a5e03cc06e80db01aa1d74826811124923d1402f8039136642942378aa31eca004481b909f15922a3c97a4ac9825e3d1401c9099022a429c07980d5055e2b2467a876b0eee2a3c4764ac9825e3b7c7a5963b0e6a174c2eb90a911fa2aae0ce8fde9547045485380f310a61534547c4fb14af12a485049b39e8a00e402f909901020454853852f01e6036c27b8f7f0a9a4bd417282e910a60abc84b8f6500224ecc81b8403213d1d760408115214e42ac297875d1366001a3aec115214e03cc3b488530a9a13ec85084a7215212ac7a280390eb926ce02f8989896e3d124b7c4a9214524fe4669096822b045437690ac822b045429ec4c32151045608d9099063a04547a2805f021e3e7401c80810232413407988c50ed242ac29e820d111d247625790a291db027c04e82e903ae4eec84b484581ae3f7a3d0d04d1e8a1db40ca87d31fbd1d9e1408b9c8e0342e48f2459da84e47921eec42907b9157e15c81e51bf50ff63b393f087f30d9c14093ef059224744a58891067e0eec40896e708a90f7696f874720f6295a15ec3eb05790ede5a88bf1027e2b22167ca59076d09562bb81472bb9008e1fe83f9179e34d44c48d35198a23b41678e032506157c71f8d35198a0fe45e783dd0706200c40288970fda1eec0118e1b0c120b3c94186311a6a33142ce82550b6d008e04c80230896079a2cec47b28f239d22afc2cf1c064a0c69a8cc507f22f3c2af859d04522d1a2cec3f9179e0f741c188050f7659ac70d86c70c66159449f94188abf34d44768cc487f30b3c94182cf1a6a380c73a83f9198a0a041ee8c55050e0d1c1f7970520f21bd481343fd859e380c3a98e7107f30fe420892d31cae34d41fe8d8706ca1b249758e3f07ba50145a343fd87f21044ab343f98d920fe49058e3f07fa1b241ee8aa30d9a157c2ce8bcf0db61b84ab484371a6a39e46c386a52d1e200c4918e748b3b157c3648aa30d5e551451f455fa41636ec2af94c11a6a39d4b818e3f07ba2d1cb7f91eb0ffa2014408886725320b14b4d897104ea386ca6889390b39157e9058e3f179e34d46dd83dd2d021ff440891e9035e399498287011cad0ff69058e3f1cea31542af8bcf07fa0f7469a827f028e0e0c401889727de1b6c73c4701932a2d1a2afc63507fa0f74167913b07de3bea1eec3dd18a90ff636483f987f227521eec2cf07b90fe6b81835507fa36ec1678e031546530469a8bcf230a1a9489f8d870e961d1411187152d2e39940d7898907f10ff636482cf25d638fc1fe80dd0abe1becb8182952aea409c70d8e65179e15dc51992df1a6a06ec73c873301d22a3c2678d8707ce4c4c8698ff708f60d347d543fd95460ff435284370e950ff636489d4859f0ff46dd8425059e142e517850a87fb0b3c1fe8aa31c1516861f5884487fb34d473a8e7907fa1684266896f059e19dc5178d8706d21c0423d94d1274a2a3c3d04701945e361cabb901c8b430ff473a8e79059e0d6c36485a11096229499a838f058a1b3418784770122158c70d94d10a01168669a8801145e1c046c343fd9cea168469a82cf07423994364835b145e361c1b492e7179e06bc4d991e907fa10441628b82936728bc6c3881510021c064b68c548b43465c167c701059e254470d42cf9a6a28bc6c382cf179e33142d08e7101322d1c478c13f217e08ac55547019a6a38fc1678bcf0b4233145178d8706ca23c472b92950e0123c673a82cf151e28bc6c38365154626cc47883811c36200c44b93ef1cf213c436d90928b430b3c5178d871a6a0d9473a89b315aa39e42d08a8f176516864a88e7515aa39e433b89b3145e361c69a8365198a0b3c5e78e1b0132168473284cf138e11ec56d8e57195e207c2bd813b2c9516861678ad50536168256ace75136628bc6c38d3515aa386c31987f518aa0a1c1df83eb1d9d2b5673a89b3145e361c69a8365059e41d4478c4f31c7e2a3ca6883812b0a2014345886715a91f7618b883a8e0323b46a545a1998a2f3c70d80990c5234d42c288f1168e33f409f8004859f34d41678b6b0b42395c73a8a2f1b0e0d941678cc5168e0f04a8d87fd101246548ae45a19cea26cc66282cf15b616844018897251a386c6628e75136616e41678adb0fba38fc2d0859d257d168651787011b0d16764018805112e219c34587030b4201442ce47dd859e180c3ee4adb88f61edca684701a6ce3152167c2cf198a34d456d8a2f1b0e23b462a93671006225c5b98e74859f1c8431c92bd198a2b6c70d8d350c7239e400b8dbb0e0210445178d871ce20d949738aa30dd6207473a93090cee0b3c72b96471cc91c065178d8706ca0b241fb87011ce92b6e56d8a2f1546047256dc63b198a39e400b8dbb059239d44d9929f0e161e1c56bc2871d950b3e66282c91a6a0d942c286771366372c40a88a5059e482255dc63920c1262609f8b4692df09fc62a48ed84f631520f6c1ed266520ce2c1898915ad1b7686b8dd32059159e5c681471ac911f60a38aba805319bc4b788ed0cd218d423e85670dba055414e86290e7e20cc56d8ab10dde0c4c36184b702160cdc9f18a4521ea09041f7802917152b6e334862912de19bc476863508fa159c41985e30dde) (q (ReplayFast.packedGroup 6 0x469c8ed877b01a6310c1a0809a95f3045c84c81111e8a003c2008a6703d222fc0c18fde936704c42e98fe0927f05dc85190ab022a429c32890a9001e084c10b8219206e407c84f83a5271520ee0c6904d022e04443bf8f9d215620ec066875d1366428c00ac015214920ee0798115214e42ac297877f1f3a0634826883b110e428400786470b722d1c80f81311fc120ee44488590aa106363bf8f9d022a429c855852f001e03cc06c82270cae083441d909f15f2407c44390a1168e191c44687c7046a1db40c6893e968f42ac2e385bd094e428a443c4fb289241da41dd0ab041a04548538657044e1dfc7ce800f01e603644438235046e111484c81131e8a1db4931813102f242a42e9883b2145221e8558115214e1efe22187c68eff045485390ab0a5e003c07980d9021204340858f452132413402f8657041a2ba457c909f088a0c6c11b87bf110e3d94323877f206d2be609893c495d3045485390ab0216413432b81091e8a03cc80f876d04121f0c3df91db16aa2d3c52b90a28fbf01343ef4adb896a428a56ac26505152b2602e927a95475a8c8524a67801e1c6c38b871d01b63b7c17282e914cd2a06296896e94cf430c84b493f897e42a242dc65d034648a4462452b8a5642923f2cedf0e811f861cc9036801f045485390ab001e1944854817707e712cc851417781b2036c06e8115214e42ac32b904d148a3e7432890a902ee13ec149c4bd214105de0bb90a501b2036c06e8115214e195c8268a451f3a045c84c852f05260b9417682e920be425c4669341215a1a6c18e913524e6216a149c0d901b6037408a90a70cae41345228f9d02223d1429780f32d4e22ca0bbc115214e195c82681172132036406d80dd148a3e740888f450a5e119427b817720961de43ba91cb1052520431f84d082ef045485384f701e6036c17282ed05d2417c84b93410d365bd2007c115214e42ac29782932146003c7ce83f3209a044408b8f45213200e400a90a509ee26cc7bf834125e900560888f450072045c84c8177022a429c29780f3002a153497a8855055e1ddc45982e505d224fa00ac117213204440408065022a429c29780f301ba036406a8edf09e613ec42290232142425c234940f062e13ac34d80150fc2473c3f291db0f064d345478213203e017481b812f14cd0056174831708d20194166938d04ae005482f8e290b262a045b08213042e40dc097901e9503472c24c85b90b8e4bcc7cd901e87e702040328115214e14bc079820d07e6001c41b8853075a15347a284fb11db130485043f382ee0454853852f10763d14089909906360c5c84f90971546215c42a91cb10821ddc47690a508ca13dca4083f309a2171c81b860d203e100c0ea48ed822a429c07980db0d66211484e905f04c64d0415082e508062b6c050484589e613ec5408469214120ee08a90a70a5e03cc1d688570aa10eb601c806f044e045485380d92396476c67a88c50eda06548548fdf024e035c2dc8d0d04bb2f548504177a15a05dc84c81131e8a045c8268115214e036446d885710a6476c4438cf505321db40ca85b9108905de0408065022a429c29780f301ba036476f833f063a2d6441d885710aa214c82691db0eee223c0088f6502222a3c10b909f206e3d144d9901f0072429409788ed09e613ec0bb963b21420eb4b6e82671c51003e14990a300ca42ac08a90a7021a042c84c904d001e4294043825d215a0c7441d425da14a1194085904d021a42640848f4500ca045485390ab0d9a2b2412e90a0959314bc01f8b5f09ea4bd442b885515f20aec4178841062e12148078d1884bb4294043810b209a043484c8065022a429c12e87dd212d097602b810d02120454853825d24022a3e7a282af220e417a007c00f04bb1dcc42e825c801f0454853852f01e6003c2a8425d822a429c2978a8e801f042c82681091e8a019408a90a70a5e03cc42b88532396097400380031eca003c3b6903709321dfe2dc963a84bb043484c80dd1dbe0c6c18e8317213e42b484b86b304ba13ac3a1915484bb043484c8317212e0c7485681091e8a045412e90a68527045485390ab0a5e2b2414990a508de1dfc7ce8109021a3d1484c831d062e2a8c856909710ae2a048ed825d8156143446690a1055e09723bfd0ab022a429c2978ad50efe21745514ad5a1562b2414990a508de035456a8f450226044484c904d063a0c5c856909715021acc279911f213a40d4316905f1fbe5b4413191be95ab0a4c85280cd022a429c29780f315d2426408b904d15aa3f7c0ca81df253633d2574c46f063a0c5c55190ad212e215c54091db09e6310c1a088b295ab0454853852f01e64b2456a4adb83b640da56ad04d007201bc06c8adb19e90a4e08a90a70a5e036456a885710aa476c41788410eee0a4c84c810d022e044c7ce904d1e8a13dc81a803919ea3f7c56dc8c50eda42a42e980d685270454853831b063a0c5c84f909715b63e7452b904720ee183430781d7052640da56dc1091e8a045485384a9214200fc27a825d08c6346424282bb201d2b5608a90a701e6153427a8a569593045485390ab0a5e1d747ce810902162a8c7a2805f209a0454853852f01e6214c0018f6503461db481b8f972151000e02f885710a6476c003800300e92a8e08a90a7151f03cc2a8475d822a429c855852f01e6) (ReplayFast.packedGroup 6 0x54481c80531f3a076c4dd86a909f64294279841d214d003e11281d701d6037c855820d024e03f45ea800f0f2205ea007d0a1213e40dc57590a3024e017c76f85b90b9e17540078f9d00a6010c46193d701a10056004806f044e068c85481951fbe1db40938179002a3e74302960e802b40dc57590a32156083407e81db0072049c0bc85b90106017c0008bd521424a944dd883523960054852400980de089c0d190a915d6001c855820d032a3f7c3b6812701fa017c000808b04423d2cb1d83af0b7200247ce8081005a075c1159525039a4eec306842f212e53dc3238323111242b442c92650a8e429c85284f70a990026045908103de00242178827069900b6b1d85b92146049c01c802d214a2f54850948109f251b2016c0812c7616e4110812700be00045ea90a1254a20d48e580158eee20dc83b83151c7a429a003c06f044e068c85490ab041a06547ef876d024e03f402f80011dbe1c7438b871b000e3e74040803901420e141d2836d06de427c5ea90a101a6428c575806d002a40dc04581d5261a0884b1d8f4d03ae00b471e85b9013623f48538ff91ecd005601c90ab041a03f40ed89bb002a4292036c0eb062a01b441b85b923964a9200ac1ab213e00e4855805f013e026c84b83210029026e04082db05420b94856809b06521f32069c5d32c7640dc0ed89bb154502860038f9d00de089c0d190a9215608340ca8fdf0eda049c07e91731e965a5447590370b72428c57581db013f0974007d037213e00e404090ab00be26ec95290a523965d7441b909706360ca484c915f2159001e38d871700de089c0d190a9215608340ca8fdf0eda049c07e805f1dbe014c0038225044240dc007969511d6027c302917c813f2bac85185b90106427c02980891dbe075c0fc804304de00d422f8499239620dc18d832921324bbc8564043a146425c8cc975d002652ca007c221206e020c112909f01d6014c04490ab041a049c1c2836d06de29640ba815108be075c494800f212e0c841fa80151b4a183c852846f21462bac3b0401587ea020c32281b6801f427c11382db05ca0bf417f909908b60abc22287f7183a18fc60d400780a6022438d87170eda049c76f87a100da0e941b6836f059e16e42e9909f210205440ab845f21462bac81b85a5010612648e5975d106e425c19482a12159000606a80d9001e1c5c00a904d00023e740848f45000e075c02181950f423f7c0298b12808700047ce81091e8a043484c90ab002a413408a90a7013e425c02182ff055e2e142218772813f017c04287dc808700047ce81091e8a017c086909921560054826820d022a429c32b852f001e1c6c38b871d01e6036c76f826f05b6430c1ff9037213e020c2229192800f00047ce810d213204247a290ab002a41341068115214e14bc07980070f861f148ed8d2f212e010c79a807520be00dc9004043801e00047ce81091e8a043484c8115214e42ac2978015209a083400387c51a5e425c1378ae90262036406d81950f423f7c1b6805305b6029c0a8400780023e74574810d213204248558015209a083408a90a70cae003c07980d9046e08d4222909f074a1e82000d0ab002a413408a90a70cae14bc0798081013e153442a885310b21ddc3e280d3046e027400080430072001c82f8f45224642641a180a081a7044c7ef8015209a034c06c81d703b61f8204fc115214e13ec04f90a08227045485390ab002a413432b852f01e601040ef88872142027ca24809c813f034c08a90a701ba13cc27b940f21490056855800f01ba036406d8a45022e3e7484c81131fbe00543d5809f05ca0ba45339097206e084c13782db03ba048c93e409f802a1de406c80db01ba29147ce81111e8a00e40698115214e03cc97d904b013e428485284f3281d00560898fdf01b2036c06e8a451f3a04447a290ab001e472c8ed8cf50306067480f90a902623f844d985b9214605dca4080148227034c855800f072e40dc109811315aa036406d80dd148a3e7404081111e8a00e408b9099022a429c855852f01e60abc82f8c431f620bb43b5831d062e1ddc85690972096027c42290a48227045c84c80d901b603745228f9d02223d1408a90a700b2016c157905f2142310c17691f925f5034e007871d022a429c30680d3022640dc310873f0c5a04ac7ce81db03ba41347ef8111022e426409a805900b60abc82f831321420bb427d8bda826b003c30680d3022640dc0958f9d03ba3f7ca2381d70e361c5c76f917c8257003c3068113288e40dc06981d7021641340ec8fdf02565bf2089c0d303ae045485390ab0a5e003c06c81350802073484f840506da086484b81131f3a0424086810b1e8a42648268d2f0cae11143e287a10471044e00780d303ae100484f813501b207342028321212e42ac10c8115214e14bc079818d2132045c089904d1e8a195c02f875d2eba0eb4851418d801e034c0eb813501b207342029097010a100484f83212156086419f82e9031a3d14088904d03be1f7c7ef418d822a429c855852f001e1c6c38b871d01e63b7c037805f00725e0c3d991c1055e429427d871f2141034e08a90a7215614bc00780f30efe3e74040818d209a044408b8f452132017c01c883b0ca205dc85490a3127e26cc80f80d32d7240dc5338af90136427c889877481a700e402f80810f56))) (q (ReplayFast.packedGroup 6 0x1c0eb81f3016d04b681b81e9260103060218154816f41cc7ce406983f20302021c0692152010c85380b702f642840b690a302a604b20b6c007096e3d14b8f877310ba05b40bacb5f154504b6034817b214242a402190a70b2a001c0ba90a3096e3d14096971e82eb05ec85080692152010c8538595000e34340ba883882f702dc03490a90086429c2ca8007091613042548f45214605dc7ce8351209a19740a98b3082ef054c0038cf5025b05d43b740b780d242a402190a70b2a001c2dc80b7214604b40bb8822825b010c03480b721464a9c2dc90a9214e16540038001069a3e7409690a102ef13047a2929702eb21dc2fe816d8ca242aa096cd0d008a13ec41040b7a54e429c2ca8007000212dc2548f45214246cc411803f2e3e178c1a6876b214a3ebc41680b680d3010c8538595000216ac850812d09e601a40a1d2191e8901a6003803f2e3e1dac416806907e504b602190a7000e421c2d590a1000213ec7ce835100a60d3482681d703de40dc09691051e8904b61038105000e5c7c3b787c50cc208d208ad71f09ea118ca2e876a8087045426180430b2a42a485284c7095e3d14851812d2155045629e80430a7e04542f391b308ea178c2d790a30286054e2dd90aa82873d047ce90a32142001c26386ed1e8a42b467a853b0ed24674952412d88ca001c2dd849f013e41341a88f9c822f050c2ff41158b5a030205bc4630905027e8cf8cf4808718dc06040079dbe0004003904d0086429c04f8f45016e063c10e90a9033a3f7c2b5824d03ea1bca05bc043016d027e021809e81bf47cc82640cd82aa054409685ae81833b7c37940b78986429a04fc4c7214d010e021809f231e3d1204fc09f016e010c003904d0002030412686630c6642a41a68aaa818302dc0218007209a087c10e816d203e037c127409f816e027c851852d0086001c82680011dbe045c327816d049604d408a8f450182054c00080b7000e413408b816d0496045406080cd087e3b7c021813505ca1d0490d830721320abc1a58a8e82db010c8c78007209a087480f80b71e8a063c0c18fdf0c12055208ac1170c9e02dc04f90a30a5a010c003904d1dbe090409a8f45020204540a9d1af09424e9c7ef84f3003a015c0c1854d2142407c42b846102d9045676f8043016e04d47a28101087e027c851852d00ca486c3a0905f06060c1c08a4135a62244043b141178086463c003904d000202dc126821d203e087c12780431e8a037e0c18fdf02d646ba05bc09f214614b40328043000e41340008edf03ae07cc0f581f71fbe40dc09180df1e8a04040c1819d203e42a410e80b704a604ac08b90a108c242ac09a909f02a612642dc817d138216d43054153810620d48e587a9106e5ad40da8315215a183c5228547214904d60fb821d007642bc09a85b90baa173c1f282af00aa486c93d4135945e05f2095c2132155045e21f8f4502023b7c3a080570002490428d905f27b64e0c1818115a1320abc8bd9096816f010c003904d01be3d1408081eb206e07dc04f90a30a5a01940008edf21561d0410981152142015c920851b270602dc54790990606476c7ae9096822b010c003904d03d640dc0f98fdf01be3d14855864f0076027c8518115022e4294307880c822f001c826804303ee3b7c3a080df1e8a04040f98fdf03d640dc09181d7013e428c29680650a221ab41d49097055e4664072909e822b040429685cc8227012c01640dfa31e010a04fc043231e010c2a58007209a3b7c7a280df013e3f7c1a891af0d9604540c781130a1e1d0208ac05303e64472089d1af00a607cc1a892552419027e7a2819d013d037e0218007209a3b7c06f8fdf033a129a06fd22506a1034e2608f4481a312ac7a2409b9e8a00e402d85b908d2119c85290a31d8a4472021c007209a010c85084c11e8a026c854819d1fbe063c7cd92610e6a12a419685da8137010c149406f81f65a9c04e40439f3a010c037800909f603ec04d81d72d4e41da04dc007209a3b7c072909f00123d1402f84fb01f6153c429885d013603ec040854b1dbe03448568329002242aa068d2ef0143198c014409b800e413476f80e5213e3d1402f8081245e08143c583290dde42b2037c0431e8a3e7484c809b105e010c7a290991f3a01bc04d409f896642a204dc4fb0ef2210c42b88b3213a44d417282e920be42b484b8263119a0cdc16e90a50d36490a037d0991e8a017c27d804508f60204003904d2396476c62182af057601bc7ef80590136027c85180a11f36175c2e99434814312cc0c7409f9fbe001c82684610a5a126c0348d0d090a1cac2ca85b90cea054c7cd937303d2407c44f9037041e1e0434b409b9fbe017c08f81270252407c0c79037041e1e0425990a308c214b424d8d0d090a1cac33d922d0d2d01be003904d033a060c854901f07e634342dc94ef1fc1010e0218f9c80db3f8480f4043899212dc85489332145002629790aa800f00040038f450012407c0c092191fbd00b60009104802b13ec3544009800e3d140048fdf0332003e26490a88013001c7a280011161001e113806f032a068c3b68fdf2152049c85580070ba605e4b1d80ed206e4a14b5190a1214a12b430788d7214d001e003806f044e068c85490ab032a3f7c3b6812701fa428c0049037002a003c0aa85950b56511c850803f08c2) (q (ReplayFast.packedGroup 6 0x42842cd9077002a1de4009813c81a3034c03790a9214e00247ef8041000e42ac328852f25960342069c06f00123f7c02090a7214614b485480072156194496580d280df050c56d90a700123f7c020852d02b2428427d806e82b312fc0a1d0a7000e3d148398292825b00247ef80070b72174c819901e803302040048fdf000e00040908217236e58e418a879700321ddc81a904c824b00247ef903703ba3d1407a8007214241cc207853d214d040e51782528167001c198833d213202cc84f40c18962428a059c103046501ee09085c7292a529a034cbab2c0e4a1a016c4a900590116b8f921716bd00b685090a70c9e001c25b8f452e3e1dcc42e8174801301ec016806901664284022901f024e03048538183024a440c7a2800902b1049631887b71e710306060891c808b0304851816d031a3d140968129206e030485180b32142001c022971f0a621da48568795235a16e4092412da15604b481b8069215201ec3278007000216f4798879f222221e43b785fd0b2a050c016800719ea0566b7e8f9c825b02cc034802d025a0e5c8d98154825b42ac03490a90b7a030485180b3214200b403d864f000e413433784b11e8a037c3b788770bfa16540aa40df807e2312060c069215201ec32780070182165406f901f2d6221c45aa90aa81bf01ec06080b300d21edc2ca90a108c242a40038f9b209a127c85540c18182000403d8069016612542b0961c81830004016834d1f3a125406f901f15d6030206fc069215202cc850802d000e440c7a28cf50ed2467409640c1800200b41a68f9d0182429c03490a90166428400385bf254a20f43b98cf5098e3d12060c069215202cc850802d00f6193c000852d030603ec022854d1e8a215c45891cb2912407a059c0b30972429a059c4a9214600b400380010166215c8ed80c1214a037c7ce8cf50285037e286834c816712a485180b301be14b402d807b0c9e06347a2810128ea153206fc02d02b1030603490a92396054ca4040b38b2a428c016807b000e000476f84c11e8a030442b91db19ea3e7405990ed0699030603490a9018205dc7ce4009800e33d43b9885d01ea01ec32780090a9903060168513214e00041a6807b0c9e040404d406980f618240168154808b00b403d864f000e060cb8f9217223500b603d864f000e075c0228f9d00a607cc0f7904d206e081c06090a100d2429c08282350f86476cb8f802d1e8901a602280691f3903060228f9d03e641340f79037040e075c03d80c1094a037c0bdc4bb1e89037e327800701fa08d43e187c523b6037c79a905e81bf49acb7082ff2132425c5758d2e818301147ce81f300f618d40608f45097e19c2060c0451f3a07cc82681ef206e081c03d864f000e075c8538105046a1f0c8ed80011dbe3cd482f9241204d026e279850d0a561532022c07b03ae193c06f8f45008a413407a800719ea05ec3b7404581be3d1401c80452142016c0eb807b000e07a411f8247206e060480f812724c23e6c2dc9211031e429c04d80c109e613dc30390a5011e13bc4198156831f03d402f864f000e141485590a5013e263c30790a3062a23ec2a08a2a8303001c10781810cce42ac8548f310f2e1ea4b5c860d0c1e141485241819e8a03d402f8081214e063c5408180831f3d14003876919e9060610780070f2a1e9c44791a503660c5420a838507e210f484f40df81be060403d8045214212fc31a82270ce1060602284bb21410276856831d2131011602280f501ee037c7a2404583ae01ec32780452152027480f8181098a12d485390a30a5a221a0c0c1d70c9e001c7a29073214e199c82682090f86476c67a409d80f618d40eb800700023b7c4588f4520e61bcc853404583ae000404e901f031e060481b85e7008a01ec3278007018241cc55c8cf509e6429c852876f0a7e1f1446e904d24c23e6c39a96dd2422178c2ed418f813a407c0eb800103d241344588f45083642aa0c0c8b11e8905ee3e28235041a42aa04ec09d0b7a42aa0b6c4af214d027602281d702da20e43bd812d013a428c27984f9214a53e42f1807b1dbe285a0b6c1d700f6193c00391110f8a0494104903703d24132096cbab2155030667a80f5259901ee06081d70086001c03d8f9d098e1be47a29099117e0b94176828720bd02de2ec895a80f703040348043a156010c03d901f024e02dc2c690a080f7429c0b690a9016e4284096807b1e8904b60b690a90b7a05748538651016e428400384ab0bba2cc203dc00712de040410b911516aa538a001c20d020a001c42b88590006476c3e28cf500f63cd411c8f9d068a417c8e89098816f05b485490a7000e000485586510a5e02dc826812d203e22c47a2971f08361dcc0eb885d0306446a096c52f0ca216f414c8105000e222444688590f8e15340bd8208816f000409690ab02da42a485380b7203e16f40038f3103024444851876f2e3e262205bc001043a22c47a280b704990636026802c82f7075c0c1416da14e00040b6817b028506067af8d0c82f712f4826817b0301060e00084f309f60d347ce4181800e4284b8f877310ba041400081811f3a0d3433084f30aa50606003971f0ee6217408292c107e505ee00384bd21425c7c3b787c5209a04140eb90731f3a07bc81b8207046a195c855416da14e0a4c0b691f31e8905b60218155016f) (ReplayFast.packedGroup 6 0x3c8268019043a000c85280091fbe001c0eb802d1e8a00ec025806d008205f481b80690cce42ac85382130c1e0404a954069801e413400081028097428c0a990a8805b16e4007904d248a0066851901f13be407c00190a5214652040048fdf0242001c41c911100f5003e855802d214e195c0828003214a14d40048fdf000e003c85180192142011c23184f5008a15347a28857096a20bca3090a8803325bc007c02d00323e7485590a70cae04141068003214a001c0008465001e428425e90a90b76270c41c91cb0f8a215c0259292801f000c8528465215600b48538657020a14d400384f5008a15347a28857001e472c4e1402da156083400190a500123f7c00380692142011c037802d098a12b47a290a301fa01d48ed8b80805b42a400190a5010e01a485090ab0a6a0834037802d1e8a00247ef859b08c6001c258849f2145003e85585bb001d01be37c86ed013901a6034808f206e022c037822102f6000c85290ab0a6a08340048fdf000e000402f803b01fa01d43b4876f233a20a409b87c5062a08d407885430a8242b4851846529025abc31f86d109ad01be85580091fbe001c80f84bb1e8a00ec07e80750ed22d54037408fa156000c85280091fbe183c325817a80df1294851406980123f7c0eb81df0a263e72025c1d701364ca2016c05f01fa45dc06f401980123f7c0ef80128007000c7ce804b209a00247ef81df00d1000e05e804b209a01bc8538105000e42ac1068657003208d40eb93111e8a000c46d4019800e00b485087c323b65c7c7a284c9003101c698894c12cc901be2618018809700642618019214e0fcc003802d214201bc7a2971f0ee621748ed810100be01c40258f9d0166407c7f08041043a007481b8083025614b40478001106e0c540788547215a2f4c18e90970d62426427993bc816701c40368007005a42840378f452e3e1da43ca807ba94e42aa036c0091fbe047c090806c80e300b4850800700e21da4b8f806f1e8901c62dc802d214200648ce87951a1a428c09690aa80df012c0898f9c809700b4850801900123f7c02585b900de01ec85184c5214e004c07d84fb1a1a14b40eb81dd239640dc42b8071031501ee03784b5003101be025809100323d1407a84b31e8a16e401690a10012001c8518b890ed2467457592a480d3006426180128097002400c802d1fbe012c81b81dd00261314092404b810200640048fdf000e010480f81212156085c0258a75062a01a48518aeb0b8e01bc8db4069895a0062025c0190082407c85580091fbe048401690a1000e429c1f9852d294e171cba9879e808304bc7f0402d897a00660208069003212ac8504019805a075c034846f0a8a010403d90372156084c0048fdf024600647ce90a9000e4a1c3c687950f4e2ff40da901f0c1a13a428490a7083202fa016c06900323e74020804b215601ec81b90a900123f7c0038001016a142428696c3214e4284328859b016617f42dc85bd005a407c572910903b24132059c0091fbe048c003887310e2461c3ca928717fa0764062406980323e74020804b215642a40048fdf0002428c2dd8069016a13cc284850d214e4284686882b28f901a685590a9214601040048fdf00f640dc091800703ae01a44764041a15600647ce90a91dbe3d1402080b301fe03f48539099209a1424257830521464b8c2dd80091fbe001c289829d2142166c08b8baa818b407c05fd171209902f6288850f0fc901ee855807b214e00647ce90a9000e194405e80bf03d6413410681050f7e08d205fc0bd00323e7403d90a7016642a432880091fbe4c44286850f21425b0c2cd8669175902f600c8f9d00f6429c059804b21521944297808f00123f7c003800103ae4c44279850d2142011c2cd80bd0a9a215c8e591b9105e21d45d58bfd0906121c30090a3203e117c0058545261a039c52c83b0817b01ec85390a900323e740eb84cd01664c4428690a100123f7c02384f30ec6194429781ab000e02fc05e8105020e413484c80d305fa474480f909720be16f412d8949225229e2059cf450202010203dc0191f3a000476f853f0a1201ec30d80b303ae02d4a6f802101834d8427540b380f6187400c8f9d2156142485480b320f6086c9888513209a3d1420d90a0816701ec004935b000200647ce850921523f7c71e80b30a262904850829d0b362ed2059c07b00323e7485585090a7e42a404781eb0386413410680c109d602cc7a280fd008102ce34d83150096599401a82e505a6095c7b59097059a50c405940c18ca600247ef800708be11a423790a12146166c2dd80c480f700647ce90ab0a1214fc85480091fbe001ca2d94170bc613a40f590a12146117c826859b093d006600c904d018242aa00cc01901a242aa00cc07b096201ec25590a10a8a42a40048fdf214e004c27d81d703ba40dc069901f215603ec29785bd003101ee26390a3215200247ef8007214e004c0eb81dd206e034c80f90ab0ca214b410b807a81a7086c884812f2daa19a2060c0d100123f7c854800701ee08340ef8653002608d425d87c32142472c5d580c081a33d1407a804080df03d42648f44808342a40048fdf1e8a00ec0038041272e429a020cf45097242a40048fdf0076001c85080750ed246745d5891c802b467c03a4013a14e03ec0048fdf0082001c03790a901a2))))) (q (q (q (ReplayFast.packedGroup 6 0x229c3af84ff0d421a9c2c0857f012e0254163875b17a5045e302809b1a36183434d87531bce28bc6b7836505c2008c657867925c215cc08b86cd0256130c23b412b8c0a346c34d8cb50246200c3fe88a7229e1a9c30b82c903560dac6d6412380da0f04302951b1ca5045e03686051a36183434d8a2f1ade0f0470782e10d42397445281ab100242fca118bbb027618e44578a1e81371d4c036809b19ee18fc2bd8d01122a21fc436913119b253d436691670045026e3a98117024618fc2bd86090136009c5d38915004621fc33c91672c6a1b34a7a8b8c81371d4c08b81230c7e01b404d8d9b122a21fc4368a2f2541026e1b38753022e048c2bd806d025622bc517809b10de2e32095c3670ea6045c091863f0af61a6c306806d0c0a28bc095891525aa356c33b886e825721fc440886d114e44c46ad8c81281a3612091c69b0c1a18246548ba321be22bc0138881193237fc6cc88a7200d045e31f857b0ea601b409f822b0be2045c0dd8d55202a55a46cc411780da04fc08b8123145e356a091c1d7122a22143de8a2f170d045e34d860d0d920d6caf68721266616a45178d5b099e402a04dc679004501b6304860501362d0c59b810300da045c5a483a1232e008c33c8120822f01b404d8609168624343a98e0b163501b604d8605166e18245a18b45161e048c5a481170916493c03684cd1676437c43f8895024b4de401141178136048c5a48b0f168a2b7c08b80c3024a19d4011412589860a7c19f8c3c8247026c5878b4515be040c08b8abd0c12181459b8b430cee04940618121024611eca23868b2b7206ac3a9889902c60cfc58d87bb161a4d4448941258d36026c5878b4515be494c9278091099a03a437b8a2c8247040c55e80c30242283409d8115288e20140d5819a82432c7c34d8b3b01e615ec30990df0d9a21fc3a99635163653d457f4117915e026c5a28605166e18245a18fe515be18e45a18721004e4af45868b4902422cec8d59157022d048631c87210c7e4a7c7d08b1e822f040c58683670cee161456f86f7161e2b346e58625114a593a08ac38307020ae41b28afe82270ae40f281ba81371d3c304809b167a04147d2409b8c122cf4304809b0c0a2cc439385e70e7223244498b4127de5b94081c10315e501b64f28585141a01b4b4c410382062bb2082c0cf03c9040e5778af301fb28bc0f240f7976e2dc45c88d591771037e15c8c5701be1f2a07ac6310c0619aa079d2c31691039e15c83e281bf0efc6c440d38ace3362062c6792cad01e603d807881872c7cb558abc816b108c22c40a5816a0a1c05240bd96fa2f445e58b8d2dda2d5a052c0bd059603a405a86c7017a0b2c06180c50c5a02940e48622818b1b1c316925e814b02942ac80bd059618b436380b50e823804062842103760f9c0248bcd1d9d0346983963a814b02f436380a51f1215e2052c0b50d8e02f416580c30c5a3d64316861f04e60292062c7410e22101a061c1c516d2272a05fcb651b0902f605e84e101d102f6363862d0e820234363862d0e1e1c4438591df017a02fca5140bd8e1e18b48ef870b0e22023405e80bf9f06156205ec70f19161c8499581cb2dfa02d43b184030c5a1b1c7ac851d01e6043408584590c5a12f499082b31da23a947618e851d9a3b5c76c803b0416111442d40b5816a18b436394ed0c3d02d606180e881672394206409f84ea403a04ed6952c1a04e204dc2b915f62d0a047cd6d231501ee15c83e307960ae41f18bff12c2303203cc2b907c62bcc4b08afe80eb1d141e48715225901be366900e80db014c09481ef02a101a63768f750d8e1bec38394008097002c1e2404593063d52020d5531c6a01040f28e2e808328bcaa9402d878e4fac871401997e609f463140158c6618d414e4013837631346fc8e73198236dc5d08d2a80130024515400fa58a1272004c745067a1d22003ca2f0551000e79f8189209100060008a57002642a40048fdf001e3d1401d800100064294003859b022a05b2009c4b30001003e25b80018026131c7a280091fbe00ec009800103ae00b400190a521461194032800f209a021c0038edf013e52042488f9d107a461c0f58773206e01e470f812301fe1d640a4909904ee11b482f80550a2d004e000800f209a075c0098f9d214e006402081010029010600190a5005a428ca40883d0ee60004007904d03ae004c7ce801900123f7c0038e1f002b45c47a24001805a0064851800f209a000c85280091fbe001c00090a7008244247a2803b02020052020c001214e00b48518003214a3b7c3278041008a3e7407d84f721fd011698881350a324102020c001214e000c85290a30a6601147a240018032003c82680410cce19948558001001e413410e8003214a00247ef800702fa3d2c55092ff206e183c9964001801e41340008019043a28bc1254041801e413400c821d00020932016c00f209a006410e8001005a0934020802d0b72003c8268019043a3b7c0be89c100950116007904d000642940048fdf000e00ec080804500ea42843b9885d0a9a13cc27b89171f39012e00494d52152003c826821d00063f7c0038001049605f4b1d958d206e3bd46b688b7165e06bc5814041805a16e4007904d0032087400190a500123f7c00380011fc20104099824d206e42ac313860f156a18240d8402d8b72) (q (ReplayFast.packedGroup 6 0x2ce0e280b282f74fbc3e5417985720f646b74177a82a05220bacb2920c63dd4078416d96122c343a880fd160105a633a896d04fe50a20b1c585101e13520adc34704fa0ff2066c0cd0b6d05661db8141028a2d320a9c169055e05265688acf0ea203f45634143a38e005a025c2b9009504f6a758b2281c3038457b4139814a09c209bd33d2af104d6316941282670ae41de412f867a1452096cfed24fd04ae0a381af26d2495a091c03d13e60ab208bd54f1b01044621d86a4821f34ac07ccd2501fa551a077c2b903ca0c02076c58314c1035e2bc8000808f0a0433b836705924794a86901d10061ff402387ed114e204453282f10d461a9c94c80f903ba13e41948537042246c2068c2c9057247ac5d48aaf0ff90306a2b90f1027606ac92b40b99f462452035c0b900d628bc6c840bf84ea0a7205cc0751b6e07946d940759b2201ae3a88db6808709fc4d54009801227342618ae28013507c314806b008607a4b4b86230e2a430400440438c5201acb68804300ea02e46bb8715169502e6035844d02a901d6035913f2ad2056ca23815480d701acab4941f0e6601d400487892ace010c05c930d2cc600bc04940b98c5211ccb4b870f2275024e1f78dc080eb01ac370847280d7010c4da80490c52193c0118093043e01ac911874501721c54385861f2d2e03a4b518b63276210f40778339049601d40dd83e903ae000458c82950de61a4ca918fa721963eb444390c480d7024c10f8043136a0124a0f86290dc20cf43eb8a3f14da292421e8669022206ec1f4844d01d2477415480011ada4bfc068806a8173087c02189b5009218a491187450e2a1c2c30f969701d25a8c9c4938716c64ec421e80ef07d2092c03a81bb29821b743ce8cb48127010c4da941f0c521d243a587150e161b84371861f2d2e28ac074966300624a7c27540779ada002c490407583d648aa035cfeb1e5a3eec15a84e28087507c035804304822a0c12495cb01e1010e0358043139a01dc03a874a80ef01dc2b889cc80ef010c035838900ee166422d40778de2273203ac56d071101ae021829b0c5203bc06e80ed00d6273429f85570a8601d44be406b81da03740218a2f053618a41238a0f12fa02e429f8547218219a43a587151696113c228802f2d9243ec2649281053a0abc5f3808e80870a6ca0f862900d6010c04980770c3e02fc076853f09ce151c0e689cd0e9600bc00e88ff08a2584ca77830a817f18a414d806b0086024c30f941f00ee02fc9b0870b0e921d143cc8a830d660d644e6810f248d010ea0f94ff00d606fc021842b0ab501de14d862900ee440205fc629053601ac049861f09d600c40e6966301b2069c8c640938e2a164c58e874880d718a4b4b862315821c3c2c890ef0a8e0302021d1e725760d4a003c2830dcd000e03686090c0a024c0018e5f1c8e52746918007177e17c4009ca2f1af1001e69186051c8e01b430487210c72009c45792e71cc636c465c8951257a1bac1408a231cce289451782c91af2059414390168007182400180070742004c36086db019e008c26184b324e215e403c8287179a0fac4a68042802718ac30480132bc6109451782bc80270e840099253162a45d48409446802712f47c340078c12551c00395211f01001e1f7860900da08c412781bb2a8e18142f390490726001c3a98bc7027e0e0c7e28805224205443b28127035201ac3998f7527a60ed2003c60900da08c412781bb20920e4caa3862b0b0a23a43028df91bce2e8c09f85f107063f146aa88050b5605447ba87bb20aa071c8a181e720b2024427d92532af1000e2c286090c0a1c8401388af13f241ec05f80070376000c3998f750f5e5adc1f7906d01ae004c2e08b988027552c00987531b320b2464c40d78b0a41ec06b9270800701b4304923b000501ae93c87531b9e393a001c3e903760a1c80c800301b62d8c154907f00d6294c5c9400384a6441400140078b0a41ec45788e90c0a4b9c4f591ab14f605e403c8287022e0fac80c84e30dea567c96c842b000d045e39983dc817f22bc5e64097817e3202049c95101250256b059130812718240498095012e045c6c48a2f2a95045e3028609022e1d4c011812316563552091c6db0d76382ca7a91c71ade350c6408d85195e15ec4bd41178f96551c0678cd8812f01b43048605022e1f2c68d95470d821b6c2bd91c7012e0da4672411780da0f043068605022e396431f91310be221ac5e887ff10fa22bcae992d50502331a08bc75300da181436086bb0046045c2bd8de71c1e382c9738cb51776026447841178db61b041b280970137394ca318c3e812f44c4437886b0ce621f485b86b6812b024c03686090c0a393c739857b1cda02546c08d2b078239c433a95930ffa42fca8d8bc7115e330204ac6091a56182473680cf0eae39c46fc8db71e663132049c06d0c1218140498e171c9e133c2bd8097012a360469584730d9a1a8473888a70e5655a43e483671b6d025604a8d2a812f182433b8e6c812b0d941e0872f0af6239c45d86cd1016211c3a540938d36183403686050e421d4c04d82e11bce383c68d8a2f1ade0f0408b86550cb219043218023195e19e404a8cb50d9222bc1ad9333177657b42d4813f11e23fbc8048fc72cf6024c2ae856f0d86289c88c9000812b0d943028a5f14c6048c40187fd109a) (ReplayFast.packedGroup 6 0x7244f68fa910321eec0e6893b26a6028c4638a50839b26dc0e489ed1f52205c4538a99267e27ac55341c98eaa57fc53181c913c624ea0e4c9b70106020405188c714a2051caa19352838f27f40048a04806b1c642c485850b0e014c7b78201006906d61b081e50ea206d40e3874f0f62554a0e3c00b03ca04e44579182836b07940da875106f506d669b8b7482fb04e48c140ef8e9e03ba09cc74f02fa0794172813901de043c140869f119206d406780cd20c610a4a7a828700c6071c2fc92a70081071e55b8901103905f6087828101de071c0be83650ea21bfa0e3c10f050203bc09c87512b1e071c3ab806b06ce1bfa0e3ca01140a043c17280171bee01ac33b81a5808e034209cc2e503ae002c15c87510e9e043c59f82870d3e0a7446481b50bce069460f81391bee033433b83330276051ca4280408273043c39982b9050a1d5c09c841100d647846f441a583ae002c3a7810f05ca2cfc15c869f119206d4143829d03ae002c06780cd021e4a9c02085f5034a051c9a441b585721ce42e286fd2851061e5da8d751a1d054697586fb02aa01dc0508ead227504c62168e0c8237006c0a8405da1660c3202bc05d06b6017402b848f254e013445783eb08ba2092076d205062501769058f81115e4a9c07683a100ae2494364804d07da06ec24784890c0a160c390824f0366416c13c85ad1f8a01743988d372be230cc08d848d030e099c2359011026200d202ec6c9149e1cc4519805d2a8103b649286c9254e0134390800b009218e407682d71ed61b7c02992ef27561e4a0a9c2fb2c262c1c17140579046015c45e91ee82370fb40dd824f009203cc0d9905680af01344b5873f254e47bc411805722fe0c4487087b702a618148d990390236178c2748441036a177208dc1bb22fe0a740e381c9023648620a9c35b00af25ac39f8ab110464a9c8f7804d0b0618148d98721061a0c4c8709311069a0d4406c87d302a60fb4705831306a20d3406c83992d0e1cc402b41c783760f9c0118faf185634040c78d5a836b037445840538066014a0a8c02b0125014e362868100a502be04681dc80a70b5c0ee404d815e1c84026805302a21cd42c1846a82a347bc411855514e502be45781510c0a160c0da85af0b6202ba0dac151254e013439a85830e421cfcab4805682a318149538053009a1cd42c187212a1207345398a890e7e017202bc057115902be0da815080bb1a0c6518057803e255a029c05300ae0dc41b7836d009a18148f78823038e0542029c05706e20dbc1b6804d00a618dc3658525015e527c01a815108de4e92029c05700a60dc41b7836d0e3601342c186370d961494057949f006a054423c90c709ba075202bc05706de0dc402e8089091200d202ec36f009a0db4542828b00af0dbc1b6804d00ba015c5424053809a0db41b78053015e18140e340af8b061b2c057826b00b231ca0e3c5830b621cfc31c8b7724624484456405386e20dbc3908053006a071ca0e94c12071071e8cb836f06da013436492e71c0e34cc145848c80a7482c9fc805281271cfc02dc28b1561014e90a8250809b013404983710d8a071c9738150809b071c362872100b60164029804d0c6e17ec293404d838e0164049805b0d8a1c6c02981db0626013401087210dde1d0435b85a90881077635c8e210d79071e0e3848f23dd076e36288c683b31b1497341d586e20db4ad7916e838f024c1b783710d8a071c5588035039b12248f741c781260dbc145414f86fa043a049c6050126160c91887350e4206d424789251185024e30281c70e6a29cc34080930d8a0ae42c1872109be0a9455888c300b601340298b0b029e1e3c18886b503930a7412783ef0366000482a90491e6e415c7c582b109f230aa0e3c0930e6a1b142c1872109be2ac4461805316f5024e53986810d8a1cd40b9809308520ee499182a4838730945ab822f189906de6b68fc4836b05cc39a84bd0952163a049c17306e200bc39a8093267106ce11891fa8363551c0d4d1e500d5035606c80db01aa0d7c8a18c3c834f079459341a387f205b20cec155231e47cc5bf40f782062f0c0b6401981ee006468a40f784fe03da0cdc3650e5a202444e9593072a1a642b9815d0da50666a77939c832b0c4c0278944831f0a5c1df8000825305040814113835e410a07bc27b196103360668373031e18c43909333031e07c4143829d031e04a4024824721e5033607b85ef031e2dd439986310bce03342f989051d35033607b85ef031e07c43188b750bce04a459a87cb02260a745dc827523da04fc066838308f6524207bc0f716ea57040899569160a0d9c4a5827f159503de5ba913f0ea2063c31881f1025203dc399913f0bce040c2f98f7525be26947a38cea825328bc399913f0ea2296c47785f313f503de5ba8733031e1c8408981290bce0a7413a91ed129603341b1836708f612249aa8ca321ce423c0b685f3027e03da0c7ce2316ea1d445178dc28253063c094800906e504a62f391b326b6511c094847b0276065452181131136201c00488d92b8207148f58b04832b00242f7418f801205ba04acf49012a1844437418983120636385829483170dfc3e54189852a4b7c31985610e76148c0c180090312250c336810b1ef9062639d8180830749d4336418194da03c43a3832f0df505f66c081e52555))) (q (ReplayFast.packedGroup 6 0x24343998f75227e4b7c07886a50ae21bec36680c1163e240c23f920b165903062b886c901563df2043c07f168a040c099843f120e2b7c5878087169219dc5b38aff014606940b640a387de29a2043c75316862c3c5a280091676040c69b80f7166e1d5c2bd8aff06ca1cbc8e9802280e71d4c5a18b4500122cec0818133121a18d40398adf161e021c58f80a30d822d2433b80c102da059c2f38f73166e15ecabe956915fd021e3a98b4300e62c3c31a8103026610fc07a80f7050e021a07bc7531686002459d8d37166e15ec5878b45020604cc0b6836723ca259401140f580fe01cc5878adf168a040c0998907169231dc0b686f7008e1c0422380f681471d4c5a18073161e2b7c31a8b4500122cec0818133121a2c7c0518b49018205b48a586af071903068f28f792819028e3a98b4312a6409a039c75316865304385807312861d4c5a197030d92002421f80f32bda3c02039d4c10e164b7c36480090aca02c44a9932500e5021e3ab92bd07da3b3a042c155049e06cc0db408395be1bdcb1494d6810334045be809918dd01fe06087510182020c04280f5010201fc0828161010e272405187290e7203344d695ff2a1a27820b0c0c101fa03d2082c0f50182041404380a300fe03d40418085135a54348e389e080ff058406080f5010e07944e48729014609d4040807f0e721d3c2f380cd038a29f20b0c0c101ea021c0f280a304ea01fc3a78a7d0a42018a051c0c113920f344af4087945e03d2040c0f51192021c0e688a310261ed4051933f010203040f2881311464cfc06781c6810303040f2808301020d3c08289350f964d4c52640a3810602044d681cb148e4d4c49880a327f5021e464887d0182020c04381d503b607240ee81e502c229aa0eec0870102033c9bf958d083e480c15f828729de1164074821b1d4607b40e741db919221f445180c103b6077c0ee81e483bf020c0428a6b1526254451490e90e06502a0eec2b903aa09d4451881311264cfc0bd81c70d3e56344c694ef2cd222bc1c341db9192075413a87ff019e03040f289c92b4226b20eac8a310fa07520e5c9851359072643e88130106021c0e481db1f52072a0edc87d1026276c7d481c883ab0304041808703aa079499f8105057229c4031933112a229320eac0c10106021c5359331148e25440ea829c83974cc44ee41c98106021c4d09331134d071e3e58fa913cd071600a8f7281eb072406080f51236071431a8a091336071c02489bf039625cc9b0970317c9072e040808514ca496ca8d41c79656266c0e28a090c9e03d448d8083010e284c0ef933f12e622a4457888313ea4cc40e341c981820ae44df83cd129d07160e580c081eb020c042899b0392076c0ee950d13ae03d43ab8a1281eb03d44b9899b03be282207ac1c5133602140e4808303ba54344eb80a513fa03d48cb89f483bb266c504827f129d076e0eb80c1001628220e5c74f1409072606082b9078626fa0e2c99b0182075c504800b05720a7413a8083010a54344eb84330eae1ccc3a3806f142503d6041808701021e8a060c0c1143207240f380c11432071449d8083010203d444287bd03c608a448540f5838a0304041808726621864528857b0c62298c30180f50b4e5b0412541c58106021c0e58635038a1fa48a788a103b629dc9988a510e424af454c933f154d07160e28991018228640408a9912c6259a0e2c1c503b700240e541c5838a28d40ed81cb00fe021c0408a7703ba220442688a703d62a9c16c8053153207a4056850108fe2944304839083d74cfc54c41e98396020404281e8838b076c0e58081010a02c454c81c514ee077444088a7267e2a9c16c81e99d3e53020e2c0b100fe071489b90c71f0a2c9411f84d905a1076e4f681cb03b6206444181dd03cf002453b41dd8106021c9988a5100ae51a453141cb818228640e4c753151905869988a4681c3297416c8375081610dc00340c1953203840608aa703924cfc454816125d62942070ca9912ce0304553933f11561fc407086c91321038604080850ef903064db80a301c226440e580c112760724041808701021d04aba863114ee1e8c52841cb8102021439089b714a22a640b087ef14c90386060893b0392020404292a30d8a29440b0881903b627b416c80e12aea2da474f89b703965bf40a38ea881c324ec0418087010229dc99888850f7a03820edcfa9136d0586060893b010602043dd80e1a6a626da060c1dd0392079c553903d0e1a26dc0b084110c6a091c03f947106b60eec69081e913da076c060813b01c23dc407841e98d8a0b641e941e7936e07740b081c90c6a091c54c933f1156206c7d489ed084610849998711127a28f20eec1dd154e26444db8a9903bf0204042934e83bb259c4c881c91532058431a827d03ba47341dd8083010a4af44db82871d965434760840313d9077654c899104fa0204042833f05e61fac44a93f107f505864db81c9048e483c0ee89ed0392292c1dd91e7067e091c03f8081010a26444b3827b02c20d8c2048407037a0cac4798a3c83bb07248f3833f010202147d488170fda077417a899083bb0724123920e8393242c0e48a8d14ee26dc0ef81dd14a1077e0a285f71315077654680a3136e0204973893b11e228bc4e841db94de3ea20eac0a325cd073605188c68393020c0408a8d136e) (q (ReplayFast.packedGroup 6 0x2f645eb4073857205e4603403781d6108c0de80b503fa07fc8a293c3081500ce0048e6c806315ac0509332801f2d1401980871692040c0398b0f001e01b49ad91b3027611ecb208114801f021c5a48b450cee00c45a18037020603cc090800f166d01ce0438b49168a19dc0188b43006e00cc08183a100ae048459b400f8066003c58d890d00ae13c403980d915be2d140438b49006e00cc018800f1636040c04880c3004e18e4121816d159a07fa039c0870066015c56f8b49168a003c58d8103125e0b1437b8425150d00de4a88033820600dc6b6808315be00cc43488072e1e0452019c031168601cc01b81551ada00cc2668b2d001e2c6c4869377166e13c42b48997167659848b0847b0cbe196c8e18fc8810700c45a180371ada2cb4081808304ea0454402886726ee2cdc03986cb006613340078b1b121a13c405585692946147c59d847b2cc1020e03980371ada2cb40188b43001e2c6c081890d18da2dec88b85a301560eec0b684f127a22cda039c08716922c7c0818037157a2cb403982752a222d12039c07315be003c58d80830166023c0488b7a8167003c58d80871692152c23b8c6d0d9a54545a2408f810e2d2458f8b2d0a06212c44a8bc91689020e58f8b2d08fe2d12039cb1f006e05546b68abd0066021c172809915ba023c06d810d12ba537cad380bb003e0b742e884f51fb23fc41738fe8806f00cc5968031010e2d24081803715be005c0b6836700e62c7c079862f168a2c3c23f8851010648740d5909080e700dc0438b490062005c37b863b0d8e452c3c3929f161e2b5a01bcb45001e2c6c01984cd00622cb45a1808702061b241ad80371132226c4278867100e01cc16289712d360c3c58f80f304ea024423f869d289602cc281816d0a961dc40cb91e480e72d1401b889910ce2244408800f163600cc2668b2d00622d0c043810300e62c7c079869d0c5e2cdc7c893e7019605b2039c35b0d9218ec0588289261603b49684037801e2c6c1ad8033099a2cb40438b4917922c7c31d80b1051203249854033965a021c5a4800f163600cc01b82c500e646a45a28955266a2c7c4528895179101ce6b68b4500622d0c01b82c500662cb40438b49001e2c6c081890d266a2294400889510c604545e4937704ea2c7c59b8b7b015613c201bc00f163600cc01b827518d900de0198b45001e2c6c0438b4902061b24636835b00f2426c4a5826506ce0d5c0b6403380622cb45a180871692003c58d810315be00cc01b86f705d6005c6b68115100a219c9bb95ff166d00de56f81032e1e040c56f80871692003c58d807302da0d9c5a28037266901ce0438b49020600c400b8d6d022a200c4539335168900de45288ab10021fc440d837d05e24a641dd833f08221152019cadf010e2d240818033006e021c018800f1636005c0478ac523a2244a019c0330206021c5a48adf0062005c01bc6f7125e2d12019cadf010e35b40aa808f006e00cc56e80bb1e7a037401084eb1fae0b9c7f7403382aa35b401985110a1e2c3c4de40379ada2b7c0818b0f24ba0452019c1551ada2b7c081970f1fad00c604380f7022600dc00480f300662b7c06180311ada055456e808f01b6037405d810d09da007c7f78fd705ba0b9c7f34031810e044c01b80090c6200c401980c301e62c7c07b8b49168a2c3c33b89c71f325b8c0824033a41601ca018c4ef006600c40108587135d01ce5a28b2d006e044c58f8abd010e2d2408180732a2100de0078b1b048e43cc099813b168a003c58d82470c6a044c58f808716922cb423f8037012207fc0d58009167659848a895f4806f04cc089953f09262d1458f8b2d08fe04ec0078b1b048e075c07b864f010e040c0b08a7b2c1e5a940ab8f8d1e4a3e5401b827f0475058658f8087167603cc8da96608267021c5a48b45001e2c6c123863502262c7c98a81fd012206ac09988af165a002459d80f302a311fc9ae95f48267003c58d8635048e07f40d593150122021c5a48b450cee044c58f810315be2c3c428816d289e059c07985e7138e1f9c84691f0822703dc0078b1b010e2d24081811302662b7c5a28c77034504ce1ad8288822718cc07b810302262d140a89101232e05540994151810e2d245a2811302062b7c58781151006225c0bb413380e63a92089c9511ad903de0078b1b050e044c09d80f70d9604cc058931482674bac6b640f784ea040c099889b100e03dc089828702a2482c6b64151826622448a78b1f022604ec143800f1636021c5a48635048e4c540fe944f061206ac59d92e72bea2cb2099cb4504ea021c9f78b488227021c5a48b4504ea040cae68114820b11ec40f40f782da03d603c91e4810f05240078b1b0206033c1368aff07d6063c011407384fe2b42007c1030ea62d0c0048b3b168a003c69b8b2b166e2bfc2bd802328c62b42007c0870d9201cc3a98b43001210fc486800f0c6615943e08f5309a60304078914b0305003e21f80f501ee03acac3800e81eb1d4c5a18009020603d457f8b45169219dc0398abd16761c8c12a8cad165903de3a98b43001203cc21f80f507da01cc55e8b3b020604cc96f84ed01ee1d2421b8223022605b207bc7531686002427680f3087e03d41f680870d9201cc0818133121a03c43528571217a112c0a8905681eb2d2404386c90ea62d0c5a280091676) (ReplayFast.packedGroup 6 0x90c89980a9207652c202dc01b145e01dc02d863b0fea3a8408e405b803600ae073814a803701dc061808b00561b140cd842b00361c2c389914b0e86532435b811b083a38f429f83530042029c4a29506803700ac0458077064a006c31d84db048603e200dca2f00ee00ac362808b064a030c02985a10036016a015c08b145e01dc0618093017e1d2421583250056090c9d88a912bd22b4a015c325085600ac07880a7051e1cfc0719506817f5584049c077235201dc517807f017e157c391809303ca2ebc09840e388560c948d08e251521024e03b94c90e1655844aa408b811628bc0718092833701dc09a802b08b20d4c372874a826b28bc071c3eb026a1152045c093084a28bc03b82430116247c548408b80ee024c12180e3011502fe45781a6812701dc01580bf01ba022e53684768057022c015801b0112024c0ff40bf86a63f0203fc9a300ef01dc067855f00fe01dc2b586db0d7611dc290814a80ff157c0f2807701aa1aec6c184f106e62b8203bca2f018606fcb79801303ca360c03b80bf00fe0a74953914d03d901fe13a81ed0e62181403f40bf83ca360c0df96f3017d01de0f2855f034e01dc39c88c90ffe2184a96819a817f015c8cb80bf03d906a60d4810e83db033409841bf8186004c0bb80cd145e07946c18189053a09d44ce81e50abe01dc39c88c90ffe21841c1819ba2c234220bcc425017504d62288453017501fe2c1807e82631d3c0f7810e81f31b149fe914b05062a443a340c3818627ac51781e501865bcc004874f021e35ec27e86c10db61f8c1e1829d0e8a104413a8713124e05e2061ca2f03ca5bcc00480f90e9e043c53f8d7b1cd601ac1d083c3008239a433c813117825a3c35f931f0ffa39242f387310186066a098c6c90c5e07c40df914b0e924b7c215813110621cda07cca2f2de6243c09a81f103560794004874f01f235ec65d8e6b00d60f0c39496f903da205436688cb2446033439c41f18c5e188456086230e2a16442a3874909d644cc5484135826a23520f7cd7b11be01aa09ac62d03e207bc366874b0e8a424c38a8135071107c651781e50012511c9b680cd0e9e03e45e08d7b00820f0c98f41ef945e5bcc0f2800903561d3c0f6ce69197639ac035909523b107ae5178a3883d31cac99740698df201a20f1ccd9052e2ffa0e1c1e30385079e1ae97268223500408886fa83c7008c08b82971aaa08bc5c641df83c6077c6f141e39a2e39440f180231ca207940ab88c911264fbc0678e5483c709fc61d41df8ea2008a0eec75103b730646ea81db04fe33a20edcddb03b6351c0ab88c9112637549bc8dd683b7076c6ea8dd7268a33a20edc0fd1831034602380d083ab03f48ad408f87ce023a0e6d1830b9102160dd83ef0109072e21595ca82af55a40ab874f03960ae45178751021e0d9c6f98c1f28ce37d20e5ca2f057205dc8c4816d965603320abc751057205b406381570e721c946ca82151b55055e0b6874f00d61d442fc81cb042a055c58141cb9b1a3d3c6c540c78e4e031a03fc72104ce2b2414685b2808f01fc02341c980fe487a008c07f0021071e03f8784838b01fc495415f80fe057a0dcc07f252106de03f8782836701fc44741a580fe20da0d1c07f22f104160828f04830b387464f82c91b35060e0c2800e82f3043c872806a82c31b1431795da811f023c0114121889204fc007411584f65882081c6552c2d0036a38835b001a289c36484770ac61b0a07ec0e700f6040c1df83d705722bfa041c2812b85004e07e80131cc60454041949d0d76008c69180cf01aa35e42788f9f02f1020e0bb808302c21f8c212812082c32cac0b041159cc641d408a949c82c309b40b041159a46311413f80830d76008c70580cf238e32e447c8114802703f46918e671cc6008c62295711136201c0c181a3293a5bb400941a38e42020c6918c4504fe47946d881770c624ccc65c951b1af228bc0cbc3ef0765060e0418d23188a09fc01195711136201c8f28db1030605dc7cf94632ad235e20c1c0831a46311413f80232ae2226c40391e51b624ebc72f8e2d1a4655c444c88671c8e51140074179a8c631120b0cd23004631141f3818f1af104866918e471b6238b4086c995001d03f609080fd145e079408640fd8ad653fc07e8189053903f60bb80fd02c105de2b592230c0e00a20b0c27502c236bc68f8bbd1c8a0d9c4ce8e2b0bd6352a0b0d5ff145e07946b98d1f177a39141e195a1100a201c43388d323fe06e47158157a0ea0332090c12102ae05843a88d8e82c30f541b387511bd637b4a32827f183904ce36385630c76148c4e74121824204cc051804882671d5c136836107ce0582090c121026601241ea86c1050e0f9c136829d02c20adc0da8ecf204d058668f8d731cc2063c620413382661d446f541338266055e3a88cec82671d5c1ea8751191e1a7c50e88c9019a06e2090c0a31466012208ad5d315e9044ea7781ce821b1d3c72d40758ea601d2082c0511d5903de1cf96928197032c5ab40f3987e2d5c61a814727a24ddc6a194a110d103ae39983eb0175032e5458bfe8193008c6c28c0d19b2350c13f859d2ae1030e7348c47052e35ea05dd21308a902d60118b6f022e18fc04740b3a6f60e0a047cd6f1a36063c61f40838106311203ec74b00fa19b2041c2b91af20efc691407380e6)))) (q (q (ReplayFast.packedGroup 6 0x23243ff87570e9e010403581b12d0209fc5a940898062006caa4408780620322003c089014e02b407081c1037a001a040c031019600c400d801502ae232440980871eea0a143ab841101022554060867f058a551c3a7809a81831b6c0b0409ba53201aa04bc6a501171b249d58ddc808b1b247ba8044810f02040ab88c9112600c400d874f0ea2552c8388a4308f6567458840818062006c038d183027241c2022c1751652418c1ae80a712121cda018c0450012006c00a803102ae233c45380710ea20204a168ec7142a2764505897513e250344ff4081802a0114018913f14b501c67ba913f002a4b7c31a873729822494b818a2b01e245b40538688808b006c0ee808702ae23240408045003601c43a88b9f16ba1a7c5b64071810e01c489f801525be3dd40458565285a1b1c31980091a6e19b452292d72219022e3a8808702ae232443080810012006c0b683cf263e04a42cf40878016038c040801b00121d440ed8d4f19e22e7c6f58d37028e3234a0340818036012a03bc00b247101c614e8287008b0114a1695e90539011636480451eea005496f8b2b227e002435280f11eda03042b88749053a09d40ab88c90ffe224c15c801b086600a42f3875103b601c48f2931f171d01c60bd8cf0808b0054018c94301c500563858733016600c402280710036005481e800b0ea233c200ac071006202cc3858287002a4af2038c0f3008a00c406a80b300121ccc398872300463e7c680807100ee02046808d3119b21c246cf889b06d21f6c672817912260eec19f81e317fe2f341604081804634c43998cd90e46030c67283691b3d01c60228d31008a02cc399802301ae31bc67b81e317fe06ec0ad40458102011400d87330e620d84496804501aa1ccc04083610ea2006c0388d4e8103011401880d501661ccc398870b010e40f414e82750101021e022801b01aa1ccc398875116f202063a8801b0102021c6a28d490cfa3542043c75107860d94ad09465100a372447b81de8103006c6a78de100e35a3458b4045806202cc38590eb006202cc385856b187a011425e87e301ca19ba022c0310d821b6c39887130d6e5a8c3998b9921c2020401180d5008a021c1f58079028a00043498fff2d2a1b72022c031016615ac61e86c10db61cc438986b72d461ccc5cc90e10102008c34d80d50c9e1c2c038808b010e0fac03c814521963fd40228155278604040eb8fad110e14c4868408b8d821b6c39887130d6e5a8c39984c9010e0fac03c85ed219901c632790b121b2436c29883270daa20fc4298551020203ec7ab80711f69020639880b300123e7c0118733013635ba018c08101d61ccc0718023017e02cc00487311f3e1c8c0c480130062022c73b8d851ca646f41b2963529fa21fcae38c0a811702cc07580310e66038c00481890ad602043988f9f01aa022c04b88d11ab6267ca7f80d2811700c40c4873301c6008c05f959328c622445e68c5729ae30aa018c56b0e1611dc1ad874300621162040c0eb0e66038c01180bf0e6202cc0048f9f01aa1c8c38b8cd91a62348c3e5856b031240bc68094ff0116020423b835b0d9a26a45ff40819a02133c637808120a6054467281ab2249022e3e584cf1a62346c66c80bf0d92022a075c0b3031a03aa079c18d016503ae39980e3004602fc39880b300123e7c06a872301d6336468d8d311a4640bc3e58d01099e035c045cc6f20a6339400789390bda219442f8167109a565404540d78ad6008c36483e70376078c06b40eb81e61ccc07180f91b0a03ac13f8c0c81f302cc38594c10e66038c0048023017e1cc47cf80d52b261ff40dd968f017903ce39980e3004602fc05980090e623e7c5e681bb01d6564c3fe95d281d71ccc071873101aa35bc6aa8191001d038e00d804881ab02cc00487330e6203540118f9f1a1e359471d94631869035600d81dc81671ccc05980cb836a032600d8f8081871c4c38b80c2817f19d433c8e76816702fc0598d0f019234c43648bff01fa1ccc01181e30e62346c66c86750f9e34042b1857900020f9c283835b08ee1f2c36689a881931cc468d85750046032468087d51a610326637802317fe032444a80d4819331bc3998cd9021e008c391887f01921f2c33c9547019633941b4875f112203569f88d3081971cc468d8717014a2acc89240c98d8e1cc468d87130db60bbc35b90b71a45030e9a38743269502ce05f80b31c76030c3988e530aea1ccc6c2836500461c8c0648a331cee19e445c88671362003a064c7331b0a0d943988e53179a352c5e581431f01030e62880fd0e62394c0868db8816702cc03c8365004619d405f87330e621c8c38580c3189a30fc61a8575019203cc60a81e927da1ff423f837d185653244c340c9986a1cc461f8c4d06ca02fc38580c918561b6406593cc8193008c33a87232515030e0b480228167008c33a80bf0e661cc43858c0d1aca36046b780fd04fe1f3c6ad80b311160322059cd6501a602ca05fc73102dd02ee0ed85e91bcd02a6212813481172f2c5be8bbb201a2e3203bc07701aa02ec35d80cf084a4ec40d04077889e03ac142405b8ffe00ae3a7814e803728bc00d842d00ee08f49e3401b8036016c015407f86ee13ba02dc0770c76016c385929e80b701dc00d8a2f00fe016c00b890f0186022c0e58ddc812707fc81d82028117) (q (ReplayFast.packedGroup 6 0x3e04004920b0112004c71d80151796051c96f8af10e9210cc21b8d8501e21d14a0385710bce00a2072c4250152483a070c951002a558206bc6c90159001e00380d71985001e698800712822afc011813d1b0a0f9c0c78c5081af035c36080771f01035e172814300ff1b0403b404399d6306c6f0827f01fa077c6f3946506ca35240ab804311910046008807e81ab00441bb40cd80224b1a02ec01100b9032e00884708193004426f40c7802240f205bc011186502c60089574815b0044a2540a7802222d204dc0111441022600894c0810f004491340818022358a03dc01108d901de008902680e7004499940678022530a032c013006201ec0c3894710f62df2030c1551ada06ec1f68ffc80bf34c46c28e6d1ca617c45e5405180221d02027c011253d012e00894c880830044954403f86da1fe201ec01121d900eeab48077070a1d440058b9f19e200ec85f8b1680770e143a8800b009600ec6f0880711a6031c58b403b870a34dc0244011aa6a004439d803b009e0a1c145826324a100ee00884c9007a00fc02885b90276020401d87211ada05bc008918f262a0fba01fc08100225c0c39d8ed9179a463c189403d80221cf4390819d0e765c0c01e83130102021a01ed18f002100ee03c803b00221c2c390870f096e1324782816f0b72178408281272d4900ee376801109923ef200cc43f07dd00463859555007e004403c8e8c802300fc00880191cfe00ec74b85d31d26019474a8e990a5e00f42dc80411d2234348e583eb073a0e7c0338e8e808300ec01f84bd1d2d00fe008803b2e061cec37d8e890082018403c970300be12cc2548ef71e423c1478a852f07d603dc01f839d1dd201cc787405f80f216e4b81870b0e1e176c25e805f1dfe3bf47768461007e0f9415d82b51d9e4934000405fae060fac1ce839f00be3c447788f171e123b8c296831b04320ad40e4405fae0600fc02f8f1b1de63c2c772852f00e7086418d82b5038d017e01f805f2e0614b4686846123960f9403980671df20ad47754073ae063b8415a8eee80cf5c0c10c81b9034a0c6c76e406180f25c0c74485b91e3a3c7c78185d31e3214e425e83eb1e260e741cf92a51e1a3b9c8e581b880831c2c38785e48023006401d870b00f200447828ebd12fe1d22008c0792e060104744805f00321cf4390860b0c9e19b40308eb71d6a3aec75f83ef0a5e113c2a88eb910a60c6c00840618e42182c03c97030e761bec7f98f9b1fc20e1401794ef2496019c0a4806102b2091c1f7970501120002030d7031d4a3aac0918ea680835c0c00c803b0e423a2c74a8e991cfe3a5c01e852f09663a4c03280790c1658ec746864f1d0225fc2a882131d1e214c18d81b280330574385870f0bca5c0c39d86fb0d9a006413a828729de0184039804101021b6c7298d1b2e061cf4388873b0e1e396412c8979201e36b426682c516d23ee430f830f039e02c417040418e420102030d7030e761bec00c83db2e960a1c172924d00761c840308f1f1d323be478d8eeb063214b415a82df0ff6020434880a70f9e30d2030c061042e171cb818f191de63a4c772803d0a5e0c6415a81a2803300ecb81873b0df61c8400c80ad00ce4f8cb91830d01363b6c2e38ed4815b5c0c39d86fb0d9a1cf439080a7010230d45ff80230e5619d43e78c2b187a315c5d2889f0d2e1a5424b85c71e3e3be476d831905021fea053c7210062314200cc721003201060188c3e80335c0c030803b0e761bec03393e32e460c3402084bd00323a1476b8edb1d9a3b2c76a8ed31d12085c2978f5d23963432020d70311c500eeb81873b0df61cf438587210e1e179c334803b02ba177c0c98b39014e03f40208ecf1db63b3403382170b7a15e49f1839b2e4641ac76b852f020e105c76a40418bce1c2c387803b02ba177c390873d0cd25c0c59c80fd016e02b439d86fb07b65d2c26596fb08f6077c028867504d100f6b81804080775c0c01e803b00833a240838e8a807b1cf42f386692e061cec37d8ebb1e3e00f475780510b7216ec78c85490946368c1ed8ed6807b049c390858d2e061cf4390873b00f24e74b078f031dae23d418983ef00c62f3201dc5e70e4200ec74c80411cfe14bc328803d1cfa049c2c681552c1e3a440eb88871cf500f6028859b0b763a442548e92807700f40b8885723b61f4439e85e70cd25c0c38587210e1e01e40b785b90bbe176c028803b1dda0414b908127273a00fc0668ece80775c0c39d86fb07de0fac07b8385073a116401d80cb1d561e6c753403b80ce00ec324403dae061cf42f386690e761bec3908ef91d7e01e40b78f070b720fac02880f7070a05cc7588eeb273a048c76d403b819200ec01c803d097a3a9417c8e9c80833a5c74a87211d323ef4328804080cf03540338e85056a3b22033c2bb00cd0356b818e8b1d9a0ac476e40d38232289a066c2bb25ed032e3908198819300fc01e8ed2818303f413082c0815b326c95640a78e4202dc59c8b2104fe326c7294089807a12cc26184bd01123bfc7818efd1e0e171c08084611d6e071408f8fe0813700c45e64089898612f42598eff1e0648dc77e4087979a3a92040c721006101ae06681668063006c018806b2a9600c4035808701c6055c464889300364fbcaa3874f0ea23c8a035c01b006241c4044801b03760204018800b02ae) (ReplayFast.packedGroup 6 0x6c0058031005e22bc071815711921ffc07383ef26ca1d446788b7923ca364a017c031005e18c4027899d053900be00d800b20e100ae2189566803f18f4028400b8076002c15c80ef00c22dd2005c00b02ae2324449805f003e0a7413a86870e0a1ffc018803b005e4a8c015402f8016055c464889300be007c14e82750065007e01d86c925ce00c2005c031003e16142c3871900be00ec5ba800b0d8a02bc01a401f807601940ab88c90ffe224c018805f003e0a740248055027600bca19847b148601ac342402f806200ec026802f07de0ecc018805f003e0a7402a814d17aa04ec0248053005e055c46487ff00b2419caa3405984fe47ac3a88c0e80ab0124029803100be007c14e802f02ae232444996cf08f6290c3e5827f0ea2308a024c03100be007c024829c803f00bc0ab88c9112600c402f803b04ea53bc1ed86870d1a19cc23d906700a6016c00f828b00aa0e4c02c824f07de3dbc0e9898080b753bcb6787330191014e0ab88c911261a3423d803120ce4fbca20802f80be00c403181571192224c13a868d08f6419c343870500b5007e00f802f1406014a035c705031500ce3ff803280cb2dd40da8061818e002a02fc951006101260ec803b8036012402f803b026601c201dc05f0572018403887510076322434f8ce680bf017c0da40619192055c5ba807f0369017e6568030807700ec451803100123d3c0dd801300862e6c2bd805f19b63174679940d0cea1f2c36b8b2b1995017e01d869f190632541b39630809305f40c4800b02ae23243ff889305720a7413a93ef0d0e1c141be87cb20ea00c201dc17d00be00ec50e8048807701fc01d405f807618d4470806a8067067c0bd402d80ee3e2421984e522561aaca004011843e292422b400796662df2002c011001e34c40038bcb027e00146ff822907a21d4c01980132cf6028c6dc4011801e34c40038bcb000a37fc11483d11b0a0044729805f02ca03dc19d8e3b0bce281a008cd31000e2f2c0078d85217e20143dd8803114e04fc0028dff04521d4c736803324463d3c00981e10d9a1b6c030860f22a639da003c0111b720014003956907d9001e07880111b72001c73b80410f7200b400b80651ca646f431a800f000a0f441d98d85013a325a016c01101ca36e2008c0810112020431a83f1000a00442b281331d66020400881331b0a003c6988e532c8a254471d4011810203c454d89cf07e200141e88d8507da00b472987311a6e1e1c60591bd002242d2016c0051bfe104c661800f1a6200b41e38e771016250c4098713155902067c080058102033c6c28005198634c46288bc5050e022c69b8e5281170d9407e94210ffa202436086db0b721cbc011826d052e07545d8906908220a1438986b72d4641942e1868f2b2502060028e770102394c0458db9181602545e58c5101fa02640114095800a10fc020809481331cac33c8d3106ce330c54a8c51178a50845cb80c5022a200c3fe834106921b3c0d681af0fda229c4e281b705ee1a9c2be884101321342045c005198610fc0708a2f1c3202a404a8d850046244c5e58f3d29e202646288bc5050e3e3a002c35b000a02a448940059536382c5178d851a6236e40398e770102394c0118679000a38ec00a81e901161ff413a80f32ba50016729862b0c62004c736863f0009022e63682c506ce02dc2b99635102a4da41fb4081953613c406c8b290e621a6c045801301e2162caff8a2f0102256406a93ca81172a6c27880db01b20d7c01186790d3605dc3988d310c1a57fc3a292d31b721b34208836707460b14605808b00ae01cc9c8863c800b39b43068f811a62001407095ff145e46f40118e531b0a02fc4bb40059a623e040e58e77153636e41b380050d8e01045e581af004602fc0438e5309e20d7c84986cd27ee330c9c880ab2875021e2bd8087227900160118d311b720d9c30680bf000a394c96a857b010f1cac8a34005817e18348de8d311b720d9c7368f81039639dc3988b2909da03ac36694f51b0a1cb497085730aee021c71d8057000a07441ef40eb9c32459c72e8577035e38ec5e5805701d503de0a089110bda1e92078c0f11bfe1d4c01940f181ee10fc07840f781ae39b402080ea81e3022407840f381fa3142078c63511c2062404a40eb8c9e3e0421f809511c218e405cc015128502566ff8a9b000a091c03b86eb017202546dc40b9884a3d6c48940959bfe001403b86eb0012091c73b8cc315360fc416483c901ba29541dd80f2800b34c454d8e6d01d636e4605836701e2394c05c86eb000a2d1403c80f3048629b4a7a8d85004602fc04a801300064d6c97e944681e71cfc69880f3035607fc0fe83ab055604ec9c194bf08222f0a079cd31179a5432002c0051cd902e670c8d311cee4b9c0568015002646f431f90dd01722214366881b25ca1d1a078ce6d01e24b9c002c005168903c60758c0b1b7234c454d86eb1652475c2788a3b077652fc20884292532361440a8801179a574a032ca9b0e62472452d40059c7603c45e5814104560014327812d1232038469880791b7226543d680651332394a078c041000b193c0968e3b1a6201e40a2800501d636e44a3899500263e0472992230db607aa002ce3b1a62330c0a28e191796055404c822b000a1284ad38bcd1f8503ae003801681cb2a6c69880e507a2))) (q (ReplayFast.packedGroup 6 0x62400d807d001602041f080950026012c014804f089204fc007404b80120624005801b0102001402d80190cee004c3a492d32ace0054045809d0c62012a00dc05b195a00543a280090026006465686cd099e00141c788a5112a13cc52193ef13ee038c13f801a80b741d405c405783760a1c07383e71421012e2bd80952afa01cc04c40458322003a021d54707020e0c1b295510ea6018200ec04b003900b601681772a8e008c33a8043002634dc91192d300321b34208804500220d9c1d182c9039a1b2402b9553019a02b409b95112b21011600c9547014e02941c580a12b21010e0218177008a554c0119547005a4de40dd889b100e0e0c02081472b21010e0bb80452aa6008c33a9547005a037c34580432b0901160bb8731005a25444a1874500321b3403d4043828a003a016c1772a8e09fc721401d915e00544a18019003a0014aa895532a8e00441b381370522016a00ec753115e554c06b80130aee551c0088367026e006407080230cf2007403080052b261cb406f884902064b8200ec019018a008c33c88af008a010c05d87cf0009004603a80ae801b004400586c9005200340168a33003210dc21988af00ae465c09b805d061a0c44246931122fe00741f3817f01dd017636488c70026133c00588af000a09d4033871d06c61c5c1ba805d08f6000c06485b280bb4eb4aa38891203a453caa890df15cd00b6364800d005a0c341ae8ab1005210dc0598a6d0e8900b602f800d005209d40398437086a28cc00c8005124a0174059800b026e554c069802d25be025a016c02d0e9a01c202ec92501661b2459480970d4a18f42c5805c80bf012c02f40678226103202fc02900160212006c00d0022100c863805e801b003417e82d90032100c01480110016001402f81ff03f618e4317813b002604dc1d3955280bf002c16c8005001a06ec15f82d50052004421983e70546008c00080f901f603ac824875304fe00ba006d3e305b20cd404682c50052002c3648073086e450c37d806f14da09d4006803d837610cc1f38001055e03ac3a9802e8053002c364803d00ee02c490580050026019c2b589d50d9a037416282d9013e0064491900f0052200c43285e7001e001c07183ef2c4e42fc3f9805e81bb019c21b86c900e60c3406e94ef13d1037638e871700b9027e03384370d9201dc039812f000a0b1416c83ff003224f4ad4848080cf10dc03389250d49019e96f920b002900460058011043e0d54033405984b2016203dc979099e04da008c0050d92002c10f809f0022037403d8c3d08721bec00c86cd0dc2291407682750e6e093a076c6c9063e403a06ec43d0dc61bea069d5470143037c71c955280df0064364806e802310d4957809f00f6087c00586c904a6506c0858011061e3da413a82c5003201be37d806f0009027e03d821f00164d8a03dc00b011201ec2b892b080f71b2437d80a100a1002e005801927f2382a006c1090329002e002835b0d92002c2b186fb0d9a00349c8809f03cd00361ad800b0d92158c37d86e127f22a44285400b8016037423b856f0aba4fe41ad86c902d651c400680d300f60c3a06ec00b29ea0faa005c35b0a163edc285821f0d920d6c34d93f9001629b204fc2c5013d002e19e80dd0492090c085801101521b0c0768152800f002c00340058016001205fc00b017d03ee00581c281f3002c0f140f780160a9a047c00b011d021600580848177002c05d40f380160612078c00b158503be0058182801f002c00740b5801602d2075c00b022d000e0058002817b002c05e40238016008a073c00b1799039600595de81c7002c81740e1801632a206fc00b251d036e0058f9e81ab002c51b40cf801626e2063c00b13a503160058a1a816f002c68d40af80163662051c00b1c1102760058d5a8133002c64f409580163402045c00b1c1d02060058dcc80ff002c518407d80162e9a038c00b178d01ae0058cf680cb002c672406380163362030c00b1aa9017e0058d6480b7002c6264059801625a202ac00b1931014e0058992809f002c6cd40498016350a01fc00b13dd00ee0058b94806f002c60a4035801630aa019c00b18dd00c60058bfe805f002c612402d80162eea00dc00b186900660058c57000a002c00c8e050f96008c0b48a2f1b110066a8187cb2a2600b401784330e66006c0048019007d00be00587cb2a26006c5e88d89005e390454f968f100a219c3a98e730012004cb30800b000a11fc0c48e1c805f10fcaa5800b0f9636240048f4f0c62004c72c857b00e60014663957d017e008a016c00b0f9636f400d8bd10ea639cc00481210025006e016954b001600c400d88af1c81006e005802d1ce6010401787cb003636f41b3800f2812501400981eb1cb100c600587cb198e0014140800b003636f401787cb23ca200c44b8125000900be00580de805b002c00d8dbd0f9601e40448cc7000a0a048f288070c6a00bc016823f1a8100be31a8245153900b6005800900261f2c6de836715522a5c72c857b0a52008a00dc02f0c6a01cc005802f1552006c00281670bce10d421b863514b61c5c49e86688037002c00d8013005e4b4c72c857b198e00c470287cb000a008c05f957d005a3622018c00b005e18d45548247084a244c01b807c805f005c8d4954a80370024053400b805e002c55d80308017) (q (ReplayFast.packedGroup 5 0x6c00487e30e9203a43a580b300321b3437686e9000a004423d90f7003f039c03d4011800a00340048903001f254409b400d80065bcc00d40039656000415c80090046006400280e726f2226c40380030d9a403c1628f8901ca47941c1800f027e00ea001c2b9280253d42198032800300044a187330186006a000c6c90012000c38b87330e6202cc00d800d004600640058005017e102420388c7035643840098079011e0f9c05e800101d603e405a80fb23ee021c30a887f06f22a92001c0030036001e00687488007002415c9569145e0064011800500064b7c00f8033000e00847c380df002251ca010c47b097a51cc0b1801191360044aa39553100e5a0200fc0052ad20ae4014862d1eea1b2403480310222036405586cd11ea165c56c400380320014ab48a2f05721b24004803304ea000c3a286ef045a007c28c8050803f000c0049569057228bc0028019006609d43a286ed0dde08b405586e11b8a00aa001c0092ad20ae45178005003200cc13a8f75003e11ec00186ed0df21d1c2139164803f004c09b96011205000e00486c9003e006400280232ad228bc01b80350042132c2f3800301b656b4aa94021aad228bc002801900121b2400f82b9006609d48c080cb00421934246401f809a007a01bcdd12ad20ae45179311000a008c01a83ef1f5d00d60278035012a3ccc040403380223564aa340318e664b7c0154029807e00640028059019d00960118019000a014c06780c5126e031a00dc009000a006c073800b004a09fcaa3402580160024721401b800a008caf38005004619d400d8019004a03e4018806300ca03f439683690d0e474c4488d371012227405b83950b8657ba012c005006603f44b680248037006c014803381ea00da014c0fd2dda00968f2804880371a6c0118675001203e4018806300ca03f4396836905861a1c06091d32a8e03fc448889b00162024408889d11421fc401980e5004a0e543ec95ef200e482417b825f0b861b3c2328afd0072057a004c1890052001402d80190cee006c004801300fe025404c80451e9e022c023804f00960ae4068404b8af6172c04e40478012004c00d80451e9e022c2bd802901320254002805b003219dc02380812afa065c04e4047808a18c405497171225011600d8015008a02040239561009d011e00d80a3012a011c03e80150012004c078812a808f006c02280810052026404a807f00b600640028009048e18d403b80790dd6012c049804f01e60244023962a808b001400d80950052026414080448097005496f801b01aa0014ac3809b1456179c89c4045887e028c04a802d008a022a014c0890012) (ReplayFast.packedGroup 4 0x580090046000c00d8001000a0ae421f9547039a1d4c14095e703510006001800b087e0004004801c800700040048027002a001c0008009004e0104011800b087e005c00186c1000a02b433a800f001a554a007c011012900360098577087e11fc38488911132551c01687532e4a219c07b95d48017008c005806b001a003c0018061000a05a4017400f800200240068027002a001a006c00b0002002400e801b0572002c057806b0046015400286750ecd002e00080090016050c517801a80070004004904e80030064001801b001e0294000800d0012008c00280e70cea4de444d88072a8e56440e6813712da3cbc03040198012003472140118132020c04e400f802211ec004801300020034002801f0032551cac881cd050211f4aa99021001d007e011800d0006000436086db128609b4bad8731004100460048023001a000c00080110e8a1c5439880b3003e1b04136975b00435a8c02b401f80020014004800d0006006407393ef1136551cac88807008604ec09f806d0b650046001801b0db603a436686db0dda1ba400887430dde1b8400280190012000c00d8011086e004c0068001004a060400f8b5b11820a1c01e401f80020034004801e8023004c000800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40156 : (runProg 6 (evenMask 217) (s40156,get4 s40156 0) p40156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h64 h76 h84 h90 h94 h100 h111 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s40156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7139,(R u1 Z3 1)⟩,⟨(R Z703 u94 94),Z4441,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1485,(R Z5088 u84 84),Z1485,Z1485⟩,⟨(R Z2268 u36 36),(R Z5643 u115 115),(R Z2268 u36 36),(R Z2268 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,Z7523,(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,(R Z4654 u115 115),Z882,Z882⟩,⟨Z1732,(R Z5220 u124 124),Z1732,Z1732⟩,⟨(R u121 Z2551 121),Z5966,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4024 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1109,(R Z4813 u76 76),Z1109,Z1109⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5371 u90 90) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6546,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z547,Z4224,Z547,Z547⟩,⟨(R (R Z1313 u30 30) u58 58),Z4953,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2102 57),(R Z5492 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3382,Z6922,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3609,Z7223,(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z4518,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,(R (R Z5121 u84 84) u114 114),Z1581,Z1581⟩,⟨(R (R Z2344 u111 111) u125 125),Z5754,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩⟩,⟨⟨Z271,Z3801,Z7589,Z271⟩,⟨Z943,(R (R Z4703 u115 115) u124 124),Z943,Z943⟩,⟨Z1791,Z5268,Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z6062,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4082,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z4859 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1973,(R Z5393 u90 90),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6690 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z563,(R Z4275 u90 90),Z563,Z563⟩,⟨Z1376,Z4987,Z1376,Z1376⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5545 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3433,Z6972,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7338,(R u1 Z40 1)⟩,⟨Z794,Z4563,Z794,Z794⟩,⟨Z1611,(R (R Z5166 u84 84) u114 114),Z1611,Z1611⟩,⟨Z2403,(R Z5784 u124 124),Z2403,Z2403⟩⟩,⟨⟨(R u7 Z304 7),Z3840,Z7693,(R u7 Z304 7)⟩,⟨(R Z992 u52 52),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5296 u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6238,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z453,(R Z4124 u84 84),Z453,Z453⟩,⟨Z1183,(R Z4885 u76 76),Z1183,Z1183⟩,⟨(R u71 Z2010 71),Z5427,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6800,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z631,Z4328,Z631,Z631⟩,⟨Z1397,(R Z5036 u114 114),Z1397,Z1397⟩,⟨Z2200,Z5599,Z2200,Z2200⟩,⟨Z3470,Z7058,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,Z7492,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),(R Z4614 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5198 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2474 64),(R (R Z5823 u114 114) u115 115),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3974 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,(R (R Z4784 u76 76) u90 90),Z1074,Z1074⟩,⟨Z1905,(R Z5333 u90 90),Z1905,Z1905⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6414,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z499,(R (R Z4172 u84 84) u115 115),Z499,Z499⟩,⟨(R Z1229 u84 84),Z4930,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2067 100),(R Z5467 u114 114),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4399 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1413,(R Z5065 u84 84),Z1413,Z1413⟩,⟨Z2239,(R Z5619 u114 114),Z2239,Z2239⟩,⟨Z3521,Z7101,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,Z7158,(R u1 Z7 1)⟩,⟨(R u7 Z710 7),(R Z4447 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5095 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),(R Z5715 u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R Z7528 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),Z4660,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u100 Z1740 100),Z5236,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5982,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4042 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,(R (R Z4820 u76 76) u114 114),Z1121,Z1121⟩,⟨Z1954,(R (R Z5376 u90 90) u114 114),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6570,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z551,(R Z4231 u114 114),Z551,Z551⟩,⟨Z1347,(R Z4960 u114 114),Z1347,Z1347⟩,⟨(R u121 Z2119 121),(R Z5504 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z6932,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7253,(R u65 Z28 65)⟩,⟨Z770,(R Z4531 u114 114),Z770,Z770⟩,⟨(R u127 Z1586 127),(R Z5144 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2377 126),Z5761,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z288,Z3808,Z7593,Z288⟩,⟨(R (R Z968 u84 84) u115 115),(R Z4716 u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5272 u115 115),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2748,Z6122,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R (R Z4863 u76 76) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R Z5399 u90 90),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6733,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z569,(R Z4286 u90 90),Z569,Z569⟩,⟨Z1384,Z5012,Z1384,Z1384⟩,⟨Z2175,(R Z5553 u114 114),Z2175,Z2175⟩,⟨Z3443,Z6986,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z7401,(R u1 Z45 1)⟩,⟨Z804,(R Z4570 u115 115),Z804,Z804⟩,⟨(R u64 Z1616 64),(R (R Z5173 u84 84) u115 115),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2425 u63 63),(R Z5796 u114 114),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z309 7),Z3859,Z7743,(R u7 Z309 7)⟩,⟨Z1032,(R (R Z4758 u76 76) u84 84),Z1032,Z1032⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5313 u90 90),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6350,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z461,(R Z4131 u84 84),Z461,Z461⟩,⟨Z1194,(R (R Z4899 u76 76) u124 124),Z1194,Z1194⟩,⟨(R u71 Z2022 71),Z5434,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z6812,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z641,(R Z4347 u114 114),Z641,Z641⟩,⟨Z1401,(R Z5043 u114 114),Z1401,Z1401⟩,⟨Z2212,(R Z5603 u115 115),Z2212,Z2212⟩,⟨Z3477,Z7077,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,Z7500,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),(R Z4626 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R (R Z5202 u90 90) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5838 u114 114) u115 115),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3988 u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R (R Z4790 u76 76) u90 90),Z1079,Z1079⟩,⟨Z1919,(R Z5342 u90 90),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6434,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z514,(R (R Z4184 u84 84) u124 124),Z514,Z514⟩,⟨(R u57 Z1248 57),(R Z4937 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2072 120),(R Z5475 u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨Z679,Z4408,Z679,Z679⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5073 u84 84) u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2243,Z5625,Z2243,Z2243⟩,⟨Z3527,Z7113,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7192,(R u1 Z15 1)⟩,⟨(R u7 Z719 7),Z4454,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5108 u84 84),Z1553,Z1553⟩,⟨Z2313,(R Z5730 u124 124),Z2313,Z2313⟩⟩,⟨⟨Z247,Z3775,Z7541,Z247⟩,⟨Z917,(R (R Z4675 u114 114) u115 115),Z917,Z917⟩,⟨Z1756,Z5240,Z1756,Z1756⟩,⟨Z2629,Z5998,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u94 94),(R Z4828 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1960,(R Z5382 u90 90),Z1960,Z1960⟩,⟨(R u121 Z2953 121),Z6602,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z555,(R Z4247 u124 124),Z555,Z555⟩,⟨Z1363,Z4970,Z1363,Z1363⟩,⟨(R u121 Z2126 121),Z5514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z6947,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7297,(R u65 Z32 65)⟩,⟨Z777,(R Z4545 u124 124),Z777,Z777⟩,⟨Z1591,(R (R Z5151 u84 84) u114 114),Z1591,Z1591⟩,⟨(R u126 Z2386 126),(R Z5769 u115 115),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z293,Z3823,Z7605,Z293⟩,⟨Z973,(R Z4741 u76 76),Z973,Z973⟩,⟨(R u100 Z1851 100),(R Z5279 u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2758,(R Z6158 u111 111),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),(R Z4099 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R Z4869 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6749,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z615,(R Z4299 u90 90),Z615,Z615⟩,⟨Z1389,(R Z5016 u115 115),Z1389,Z1389⟩,⟨Z2185,(R Z5564 u124 124),Z2185,Z2185⟩,⟨Z3449,Z6996,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,Z7418,(R u65 Z65 65)⟩,⟨Z808,(R Z4583 u124 124),Z808,Z808⟩,⟨Z1640,(R (R (R Z5181 u84 84) u114 114) u124 124),Z1640,Z1640⟩,⟨Z2459,(R (R Z5802 u114 114) u115 115),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z316 7),Z3863,Z7753,(R u7 Z316 7)⟩,⟨Z1051,(R (R (R Z4766 u76 76) u84 84) u124 124),Z1051,Z1051⟩,⟨Z1893,(R Z5318 u90 90),Z1893,Z1893⟩,⟨Z2838,Z6366,Z2838,Z2838⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4148 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1207 u56 56),(R Z4911 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5438 u115 115),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6841,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z649,(R Z4363 u124 124),Z649,Z649⟩,⟨Z1405,(R Z5052 u124 124),Z1405,Z1405⟩,⟨Z2223,Z5609,Z2223,Z2223⟩,⟨Z3501,Z7086,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3725,Z7504,Z158⟩,⟨(R u65 Z856 65),Z4635,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5208,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u128 128),(R (R Z5845 u115 115) u124 124),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4006 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4795 u76 76) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1923,(R (R Z5346 u90 90) u114 114),Z1923,Z1923⟩,⟨(R u120 Z2914 120),Z6502,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z519,Z4200,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z4943 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2076 120),Z5481,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3357,Z6896,Z3357,Z3357⟩⟩,⟨⟨Z687,Z4428,Z687,Z687⟩,⟨Z1447,(R (R Z5078 u84 84) u90 90),Z1447,Z1447⟩,⟨Z2249,(R Z5630 u124 124),Z2249,Z2249⟩,⟨Z3534,Z7123,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7205,(R u65 Z19 65)⟩,⟨(R u7 Z725 7),(R Z4463 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u63 63),(R Z5117 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5741 u114 114) u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z267,Z3782,Z7578,Z267⟩,⟨Z935,(R (R Z4687 u114 114) u124 124),Z935,Z935⟩,⟨(R Z1787 u36 36),(R Z5245 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2637 u52 52),(R Z6018 u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4070,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R Z4834 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,(R Z5386 u90 90),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6634,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,(R Z4262 u90 90),Z559,Z559⟩,⟨Z1369,Z4981,Z1369,Z1369⟩,⟨Z2140,(R Z5519 u124 124),Z2140,Z2140⟩,⟨Z3425,Z6953,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7326,(R u1 Z36 1)⟩,⟨Z783,Z4554,Z783,Z783⟩,⟨(R u127 Z1597 127),(R (R Z5159 u84 84) u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2393 126),(R Z5775 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z297,Z3833,Z7673,Z297⟩,⟨Z981,(R (R Z4745 u76 76) u114 114),Z981,Z981⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5290 u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2767 u125 125),Z6198,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z436,(R Z4114 u124 124),Z436,Z436⟩,⟨(R u71 Z1172 71),(R Z4876 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z5421,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6789,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z625,(R (R Z4308 u90 90) u124 124),Z625,Z625⟩,⟨Z1393,Z5025,Z1393,Z1393⟩,⟨Z2189,(R (R Z5575 u114 114) u124 124),Z2189,Z2189⟩,⟨Z3455,Z7038,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3692,Z7448,(R u65 Z69 65)⟩,⟨(R u1 Z814 1),(R Z4598 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5193 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u64 Z2464 64),(R Z5812 u124 124),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3875,Z7798,(R u71 Z320 71)⟩,⟨Z1058,(R Z4775 u76 76),Z1058,Z1058⟩,⟨Z1899,(R (R Z5325 u90 90) u124 124),Z1899,Z1899⟩,⟨(R Z2851 u63 63),Z6386,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4160 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1222,(R Z4921 u90 90),Z1222,Z1222⟩,⟨(R u120 Z2059 120),Z5460,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3319,Z6884,Z3319,Z3319⟩⟩,⟨⟨Z653,Z4372,Z653,Z653⟩,⟨Z1409,(R Z5060 u84 84),Z1409,Z1409⟩,⟨Z2235,Z5613,Z2235,Z2235⟩,⟨Z3509,Z7090,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3732,Z7512,(R Z165 u36 36)⟩,⟨Z868,(R Z4644 u124 124),Z868,Z868⟩,⟨Z1706,Z5214,Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R (R Z5864 u115 115) u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4018 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4804 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,(R Z5366 u90 90),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6522 u111 111),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z541 u76 76),Z4212,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1296,(R (R Z4947 u90 90) u115 115),Z1296,Z1296⟩,⟨(R u57 Z2093 57),(R Z5486 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩,⟨⟨Z696,Z4434,Z696,Z696⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2258,(R Z5636 u124 124),Z2258,Z2258⟩,⟨Z3550,Z7132,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,Z7146,(R u1 Z4 1)⟩,⟨(R Z704 u94 94),Z4442,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1487,(R Z5089 u84 84),Z1487,Z1487⟩,⟨Z2269,(R (R Z5645 u115 115) u124 124),Z2269,Z2269⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,Z7524,(R u7 (R u1 Z205 1) 7)⟩,⟨Z885,(R Z4655 u115 115),Z885,Z885⟩,⟨(R Z1734 u36 36),Z5222,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2556 u114 114) u115 115),Z5970,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4026 u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1112,(R Z4816 u76 76),Z1112,Z1112⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5373 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6550,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,Z4226,Z548,Z548⟩,⟨(R (R Z1314 u30 30) u58 58),Z4956,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R (R Z5494 u114 114) u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,Z6925,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,Z7232,(R u65 Z25 65)⟩,⟨(R u71 Z745 71),Z4522,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,(R Z5123 u84 84),Z1582,Z1582⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z5755 u114 114),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨Z284,Z3803,Z7590,Z284⟩,⟨(R Z964 u84 84),(R (R Z4704 u115 115) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1817 u115 115),Z5269,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6078,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4084,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z4860 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1974,(R (R Z5395 u90 90) u124 124),Z1974,Z1974⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨Z564,(R Z4276 u90 90),Z564,Z564⟩,⟨Z1378,(R Z4989 u124 124),Z1378,Z1378⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5549 u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3437,Z6974,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7356,(R u1 Z41 1)⟩,⟨Z798,Z4564,Z798,Z798⟩,⟨Z1612,(R Z5168 u84 84),Z1612,Z1612⟩,⟨Z2405,Z5789,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z305 7),Z3841,Z7696,(R u7 Z305 7)⟩,⟨(R Z994 u52 52),(R (R Z4753 u76 76) u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5301 u114 114) u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u126 Z2806 126),Z6294,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z454,(R (R Z4126 u84 84) u90 90),Z454,Z454⟩,⟨Z1184,(R (R Z4887 u76 76) u124 124),Z1184,Z1184⟩,⟨(R u71 Z2013 71),(R Z5429 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3255 127),Z6807,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z632,Z4340,Z632,Z632⟩,⟨Z1398,(R Z5037 u115 115),Z1398,Z1398⟩,⟨Z2204,Z5600,Z2204,Z2204⟩,⟨Z3471,Z7068,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,Z7493,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),(R Z4615 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5199 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,(R (R Z5826 u114 114) u124 124),Z2493,Z2493⟩⟩,⟨⟨(R u71 Z326 71),(R Z3976 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,(R (R Z4786 u76 76) u90 90),Z1075,Z1075⟩,⟨Z1908,(R (R Z5334 u90 90) u114 114),Z1908,Z1908⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6418,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z500,(R Z4176 u84 84),Z500,Z500⟩,⟨Z1235,(R Z4931 u114 114),Z1235,Z1235⟩,⟨(R u120 (R u100 Z2068 100) 120),Z5469,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4403 u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1414,(R Z5066 u84 84),Z1414,Z1414⟩,⟨(R Z2240 u111 111),(R Z5620 u115 115),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3522,Z7103,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R Z7160 u111 111),(R u1 Z12 1)⟩,⟨(R u7 Z713 7),(R Z4448 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5096 u84 84) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5718,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,Z7530,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4666 u124 124),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1749 100),Z5237,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5986,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4043 u76 76) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),(R (R Z4821 u76 76) u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1955,(R (R Z5377 u90 90) u115 115),Z1955,Z1955⟩,⟨(R u121 Z2949 121),Z6574,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z552,(R Z4235 u115 115),Z552,Z552⟩,⟨Z1349,Z4962,Z1349,Z1349⟩,⟨(R u121 Z2121 121),Z5511,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3390,Z6936,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7254 u111 111),(R u65 Z29 65)⟩,⟨Z771,(R Z4535 u115 115),Z771,Z771⟩,⟨(R u127 Z1588 127),(R (R Z5146 u84 84) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2380 126),(R Z5762 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z289,Z3809,(R Z7594 u111 111),Z289⟩,⟨(R Z969 u115 115),(R (R Z4733 u76 76) u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u100 Z1848 100),Z5273,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2749,Z6126,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z421 65),Z4094,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R Z4864 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R (R Z5401 u90 90) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6734,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R Z4288 u90 90),Z599,Z599⟩,⟨Z1385,Z5013,Z1385,Z1385⟩,⟨Z2177,(R Z5554 u115 115),Z2177,Z2177⟩,⟨Z3445,Z6993,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7405,(R u65 Z62 65)⟩,⟨(R Z805 u76 76),(R Z4571 u115 115),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u64 Z1626 64),(R Z5174 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2426 u63 63),(R Z5797 u115 115),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z312 7),Z3860,Z7749,(R u7 Z312 7)⟩,⟨Z1044,(R (R Z4759 u76 76) u84 84),Z1044,Z1044⟩,⟨(R u100 Z1866 100),(R Z5314 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2818 126),Z6354,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z462,(R Z4136 u84 84),Z462,Z462⟩,⟨Z1203,(R Z4904 u84 84),Z1203,Z1203⟩,⟨Z2030,Z5435,Z2030,Z2030⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z6823,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z644,Z4354,Z644,Z644⟩,⟨Z1402,(R (R Z5045 u114 114) u124 124),Z1402,Z1402⟩,⟨Z2213,Z5604,Z2213,Z2213⟩,⟨Z3489,Z7078,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,Z7501,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R Z4627 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R (R Z5203 u90 90) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5839 u114 114),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3990 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z4791 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1920,(R Z5343 u90 90),Z1920,Z1920⟩,⟨(R u120 Z2908 120),(R Z6438 u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z515,(R Z4191 u90 90),Z515,Z515⟩,⟨(R u57 Z1250 57),(R Z4938 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5476 u115 115),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4414 u124 124),Z680,Z680⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5074 u84 84) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2245,(R Z5626 u114 114),Z2245,Z2245⟩,⟨Z3530,Z7118,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,Z7198,(R u1 Z16 1)⟩,⟨(R u7 Z720 7),Z4455,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R (R Z5109 u84 84) u114 114),Z1554,Z1554⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5732 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z262,Z3776,(R Z7543 u111 111),Z262⟩,⟨Z922,(R Z4679 u114 114),Z922,Z922⟩,⟨(R Z1763 u114 114),(R Z5241 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2632,Z6002,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z366 71),(R Z4058 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R Z4829 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,(R Z5383 u90 90),Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z6610,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z556,(R Z4248 u124 124),Z556,Z556⟩,⟨Z1364,(R Z4973 u114 114),Z1364,Z1364⟩,⟨(R u121 Z2128 121),(R Z5515 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,Z6949,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7308,(R u65 Z33 65)⟩,⟨Z779,(R Z4546 u124 124),Z779,Z779⟩,⟨(R u127 Z1592 127),(R Z5153 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2388 126),Z5770,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z294,Z3824,Z7608,Z294⟩,⟨Z975,(R Z4742 u76 76),Z975,Z975⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5281,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2761,Z6174,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),(R Z4103 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R (R Z4870 u76 76) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R (R Z5408 u90 90) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6754,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z620,(R (R Z4305 u90 90) u124 124),Z620,Z620⟩,⟨Z1390,Z5017,Z1390,Z1390⟩,⟨Z2186,(R Z5566 u114 114),Z2186,Z2186⟩,⟨Z3451,Z7000,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7428,(R u65 Z66 65)⟩,⟨(R Z809 u76 76),(R Z4584 u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1649,(R (R Z5183 u84 84) u115 115),Z1649,Z1649⟩,⟨Z2461,(R (R Z5805 u114 114) u124 124),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z317 7),Z3864,Z7754,(R u7 Z317 7)⟩,⟨Z1053,(R (R Z4768 u76 76) u90 90),Z1053,Z1053⟩,⟨Z1894,(R Z5320 u90 90),Z1894,Z1894⟩,⟨(R Z2848 u56 56),Z6370,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4150 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1210,(R Z4914 u84 84),Z1210,Z1210⟩,⟨(R (R Z2056 u36 36) u56 56),Z5439,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6844,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z650,(R Z4364 u124 124),Z650,Z650⟩,⟨Z1406,(R (R Z5057 u84 84) u90 90),Z1406,Z1406⟩,⟨Z2224,Z5610,Z2224,Z2224⟩,⟨Z3503,Z7087,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z162,Z3726,Z7506,Z162⟩,⟨Z859,Z4636,Z859,Z859⟩,⟨(R u65 Z1701 65),Z5209,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z5848 u124 124),Z2507,Z2507⟩⟩,⟨⟨Z334,(R Z4010 u76 76),Z334,Z334⟩,⟨(R Z1099 u54 54),(R (R (R Z4797 u76 76) u90 90) u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1924,(R (R Z5347 u90 90) u115 115),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6506,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z535,Z4203,Z535,Z535⟩,⟨(R u121 Z1279 121),(R Z4944 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z5482 u114 114),Z2083,Z2083⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨Z689,Z4430,Z689,Z689⟩,⟨Z1458,(R (R Z5079 u84 84) u90 90),Z1458,Z1458⟩,⟨Z2252,(R Z5632 u114 114),Z2252,Z2252⟩,⟨Z3545,Z7129,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7206,(R u65 Z20 65)⟩,⟨(R u71 Z733 71),(R Z4464 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1578 u63 63),(R Z5118 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2330,(R (R Z5745 u115 115) u124 124),Z2330,Z2330⟩⟩,⟨⟨Z268,Z3783,Z7580,Z268⟩,⟨Z938,(R (R Z4688 u114 114) u124 124),Z938,Z938⟩,⟨(R Z1788 u36 36),Z5261,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2719,Z6030,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z370 71),Z4071,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R (R Z4836 u76 76) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,(R (R Z5388 u90 90) u124 124),Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R Z6642 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z560,(R Z4263 u90 90),Z560,Z560⟩,⟨Z1372,Z4982,Z1372,Z1372⟩,⟨Z2151,(R Z5540 u124 124),Z2151,Z2151⟩,⟨Z3427,Z6958,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7333,(R u1 Z37 1)⟩,⟨Z784,Z4558,Z784,Z784⟩,⟨(R u127 Z1598 127),(R (R Z5160 u84 84) u115 115),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2394 126),(R (R Z5777 u114 114) u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z298,Z3835,(R Z7675 u111 111),Z298⟩,⟨Z982,(R Z4747 u76 76),Z982,Z982⟩,⟨(R u100 Z1857 100),(R Z5292 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2769 u125 125),Z6214,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z440,(R Z4115 u124 124),Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R Z4881 u76 76) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5423,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3204 126),Z6793,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z626,Z4316,Z626,Z626⟩,⟨Z1394,(R Z5027 u124 124),Z1394,Z1394⟩,⟨Z2194,(R (R Z5579 u115 115) u124 124),Z2194,Z2194⟩,⟨Z3456,Z7043,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,Z7449,(R u65 Z70 65)⟩,⟨(R u1 Z817 1),(R Z4602 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1657 u128 128),(R Z5194 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u64 Z2471 64),(R Z5817 u114 114),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3881,Z7802,(R u71 Z321 71)⟩,⟨Z1070,(R Z4777 u76 76),Z1070,Z1070⟩,⟨Z1900,(R Z5327 u90 90),Z1900,Z1900⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6390 u111 111),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4162 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u120 Z1223 120),Z4922,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u100 Z2061 100),(R Z5462 u124 124),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4383,Z654,Z654⟩,⟨Z1410,(R Z5062 u84 84),Z1410,Z1410⟩,⟨(R Z2236 u111 111),(R Z5615 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3515,Z7091,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3733,Z7513,(R Z166 u36 36)⟩,⟨Z875,(R Z4650 u114 114),Z875,Z875⟩,⟨Z1712,Z5215,Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z5954,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4020 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R Z4806 u76 76),Z1103,Z1103⟩,⟨Z1937,(R (R Z5367 u90 90) u114 114),Z1937,Z1937⟩,⟨(R (R u120 Z2928 120) u128 128),Z6534,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),Z4214,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1302,(R Z4948 u90 90),Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z5488 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,Z6907,Z3376,Z3376⟩⟩,⟨⟨(R Z699 u94 94),Z4436,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5083 u84 84) u90 90) u115 115),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2261,(R (R Z5638 u114 114) u115 115),Z2261,Z2261⟩,⟨Z3551,Z7133,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,Z7147,(R u1 Z5 1)⟩,⟨Z705,Z4443,Z705,Z705⟩,⟨Z1490,(R Z5092 u84 84),Z1490,Z1490⟩,⟨(R u100 Z2270 100),(R Z5648 u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3741,Z7526,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z4658,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1735 u36 36),Z5225,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5974,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4036 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R Z4817 u76 76),Z1114,Z1114⟩,⟨Z1951,(R Z5374 u90 90),Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6554,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z549,Z4227,Z549,Z549⟩,⟨Z1341,Z4957,Z1341,Z1341⟩,⟨(R u121 Z2115 121),(R (R Z5497 u114 114) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z6926,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z7250,(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z4524,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1583 127),(R (R Z5125 u84 84) u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2346 u125 125),Z5757,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z286,Z3805,Z7591,Z286⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4714 u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u100 Z1845 100),Z5270,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6114,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4086,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z4861 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,(R (R Z5397 u90 90) u114 114),Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z6723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z565,(R Z4280 u90 90),Z565,Z565⟩,⟨Z1379,Z5008,Z1379,Z1379⟩,⟨Z2166,Z5551,Z2166,Z2166⟩,⟨Z3439,Z6976,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7357,(R u1 Z42 1)⟩,⟨Z799,(R Z4566 u114 114),Z799,Z799⟩,⟨Z1614,(R (R Z5170 u84 84) u124 124),Z1614,Z1614⟩,⟨Z2412,(R Z5790 u114 114),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z306 7),Z3854,Z7741,(R u7 Z306 7)⟩,⟨Z1023,(R (R Z4754 u76 76) u84 84),Z1023,Z1023⟩,⟨(R u100 Z1862 100),(R (R Z5305 u115 115) u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 Z2807 126),Z6310,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z456,(R (R Z4127 u84 84) u90 90),Z456,Z456⟩,⟨Z1187,(R (R (R Z4892 u76 76) u114 114) u124 124),Z1187,Z1187⟩,⟨(R u71 Z2016 71),Z5432,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6808,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z635,Z4342,Z635,Z635⟩,⟨Z1399,Z5038,Z1399,Z1399⟩,⟨Z2206,Z5601,Z2206,Z2206⟩,⟨Z3472,Z7072,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,Z7494,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),Z4623,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z5200 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R (R Z5830 u115 115) u124 124),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3978 u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R (R Z4788 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1909,(R (R Z5338 u90 90) u124 124),Z1909,Z1909⟩,⟨(R u127 Z2865 127),Z6422,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z503,(R (R Z4182 u84 84) u124 124),Z503,Z503⟩,⟨(R u57 Z1239 57),Z4933,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2070 120),(R Z5471 u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3337,Z6890,Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4404 u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5067 u84 84) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2241 u111 111),Z5621,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3524,Z7110,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z7163,(R u1 Z13 1)⟩,⟨(R u7 Z714 7),(R Z4450 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5100 u84 84) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,(R Z5719 u114 114),Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,Z7533,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4667 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u100 Z1751 100),Z5238,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5990,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4044 u76 76) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),(R (R Z4824 u76 76) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,(R Z5378 u90 90),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6582,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z553,Z4239,Z553,Z553⟩,⟨Z1358,(R Z4964 u124 124),Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z5512,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3412,Z6938,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7256,(R u65 Z30 65)⟩,⟨Z773,Z4539,Z773,Z773⟩,⟨(R u127 Z1589 127),(R Z5148 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2382 126),(R Z5766 u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z290,Z3818,Z7596,Z290⟩,⟨Z971,(R Z4734 u76 76),Z971,Z971⟩,⟨(R u100 Z1849 100),(R Z5275 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2755,Z6130,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z422 65),Z4096,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z4866 u76 76) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6738,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z602,(R (R Z4291 u90 90) u114 114),Z602,Z602⟩,⟨Z1386,Z5014,Z1386,Z1386⟩,⟨Z2180,(R Z5557 u124 124),Z2180,Z2180⟩,⟨Z3446,Z6994,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z7413,(R u65 Z63 65)⟩,⟨(R Z806 u76 76),Z4575,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1637,(R (R Z5176 u84 84) u124 124),Z1637,Z1637⟩,⟨(R Z2427 u63 63),Z5798,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z3861,Z7750,(R u7 Z314 7)⟩,⟨Z1046,(R (R Z4761 u76 76) u84 84),Z1046,Z1046⟩,⟨Z1871,(R Z5316 u90 90),Z1871,Z1871⟩,⟨Z2825,Z6358,Z2825,Z2825⟩⟩,⟨⟨Z473,(R Z4138 u84 84),Z473,Z473⟩,⟨(R Z1205 u56 56),(R (R Z4905 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2052 u36 36),Z5436,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6829,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z646,Z4356,Z646,Z646⟩,⟨Z1403,(R Z5047 u115 115),Z1403,Z1403⟩,⟨Z2217,(R Z5606 u124 124),Z2217,Z2217⟩,⟨Z3498,Z7084,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,Z7502,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),(R Z4630 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z5204 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z5841 u114 114) u124 124),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3998 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R (R Z4792 u76 76) u90 90),Z1088,Z1088⟩,⟨Z1921,(R Z5344 u90 90),Z1921,Z1921⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6494,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z517,Z4196,Z517,Z517⟩,⟨(R u121 Z1274 121),(R Z4939 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2074 100),Z5477,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4415 u124 124),Z682,Z682⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5075 u84 84) u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2246,(R Z5627 u115 115),Z2246,Z2246⟩,⟨Z3531,Z7120,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7202,(R u1 Z17 1)⟩,⟨(R u7 Z722 7),Z4456,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,(R (R Z5113 u84 84) u124 124),Z1564,Z1564⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5733 u115 115),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z263,Z3778,Z7545,Z263⟩,⟨Z924,(R (R Z4685 u114 114) u124 124),Z924,Z924⟩,⟨Z1765,(R Z5242 u115 115),Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6010,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4060 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R Z4831 u76 76),Z1129,Z1129⟩,⟨Z1965,(R (R Z5384 u90 90) u114 114),Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z6614,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,(R Z4254 u90 90),Z557,Z557⟩,⟨Z1365,(R Z4977 u124 124),Z1365,Z1365⟩,⟨Z2136,(R Z5516 u115 115),Z2136,Z2136⟩,⟨Z3422,Z6951,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7314,(R u65 Z34 65)⟩,⟨Z780,(R Z4547 u124 124),Z780,Z780⟩,⟨(R u127 Z1594 127),(R (R Z5155 u84 84) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2390 126),(R Z5772 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z295,Z3825,Z7646,Z295⟩,⟨Z976,(R Z4743 u76 76),Z976,Z976⟩,⟨(R u100 Z1853 100),(R Z5283 u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2764,Z6190,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),Z4107,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R Z4872 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6760,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z621,(R (R Z4306 u90 90) u124 124),Z621,Z621⟩,⟨Z1391,(R Z5019 u124 124),Z1391,Z1391⟩,⟨Z2187,Z5568,Z2187,Z2187⟩,⟨Z3452,Z7009,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7445,(R u65 Z67 65)⟩,⟨(R Z810 u76 76),Z4590,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5185 u84 84) u115 115) u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u64 Z2462 64),(R Z5807 u115 115),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3866,Z7755,(R u71 Z318 71)⟩,⟨Z1054,(R Z4771 u76 76),Z1054,Z1054⟩,⟨Z1895,(R (R Z5321 u90 90) u114 114),Z1895,Z1895⟩,⟨(R (R Z2849 u56 56) u63 63),Z6374,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4154 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u120 Z1212 120),(R (R Z4915 u84 84) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u100 Z2057 100),(R Z5441 u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3317,Z6847,Z3317,Z3317⟩⟩,⟨⟨Z651,Z4370,Z651,Z651⟩,⟨Z1407,(R Z5058 u84 84),Z1407,Z1407⟩,⟨Z2225,(R Z5611 u114 114),Z2225,Z2225⟩,⟨Z3505,Z7088,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3727,Z7507,(R Z163 u36 36)⟩,⟨Z864,(R Z4642 u124 124),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5212,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4012 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4800 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,(R Z5348 u90 90),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6514,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z538,Z4204,Z538,Z538⟩,⟨(R u121 Z1280 121),(R Z4945 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),(R Z5483 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z6898 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z691,Z4431,Z691,Z691⟩,⟨Z1461,(R (R Z5080 u84 84) u90 90),Z1461,Z1461⟩,⟨Z2254,(R Z5633 u115 115),Z2254,Z2254⟩,⟨Z3547,Z7130,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3606,Z7207,(R u65 Z21 65)⟩,⟨(R u71 Z736 71),Z4514,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u63 63),(R Z5119 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2339,(R Z5748 u124 124),Z2339,Z2339⟩⟩,⟨⟨Z269,Z3784,Z7582,Z269⟩,⟨Z940,(R Z4695 u115 115),Z940,Z940⟩,⟨(R Z1789 u36 36),(R Z5262 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2735,Z6046,Z2735,Z2735⟩⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z4852 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1971,(R Z5390 u90 90),Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z6674,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z561,(R Z4264 u90 90),Z561,Z561⟩,⟨Z1373,Z4984,Z1373,Z1373⟩,⟨(R (R Z2157 u46 46) u58 58),Z5542,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3428,Z6961,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7335,(R u1 Z38 1)⟩,⟨Z787,Z4560,Z787,Z787⟩,⟨Z1600,(R Z5161 u84 84),Z1600,Z1600⟩,⟨Z2396,(R Z5779 u115 115),Z2396,Z2396⟩⟩,⟨⟨(R u7 Z302 7),Z3837,Z7691,(R u7 Z302 7)⟩,⟨Z984,(R (R Z4749 u76 76) u124 124),Z984,Z984⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5293 u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2770 u125 125),Z6218,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z450,(R Z4116 u124 124),Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R Z4883 u76 76) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5424,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),Z6795,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z628,Z4318,Z628,Z628⟩,⟨Z1395,(R Z5030 u114 114),Z1395,Z1395⟩,⟨Z2196,(R Z5582 u124 124),Z2196,Z2196⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,Z7490,(R u65 Z71 65)⟩,⟨(R u1 Z823 1),(R Z4603 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5195 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,Z5819,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z322 71),(R Z3903 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,(R (R Z4779 u76 76) u115 115),Z1072,Z1072⟩,⟨Z1902,(R Z5330 u90 90),Z1902,Z1902⟩,⟨(R u120 Z2854 120),Z6406,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z493,(R Z4164 u84 84),Z493,Z493⟩,⟨(R u120 Z1224 120),Z4924,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z5464,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨Z3322,Z6886,Z3322,Z3322⟩⟩,⟨⟨Z657,Z4391,Z657,Z657⟩,⟨Z1411,(R Z5063 u84 84),Z1411,Z1411⟩,⟨(R Z2237 u111 111),Z5617,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3517,(R Z7092 u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3735,Z7516,(R (R Z188 u76 76) u84 84)⟩,⟨Z877,(R Z4651 u114 114),Z877,Z877⟩,⟨Z1720,(R Z5216 u114 114),Z1720,Z1720⟩,⟨(R u57 Z2522 57),Z5958,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4022 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z4809 u76 76),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5368 u90 90) u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6538,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4218,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4950 u90 90) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2097 57),(R Z5489 u115 115),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u94 94),Z4439,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5084 u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2264 u36 36),(R Z5639 u114 114),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3563,(R Z7134 u111 111),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,Z7154,(R u1 Z6 1)⟩,⟨(R u7 Z707 7),(R Z4446 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5093 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),(R Z5711 u114 114),(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3750,Z7527,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4659,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1738 u36 36),(R Z5229 u114 114),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5978,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4041 u76 76) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R Z4819 u76 76),Z1118,Z1118⟩,⟨Z1952,(R Z5375 u90 90),Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R Z6558 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z550,Z4228,Z550,Z550⟩,⟨Z1346,Z4959,Z1346,Z1346⟩,⟨(R u121 Z2117 121),(R (R Z5501 u115 115) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,(R Z6929 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z7251,(R u65 Z27 65)⟩,⟨Z758,Z4528,Z758,Z758⟩,⟨Z1585,(R (R Z5142 u84 84) u114 114),Z1585,Z1585⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z5759 u124 124),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨Z287,Z3806,Z7592,Z287⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4715 u124 124),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u100 Z1846 100),(R Z5271 u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6118,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R (R Z4862 u76 76) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1976,(R (R Z5398 u90 90) u115 115),Z1976,Z1976⟩,⟨(R u57 Z3021 57),Z6731,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z566,(R Z4283 u90 90),Z566,Z566⟩,⟨Z1381,(R Z5010 u124 124),Z1381,Z1381⟩,⟨Z2171,Z5552,Z2171,Z2171⟩,⟨Z3441,Z6982,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7399,(R u1 Z44 1)⟩,⟨Z800,(R Z4567 u114 114),Z800,Z800⟩,⟨(R u64 Z1615 64),(R (R Z5172 u84 84) u114 114),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2423,(R Z5794 u124 124),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z308 7),Z3858,Z7742,(R u7 Z308 7)⟩,⟨Z1030,(R (R Z4755 u76 76) u84 84),Z1030,Z1030⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5308 u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6334,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z459,(R Z4130 u84 84),Z459,Z459⟩,⟨Z1193,(R (R (R Z4896 u76 76) u115 115) u124 124),Z1193,Z1193⟩,⟨(R u71 Z2019 71),Z5433,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6810,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z638,Z4344,Z638,Z638⟩,⟨Z1400,(R Z5040 u124 124),Z1400,Z1400⟩,⟨Z2207,(R Z5602 u114 114),Z2207,Z2207⟩,⟨Z3475,Z7076,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,Z7495,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z4624,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5201 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z5833 u124 124),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3986 u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z4789 u76 76) u90 90),Z1077,Z1077⟩,⟨Z1911,(R Z5341 u90 90),Z1911,Z1911⟩,⟨(R u127 Z2866 127),Z6430,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z509,(R (R Z4183 u84 84) u124 124),Z509,Z509⟩,⟨(R u57 Z1242 57),(R Z4935 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z5474,Z2071,Z2071⟩,⟨Z3339,Z6891,Z3339,Z3339⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4407,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5071 u84 84) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2242,(R Z5623 u124 124),Z2242,Z2242⟩,⟨Z3525,Z7112,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7176,(R u1 Z14 1)⟩,⟨(R u7 Z716 7),(R Z4451 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),(R Z5102 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,(R Z5723 u124 124),Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,Z7539,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4668 u124 124),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1753 100),Z5239,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2625,Z5994,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z364 71),(R Z4052 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u94 94),(R Z4827 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1959,(R (R Z5380 u90 90) u124 124),Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z6586,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z554,(R Z4246 u124 124),Z554,Z554⟩,⟨Z1362,Z4966,Z1362,Z1362⟩,⟨(R u121 Z2125 121),Z5513,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3413,Z6946,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7282,(R u65 Z31 65)⟩,⟨Z774,Z4540,Z774,Z774⟩,⟨Z1590,(R Z5150 u84 84),Z1590,Z1590⟩,⟨(R u126 Z2384 126),(R Z5768 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z292,Z3822,Z7599,Z292⟩,⟨Z972,(R Z4736 u76 76),Z972,Z972⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5278,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2757,Z6150,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),(R Z4098 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z4868 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R (R Z5404 u90 90) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6744,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,(R (R Z4295 u90 90) u115 115),Z609,Z609⟩,⟨Z1388,(R Z5015 u114 114),Z1388,Z1388⟩,⟨Z2183,(R Z5560 u114 114),Z2183,Z2183⟩,⟨Z3447,Z6995,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7417,(R u65 Z64 65)⟩,⟨(R Z807 u76 76),(R Z4582 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1638,(R (R Z5179 u84 84) u114 114),Z1638,Z1638⟩,⟨Z2454,(R Z5800 u124 124),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z315 7),Z3862,(R Z7751 u111 111),(R u7 Z315 7)⟩,⟨Z1049,(R (R (R Z4762 u76 76) u84 84) u114 114),Z1049,Z1049⟩,⟨Z1879,(R Z5317 u90 90),Z1879,Z1879⟩,⟨Z2837,Z6362,Z2837,Z2837⟩⟩,⟨⟨Z484,(R Z4139 u84 84),Z484,Z484⟩,⟨(R Z1206 u56 56),(R Z4908 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5437 u114 114),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6833,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z647,(R Z4362 u124 124),Z647,Z647⟩,⟨Z1404,(R (R Z5049 u115 115) u124 124),Z1404,Z1404⟩,⟨Z2219,Z5608,Z2219,Z2219⟩,⟨Z3500,Z7085,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z7503,Z141⟩,⟨(R u65 Z854 65),(R Z4631 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R (R Z5206 u90 90) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5843 u115 115),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4000 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z4793 u76 76) u90 90) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1922,(R Z5345 u90 90),Z1922,Z1922⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6498,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z518,Z4199,Z518,Z518⟩,⟨(R u121 Z1276 121),(R Z4942 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z5479 u124 124),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4416 u124 124),Z683,Z683⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5077 u84 84) u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2248,Z5628,Z2248,Z2248⟩,⟨Z3533,Z7122,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7203,(R u1 Z18 1)⟩,⟨(R u7 Z723 7),(R Z4462 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R Z5116 u84 84),Z1574,Z1574⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5736 u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z266,Z3780,Z7568,Z266⟩,⟨Z926,(R (R Z4686 u114 114) u124 124),Z926,Z926⟩,⟨Z1782,Z5243,Z1782,Z1782⟩,⟨(R Z2635 u52 52),Z6014,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R (R Z4832 u76 76) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,(R (R Z5385 u90 90) u115 115),Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R Z6618 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z558,(R Z4261 u90 90),Z558,Z558⟩,⟨Z1366,Z4980,Z1366,Z1366⟩,⟨Z2138,Z5517,Z2138,Z2138⟩,⟨Z3424,Z6952,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7322,Z35⟩,⟨Z782,(R Z4548 u124 124),Z782,Z782⟩,⟨(R u127 Z1595 127),(R Z5158 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2391 126),(R (R Z5774 u114 114) u115 115),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z296,Z3830,Z7651,Z296⟩,⟨Z978,(R Z4744 u76 76),Z978,Z978⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5285,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2766 u125 125),Z6194,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4108,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R Z4874 u76 76) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R (R Z5413 u90 90) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3090 64),Z6783,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z623,(R (R Z4307 u90 90) u124 124),Z623,Z623⟩,⟨Z1392,(R Z5023 u114 114),Z1392,Z1392⟩,⟨Z2188,(R Z5570 u124 124),Z2188,Z2188⟩,⟨Z3454,Z7017,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7447,(R u65 Z68 65)⟩,⟨Z811,Z4594,Z811,Z811⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5188 u84 84) u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2463,(R (R Z5809 u115 115) u124 124),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R Z7767 u111 111),(R u71 Z319 71)⟩,⟨Z1056,(R Z4774 u76 76),Z1056,Z1056⟩,⟨Z1897,(R (R Z5322 u90 90) u115 115),Z1897,Z1897⟩,⟨(R (R Z2850 u56 56) u63 63),Z6382,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4158 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u120 Z1217 120),(R (R Z4919 u84 84) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2058,Z5457,Z2058,Z2058⟩,⟨Z3318,Z6856,Z3318,Z3318⟩⟩,⟨⟨Z652,Z4371,Z652,Z652⟩,⟨Z1408,(R Z5059 u84 84),Z1408,Z1408⟩,⟨Z2230,(R Z5612 u115 115),Z2230,Z2230⟩,⟨Z3506,Z7089,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3729,(R Z7509 u111 111),(R Z164 u36 36)⟩,⟨Z866,(R Z4643 u124 124),Z866,Z866⟩,⟨(R u65 Z1704 65),Z5213,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R Z5858 u114 114) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4014 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4803 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R (R Z5350 u90 90) u124 124),Z1928,Z1928⟩,⟨(R u120 Z2920 120),Z6518,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4211,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1282 u90 90),(R (R Z4946 u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2089 57),Z5484,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4432,Z693,Z693⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5081 u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2255,Z5634,Z2255,Z2255⟩,⟨Z3548,Z7131,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3608,Z7217,(R u65 Z22 65)⟩,⟨(R u71 Z739 71),Z4516,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1580,(R Z5120 u84 84),Z1580,Z1580⟩,⟨(R (R Z2342 u111 111) u125 125),Z5753,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩⟩,⟨⟨Z270,Z3786,Z7588,Z270⟩,⟨Z942,(R (R Z4702 u115 115) u124 124),Z942,Z942⟩,⟨(R Z1790 u36 36),(R Z5266 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2738,Z6054,Z2738,Z2738⟩⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,⟨(R u7 Z1141 7),(R (R Z4857 u76 76) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1972,(R (R Z5391 u90 90) u114 114),Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6678 u111 111),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z562,(R Z4274 u90 90),Z562,Z562⟩,⟨Z1375,(R Z4985 u114 114),Z1375,Z1375⟩,⟨(R (R Z2159 u46 46) u58 58),Z5544,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7337,(R u1 Z39 1)⟩,⟨Z788,Z4562,Z788,Z788⟩,⟨Z1606,(R (R Z5163 u84 84) u124 124),Z1606,Z1606⟩,⟨Z2402,(R (R Z5781 u115 115) u124 124),Z2402,Z2402⟩⟩,⟨⟨(R u7 Z303 7),Z3839,Z7692,(R u7 Z303 7)⟩,⟨Z987,(R (R Z4751 u76 76) u84 84),Z987,Z987⟩,⟨(R u100 Z1859 100),Z5294,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2771 u125 125),(R Z6222 u111 111),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z452,(R Z4123 u84 84),Z452,Z452⟩,⟨Z1182,(R (R Z4884 u76 76) u115 115),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R Z5425 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3207 126),Z6796,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z629,Z4319,Z629,Z629⟩,⟨Z1396,(R Z5034 u124 124),Z1396,Z1396⟩,⟨Z2198,Z5598,Z2198,Z2198⟩,⟨Z3469,Z7054,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,Z7491,(R u7 (R u1 Z89 1) 7)⟩,⟨Z833,(R Z4613 u124 124),Z833,Z833⟩,⟨Z1659,(R Z5197 u90 90),Z1659,Z1659⟩,⟨(R u64 Z2473 64),(R Z5821 u124 124),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3955 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,(R (R Z4782 u76 76) u124 124),Z1073,Z1073⟩,⟨Z1903,(R Z5331 u90 90),Z1903,Z1903⟩,⟨(R u120 Z2855 120),Z6410,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z496,(R (R Z4167 u84 84) u114 114),Z496,Z496⟩,⟨(R u120 Z1228 120),Z4927,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2064 120),Z5466,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3323,Z6887,Z3323,Z3323⟩⟩,⟨⟨Z663,Z4394,Z663,Z663⟩,⟨Z1412,(R Z5064 u84 84),Z1412,Z1412⟩,⟨(R Z2238 u111 111),Z5618,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3519,Z7097,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3737,Z7522,Z194⟩,⟨Z879,(R Z4652 u114 114),Z879,Z879⟩,⟨Z1729,Z5218,Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z5962,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4023 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R (R Z4811 u76 76) u124 124),Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5369 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6542,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z545,Z4222,Z545,Z545⟩,⟨(R (R Z1311 u30 30) u58 58),Z4952,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5490,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩,⟨⟨(R Z702 u94 94),Z4440,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1484,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1484,Z1484⟩,⟨(R Z2266 u36 36),(R (R Z5641 u114 114) u124 124),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3564,Z7136,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40156 ok40156)
